module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesShortSides

@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with one short side, by any factor

Hub task #7580 (continues #7574), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and
Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, **a part of item (1)** is proved, with `s` and `t` **anywhere** and the same side the short one in every gap:
* the quotient of the two side links is **at least `10¹³`** in every gap, without any upper limit; gaps with any other quotient may be mixed in if their links on the short side are light together (at most `10⁻¹³` times the least lower weight
  of a walk from `s` to `t` through all nodes).  The gain is a number;
* **any quotients, mixed in any way**, if the rungs have no peak (`FanLaddersFlat`): no rung is longer than `ρ` times some rung on its left and also longer than `ρ` times some rung on its right.  The gain depends on `ρ`, so on the **rungs**, but not
  on the side links.

Of item (2) only this: if the rungs have no peak and the shorter side links are not light together, the short side may change from gap to gap in any way (`fanLadders_flat_plan`).  Open of item (1): mixed quotients with rungs that have peaks, with a
gain that does not depend on them.  Open of item (2): the rest.

## Results

**Main result, `s` and `t` anywhere** (class `FanLaddersAny`: factor `10¹³` outside a set of light gaps): a plan with ratio `ϑ - 10⁻³¹` (`FanLaddersAny.plan`), one algorithm with ratio at most `min(ϑ, 2) - 10⁻³¹`
(`fanLadders_any_ratio`), and one algorithm for this class and the ladders of #7574 with factor `10¹³` (`fanLadders_any_either`).

**Side links of any lengths, rungs without a peak** (class `FanLaddersMixed`, one short side): a plan with ratio `ϑ - 1/(10³¹ ρ)` (`FanLaddersMixed.plan`), and one algorithm for each `ρ` with ratio at most `min(ϑ, 2) - 1/(10³¹ ρ)`
(`fanLadders_mixed_ratio`).  Example: short links `v ≤ 1` in every second gap, all other links `1` (`fanLadders_mixed_example_ratio`, gain `10⁻³¹` for every `K` and `v`).  The general gain is `fanLadders_runs`: `1/(17 ρ)` times the sum of the
shorter side links, on any side, if every gap has short ways across at both ends, or a shorter link of at most `ρ` times every rung on its left, or on its right.

**The case with a larger gain, `s` near the short side.**  A ladder (`RungsLadder`) has the columns `0, …, K`; `K` is arbitrary.  Here light means at most `10⁻⁹` times that least lower weight.  A ladder is in the class `FanLadders` if, for one side and a set `S` of gaps,

* outside `S` the long side link has a lower end of at least `10⁹` times that of the short one, and the short side is the same in all these gaps;
* the links of the gaps in `S` on that side are light together (the other links of these gaps are arbitrary, so the short side may change there);
* `s` lies on that side, or some way from `s` to it is light.

Special cases: `fanLadders_steep` (`S` empty, `s` on the short side), `fanLadders_door` (`S` empty, `s` on the long side at a light rung), `fanLadders_light` (one whole side is light, no condition on single gaps).  Nothing is asked of the factor
above `10⁹`, of different gaps, of the rungs, of the upper ends, or of the place of `t`.

1. **A plan with ratio `ϑ - 10⁻⁹`** for `5/3 ≤ ϑ ≤ 2` (`FanLadders.plan`).  The gain is a number.  In `EstimatesShortSides` the gain goes to `0` when the factor grows.
2. One algorithm, `fanLaddersRule (10⁻⁹)`, has ratio at most `min(ϑ, 2) - 10⁻⁹` on the class (`fanLadders_ratio`) and at most `ϑ` on every instance (`fanLaddersRule_solves`).
3. One algorithm and one (much smaller) gain for both kinds of ladders (`fanLadders_either`): all gaps within the factor `10⁹` (#7574, any `s` and `t`), or the class `FanLadders`.
4. **Example** (`fanLadders_example_ratio`): short links `1/M`, all other links `1`, any `K ≥ 1`, any `M ≥ 10⁹`: at most `min(ϑ, 2) - 10⁻⁹`.

So these ladders, which become a fan (hub = short side, spokes = rungs) for short links near `0`, do not force `min(ϑ, 2)`.  The constants are not optimised.

## Proof

*Scan or share* (`FanLadders.plan`).  If the short side is not short against the least lower weight of a walk, that walk is good enough: both walks use most of the short links, and a shared link gains (`fanLadders_share`).  Otherwise the
robot first goes to the short side, walks along all of it and back (`fanLadders_scan`).  Then it knows all rungs.

*The plan for known rungs* (`fanLadders_core`).  No condition on the side links is needed: the price is at most `θ - 1/3000000` times that of the offline walk, plus the lower weight of the whole short side.  Let `P` be a walk of least weight when a long link counts `ϑ` times its lower end and a rung `9/8` times its true weight.  The robot follows `P`.  Before a long link it sees its true
weight and compares it with the best way round: along the long side to a rung, over it, along the short side, and back (`fanLadders_round`).  It goes round if the upper price of this way is at most `1.0001` times the seen weight.

*Against the upper prices* the plan gains a part of all rungs of `P`, of all rungs of the offline walk `Z`, and of all long links that both use.  So only the case is left in which these are few.

*Against the ways of `Z`.*  At a gap whose long link `Z` leaves out, the plan pays less than `ϑ` times two ways of `Z`, one on each side, along the long side to the nearest rung of `Z` (`fanLadders_side`, `fanLadders_unused`).  All these ways
are disjoint (`fanLadders_charge`), and by parity `Z` uses every link on them twice (`fanLadders_twice`), as often as `P` can use the gap.  So together they cost no more than `Z`, up to some rungs.

*If `t` lies on the long side*, `Z` may use a link on these ways only once.  Then the parity of `P` gives a way from `t` to the short side over long links that both walks use (`fanLadders_stretch`).  `Z` is closed by this way, at a price that is
already covered, and the count holds for the closed walk (`fanLadders_close`).

No exchange argument on `Z` is needed in this part, and the walk `P` is not reordered; only single steps are replaced.

*If `s` lies on the long side and every way to the short side is dear* (`fanLadders_dear`), no direction has to be chosen before the rungs are compared.  Let `O` be the least lower weight of a walk, so all these ways cost more than
`q = 10⁻⁹ O`.  Take seven scales `μ` far below `q`.
* *A scale without columns*: no column of the long side has a distance from `s` between `μ` and `100 μ`.  The robot walks through all columns within `μ` and back, for at most `8 μ`.  Now it knows every link there.  Every offline walk must leave
  these columns, and pays `100 μ` or more for links that are now known (`fanLadders_leave`).  The best walk for the known weights and the upper prices of the others gains the part `ϑ - 1` of that (`fanLadders_look`).
* *Columns at every scale*: the robot follows the walk `P` of least lower weight.  A walk that leaves out four long links within `q/8` of `s` is not good: between two of them lies a stretch with neither end of the walk, and visiting it from
  its end instead of over two rungs saves `q` (`fanLadders_skip`, `fanLadders_omit`, `fanLadders_few`).  So `P` and a good `Z` leave out at most six links together, and at one of the seven scales they share all long links, which gain
  (`fanLadders_band`, `fanLadders_both`).

*Side links of any lengths* (`fanLadders_runs`).  The robot follows the walk `P` of least lower weight.  At the last crossing of a piece of `P` it takes the cheapest rung, and at a gap with short ways across the cheaper side link, as in
`EstimatesShortSides`; but the saving is compared rung by rung (`fanLadders_rung`), so only the side links between two rungs count against it.  Cut the ladder at the gaps at which `P` and the offline walk `Z` both leave out a side link.  In every
block between two such cuts there are a rung of `P` and a rung of `Z` with no left-out link of either walk between them (`fanLadders_meet`): the pieces of `P` and of `Z` cannot all avoid each other, because no gap inside the block ends a piece of
both.  So both walks use all side links between the two rungs, and these links gain; and the two rungs can be exchanged, so the rung of `P` gains as well.  At every gap that is not a cut the two walks share a side link.  At a cut the shorter link is
paid by the look, or by the rung of the block on one side.  No condition on the quotient of the side links is needed.  If the shorter links are light together, `FanLaddersAny.plan` is used instead.

## Search (evidence only, about 12 CPU-minutes, not part of any proof)

Exact value of the finite game on the **fan** (short side contracted to one node, the hub), true weights at the ends of the intervals; this is a lower bound of the value of the instance.  Largest value found by hill climbing over the lower ends.
"Rungs known": the robot starts at the hub, sees all rungs, and their upper ends do not matter.

| outer nodes | start, end | rungs | `ϑ = 5/3` | `ϑ = 2` | instances |
|---|---|---|---|---|---|
| 4 | hub, hub | known | `1.102` | `1.127` | about 150000 |
| 5 | hub, hub | known | `1.101` | `1.126` | about 26000 |
| 6 | hub, hub | known | `1.092` | `1.095` | about 7000 |
| 4 | hub, hub | seen at the start | `1.099` | `1.127` | about 8800 |
| 4 | first outer node, hub | unknown | `1.122` | `1.165` | about 15000 |
| 4 | second outer node, hub | unknown | `1.331` | `1.395` | about 11000 |
| 4 | second and third outer node | unknown | `1.125` | `1.166` | about 11000 |
| 5 | first outer node, hub | unknown | `1.113` | `1.163` | about 2200 |
| 5 | third outer node, hub | unknown | `1.263` | `1.367` | about 1750 |

All values are far below `ϑ`.  The largest ones have `s` on the long side.  Fans with 7 and 8 columns were not solved.  The rule with fixed thresholds (`9/8` and `1.0001` replaced by `6/5` and `1.05`, hub to
hub, 4 to 6 outer nodes) reached `1.611` for `ϑ = 5/3` and `1.929` for `ϑ = 2`, so its gain is small there.  For 3 outer
nodes the same program printed `2.389` and `2.905`, above `ϑ`, at instances whose lengths all print as `0.0000`; this may be a rounding fault, but it was not examined, so the test says nothing for 3 nodes.

## Status

| source | Lean | status |
|---|---|---|
| (none) ways along a side, round a long link, the scan, the way out | `fanLadders_leg`, `fanLadders_round`, `fanLadders_scan`, `fanLadders_exit` | PROVED (hypotheses: `RungsLadder`, columns in range) |
| (none) parity of a stretch of the long side | `fanLadders_parity`, `fanLadders_twice`, `fanLadders_cut`, `fanLadders_right`, `fanLadders_left` | PROVED (hypotheses: `RungsLadder`, a walk through all nodes from the short side; except for the first and third: it does not end in the stretch, and only one link out of it is used) |
| (none) the ways to the nearest rungs are disjoint | `fanLadders_charge` | PROVED (hypotheses: weights `≥ 0`, multiplicities `q ≤ 2`, a rung between two left-out gaps, links on the ways of `k` used at least `q k` times) |
| (none) prices at one gap, and all together | `fanLadders_side`, `fanLadders_unused`, `fanLadders_gap`, `fanLadders_total` | PROVED (real inequalities; hypotheses: `5/3 ≤ θ`, for the last two also `θ ≤ 2`, and those listed in the statement) |
| (none) first and last index; price lists | `fanLadders_first`, `fanLadders_last`, `fanLadders_list`, `fanLadders_price`, `fanLadders_pos` | PROVED (hypotheses: `RungsLadder` for the lists) |
| (none) a step replaced when a high weight is seen | `fanLadders_step` | PROVED (hypotheses: a link and a way with the same ends) |
| (none) walks of least weight | `fanLadders_two`, `fanLadders_opt` | PROVED (hypotheses: `RungsLadder`, a walk of least weight; for the first positive weights) |
| (none) the ways of the offline walk are paid by it | `fanLadders_ways`, `fanLadders_stretch`, `fanLadders_close` | PROVED (hypotheses: `RungsLadder`, walks from the short side; for the first the count of uses; for the second `t` on the long side and the ends of the stretch; for the third `P` uses long links at most twice) |
| (none) the plan for known rungs | `fanLadders_core` | PROVED (hypotheses: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, the start on the side `false`; error term: the lower weight of that side; the bound is for weights that agree with what was seen on rungs and on that side) |
| (none) the short side is not short | `fanLadders_nonneg`, `fanLadders_share` | PROVED (hypotheses: `RungsLadder`, `5/3 ≤ θ`, lower ends `> 0`, factor at least `10⁹` outside `S`, `S` light, `P` of least lower weight, short side at least `10⁻⁸` times it) |
| (none) special cases of the class | `fanLadders_steep`, `fanLadders_door`, `fanLadders_light` | PROVED (hypotheses: those named under Results) |
| (none) ratio `θ - 10⁻⁹` (part of item (1)) | `FanLadders.plan` | PROVED (hypotheses: `FanLadders`, so factor at least `10⁹` outside light gaps and a light way from `s` to the short side; `5/3 ≤ θ ≤ 2`, lower ends `> 0`, `t` in the ladder) |
| (none) ratio at most `min(ϑ, 2) - 10⁻⁹` | `fanLadders_ratio` | PROVED (hypotheses: `FanLadders`, `5/3 ≤ ϑ ≤ 2`) |
| (none) both kinds of ladders with one rule | `fanLadders_either` | PROVED (hypotheses: `ShortSides` with factor `10⁹`, or `FanLadders`; `5/3 ≤ ϑ ≤ 2`) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `fanLaddersRule γ` | `fanLaddersRule_solves`, `fanLaddersRule_plan` | PROVED (hypotheses: `0 ≤ γ < 1`, every instance; for the second `γ < 1` and a plan with ratio `ϑ - γ`) |
| (none) example with short links `1/M` | `fanLadders_example`, `fanLadders_example_ratio` | PROVED (hypotheses: `K ≥ 1`, `θ ≥ 1`, `M ≥ 10⁹`; for the ratio `5/3 ≤ θ ≤ 2`) |
| (none) a stretch of the long side left out of a walk and visited from its end | `fanLadders_part_link`, `fanLadders_hub`, `fanLadders_skip`, `fanLadders_add`, `fanLadders_omit` | PROVED (hypotheses: `RungsLadder`, weights `> 0`; for the third: the long link at `g` unused, and the long link at `v` unused only if `v < K`, the walk does not end in the stretch, its rungs at least `R`, short side at most `2 R`; for the last: both long links unused and `v < K`, the walk does not end nor start in the stretch, its rungs at least `R`, short side at most `2 R`) |
| (none) a good walk leaves out at most three long links near `s` | `fanLadders_four`, `fanLadders_few` | PROVED (hypotheses: `RungsLadder`, lower ends `> 0`, `s` on the long side, all ways to the short side at least `q > 0`, short side at most `q/100`) |
| (none) links used by both walks gain | `fanLadders_lin`, `fanLadders_used`, `fanLadders_both` | PROVED (hypotheses: `RungsLadder`, walks through all nodes that use the links; for the last `1 ≤ θ`) |
| (none) distances along the long side | `fanLadders_dist_right`, `fanLadders_dist_left`, `fanLadders_mono`, `fanLadders_dist_step`, `fanLadders_near`, `fanLadders_band` | PROVED (hypotheses: positive long links, columns in range) |
| (none) every walk pays for its way out; look around and plan again | `fanLadders_leave`, `fanLadders_look` | PROVED (hypotheses: `RungsLadder`, lower ends `> 0`, rungs at the columns looked at and the distance to all others at least `κ`, or `100 μ`; for the second also those columns within `μ`, `5/3 ≤ θ ≤ 2`) |
| (none) `s` on the long side, every way to the short side dear | `fanLadders_dear` | PROVED (hypotheses: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, `P` of least lower weight, every way more than `10⁻⁹` and the short side at most `10⁻¹¹` times it) |
| (none) the short side is not light, `s` and `t` anywhere | `fanLadders_heavy` | PROVED (hypotheses: `RungsLadder`, `5/3 ≤ θ`, lower ends `> 0`, factor at least `10¹³` outside `S`, `S` light, `P` of least lower weight, short side at least `10⁻¹¹` times it) |
| (none) ratio `θ - 10⁻³¹`, `s` and `t` anywhere (part of item (1)) | `FanLaddersAny.plan`, `fanLadders_any_ratio` | PROVED (hypotheses: `FanLaddersAny`, so factor at least `10¹³` outside light gaps; `5/3 ≤ θ ≤ 2`; for the plan lower ends `> 0`) |
| (none) both kinds of ladders with one rule, `s` and `t` anywhere | `fanLadders_any_either` | PROVED (hypotheses: `ShortSides` with factor `10¹³`, or `FanLaddersAny`; `5/3 ≤ ϑ ≤ 2`) |
| (none) the plan with savings compared rung by rung | `fanLadders_rung`, `fanLadders_part` | PROVED (hypotheses: `RungsLadder`, lower ends `> 0`, a walk `P` through all nodes, ways across of price `≤ D j` at the gaps `S`; for the first a piece of `P`).  The proofs follow `shortSides_rung` and `shortSides_part`, with a sharper saving |
| (none) two walks meet in every block | `fanLadders_meet` | PROVED (hypotheses: no gap inside the block is left out by both; every piece holds a marked column) |
| (none) sums over different places; the account at one gap | `fanLadders_pick`, `fanLadders_stretches`, `fanLadders_term` | PROVED (hypotheses: terms `≥ 0`, places different; for the last `5/3 ≤ θ` and those listed in the statement) |
| (none) gain `1/(17 ρ)` times the sum of the shorter side links, side links of any lengths | `fanLadders_runs` | PROVED (hypotheses: `RungsLadder`, `5/3 ≤ θ ≤ 2`, `1 ≤ ρ`, lower ends `> 0`, `P` of least lower weight; every gap has ways across of at most `1/12` of its shorter link at both ends, or that link is at most `ρ` times every rung on its left, or on its right) |
| (none) the same for rungs without a peak | `fanLadders_flat`, `fanLadders_flat_gain`, `fanLadders_flat_plan` | PROVED (hypotheses: `FanLaddersFlat`, for the first rungs within the factor `ρ`; for the last also shorter side links of at least `1/N` times the least lower weight together) |
| (none) ratio `θ - 1/(10³¹ ρ)`, one short side, any quotients (part of item (1)) | `FanLaddersMixed.plan`, `fanLadders_mixed_ratio` | PROVED (hypotheses: `FanLaddersMixed`, so one short side and rungs without a peak of more than `ρ`; `1 ≤ ρ`, `5/3 ≤ θ ≤ 2`; for the plan lower ends `> 0`) |
| (none) example with uneven and even gaps in turn | `fanLadders_mixed_example`, `fanLadders_mixed_example_ratio` | PROVED (hypotheses: `K ≥ 1`, `θ ≥ 1`, `0 < v ≤ 1`; for the ratio `5/3 ≤ θ ≤ 2`) |
| (none) one short side, gaps with a factor below `10¹³` that are not light among steeper ones, rungs with peaks, a gain that depends on `θ` only (item (1)) | none | NOT STATED: open |
| (none) the short side changes from gap to gap, beyond light gaps and beyond `fanLadders_flat_plan`; all ladders (item (2)) | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Mixed quotients and rungs with peaks.**  Let `P` use one side of a gap and `Z` the other, with long rungs on both sides of the gap.  The rung that gains in the block (`fanLadders_meet`) may lie far away and be much shorter than the links of the gap,
  for example if the rungs fall by the factor `2` from column to column on both sides.  Then the gain does not pay for the gap.
* **Light shorter links whose side changes** from gap to gap.  `FanLaddersAny.plan` needs one light side.
* One gap that matters, with rungs of any lengths: see `EstimatesFanGate`.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesUnevenSides

/-! ## Ways over the short side -/

section Ways

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V}

/-- The way along one side from column `i` to column `j ≥ i`, and back, with its price as one sum. -/
theorem fanLadders_leg (H : RungsLadder G B K c) (a : Bool) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    ∃ l, LooksWay G B (c a i) (c a j) l ∧ LooksWay G B (c a j) (c a i) l.reverse ∧ (∀ w, walkWeight w l = ∑ m ∈ Finset.Ico i j, rungsSide c w a m) ∧
      ∀ m, i ≤ m → m ≤ j → c a m ∈ l := by
  obtain ⟨l, h1, h2, h3, h4⟩ := unevenSides_leg H a hij hj
  refine ⟨l, h1, h2, fun w => ?_, h4⟩
  rw [h3, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  rw [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  omega

/-- **The way round a long link**: from `c true k` back to column `m`, over its rung, along the short side to column `m'`, over that rung, and back to `c true (k + 1)`. -/
theorem fanLadders_round (H : RungsLadder G B K c) {m k m' : ℕ} (hm : m ≤ k) (hk : k + 1 ≤ m') (hm' : m' ≤ K) :
    ∃ l, LooksWay G B (c true k) (c true (k + 1)) l ∧ ∀ w, walkWeight w l = rungsRung c w m + rungsRung c w m' + ∑ j ∈ Finset.Ico m k, rungsSide c w true j +
      ∑ j ∈ Finset.Ico (k + 1) m', rungsSide c w true j + ∑ j ∈ Finset.Ico m m', rungsSide c w false j := by
  obtain ⟨l1, -, a2, a3, -⟩ := fanLadders_leg H true hm (by omega)
  obtain ⟨l2, b1, -, b3, -⟩ := fanLadders_leg H false (show m ≤ m' by omega) hm'
  obtain ⟨l3, -, d2, d3, -⟩ := fanLadders_leg H true hk hm'
  obtain ⟨M1, m1, m2, -⟩ := longRungs_glue a2 (rungs_pair (H.rung true (show m ≤ K by omega)))
  obtain ⟨M2, n1, n2, -⟩ := longRungs_glue m1 b1
  obtain ⟨M3, p1, p2, -⟩ := longRungs_glue n1 (rungs_pair (H.rung false hm'))
  obtain ⟨M4, q1, q2, -⟩ := longRungs_glue p1 d2
  refine ⟨M4, q1, fun w => ?_⟩
  rw [q2, p2, n2, m2, rungs_pair_weight, rungs_pair_weight, rungs_rung w true, rungs_rung w false, looks_reverse, looks_reverse, a3, b3, d3]
  ring

/-- **The scan**: a round trip from column `i` of the short side through all its nodes, at twice its length. -/
theorem fanLadders_scan (H : RungsLadder G B K c) {i : ℕ} (hi : i ≤ K) :
    ∃ l, LooksWay G B (c false i) (c false i) l ∧ (∀ m ≤ K, c false m ∈ l) ∧ ∀ w, walkWeight w l = 2 * ∑ j ∈ Finset.range K, rungsSide c w false j := by
  obtain ⟨l1, -, a2, a3, -⟩ := fanLadders_leg H false (Nat.zero_le i) hi
  obtain ⟨l2, b1, -, b3, b4⟩ := fanLadders_leg H false (Nat.zero_le K) le_rfl
  obtain ⟨l3, -, d2, d3, -⟩ := fanLadders_leg H false hi le_rfl
  obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue a2 b1
  obtain ⟨M2, n1, n2, n3⟩ := longRungs_glue m1 d2
  refine ⟨M2, n1, fun m hm => (n3 _).2 (Or.inl ((m3 _).2 (Or.inr (b4 m (Nat.zero_le _) hm)))), fun w => ?_⟩
  rw [n2, m2, looks_reverse, looks_reverse, a3, b3, d3, ← Finset.sum_Ico_consecutive _ (Nat.zero_le i) hi, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le i) hi]
  ring

end Ways

/-! ## The offline walk: gaps whose long link it leaves out -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {P Z : List V} {i₀ k₀ : ℕ} {f₀ : Bool}

/-- **The parity of the nodes `u, …, v` of the long side** in a walk that starts on the short side: the links out of them are used an even number of times if the walk does not end there, and an odd number of times otherwise. -/
theorem fanLadders_parity (H : RungsLadder G B K c) (hi : i₀ ≤ K) (hk : k₀ ≤ K) (hZ : ModesTour G B (c false i₀) (c f₀ k₀) Z) (u v : ℕ) :
    (∑ x ∈ oppositeCut K (fun f i => f = true ∧ u ≤ i ∧ i ≤ v), longRungsUse c Z x) % 2 = 0 ↔ ¬ (f₀ = true ∧ u ≤ k₀ ∧ k₀ ≤ v) := by
  set Q : Bool → ℕ → Prop := fun f i => f = true ∧ u ≤ i ∧ i ≤ v with hQ
  obtain ⟨hh, hl, hc, -⟩ := hZ
  cases Z with
  | nil => simp at hh
  | cons x l =>
    obtain rfl : x = c false i₀ := by simpa using hh
    have h3 := ladders_parity (opposite_cut H Q) (c f₀ k₀) l _ hl hc
    rw [Finset.sum_image (s := oppositeCut K Q) ((opposite_edge_inj H).mono fun x hx => Finset.mem_coe.2 (opposite_mem_cut.1 (Finset.mem_coe.1 hx)).1), opposite_set H hi, opposite_set H hk] at h3
    refine h3.trans ⟨fun h h' => ?_, fun h => ⟨fun h' => absurd h'.1 (by simp), fun h' => absurd h' h⟩⟩
    exact absurd (h.2 h').1 (by simp)

/-- If only one link leads out of the nodes `u, …, v` of the long side, a walk that starts on the short side and does not end in these nodes uses it at least twice. -/
theorem fanLadders_twice (H : RungsLadder G B K c) (hi : i₀ ≤ K) (hk : k₀ ≤ K) (hZ : ModesTour G B (c false i₀) (c f₀ k₀) Z) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ K) (he : ¬ (f₀ = true ∧ u ≤ k₀ ∧ k₀ ≤ v))
    (x₀ : Option Bool × ℕ) (h : ∀ x ∈ oppositeCut K (fun f i => f = true ∧ u ≤ i ∧ i ≤ v), x ≠ x₀ → longRungsUse c Z x = 0) : 2 ≤ longRungsUse c Z x₀ := by
  set Q : Bool → ℕ → Prop := fun f i => f = true ∧ u ≤ i ∧ i ≤ v with hQ
  have cut : ¬ ∀ x ∈ oppositeCut K Q, longRungsUse c Z x = 0 := fun h0 => by
    have := longRungs_cut H Q hZ h0 (a := true) (b := false) (i := u) (k := u) (huv.trans hv) (huv.trans hv)
    simp [hQ, huv] at this
  have h1 : longRungsUse c Z x₀ ≠ 0 := fun h0 => cut fun x hx => by
    by_cases hx' : x = x₀
    · rw [hx']; exact h0
    · exact h x hx hx'
  have h2 := (fanLadders_parity H hi hk hZ u v).2 he
  have h4 : ∑ x ∈ oppositeCut K Q, longRungsUse c Z x = longRungsUse c Z x₀ := by
    by_cases hx : x₀ ∈ oppositeCut K Q
    · exact Finset.sum_eq_single x₀ (fun y hy hne => h y hy hne) fun hn => absurd hx hn
    · exact absurd (fun y hy => h y hy fun hyx => hx (hyx ▸ hy)) cut
  rw [h4] at h2
  omega

/-- The links out of the nodes `u, …, v` of the long side are their rungs and the two side links at the ends. -/
theorem fanLadders_cut {u v : ℕ} {x : Option Bool × ℕ} (hx : x ∈ oppositeCut K (fun f i => f = true ∧ u ≤ i ∧ i ≤ v)) :
    (∃ i, u ≤ i ∧ i ≤ v ∧ x = (none, i)) ∨ (x = (some true, v) ∧ v < K) ∨ ∃ i, i + 1 = u ∧ x = (some true, i) := by
  obtain ⟨x, i⟩ := x
  obtain ⟨h1, h2⟩ := opposite_mem_cut.1 hx
  rw [opposite_links] at h1
  rcases x with _ | _ | _
  · left
    simp only [oppositeTail, oppositeHead] at h2
    exact ⟨i, by simp at h2; omega, by simp at h2; omega, rfl⟩
  · simp [oppositeTail, oppositeHead] at h2
  · right
    have hK : i < K := by simpa using h1.2
    simp only [oppositeTail, oppositeHead, true_and] at h2
    by_cases h3 : i + 1 = u
    · exact Or.inr ⟨i, h3, rfl⟩
    · left
      have : i = v := by omega
      exact ⟨by rw [this], this ▸ hK⟩

/-- **On the right of a long link that the walk leaves out**: up to its next rung it uses every long link at least twice, and there is such a rung. -/
theorem fanLadders_right (H : RungsLadder G B K c) (hi : i₀ ≤ K) (hk : k₀ ≤ K) (hZ : ModesTour G B (c false i₀) (c f₀ k₀) Z) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ K) (he : ¬ (f₀ = true ∧ u ≤ k₀ ∧ k₀ ≤ v))
    (hr : ∀ i, u ≤ i → i ≤ v → longRungsUse c Z (none, i) = 0) (hl : ∀ i, i + 1 = u → longRungsUse c Z (some true, i) = 0) : v < K ∧ 2 ≤ longRungsUse c Z (some true, v) := by
  refine ⟨?_, fanLadders_twice H hi hk hZ huv hv he _ fun x hx hne => ?_⟩
  · by_contra hc
    obtain ⟨k, h1, h2, h3⟩ := unevenSides_between H hZ huv hv (a := true) (b := true) (fun h => absurd h hc) hl
    exact h3 (hr k h1 h2)
  · rcases fanLadders_cut hx with ⟨i, h1, h2, rfl⟩ | ⟨rfl, -⟩ | ⟨i, h1, rfl⟩
    · exact hr i h1 h2
    · exact absurd rfl hne
    · exact hl i h1

/-- **On the left of such a link**, the same. -/
theorem fanLadders_left (H : RungsLadder G B K c) (hi : i₀ ≤ K) (hk : k₀ ≤ K) (hZ : ModesTour G B (c false i₀) (c f₀ k₀) Z) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ K) (he : ¬ (f₀ = true ∧ u ≤ k₀ ∧ k₀ ≤ v))
    (hr : ∀ i, u ≤ i → i ≤ v → longRungsUse c Z (none, i) = 0) (hl : v < K → longRungsUse c Z (some true, v) = 0) : ∃ i, i + 1 = u ∧ 2 ≤ longRungsUse c Z (some true, i) := by
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · obtain ⟨k, h1, h2, h3⟩ := unevenSides_between H hZ huv hv (a := true) (b := true) hl fun i hi => by omega
    exact absurd (hr k h1 h2) h3
  · refine ⟨u - 1, by omega, fanLadders_twice H hi hk hZ huv hv he _ fun x hx hne => ?_⟩
    rcases fanLadders_cut hx with ⟨i, h1, h2, rfl⟩ | ⟨rfl, h⟩ | ⟨i, h1, rfl⟩
    · exact hr i h1 h2
    · exact hl h
    · exact absurd (by rw [show i = u - 1 by omega]) hne

end Offline

/-! ## The ways of the offline walk to its nearest rungs are disjoint -/

section Charge

/-- **Charging**: at every gap `k` that is left out (`z k = 0`) take the ways along the long side to the nearest used rungs on both sides, `q k ≤ 2` times, where no link on them is used less often than `q k` times.
Together they cost at most what the walk pays for its long links, and the rungs at their ends at most four times what it pays for its rungs. -/
theorem fanLadders_charge {K : ℕ} {r z q : ℕ → ℕ} {R β : ℕ → ℝ} {m m' : ℕ → ℕ} (hR : ∀ i ≤ K, 0 ≤ R i) (hβ : ∀ j < K, 0 ≤ β j) (hq : ∀ k < K, q k ≤ 2)
    (sep' : ∀ k k', k < k' → k' < K → z k = 0 → z k' = 0 → ∃ i, k + 1 ≤ i ∧ i ≤ k' ∧ r i ≠ 0)
    (hz : ∀ k < K, z k = 0 → ∀ j < K, (m k ≤ j ∧ j < k) ∨ (k + 1 ≤ j ∧ j < m' k) → q k ≤ z j)
    (hm : ∀ k < K, z k = 0 → m k ≤ k ∧ r (m k) ≠ 0 ∧ ∀ i, m k < i → i ≤ k → r i = 0)
    (hm' : ∀ k < K, z k = 0 → k + 1 ≤ m' k ∧ m' k ≤ K ∧ r (m' k) ≠ 0 ∧ ∀ i, k + 1 ≤ i → i < m' k → r i = 0) :
    ∑ k ∈ (Finset.range K).filter (fun k => z k = 0), (q k : ℝ) * (R (m k) + ∑ j ∈ Finset.Ico (m k) k, β j + (R (m' k) + ∑ j ∈ Finset.Ico (k + 1) (m' k), β j)) ≤
      ∑ j ∈ Finset.range K, (z j : ℝ) * β j + 4 * ∑ i ∈ Finset.range (K + 1), (r i : ℝ) * R i := by
  classical
  set S := (Finset.range K).filter fun k => z k = 0 with hS
  have mS : ∀ {k}, k ∈ S ↔ k < K ∧ z k = 0 := fun {k} => by rw [hS, Finset.mem_filter, Finset.mem_range]
  -- between two left-out gaps there is a rung
  have sep : ∀ k ∈ S, ∀ k' ∈ S, k < k' → ∃ i, k + 1 ≤ i ∧ i ≤ k' ∧ r i ≠ 0 := fun k hk k' hk' h => by
    exact sep' k k' h (mS.1 hk').1 (mS.1 hk).2 (mS.1 hk').2
  have rungs : ∀ f : ℕ → ℕ, (∀ k ∈ S, f k ≤ K ∧ r (f k) ≠ 0) → Set.InjOn f S → ∑ k ∈ S, R (f k) ≤ ∑ i ∈ Finset.range (K + 1), (r i : ℝ) * R i := fun f hf hinj => by
    rw [← Finset.sum_image (f := R) hinj]
    have hsub : S.image f ⊆ Finset.range (K + 1) := fun i hi => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (hf k hk).1)
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => mul_nonneg (Nat.cast_nonneg _) (hR i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    exact le_mul_of_one_le_left (hR _ (hf k hk).1) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hf k hk).2)
  have inj : Set.InjOn m S := fun k hk k' hk' h => by
    have a := hm k (mS.1 hk).1 (mS.1 hk).2
    have b := hm k' (mS.1 hk').1 (mS.1 hk').2
    rcases Nat.lt_trichotomy k k' with h1 | h1 | h1
    · obtain ⟨i, i1, i2, i3⟩ := sep k hk k' hk' h1
      exact absurd (b.2.2 i (by omega) i2) i3
    · exact h1
    · obtain ⟨i, i1, i2, i3⟩ := sep k' hk' k hk h1
      exact absurd (a.2.2 i (by omega) i2) i3
  have inj' : Set.InjOn m' S := fun k hk k' hk' h => by
    have a := hm' k (mS.1 hk).1 (mS.1 hk).2
    have b := hm' k' (mS.1 hk').1 (mS.1 hk').2
    rcases Nat.lt_trichotomy k k' with h1 | h1 | h1
    · obtain ⟨i, i1, i2, i3⟩ := sep k hk k' hk' h1
      exact absurd (a.2.2.2 i i1 (by omega)) i3
    · exact h1
    · obtain ⟨i, i1, i2, i3⟩ := sep k' hk' k hk h1
      exact absurd (b.2.2.2 i i1 (by omega)) i3
  have e1 := rungs m (fun k hk => by have := hm k (mS.1 hk).1 (mS.1 hk).2; exact ⟨this.1.trans (mS.1 hk).1.le, this.2.1⟩) inj
  have e2 := rungs m' (fun k hk => by have := hm' k (mS.1 hk).1 (mS.1 hk).2; exact ⟨this.2.1, this.2.2.1⟩) inj'
  -- the long links
  have e3 : ∑ k ∈ S, (q k : ℝ) * (∑ j ∈ Finset.Ico (m k) k, β j + ∑ j ∈ Finset.Ico (k + 1) (m' k), β j) ≤ ∑ j ∈ Finset.range K, (z j : ℝ) * β j := by
    set A : ℕ → Finset ℕ := fun k => (Finset.range K).filter fun j => (m k ≤ j ∧ j < k) ∨ (k + 1 ≤ j ∧ j < m' k) with hA
    have h1 : ∀ k ∈ S, ∑ j ∈ Finset.Ico (m k) k, β j + ∑ j ∈ Finset.Ico (k + 1) (m' k), β j = ∑ j ∈ Finset.range K, if (m k ≤ j ∧ j < k) ∨ (k + 1 ≤ j ∧ j < m' k) then β j else 0 := fun k hk => by
      have b := hm' k (mS.1 hk).1 (mS.1 hk).2
      have hkK := (mS.1 hk).1
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun j h1 h2 => by rw [Finset.mem_Ico] at h1 h2; omega), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    rw [Finset.sum_congr rfl fun k hk => by rw [h1 k hk, Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    set T := S.filter fun k => (m k ≤ j ∧ j < k) ∨ (k + 1 ≤ j ∧ j < m' k) with hT
    have mT : ∀ {k}, k ∈ T ↔ k ∈ S ∧ ((m k ≤ j ∧ j < k) ∨ (k + 1 ≤ j ∧ j < m' k)) := fun {k} => by rw [hT, Finset.mem_filter]
    have one : ∀ k ∈ T, ∀ k' ∈ T, ¬ k < k' := fun k hk k' hk' h => by
      obtain ⟨hk, hkj⟩ := mT.1 hk
      obtain ⟨hk', hkj'⟩ := mT.1 hk'
      have a := hm k (mS.1 hk).1 (mS.1 hk).2
      have a' := hm' k (mS.1 hk).1 (mS.1 hk).2
      have b := hm k' (mS.1 hk').1 (mS.1 hk').2
      obtain ⟨i, i1, i2, i3⟩ := sep k hk k' hk' h
      by_cases hij : i ≤ j
      · rcases hkj with h1 | h1
        · exact absurd (b.2.2 i (by omega) i2) i3
        · exact absurd (a'.2.2.2 i i1 (by omega)) i3
      · rcases hkj' with h1 | h1
        · exact absurd (b.2.2 i (by omega) i2) i3
        · omega
    have hcard : T.card ≤ 1 := Finset.card_le_one.2 fun k hk k' hk' => by
      have := one k hk k' hk'
      have := one k' hk' k hk
      omega
    rcases T.eq_empty_or_nonempty with h0 | ⟨k, hk⟩
    · rw [h0, Finset.sum_empty]; exact mul_nonneg (Nat.cast_nonneg _) (hβ j hj)
    · have hT1 : T = {k} := Finset.eq_singleton_iff_unique_mem.2 ⟨hk, fun k' hk' => Finset.card_le_one.1 hcard k' hk' k hk⟩
      obtain ⟨hk, hkj⟩ := mT.1 hk
      rw [hT1, Finset.sum_singleton]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz k (mS.1 hk).1 (mS.1 hk).2 j hj hkj) (hβ j hj)
  have e4 : ∑ k ∈ S, (q k : ℝ) * (R (m k) + ∑ j ∈ Finset.Ico (m k) k, β j + (R (m' k) + ∑ j ∈ Finset.Ico (k + 1) (m' k), β j)) ≤
      ∑ k ∈ S, (q k : ℝ) * (∑ j ∈ Finset.Ico (m k) k, β j + ∑ j ∈ Finset.Ico (k + 1) (m' k), β j) + 2 * (∑ k ∈ S, R (m k) + ∑ k ∈ S, R (m' k)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have a1 := hR (m k) ((hm k (mS.1 hk).1 (mS.1 hk).2).1.trans (mS.1 hk).1.le)
    have a2 := hR (m' k) (hm' k (mS.1 hk).1 (mS.1 hk).2).2.1
    have a3 : (q k : ℝ) ≤ 2 := by exact_mod_cast hq k (mS.1 hk).1
    have := mul_le_mul_of_nonneg_right a3 (add_nonneg a1 a2)
    linarith
  linarith

end Charge

/-! ## The prices at one gap -/

section Prices

variable {θ : ℝ}

/-- The way of the plan to a rung on one side (`Rm`, chosen by upper prices, a known rung counting `9/8`) against the way of the offline walk to its rung (`Rz`): `C` are lower prices along the long side, `D` true ones. -/
theorem fanLadders_side {Rm Rz Cm Cz Dm Dz : ℝ} (h1 : 5 / 3 ≤ θ) (hm : 0 ≤ Rm) (hz : 0 ≤ Rz) (hmin : 9 / 8 * Rm + θ * Cm ≤ 9 / 8 * Rz + θ * Cz) (hC : Cz ≤ Dz) (hDm : 0 ≤ Dm) (hDz : 0 ≤ Dz)
    (h : Dm - Dz ≤ θ * (Cm - Cz) ∨ Cz - Cm ≤ Dz - Dm ∧ Dm ≤ Dz) : 9 / 8 * (Rm + Dm) ≤ θ * (Rz + Dz) ∧ Rm + θ * Cm ≤ θ * (Rz + Dz) := by
  have a1 := mul_le_mul_of_nonneg_right h1 hz
  have a2 := mul_le_mul_of_nonneg_right h1 hDz
  have a3 := mul_le_mul_of_nonneg_left hC (by linarith : 0 ≤ θ)
  refine ⟨?_, by linarith⟩
  rcases h with h | ⟨h, h'⟩
  · linarith
  · have a4 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ θ)
    have a5 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Dz - Dm)
    have a6 := mul_le_mul_of_nonneg_right h1 hDm
    linarith

/-- **At a long link that the offline walk leaves out**: the price of the plan is below `θ` times the two ways of the offline walk (`ζ₁`, `ζ₂`), by a fixed part of the link, and by a much larger part if the plan goes round; up to
the short link `α` of the gap. -/
theorem fanLadders_unused {b β p r₁ r₂ s₁ s₂ t₁ t₂ α ζ₁ ζ₂ pay g : ℝ} (h1 : 5 / 3 ≤ θ) (hb : 0 ≤ b) (hbβ : b ≤ β) (hp0 : 0 ≤ p) (hp : p ≤ 2) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (c1 : 9 / 8 * (r₁ + t₁) ≤ θ * ζ₁ ∧ r₁ + θ * s₁ ≤ θ * ζ₁) (c2 : 9 / 8 * (r₂ + t₂) ≤ θ * ζ₂ ∧ r₂ + θ * s₂ ≤ θ * ζ₂) (hα : 0 ≤ α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hopt : p ≠ 0 → θ * b ≤ 9 / 8 * (r₁ + r₂) + θ * (s₁ + s₂) + α)
    (h : (pay = r₁ + r₂ + t₁ + t₂ + α ∧ g = 1 / 20) ∨ (10001 / 10000 * β < r₁ + r₂ + θ * (s₁ + s₂) + α ∧ pay = β ∧ g = 1 / 20000)) :
    p * (pay + g * b) ≤ p * (θ * (ζ₁ + ζ₂)) + 4 * α := by
  have b1 := mul_le_mul_of_nonneg_right h1 hb
  have b2 := mul_nonneg (by linarith : 0 ≤ θ) hs₁
  have b3 := mul_nonneg (by linarith : 0 ≤ θ) hs₂
  rcases eq_or_ne p 0 with h0 | h0
  · rw [h0]; linarith
  · have h3 := hopt h0
    have key : pay + g * b ≤ θ * (ζ₁ + ζ₂) + 2 * α := by
      rcases h with ⟨rfl, rfl⟩ | ⟨h4, rfl, rfl⟩ <;> linarith
    have k1 := mul_le_mul_of_nonneg_left key hp0
    have k2 := mul_le_mul_of_nonneg_right hp hα
    linarith

/-- **Three bounds at one gap**: against the upper prices, against the ways of the offline walk (`X`), and in all.  `sh` counts a long link used by both walks, `nd` one that only the plan has and goes round, `n₀` one that
only the plan has and walks along. -/
theorem fanLadders_gap {b β p pay sh nd n₀ X : ℝ} {z : ℕ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hb : 0 ≤ b) (hbβ : b ≤ β) (hβ : β ≤ θ * b) (hp : p = 0 ∨ p = 1 ∨ p = 2)
    (h : (z ≠ 0 ∧ sh = p * b ∧ nd = 0 ∧ n₀ = 0 ∧ X = 0 ∧ pay ≤ 10001 / 10000 * β) ∨ (z = 0 ∧ sh = 0 ∧ nd = p * b ∧ n₀ = 0 ∧ pay ≤ 10001 / 10000 * β ∧ p * (pay + 1 / 20 * b) ≤ X) ∨
      (z = 0 ∧ sh = 0 ∧ nd = 0 ∧ n₀ = p * b ∧ pay = β ∧ p * (pay + 1 / 20000 * b) ≤ X)) :
    p * pay + sh / 2 ≤ p * (θ * b) + (θ * (z * β) - z * (θ * b)) + nd / 5000 ∧ p * pay + nd / 20 + n₀ / 20000 ≤ 3 * sh + X ∧ p * pay ≤ 3 * (sh + n₀ + nd) := by
  have b1 := mul_le_mul_of_nonneg_right h1 hb
  have b2 := mul_le_mul_of_nonneg_right h2 hb
  rcases h with ⟨hz, rfl, rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, h, h'⟩ | ⟨rfl, rfl, rfl, rfl, rfl, h'⟩
  · have hz : (1 : ℝ) ≤ z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz
    have e1 : θ * (β - b) ≤ θ * (z * β) - z * (θ * b) := by
      have := mul_le_mul_of_nonneg_right hz (mul_nonneg (by linarith : 0 ≤ θ) (sub_nonneg.2 hbβ))
      nlinarith
    have e2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hbβ)
    rcases hp with rfl | rfl | rfl
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
  · push_cast
    rcases hp with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith, by linarith⟩
  · push_cast
    rcases hp with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- **All together.**  `x`, `y`: rungs of the plan and of the offline walk; `aP`, `aZ`: short links; `pB`: what the plan pays at the long links, `pT` and `zT` upper prices, `zB` the true price of the offline walk there. -/
theorem fanLadders_total {x y aP aZ pB pT zT zB Sh Nd N₀ X A : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y) (haZ : 0 ≤ aZ) (hSh : 0 ≤ Sh) (hNd : 0 ≤ Nd) (hzB : 0 ≤ zB)
    (haP : aP ≤ 4 * A) (hA : 0 ≤ A) (hopt : 9 / 8 * x + (aP + pT) ≤ 9 / 8 * y + (aZ + zT)) (e1 : pB + Sh / 2 ≤ pT + (θ * zB - zT) + Nd / 5000) (e2 : pB + Nd / 20 + N₀ / 20000 ≤ 3 * Sh + X)
    (e3 : pB ≤ 3 * (Sh + N₀ + Nd)) (hX : X ≤ θ * (zB + (2 * Sh + 8 * y + 4 * x + 8 * A)) + 8 * A) : x + (aP + pB) + (y + (aZ + zB)) / 3000000 ≤ θ * (y + (aZ + zB)) + A := by
  have k1 := mul_le_mul_of_nonneg_right h1 hy
  have k2 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 2 * Sh + 7 * y + 4 * x + 8 * A)
  have k3 := mul_le_mul_of_nonneg_right h1 haZ
  have k4 := mul_le_mul_of_nonneg_right h1 hzB
  by_contra hc
  push Not at hc
  have f1 : x / 8 + y / 2 + Sh / 2 ≤ (θ * (y + (aZ + zB)) - (x + (aP + pB))) + Nd / 5000 := by linarith
  have f2 : Nd / 20 + N₀ / 20000 ≤ (θ * (y + (aZ + zB)) - (x + (aP + pB))) + 9 * x + aP + 7 * Sh + 14 * y + 24 * A := by linarith
  have f3 : θ * (y + (aZ + zB)) ≤ (θ * (y + (aZ + zB)) - (x + (aP + pB))) + x + aP + 3 * (Sh + N₀ + Nd) := by linarith
  linarith

end Prices

/-! ## The plan, once all rungs are known -/

section Core

/-- The last index up to `k` with `r i ≠ 0`. -/
theorem fanLadders_last {r : ℕ → ℕ} {k : ℕ} (h : ∃ i ≤ k, r i ≠ 0) : ∃ m ≤ k, r m ≠ 0 ∧ ∀ i, m < i → i ≤ k → r i = 0 := by
  classical
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨Nat.findGreatest (fun i => r i ≠ 0) k, Nat.findGreatest_le _, Nat.findGreatest_spec (P := fun i => r i ≠ 0) h1 h2, fun j h3 h4 => not_not.1 (Nat.findGreatest_is_greatest h3 h4)⟩

/-- The first index from `u` on with `r i ≠ 0`. -/
theorem fanLadders_first {r : ℕ → ℕ} {u v : ℕ} (h : ∃ i, u ≤ i ∧ i ≤ v ∧ r i ≠ 0) : ∃ m, u ≤ m ∧ m ≤ v ∧ r m ≠ 0 ∧ ∀ i, u ≤ i → i < m → r i = 0 := by
  classical
  have h' := Nat.find_spec h
  exact ⟨Nat.find h, h'.1, h'.2.1, h'.2.2, fun i h1 h2 => by_contra fun h3 => Nat.find_min h h2 ⟨h1, by omega, h3⟩⟩

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {i₀ k₀ : ℕ} {f₀ : Bool}

/-- A step that is replaced by the way `l` as soon as the link shows a high weight. -/
theorem fanLadders_step {u v : V} (h : BranchLink G B u v) {l : List V} (hl : LooksWay G B u v l) (U : ℝ) : ∃ S : (Sym2 V → ℝ) → List V, ModesOnline S ∧ (∀ w, LooksWay G B u v (S w)) ∧
    ∀ w, walkWeight w (S w) = if U ≤ 10001 / 10000 * w s(u, v) then walkWeight w l else w s(u, v) := by
  classical
  refine ⟨fun w => if U ≤ 10001 / 10000 * w s(u, v) then l else [u, v], modes_online_ite _ (p := [u]) ?_ ⟨[v], rfl⟩ (fun w w' hw h1 => ?_), fun w => ?_, fun w => ?_⟩
  · have := hl.head
    cases l with
    | nil => simp at this
    | cons a l => obtain rfl : a = u := by simpa using this
                  exact ⟨l, rfl⟩
  · rw [← hw s(u, v) ⟨u, by simp, by simp⟩]; exact h1
  · dsimp only; split_ifs
    · exact hl
    · exact rungs_pair h
  · dsimp only; split_ifs
    · rfl
    · exact rungs_pair_weight w u v

variable [DecidableEq V]

/-- A walk of least weight uses every link of the ladder at most twice. -/
theorem fanLadders_two (H : RungsLadder G B K c) {φ : Sym2 V → ℝ} (hφ : ∀ a b, BranchLink G B a b → 0 < φ s(a, b)) {g e : V} {P : List V} (hP : ModesTour G B g e P)
    (hmin : ∀ Q, ModesTour G B g e Q → walkWeight φ P ≤ walkWeight φ Q) : ∀ x ∈ oppositeLinks K, longRungsUse c P x ≤ 2 := fun x hx => by
  have one : ∀ p q, p ≠ q → looksDir p q P ≤ 1 := fun p q hpq => by
    by_contra hc
    obtain ⟨h1, l', h2, h3⟩ := looks_save hP hpq (by omega)
    linarith [hmin l' h2, h3 φ, hφ p q h1]
  obtain ⟨x1, x2⟩ := opposite_links_le hx
  have hne : c (oppositeTail x).1 (oppositeTail x).2 ≠ c (oppositeHead x).1 (oppositeHead x).2 := fun h => by
    obtain ⟨h1, h2⟩ := H.inj _ _ _ _ x1 x2 h
    obtain ⟨x, i⟩ := x
    rcases x with _ | a <;> simp [oppositeTail, oppositeHead] at h1 h2
  have := one _ _ hne
  have := one _ _ hne.symm
  unfold longRungsUse oppositeEdge
  rw [looksDir_use hne]
  omega

omit [DecidableEq V] in
/-- The price list of a ladder: rungs, short side, long side. -/
theorem fanLadders_list (H : RungsLadder G B K c) (r a b : ℕ → ℝ) : ∃ φ : Sym2 V → ℝ, (∀ i ≤ K, rungsRung c φ i = r i) ∧ (∀ j < K, rungsSide c φ false j = a j) ∧ ∀ j < K, rungsSide c φ true j = b j := by
  obtain ⟨φ, hφ⟩ := longRungs_extend H fun x => match x.1 with
    | none => r x.2
    | some false => a x.2
    | some true => b x.2
  exact ⟨φ, fun i hi => hφ (none, i) (opposite_links.2 ⟨hi, Or.inl rfl⟩), fun j hj => hφ (some false, j) (opposite_links.2 ⟨hj.le, Or.inr hj⟩), fun j hj => hφ (some true, j) (opposite_links.2 ⟨hj.le, Or.inr hj⟩)⟩

/-- The price of a walk by such a list. -/
theorem fanLadders_price (H : RungsLadder G B K c) {φ : Sym2 V → ℝ} {r a b : ℕ → ℝ} (h : (∀ i ≤ K, rungsRung c φ i = r i) ∧ (∀ j < K, rungsSide c φ false j = a j) ∧ ∀ j < K, rungsSide c φ true j = b j)
    {g e : V} {P : List V} (hP : ModesTour G B g e P) : walkWeight φ P = ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * r i +
      (∑ j ∈ Finset.range K, (longRungsUse c P (some false, j) : ℝ) * a j + ∑ j ∈ Finset.range K, (longRungsUse c P (some true, j) : ℝ) * b j) := by
  rw [longRungs_weight H φ hP, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun j hj => ?_)
  · rw [h.1 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  · rw [h.2.1 j (Finset.mem_range.1 hj), h.2.2 j (Finset.mem_range.1 hj)]

omit [DecidableEq V] in
/-- Positive on all links. -/
theorem fanLadders_pos (H : RungsLadder G B K c) {φ : Sym2 V → ℝ} (h1 : ∀ i ≤ K, 0 < rungsRung c φ i) (h2 : ∀ a, ∀ j < K, 0 < rungsSide c φ a j) : ∀ a b, BranchLink G B a b → 0 < φ s(a, b) := fun a b hab => by
  rcases (H.link a b).1 hab with ⟨f, j, hj, rfl, rfl⟩ | ⟨f, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [rungs_rung φ f j]; exact h1 j hj
  · exact h2 f j hj
  · rw [Sym2.eq_swap]; exact h2 f j hj

/-- **In a walk of least weight a long link costs at most any way round it.** -/
theorem fanLadders_opt (H : RungsLadder G B K c) {φ : Sym2 V → ℝ} {g e : V} {P : List V} (hP : ModesTour G B g e P)
    (hmin : ∀ Q, ModesTour G B g e Q → walkWeight φ P ≤ walkWeight φ Q) {k : ℕ} (hk : k < K) (h0 : longRungsUse c P (some true, k) ≠ 0) {l : List V} (hl : LooksWay G B (c true k) (c true (k + 1)) l) :
    rungsSide c φ true k ≤ walkWeight φ l := by
  obtain ⟨Q, q1, q2⟩ := unevenSides_exchange (lo := φ) H hP (fun x => if x = (some true, k) then walkWeight φ l else φ (oppositeEdge c x)) fun x hx => by
    by_cases h : x = (some true, k)
    · subst h; exact ⟨l, hl, by simp⟩
    · refine ⟨_, rungs_pair ?_, by rw [rungs_pair_weight, ite_eq_right h]; exact le_rfl⟩
      obtain ⟨x, i⟩ := x
      obtain ⟨x1, x2⟩ := opposite_links.1 hx
      rcases x with _ | a
      · exact H.rung false x1
      · exact H.side a (show i < K by simpa using x2)
  have q3 := (hmin Q q1).trans q2
  rw [longRungs_weight H φ hP] at q3
  have e1 : ∑ i ∈ Finset.range K, ((longRungsUse c P (some false, i) : ℝ) * (if ((some false, i) : Option Bool × ℕ) = (some true, k) then walkWeight φ l else φ (oppositeEdge c (some false, i))) +
      (longRungsUse c P (some true, i) : ℝ) * (if ((some true, i) : Option Bool × ℕ) = (some true, k) then walkWeight φ l else φ (oppositeEdge c (some true, i)))) =
      ∑ i ∈ Finset.range K, ((longRungsUse c P (some false, i) : ℝ) * rungsSide c φ false i + (longRungsUse c P (some true, i) : ℝ) * rungsSide c φ true i) +
        ∑ i ∈ Finset.range K, if i = k then (longRungsUse c P (some true, k) : ℝ) * (walkWeight φ l - rungsSide c φ true k) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : φ (oppositeEdge c (some false, i)) = rungsSide c φ false i := rfl
    have h2 : φ (oppositeEdge c (some true, i)) = rungsSide c φ true i := rfl
    by_cases h : i = k
    · subst h; simp [h1]; ring
    · simp [h, h1, h2]
  have e2 : ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * (if ((none, i) : Option Bool × ℕ) = (some true, k) then walkWeight φ l else φ (oppositeEdge c (none, i))) =
      ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * rungsRung c φ i := Finset.sum_congr rfl fun i _ => by simp; exact Or.inl rfl
  rw [e1, e2, Finset.sum_ite_eq' _ _ _, ite_eq_left (Finset.mem_range.2 hk)] at q3
  have h3 : (0 : ℝ) < longRungsUse c P (some true, k) := by exact_mod_cast Nat.pos_of_ne_zero h0
  by_contra hc
  push Not at hc
  have := mul_pos h3 (sub_pos.2 hc)
  linarith

end Core

/-- The way from a node of the long side along it to column `i` and over the rung there. -/
theorem fanLadders_exit {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} (H : RungsLadder G B K c) {t i : ℕ} (ht : t ≤ K) (hi : i ≤ K) :
    ∃ l, LooksWay G B (c true t) (c false i) l ∧ ∀ w, walkWeight w l = rungsRung c w i + ∑ j ∈ Finset.Ico (min t i) (max t i), rungsSide c w true j := by
  rcases le_total t i with h | h
  · obtain ⟨l, a1, -, a3, -⟩ := fanLadders_leg H true h hi
    obtain ⟨M, m1, m2, -⟩ := longRungs_glue a1 (rungs_pair (H.rung true hi))
    exact ⟨M, m1, fun w => by rw [m2, a3, rungs_pair_weight, rungs_rung w true, min_eq_left h, max_eq_right h]; ring⟩
  · obtain ⟨l, -, a2, a3, -⟩ := fanLadders_leg H true h ht
    obtain ⟨M, m1, m2, -⟩ := longRungs_glue a2 (rungs_pair (H.rung true hi))
    exact ⟨M, m1, fun w => by rw [m2, looks_reverse, a3, rungs_pair_weight, rungs_rung w true, min_eq_right h, max_eq_left h]; ring⟩

section Close

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {P Z : List V} {i₀ k₀ : ℕ} {f₀ : Bool}

/-- **The ways of a walk are paid by the walk itself**, if no link on the ways of the gap `k` is used less often than `q k` times. -/
theorem fanLadders_ways (H : RungsLadder G B K c) (hZ : ModesTour G B (c false i₀) (c f₀ k₀) Z) {q : ℕ → ℕ} (hq : ∀ k < K, q k ≤ 2) {R β : ℕ → ℝ} (hR : ∀ i ≤ K, 0 ≤ R i) (hβ : ∀ j < K, 0 ≤ β j)
    (hgood : ∀ k < K, longRungsUse c Z (some true, k) = 0 → ∀ j < K, (j < k ∧ ∀ i, j + 1 ≤ i → i ≤ k → longRungsUse c Z (none, i) = 0) ∨ (k < j ∧ ∀ i, k + 1 ≤ i → i ≤ j → longRungsUse c Z (none, i) = 0) →
      q k ≤ longRungsUse c Z (some true, j)) :
    ∃ n n' : ℕ → ℕ, (∀ k < K, longRungsUse c Z (some true, k) = 0 → n k ≤ k ∧ k + 1 ≤ n' k ∧ n' k ≤ K) ∧
      ∑ k ∈ (Finset.range K).filter (fun k => longRungsUse c Z (some true, k) = 0), (q k : ℝ) * (R (n k) + ∑ j ∈ Finset.Ico (n k) k, β j + (R (n' k) + ∑ j ∈ Finset.Ico (k + 1) (n' k), β j)) ≤
        ∑ j ∈ Finset.range K, (longRungsUse c Z (some true, j) : ℝ) * β j + 4 * ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * R i := by
  have hn : ∀ k, k < K → longRungsUse c Z (some true, k) = 0 → ∃ n ≤ k, longRungsUse c Z (none, n) ≠ 0 ∧ ∀ i, n < i → i ≤ k → longRungsUse c Z (none, i) = 0 := fun k hk h0 => by
    obtain ⟨i, -, i2, i3⟩ := unevenSides_between H hZ (Nat.zero_le k) hk.le (a := true) (b := true) (fun _ => h0) fun i hi => by omega
    exact fanLadders_last (r := fun i => longRungsUse c Z (none, i)) ⟨i, i2, i3⟩
  have hn' : ∀ k, k < K → longRungsUse c Z (some true, k) = 0 → ∃ n, k + 1 ≤ n ∧ n ≤ K ∧ longRungsUse c Z (none, n) ≠ 0 ∧ ∀ i, k + 1 ≤ i → i < n → longRungsUse c Z (none, i) = 0 := fun k hk h0 => by
    obtain ⟨i, i1, i2, i3⟩ := unevenSides_between H hZ (show k + 1 ≤ K from hk) le_rfl (a := true) (b := true) (fun h => absurd h (lt_irrefl _)) fun i hi => by rw [show i = k by omega]; exact h0
    exact fanLadders_first (r := fun i => longRungsUse c Z (none, i)) ⟨i, i1, i2, i3⟩
  choose! n n1 n2 n3 using hn
  choose! n' n1' n2' n3' n4' using hn'
  refine ⟨n, n', fun k hk h0 => ⟨n1 k hk h0, n1' k hk h0, n2' k hk h0⟩, ?_⟩
  refine fanLadders_charge (r := fun i => longRungsUse c Z (none, i)) (z := fun j => longRungsUse c Z (some true, j)) hR hβ hq (fun k k' h hk' h0 h0' => ?_) (fun k hk h0 j hj h => ?_)
    (fun k hk h0 => ⟨n1 k hk h0, n2 k hk h0, n3 k hk h0⟩) fun k hk h0 => ⟨n1' k hk h0, n2' k hk h0, n3' k hk h0, n4' k hk h0⟩
  · exact unevenSides_between H hZ h hk'.le (a := true) (b := true) (fun _ => h0') fun i hi => by rw [show i = k by omega]; exact h0
  · refine hgood k hk h0 j hj ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, fun i i1 i2 => n3 k hk h0 i (by omega) i2⟩
    · exact Or.inr ⟨h1, fun i i1 i2 => n4' k hk h0 i i1 (by omega)⟩

/-- **From the end `c true t` of the walk `P` there is a way to the short side over links that `P` uses**, inside any stretch `A, …, C` with `t` whose ends are marked columns (`r ≠ 0`) or gaps that `P` crosses an even number
of times; it ends at a marked column or at a rung of `P`. -/
theorem fanLadders_stretch (H : RungsLadder G B K c) (hi : i₀ ≤ K) (hk : k₀ ≤ K) (hP : ModesTour G B (c false i₀) (c true k₀) P) {r : ℕ → ℕ} {A C : ℕ} (hA : A ≤ k₀) (hC : k₀ ≤ C)
    (h1 : r A ≠ 0 ∨ ∀ i, i + 1 = A → longRungsUse c P (some true, i) % 2 = 0) (h2 : r C ≠ 0 ∨ longRungsUse c P (some true, C) % 2 = 0) :
    ∃ i, A ≤ i ∧ i ≤ C ∧ (r i ≠ 0 ∨ longRungsUse c P (none, i) ≠ 0) ∧ ∀ l, min k₀ i ≤ l → l < max k₀ i → longRungsUse c P (some true, l) ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  have hu : ∃ u, A ≤ u ∧ u ≤ k₀ ∧ ∀ l, u ≤ l → l < k₀ → longRungsUse c P (some true, l) ≠ 0 := ⟨k₀, hA, le_rfl, fun l h h' => by omega⟩
  obtain ⟨u1, u2, u3⟩ := Nat.find_spec hu
  have umin := fun u => Nat.find_min hu (m := u)
  set u := Nat.find hu
  have hv : ∃ d, k₀ ≤ C - d ∧ ∀ l, k₀ ≤ l → l < C - d → longRungsUse c P (some true, l) ≠ 0 := ⟨C - k₀, by omega, fun l h h' => by omega⟩
  obtain ⟨v1, v2⟩ := Nat.find_spec hv
  have vmin := fun d => Nat.find_min hv (m := d)
  set d := Nat.find hv
  set v := C - d with hvd
  have hvC : v ≤ C := Nat.sub_le _ _
  -- marked columns and rungs of `P` do not occur between `u` and `v`
  have no : ∀ i, u ≤ i → i ≤ v → r i = 0 ∧ longRungsUse c P (none, i) = 0 := fun i i1 i2 => by
    by_contra h
    obtain ⟨l, l1, l2, l3⟩ := hc i (u1.trans i1) (i2.trans hvC) (by by_contra h'; push Not at h'; exact h h')
    rcases le_total k₀ i with hh | hh
    · rw [min_eq_left hh] at l1; rw [max_eq_right hh] at l2
      exact v2 l l1 (by omega) l3
    · rw [min_eq_right hh] at l1; rw [max_eq_left hh] at l2
      exact u3 l (by omega) l2 l3
  have left : ∀ i, i + 1 = u → longRungsUse c P (some true, i) % 2 = 0 := fun i hi => by
    rcases Nat.eq_or_lt_of_le u1 with h | h
    · rcases h1 with h1 | h1
      · exact absurd (no A h.ge (by omega)).1 h1
      · exact h1 i (by omega)
    · by_contra h0
      refine umin i (by omega) ⟨by omega, by omega, fun l l1 l2 => ?_⟩
      rcases Nat.eq_or_lt_of_le l1 with h3 | h3
      · rw [← h3]; intro h4; rw [h4] at h0; exact h0 rfl
      · exact u3 l (by omega) l2
  have right : longRungsUse c P (some true, v) % 2 = 0 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · have hvC' : v = C := by omega
      rcases h2 with h2 | h2
      · exact absurd (no C (by omega) hvC'.ge).1 h2
      · rw [hvC']; exact h2
    · by_contra h0
      refine vmin (d - 1) (by omega) ⟨by omega, fun l l1 l2 => ?_⟩
      by_cases h3 : l = v
      · rw [h3]; intro h4; rw [h4] at h0; exact h0 rfl
      · exact v2 l l1 (by omega)
  refine absurd ⟨rfl, u2, v1⟩ ((fanLadders_parity H hi hk hP u v).1 (Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun x hx => Nat.dvd_of_mod_eq_zero ?_)))
  rcases fanLadders_cut hx with ⟨i, i1, i2, rfl⟩ | ⟨rfl, -⟩ | ⟨i, i1, rfl⟩
  · rw [(no i i1 i2).2]
  · exact right
  · exact left i i1

/-- **The ways of the offline walk, taken as often as the plan uses the gap**, for walks that start on the short side and end anywhere.  If the count by parity fails, the offline walk is closed to the short side over links that both
walks use. -/
theorem fanLadders_close (H : RungsLadder G B K c) (hi : i₀ ≤ K) (hk : k₀ ≤ K) (hP : ModesTour G B (c false i₀) (c f₀ k₀) P) (hZ : ModesTour G B (c false i₀) (c f₀ k₀) Z)
    (hp : ∀ j < K, longRungsUse c P (some true, j) ≤ 2) {R β : ℕ → ℝ} (hR : ∀ i ≤ K, 0 ≤ R i) (hβ : ∀ j < K, 0 ≤ β j) :
    ∃ n n' : ℕ → ℕ, (∀ k < K, longRungsUse c Z (some true, k) = 0 → n k ≤ k ∧ k + 1 ≤ n' k ∧ n' k ≤ K) ∧
      ∑ k ∈ (Finset.range K).filter (fun k => longRungsUse c Z (some true, k) = 0), (longRungsUse c P (some true, k) : ℝ) *
          (R (n k) + ∑ j ∈ Finset.Ico (n k) k, β j + (R (n' k) + ∑ j ∈ Finset.Ico (k + 1) (n' k), β j)) ≤
        ∑ j ∈ Finset.range K, (longRungsUse c Z (some true, j) : ℝ) * β j + ((∑ j ∈ Finset.range K, if longRungsUse c Z (some true, j) = 0 then 0 else (longRungsUse c P (some true, j) : ℝ) * β j) +
          8 * ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * R i + 4 * ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * R i) := by
  classical
  have nn : ∀ Q : List V, ∀ i ∈ Finset.range (K + 1), 0 ≤ (longRungsUse c Q (none, i) : ℝ) * R i := fun Q i hi => mul_nonneg (Nat.cast_nonneg _) (hR i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have sn := fun Q : List V => Finset.sum_nonneg (nn Q)
  have shn : ∀ j ∈ Finset.range K, 0 ≤ if longRungsUse c Z (some true, j) = 0 then 0 else (longRungsUse c P (some true, j) : ℝ) * β j := fun j hj => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (hβ j (Finset.mem_range.1 hj))
  by_cases hgood : ∀ k < K, longRungsUse c Z (some true, k) = 0 → ∀ j < K, (j < k ∧ ∀ i, j + 1 ≤ i → i ≤ k → longRungsUse c Z (none, i) = 0) ∨ (k < j ∧ ∀ i, k + 1 ≤ i → i ≤ j → longRungsUse c Z (none, i) = 0) →
      longRungsUse c P (some true, k) ≤ longRungsUse c Z (some true, j)
  · obtain ⟨n, n', h1, h2⟩ := fanLadders_ways H hZ hp hR hβ hgood
    refine ⟨n, n', h1, h2.trans ?_⟩
    have a1 := sn Z
    have a2 := sn P
    have a3 := Finset.sum_nonneg shn
    linarith
  · push Not at hgood
    obtain ⟨k, hkK, hk0, j, hj, hside, hlt⟩ := hgood
    have hpk := hp k hkK
    -- a stretch with the end node, inside which the offline walk uses every long link
    obtain ⟨rfl, A, C, hA, hC, hCK, hin, e1, e2⟩ : f₀ = true ∧ ∃ A C, A ≤ k₀ ∧ k₀ ≤ C ∧ C ≤ K ∧ (∀ l, A ≤ l → l < C → longRungsUse c Z (some true, l) ≠ 0) ∧
        (longRungsUse c Z (none, A) ≠ 0 ∨ ∀ i, i + 1 = A → longRungsUse c P (some true, i) % 2 = 0) ∧ (longRungsUse c Z (none, C) ≠ 0 ∨ longRungsUse c P (some true, C) % 2 = 0) := by
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨i, i1, i2, i3⟩ := unevenSides_between H hZ (Nat.zero_le k) hkK.le (a := true) (b := true) (fun _ => hk0) fun i hi => by omega
        obtain ⟨A, a1, a2, a3⟩ := fanLadders_last (r := fun i => longRungsUse c Z (none, i)) ⟨i, i2, i3⟩
        have used : ∀ l, A ≤ l → l < k → longRungsUse c Z (some true, l) ≠ 0 := fun l l1 l2 h0 => by
          obtain ⟨i, i1, i2, i3⟩ := unevenSides_between H hZ (show l + 1 ≤ k from l2) hkK.le (a := true) (b := true) (fun _ => hk0) fun i hi => by rw [show i = l by omega]; exact h0
          exact i3 (a3 i (by omega) i2)
        have hAj : A ≤ j := by by_contra h; exact a2 (h2 A (by omega) a1)
        have he : f₀ = true ∧ j + 1 ≤ k₀ ∧ k₀ ≤ k := by
          by_contra he
          obtain ⟨i, i1, i2⟩ := fanLadders_left H hi hk hZ (show j + 1 ≤ k from h1) hkK.le he h2 fun _ => hk0
          rw [show i = j by omega] at i2; omega
        have := used j hAj h1
        exact ⟨he.1, A, k, by omega, he.2.2, hkK.le, used, Or.inl a2, Or.inr (by omega)⟩
      · obtain ⟨i, i1, i2, i3⟩ := unevenSides_between H hZ (show k + 1 ≤ K from hkK) le_rfl (a := true) (b := true) (fun h => absurd h (lt_irrefl _)) fun i hi => by rw [show i = k by omega]; exact hk0
        obtain ⟨C, a1, a2, a3, a4⟩ := fanLadders_first (r := fun i => longRungsUse c Z (none, i)) ⟨i, i1, i2, i3⟩
        have used : ∀ l, k + 1 ≤ l → l < C → longRungsUse c Z (some true, l) ≠ 0 := fun l l1 l2 h0 => by
          obtain ⟨i, i1, i2, i3⟩ := unevenSides_between H hZ l1 (by omega) (a := true) (b := true) (fun _ => h0) fun i hi => by rw [show i = k by omega]; exact hk0
          exact i3 (a4 i i1 (by omega))
        have hCj : j < C := by by_contra h; exact a3 (h2 C a1 (by omega))
        have he : f₀ = true ∧ k + 1 ≤ k₀ ∧ k₀ ≤ j := by
          by_contra he
          have := (fanLadders_right H hi hk hZ (show k + 1 ≤ j from h1) hj.le he h2 fun i hi => by rw [show i = k by omega]; exact hk0).2
          omega
        have := used j h1 hCj
        exact ⟨he.1, k + 1, C, he.2.1, by omega, a2, used, Or.inr fun i hi => by rw [show i = k by omega]; omega, Or.inl a3⟩
    obtain ⟨i, i1, i2, i3, i4⟩ := fanLadders_stretch H hi hk hP (r := fun i => longRungsUse c Z (none, i)) hA hC e1 e2
    have hiK : i ≤ K := i2.trans hCK
    obtain ⟨l, l1, l2⟩ := fanLadders_exit H hk hiK
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (looks_way hZ) l1
    have hM : ModesTour G B (c false i₀) (c false i) M := m1.tour fun v hv => (m3 v).2 (Or.inl ((hZ.mem v).2 hv))
    -- how often the closed walk uses the links
    have uR : ∑ i ∈ Finset.range (K + 1), (longRungsUse c M (none, i) : ℝ) * R i = ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * R i + R i := by
      obtain ⟨φ, hφ⟩ := fanLadders_list H R (fun _ => 0) fun _ => 0
      have := m2 φ
      rw [fanLadders_price H hφ hM, fanLadders_price H hφ hZ, l2, hφ.1 i hiK, Finset.sum_eq_zero fun j hj => hφ.2.2 j (by rw [Finset.mem_Ico] at hj; omega)] at this
      simpa using this
    have uβ : ∀ b : ℕ → ℝ, ∑ j ∈ Finset.range K, (longRungsUse c M (some true, j) : ℝ) * b j = ∑ j ∈ Finset.range K, (longRungsUse c Z (some true, j) : ℝ) * b j + ∑ j ∈ Finset.Ico (min k₀ i) (max k₀ i), b j := fun b => by
      obtain ⟨φ, hφ⟩ := fanLadders_list H (fun _ => 0) (fun _ => 0) b
      have := m2 φ
      rw [fanLadders_price H hφ hM, fanLadders_price H hφ hZ, l2, hφ.1 i hiK, Finset.sum_congr rfl fun j hj => hφ.2.2 j (by rw [Finset.mem_Ico] at hj; omega)] at this
      simpa using this
    have zero : ∀ k < K, longRungsUse c M (some true, k) = 0 ↔ longRungsUse c Z (some true, k) = 0 := fun k hk => by
      have := uβ fun j => if j = k then 1 else 0
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range, hk, ite_true, Finset.mem_Ico] at this
      by_cases h : min k₀ i ≤ k ∧ k < max k₀ i
      · have h5 := hin k (by omega) (by omega)
        rw [ite_eq_left h] at this
        refine ⟨fun h6 => ?_, fun h6 => absurd h6 h5⟩
        rw [h6] at this
        have : (0 : ℝ) ≤ longRungsUse c Z (some true, k) := Nat.cast_nonneg _
        push_cast at *
        linarith
      · rw [ite_eq_right h, add_zero] at this
        rw [show longRungsUse c M (some true, k) = longRungsUse c Z (some true, k) by exact_mod_cast this]
    obtain ⟨n, n', h1, h2⟩ := fanLadders_ways H hM hp hR hβ fun k hkK hk0 j hj h => by
      refine (hp k hkK).trans ?_
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨i, i1, i2⟩ := fanLadders_left H hi hiK hM (show j + 1 ≤ k from h1) hkK.le (by simp) h2 fun _ => hk0
        rwa [show i = j by omega] at i2
      · exact (fanLadders_right H hi hiK hM (show k + 1 ≤ j from h1) hj.le (by simp) h2 fun i hi => by rw [show i = k by omega]; exact hk0).2
    refine ⟨n, n', fun k hk h0 => h1 k hk ((zero k hk).2 h0), ?_⟩
    rw [Finset.filter_congr fun k hk => (zero k (Finset.mem_range.1 hk))] at h2
    refine h2.trans ?_
    rw [uR, uβ]
    have a1 : R i ≤ ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * R i + ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * R i := by
      have hmem : i ∈ Finset.range (K + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hiK)
      have one : ∀ Q : List V, longRungsUse c Q (none, i) ≠ 0 → R i ≤ ∑ i ∈ Finset.range (K + 1), (longRungsUse c Q (none, i) : ℝ) * R i := fun Q hQ =>
        (le_mul_of_one_le_left (hR i hiK) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hQ)).trans (Finset.single_le_sum (nn Q) hmem)
      rcases i3 with h | h
      · linarith [one Z h, sn P]
      · linarith [one P h, sn Z]
    have a2 : ∑ j ∈ Finset.Ico (min k₀ i) (max k₀ i), β j ≤ ∑ j ∈ Finset.range K, if longRungsUse c Z (some true, j) = 0 then 0 else (longRungsUse c P (some true, j) : ℝ) * β j := by
      refine le_trans (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => shn j hj)
      · rw [Finset.mem_Ico] at hj
        rw [ite_eq_right (hin j (by omega) (by omega))]
        exact le_mul_of_one_le_left (hβ j (by omega)) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (i4 j hj.1 hj.2))
      · rw [Finset.mem_Ico] at hj; exact Finset.mem_range.2 (by omega)
    linarith

end Close

section Core

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {i₀ k₀ : ℕ} {f₀ : Bool} [DecidableEq V]

/-- **The plan when all rungs and the short side are known**, and its price against every offline walk, from a node of the side `false` to any node.  Nothing is asked of the side links: the side `false` enters with its whole length
as an error.  `w₀` stands for what was seen. -/
theorem fanLadders_core [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b))
    (hi : i₀ ≤ K) (hk : k₀ ≤ K) (hT : ∃ l, ModesTour G B (c false i₀) (c f₀ k₀) l) {w₀ : Sym2 V → ℝ}
    (hw₀ : ChordsOk G B lo θ w₀) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false i₀) (c f₀ k₀) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → (∀ i ≤ K, rungsRung c w i = rungsRung c w₀ i) →
      (∀ j < K, rungsSide c w false j = rungsSide c w₀ false j) → ∀ Z, ModesTour G B (c false i₀) (c f₀ k₀) Z →
        walkWeight w (W w) + walkWeight w Z / 3000000 ≤ θ * walkWeight w Z + ∑ j ∈ Finset.range K, rungsSide c lo false j := by
  classical
  have hθ0 : 0 < θ := by linarith
  obtain ⟨os, or⟩ := H.ok hlo hw₀
  set R : ℕ → ℝ := fun i => rungsRung c w₀ i with hRdef
  set α : ℕ → ℝ := fun j => rungsSide c w₀ false j with hαdef
  set b : ℕ → ℝ := fun j => rungsSide c lo true j with hbdef
  have hR : ∀ i ≤ K, 0 < R i := fun i hi => (or i hi).1.trans_le (or i hi).2.1
  have hα : ∀ j < K, 0 < α j ∧ α j ≤ 2 * rungsSide c lo false j := fun j hj => by
    have a1 := os false j hj
    have a3 := mul_le_mul_of_nonneg_right h2 a1.1.le
    exact ⟨a1.1.trans_le a1.2.1, by simp only [hαdef]; linarith⟩
  have hb : ∀ j < K, 0 < b j := fun j hj => (os true j hj).1
  -- the lower and true prices of the long side, with the short link of the gap
  set b' : ℕ → ℝ := fun j => b j + α j / θ with hb'def
  have hb' : ∀ j, θ * b' j = θ * b j + α j := fun j => by simp only [hb'def]; field_simp
  have hb'0 : ∀ j < K, 0 < b' j := fun j hj => add_pos (hb j hj) (div_pos (hα j hj).1 hθ0)
  -- the upper prices, and a walk that is best for them
  obtain ⟨φ, hφ⟩ := fanLadders_list H (fun i => 9 / 8 * R i) α fun j => θ * b j
  have hφ0 : ∀ a b, BranchLink G B a b → 0 < φ s(a, b) := fanLadders_pos H (fun i hi => by rw [hφ.1 i hi]; linarith [hR i hi]) fun a j hj => by
    cases a
    · rw [hφ.2.1 j hj]; exact (hα j hj).1
    · rw [hφ.2.2 j hj]; exact mul_pos hθ0 (hb j hj)
  obtain ⟨P, hP, hmin⟩ := chords_shortest hT hφ0
  have two := fanLadders_two H hφ0 hP hmin
  -- the ways round the long links
  have hex : ∀ k, ∃ m, m ≤ k ∧ ∀ i ≤ k, 9 / 8 * R m + θ * ∑ j ∈ Finset.Ico m k, b' j ≤ 9 / 8 * R i + θ * ∑ j ∈ Finset.Ico i k, b' j := fun k => by
    obtain ⟨m, hm, h⟩ := Finset.exists_min_image (Finset.range (k + 1)) (fun m => 9 / 8 * R m + θ * ∑ j ∈ Finset.Ico m k, b' j) ⟨0, by simp⟩
    exact ⟨m, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm), fun i hi => h i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))⟩
  have hex' : ∀ k, k < K → ∃ m, k + 1 ≤ m ∧ m ≤ K ∧ ∀ i, k + 1 ≤ i → i ≤ K → 9 / 8 * R m + θ * ∑ j ∈ Finset.Ico (k + 1) m, b' j ≤ 9 / 8 * R i + θ * ∑ j ∈ Finset.Ico (k + 1) i, b' j := fun k hk => by
    obtain ⟨m, hm, h⟩ := Finset.exists_min_image (Finset.Icc (k + 1) K) (fun m => 9 / 8 * R m + θ * ∑ j ∈ Finset.Ico (k + 1) m, b' j) ⟨k + 1, by rw [Finset.mem_Icc]; omega⟩
    rw [Finset.mem_Icc] at hm
    exact ⟨m, hm.1, hm.2, fun i hi hi' => h i (Finset.mem_Icc.2 ⟨hi, hi'⟩)⟩
  choose m m1 m2 using hex
  choose! m' m1' m2' m3' using hex'
  have hround : ∀ k, k < K → ∃ l, LooksWay G B (c true k) (c true (k + 1)) l ∧ ∀ w, walkWeight w l = rungsRung c w (m k) + rungsRung c w (m' k) + ∑ j ∈ Finset.Ico (m k) k, rungsSide c w true j +
      ∑ j ∈ Finset.Ico (k + 1) (m' k), rungsSide c w true j + ∑ j ∈ Finset.Ico (m k) (m' k), rungsSide c w false j := fun k hk => fanLadders_round H (m1 k) (m1' k hk) (m2' k hk)
  choose! D d1 d2 using hround
  set U : ℕ → ℝ := fun k => R (m k) + R (m' k) + θ * (∑ j ∈ Finset.Ico (m k) k, b' j + ∑ j ∈ Finset.Ico (k + 1) (m' k), b' j) + α k with hU
  set pay : (Sym2 V → ℝ) → ℕ → ℝ := fun w k => if U k ≤ 10001 / 10000 * rungsSide c w true k then walkWeight w (D k) else rungsSide c w true k with hpay
  choose ψ hψ using fun w : Sym2 V → ℝ => fanLadders_list H (rungsRung c w) (rungsSide c w false) (pay w)
  have hloc : ∀ u v, BranchLink G B u v → ∃ S, ModesOnline S ∧ (∀ w, LooksWay G B u v (S w)) ∧ ∀ w, (fun _ => True) w → walkWeight w (S w) ≤ ψ w s(u, v) := fun u v huv => by
    rcases (H.link u v).1 huv with ⟨f, j, hj, rfl, rfl⟩ | ⟨f, j, hj, h⟩
    · refine ⟨fun _ => _, modes_online_const _, fun _ => rungs_pair huv, fun w _ => ?_⟩
      rw [rungs_pair_weight, rungs_rung w f j, rungs_rung (ψ w) f j, (hψ w).1 j hj]
    · cases f
      · refine ⟨fun _ => _, modes_online_const _, fun _ => rungs_pair huv, fun w _ => ?_⟩
        have e := (hψ w).2.1 j hj
        rw [rungs_pair_weight]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e.ge
        · rw [Sym2.eq_swap]; exact e.ge
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨S, s1, s2, s3⟩ := fanLadders_step huv (d1 j hj) (U j)
          exact ⟨S, s1, s2, fun w _ => by rw [s3]; exact ((hψ w).2.2 j hj).ge⟩
        · obtain ⟨S, s1, s2, s3⟩ := fanLadders_step huv (ladders_reverse (d1 j hj)) (U j)
          refine ⟨S, s1, s2, fun w _ => ?_⟩
          rw [s3, looks_reverse, Sym2.eq_swap]; exact ((hψ w).2.2 j hj).ge
  obtain ⟨W, w1, w2, w3, w4⟩ : ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B (c false i₀) (c f₀ k₀) (W w)) ∧ (∀ w, ∀ v ∈ P, v ∈ W w) ∧ ∀ w, (fun _ => True) w → walkWeight w (W w) ≤ walkWeight (ψ w) P := by
    have hP' := hP
    obtain ⟨hh, hl, hc, hm⟩ := hP'
    cases P with
    | nil => simp at hh
    | cons x l =>
      obtain rfl : x = c false i₀ := by simpa using hh
      exact longRungs_swap hloc _ l _ (H.node false hi) hl hc
  refine ⟨W, w1, fun w => (w2 w).tour fun v hv => w3 w v ((hP.mem v).2 hv), fun w hw hwR hwα Z' hZ' => ?_⟩
  obtain ⟨Z, hZ, hZmin⟩ := chords_shortest hT (u := w) fun u v h => (hlo u v h).trans_le (hw u v h).1
  have twoZ := fanLadders_two H (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ hZmin
  suffices hmain : walkWeight w (W w) + walkWeight w Z / 3000000 ≤ θ * walkWeight w Z + ∑ j ∈ Finset.range K, rungsSide c lo false j by
    have a1 := hZmin Z' hZ'
    have a2 := mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ θ - 1 / 3000000)
    linarith
  refine (add_le_add_left (w4 w trivial) _).trans ?_
  obtain ⟨ws, wr⟩ := H.ok hlo hw
  set β : ℕ → ℝ := fun j => rungsSide c w true j with hβdef
  have hβ : ∀ j < K, b j ≤ β j ∧ β j ≤ θ * b j := fun j hj => (ws true j hj).2
  have hβ0 : ∀ j < K, 0 ≤ β j := fun j hj => (hb j hj).le.trans (hβ j hj).1
  set β' : ℕ → ℝ := fun j => β j + α j with hβ'def
  have hβ' : ∀ j < K, b' j ≤ β' j ∧ β' j ≤ θ * b' j := fun j hj => by
    have a1 := hβ j hj
    have a2 := div_le_self (hα j hj).1.le (by linarith : 1 ≤ θ)
    refine ⟨by simp only [hb'def, hβ'def]; linarith, ?_⟩
    rw [hb']; simp only [hβ'def]; linarith
  have hβ'0 : ∀ j < K, 0 ≤ β' j := fun j hj => (hb'0 j hj).le.trans (hβ' j hj).1
  -- sums along the long side
  have sb : ∀ {i j}, j ≤ K → 0 ≤ ∑ l ∈ Finset.Ico i j, b' l := fun {i j} hj => Finset.sum_nonneg fun l hl => (hb'0 l (by rw [Finset.mem_Ico] at hl; omega)).le
  have sβ : ∀ {i j}, j ≤ K → ∑ l ∈ Finset.Ico i j, b' l ≤ ∑ l ∈ Finset.Ico i j, β' l ∧ ∑ l ∈ Finset.Ico i j, β' l ≤ θ * ∑ l ∈ Finset.Ico i j, b' l := fun {i j} hj =>
    ⟨Finset.sum_le_sum fun l hl => (hβ' l (by rw [Finset.mem_Ico] at hl; omega)).1, by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l hl => (hβ' l (by rw [Finset.mem_Ico] at hl; omega)).2⟩
  have sα : ∀ {i k j}, i ≤ k → k + 1 ≤ j → ∑ l ∈ Finset.Ico i j, α l = ∑ l ∈ Finset.Ico i k, α l + α k + ∑ l ∈ Finset.Ico (k + 1) j, α l := fun {i k j} h1 h2 => by
    rw [← Finset.sum_Ico_consecutive _ h1 (by omega : k ≤ j), Finset.sum_eq_sum_Ico_succ_bot (by omega : k < j)]; ring
  -- the nearest rungs of the offline walk
  set z : ℕ → ℕ := fun j => longRungsUse c Z (some true, j) with hz
  set r : ℕ → ℕ := fun i => longRungsUse c Z (none, i) with hr
  obtain ⟨n, n', hn, hch⟩ := fanLadders_close H hi hk hP hZ (fun j hj => two _ (opposite_links.2 ⟨hj.le, Or.inr hj⟩)) (R := R) (β := β') (fun i hi => (hR i hi).le) hβ'0
  -- one gap
  set p : ℕ → ℝ := fun j => (longRungsUse c P (some true, j) : ℝ) with hp
  have hp2 : ∀ j < K, p j = 0 ∨ p j = 1 ∨ p j = 2 := fun j hj => by
    have := two _ (opposite_links.2 ⟨hj.le, Or.inr hj⟩ : ((some true, j) : Option Bool × ℕ) ∈ oppositeLinks K)
    simp only [hp]
    interval_cases longRungsUse c P (some true, j) <;> simp
  set X : ℕ → ℝ := fun k => if z k = 0 then θ * (p k * (R (n k) + ∑ j ∈ Finset.Ico (n k) k, β' j + (R (n' k) + ∑ j ∈ Finset.Ico (k + 1) (n' k), β' j))) + 4 * α k else 0 with hX
  set sh : ℕ → ℝ := fun j => if z j = 0 then 0 else p j * b j with hsh
  set nd : ℕ → ℝ := fun j => if z j = 0 ∧ U j ≤ 10001 / 10000 * β j then p j * b j else 0 with hnd
  set n₀ : ℕ → ℝ := fun j => if z j = 0 ∧ ¬ U j ≤ 10001 / 10000 * β j then p j * b j else 0 with hn₀
  have hDw : ∀ k < K, walkWeight w (D k) = R (m k) + R (m' k) + ∑ j ∈ Finset.Ico (m k) k, β' j + ∑ j ∈ Finset.Ico (k + 1) (m' k), β' j + α k := fun k hk => by
    have a1 := m1 k
    have a2 := m2' k hk
    have e : ∑ j ∈ Finset.Ico (m k) (m' k), rungsSide c w false j = ∑ j ∈ Finset.Ico (m k) (m' k), α j := Finset.sum_congr rfl fun j hj => hwα j (by rw [Finset.mem_Ico] at hj; omega)
    rw [d2 k hk w, hwR _ (by omega), hwR _ a2, e, sα a1 (m1' k hk)]
    simp only [hβ'def, Finset.sum_add_distrib]
    ring
  have gap : ∀ k < K, p k * pay w k + sh k / 2 ≤ p k * (θ * b k) + (θ * (z k * β k) - z k * (θ * b k)) + nd k / 5000 ∧ p k * pay w k + nd k / 20 + n₀ k / 20000 ≤ 3 * sh k + X k ∧
      p k * pay w k ≤ 3 * (sh k + n₀ k + nd k) := fun k hk => by
    have a1 := m1 k
    have a2 := m1' k hk
    have a3 := m2' k hk
    have b1 := sb (i := m k) (j := k) hk.le
    have b2 := sb (i := k + 1) (j := m' k) a3
    have b3 := sβ (i := m k) (j := k) hk.le
    have b4 := sβ (i := k + 1) (j := m' k) a3
    have hDU : walkWeight w (D k) ≤ U k := by rw [hDw k hk]; simp only [hU]; linarith
    refine fanLadders_gap h1 h2 (hb k hk).le (hβ k hk).1 (hβ k hk).2 (hp2 k hk) ?_
    have hβk := hβ0 k hk
    by_cases hz0 : z k = 0
    · right
      obtain ⟨q1, q2, q3⟩ := hn k hk hz0
      have r1 := hR (m k) (by omega)
      have r2 := hR (m' k) a3
      have r3 := hR (n k) (by omega)
      have r4 := hR (n' k) q3
      have c0 := sb (i := n k) (j := k) hk.le
      have c0' := sb (i := k + 1) (j := n' k) q3
      have c1 := sβ (i := n k) (j := k) hk.le
      have c2 := sβ (i := k + 1) (j := n' k) q3
      have s1 := fanLadders_side h1 r1.le r3.le (m2 k (n k) q1) c1.1 (b1.trans b3.1) (c0.trans c1.1) (by
        rcases le_total (m k) (n k) with h | h
        · left
          rw [← Finset.sum_Ico_consecutive β' h q1, ← Finset.sum_Ico_consecutive b' h q1]
          have := (sβ (i := m k) (j := n k) (by omega)).2
          simpa using this
        · right
          have h3 := sβ (i := n k) (j := m k) (by omega)
          have h4 := sb (i := n k) (j := m k) (by omega)
          rw [← Finset.sum_Ico_consecutive β' h a1, ← Finset.sum_Ico_consecutive b' h a1]
          exact ⟨by linarith [h3.1], by linarith [h3.1]⟩)
      have s2 := fanLadders_side h1 r2.le r4.le (m3' k hk (n' k) q2 q3) c2.1 (b2.trans b4.1) (c0'.trans c2.1) (by
        rcases le_total (n' k) (m' k) with h | h
        · left
          rw [← Finset.sum_Ico_consecutive β' q2 h, ← Finset.sum_Ico_consecutive b' q2 h]
          have := (sβ (i := n' k) (j := m' k) a3).2
          simpa using this
        · right
          have h3 := sβ (i := m' k) (j := n' k) q3
          have h4 := sb (i := m' k) (j := n' k) q3
          rw [← Finset.sum_Ico_consecutive β' a2 h, ← Finset.sum_Ico_consecutive b' a2 h]
          exact ⟨by linarith [h3.1], by linarith [h3.1]⟩)
      have hopt : p k ≠ 0 → θ * b k ≤ 9 / 8 * (R (m k) + R (m' k)) + θ * (∑ j ∈ Finset.Ico (m k) k, b' j + ∑ j ∈ Finset.Ico (k + 1) (m' k), b' j) + α k := fun h0 => by
        have e := fanLadders_opt H hP hmin hk (by simpa [hp] using h0) (d1 k hk)
        rw [hφ.2.2 k hk, d2 k hk φ, hφ.1 _ (by omega), hφ.1 _ a3] at e
        have e0 : ∀ {i j}, j ≤ K → ∑ l ∈ Finset.Ico i j, rungsSide c φ true l + ∑ l ∈ Finset.Ico i j, α l = θ * ∑ l ∈ Finset.Ico i j, b' l := fun {i j} hj => by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l hl => by rw [hφ.2.2 l (by rw [Finset.mem_Ico] at hl; omega), hb']
        have e3 : ∑ j ∈ Finset.Ico (m k) (m' k), rungsSide c φ false j = ∑ j ∈ Finset.Ico (m k) (m' k), α j := Finset.sum_congr rfl fun j hj => hφ.2.1 j (by rw [Finset.mem_Ico] at hj; omega)
        have e4 := e0 (i := m k) (j := k) hk.le
        have e5 := e0 (i := k + 1) (j := m' k) a3
        rw [e3, sα a1 a2] at e
        linarith [e, e4, e5]
      have hp0 : 0 ≤ p k ∧ p k ≤ 2 := by rcases hp2 k hk with h | h | h <;> rw [h] <;> norm_num
      have hXk : X k = p k * (θ * (R (n k) + ∑ j ∈ Finset.Ico (n k) k, β' j + (R (n' k) + ∑ j ∈ Finset.Ico (k + 1) (n' k), β' j))) + 4 * α k := by simp only [hX, ite_eq_left hz0]; ring
      by_cases hUk : U k ≤ 10001 / 10000 * β k
      · left
        have epay : pay w k = walkWeight w (D k) := by simp only [hpay]; exact ite_eq_left hUk
        refine ⟨hz0, by simp only [hsh, ite_eq_left hz0], by simp only [hnd]; exact ite_eq_left ⟨hz0, hUk⟩, by simp only [hn₀]; exact ite_eq_right fun h => h.2 hUk, epay ▸ hDU.trans hUk, ?_⟩
        rw [hXk]
        exact fanLadders_unused h1 (hb k hk).le (hβ k hk).1 hp0.1 hp0.2 r1.le r2.le s1 s2 (hα k hk).1.le b1 b2 hopt
          (Or.inl ⟨by rw [epay, hDw k hk], rfl⟩)
      · right
        have epay : pay w k = β k := by simp only [hpay]; exact ite_eq_right hUk
        refine ⟨hz0, by simp only [hsh, ite_eq_left hz0], by simp only [hnd]; exact ite_eq_right fun h => hUk h.2, by simp only [hn₀]; exact ite_eq_left ⟨hz0, hUk⟩, epay, ?_⟩
        rw [hXk]
        exact fanLadders_unused h1 (hb k hk).le (hβ k hk).1 hp0.1 hp0.2 r1.le r2.le s1 s2 (hα k hk).1.le b1 b2 hopt
          (Or.inr ⟨not_le.1 hUk, epay, rfl⟩)
    · left
      refine ⟨hz0, by simp only [hsh, ite_eq_right hz0], by simp only [hnd]; exact ite_eq_right fun h => hz0 h.1, by simp only [hn₀]; exact ite_eq_right fun h => hz0 h.1, by simp only [hX, ite_eq_right hz0], ?_⟩
      simp only [hpay]
      split_ifs with h
      · exact hDU.trans h
      · show β k ≤ _
        linarith
  -- the sums over all gaps
  have hpb : ∀ j < K, 0 ≤ p j * b j := fun j hj => mul_nonneg (by simp only [hp]; exact Nat.cast_nonneg _) (hb j hj).le
  have sum := fun (f g : ℕ → ℝ) (h : ∀ k < K, f k ≤ g k) => Finset.sum_le_sum (s := Finset.range K) fun k hk => h k (Finset.mem_range.1 hk)
  have g1 := sum _ _ fun k hk => (gap k hk).1
  have g2 := sum _ _ fun k hk => (gap k hk).2.1
  have g3 := sum _ _ fun k hk => (gap k hk).2.2
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum] at g1 g2 g3
  set A := ∑ j ∈ Finset.range K, rungsSide c lo false j with hAdef
  have hαA : ∀ q : ℕ → ℝ, (∀ j < K, 0 ≤ q j ∧ q j ≤ 2) → ∑ j ∈ Finset.range K, q j * α j ≤ 4 * A := fun q hq => by
    rw [hAdef, Finset.mul_sum]
    refine sum _ _ fun j hj => ?_
    have a1 := hα j hj
    have := mul_le_mul_of_nonneg_right (hq j hj).2 a1.1.le
    linarith
  have hz2 : ∀ j < K, (0 : ℝ) ≤ z j ∧ (z j : ℝ) ≤ 2 := fun j hj => ⟨Nat.cast_nonneg _, by exact_mod_cast twoZ _ (opposite_links.2 ⟨hj.le, Or.inr hj⟩)⟩
  have hp2' : ∀ j < K, 0 ≤ p j ∧ p j ≤ 2 := fun j hj => by rcases hp2 j hj with h | h | h <;> rw [h] <;> norm_num
  have hCs : (∑ j ∈ Finset.range K, if z j = 0 then 0 else p j * β' j) ≤ 2 * ∑ j ∈ Finset.range K, sh j + 4 * A := by
    refine le_trans ?_ (add_le_add_right (hαA p hp2') _)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum _ _ fun j hj => ?_
    have a0 := hp2' j hj
    have a3 := mul_nonneg a0.1 (hα j hj).1.le
    simp only [hsh]
    split_ifs
    · linarith
    · have a1 := (hβ j hj).2.trans (mul_le_mul_of_nonneg_right h2 (hb j hj).le)
      have := mul_le_mul_of_nonneg_left a1 a0.1
      simp only [hβ'def]
      linarith
  have hzB : ∑ j ∈ Finset.range K, (z j : ℝ) * β' j ≤ ∑ j ∈ Finset.range K, (z j : ℝ) * β j + 4 * A := by
    simp only [hβ'def, mul_add, Finset.sum_add_distrib]
    linarith [hαA (fun j => (z j : ℝ)) hz2]
  have hSX : ∑ k ∈ Finset.range K, X k ≤ θ * (∑ j ∈ Finset.range K, (z j : ℝ) * β j + (2 * ∑ j ∈ Finset.range K, sh j + 8 * ∑ i ∈ Finset.range (K + 1), (r i : ℝ) * R i +
      4 * ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * R i + 8 * A)) + 8 * A := by
    simp only [hX]
    rw [← Finset.sum_filter, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left (hch.trans (by linarith)) hθ0.le) ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ => by linarith [(hα j (Finset.mem_range.1 hj)).1]).trans ?_
    have := hαA (fun _ => 2) fun j _ => by norm_num
    rw [← Finset.mul_sum] at this ⊢
    linarith
  have pr : ∀ Q : List V, 0 ≤ ∑ i ∈ Finset.range (K + 1), (longRungsUse c Q (none, i) : ℝ) * R i := fun Q => Finset.sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (hR i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).le
  have hopt := hmin Z hZ
  rw [fanLadders_price H hφ hP, fanLadders_price H hφ hZ] at hopt
  have pull : ∀ Q : List V, ∑ i ∈ Finset.range (K + 1), (longRungsUse c Q (none, i) : ℝ) * (9 / 8 * R i) = 9 / 8 * ∑ i ∈ Finset.range (K + 1), (longRungsUse c Q (none, i) : ℝ) * R i := fun Q => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [pull, pull] at hopt
  have eP : walkWeight (ψ w) P = ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * R i + (∑ j ∈ Finset.range K, (longRungsUse c P (some false, j) : ℝ) * α j + ∑ j ∈ Finset.range K, p j * pay w j) := by
    refine fanLadders_price H ⟨fun i hi => ((hψ w).1 i hi).trans (hwR i hi), fun j hj => ((hψ w).2.1 j hj).trans (hwα j hj), (hψ w).2.2⟩ hP
  have eZ : walkWeight w Z = ∑ i ∈ Finset.range (K + 1), (r i : ℝ) * R i + (∑ j ∈ Finset.range K, (longRungsUse c Z (some false, j) : ℝ) * α j + ∑ j ∈ Finset.range K, (z j : ℝ) * β j) :=
    fanLadders_price H ⟨hwR, hwα, fun j _ => rfl⟩ hZ
  rw [eP, eZ]
  have haP := hαA (fun j => (longRungsUse c P (some false, j) : ℝ)) fun j hj => ⟨Nat.cast_nonneg _, by exact_mod_cast two _ (opposite_links.2 ⟨hj.le, Or.inr hj⟩)⟩
  refine fanLadders_total (X := ∑ k ∈ Finset.range K, X k) h1 h2 (pr P) (pr Z) ?_ ?_ ?_ ?_ haP ?_ hopt g1 g2 g3 hSX
  · exact Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) (hα j (Finset.mem_range.1 hj)).1.le
  · exact Finset.sum_nonneg fun j hj => by simp only [hsh]; split_ifs; exacts [le_rfl, hpb j (Finset.mem_range.1 hj)]
  · exact Finset.sum_nonneg fun j hj => by simp only [hnd]; split_ifs; exacts [hpb j (Finset.mem_range.1 hj), le_rfl]
  · exact Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) (hβ0 j (Finset.mem_range.1 hj))
  · exact Finset.sum_nonneg fun j hj => (os false j (Finset.mem_range.1 hj)).1.le

end Core

/-! ## The ratio -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- The weight of a walk with positive links is not negative. -/
theorem fanLadders_nonneg (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {l : List V} (hl : l.IsChain (BranchLink G B)) : 0 ≤ walkWeight lo l := by
  have := walkWeight_le_mul (f := fun _ => 0) (g := lo) (c := 1) (fun u v h => by rw [one_mul]; exact (hlo u v h).le) l hl
  have e0 : walkWeight (fun _ => (0 : ℝ)) l = 0 := by simpa using looks_weight_add (fun _ => (0 : ℝ)) (fun _ => 0) l
  linarith

/-- **If the short side is not short against the walk of least lower weight, that walk is good enough**: both walks use most of the short links. -/
theorem fanLadders_share [DecidableEq V] {K : ℕ} {c : Bool → ℕ → V} {P Z : List V} {w : Sym2 V → ℝ} (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b))
    {S : Finset ℕ} (hS : S ⊆ Finset.range K) (hs : ∀ j < K, j ∉ S → 1000000000 * rungsSide c lo false j ≤ rungsSide c lo true j) (hP : ModesTour G B g e P) (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q)
    (hSA : 1000000000 * ∑ j ∈ S, rungsSide c lo false j ≤ walkWeight lo P)
    (hA : 1 / 100000000 * walkWeight lo P ≤ ∑ j ∈ Finset.range K, rungsSide c lo false j) (hw : ChordsOk G B lo θ w) (hZ : ModesTour G B g e Z) :
    walkWeight w P + 1 / 1000000000 * walkWeight w Z ≤ θ * walkWeight w Z := by
  obtain ⟨ws, wr⟩ := H.ok hlo hw
  have hθ0 : 0 < θ := by linarith
  have k1 := hmin Z hZ
  have k2 : walkWeight lo Z ≤ walkWeight w Z := by simpa using walkWeight_le_mul (c := 1) (fun u v h => by rw [one_mul]; exact (hw u v h).1) Z hZ.chain
  have k3 : walkWeight w P ≤ θ * walkWeight lo P := walkWeight_le_mul (fun u v h => (hw u v h).2) P hP.chain
  have key : walkWeight w P + θ * walkWeight lo Z + 2 / 3 * (∑ j ∈ Finset.range K, rungsSide c lo false j - ∑ j ∈ S, rungsSide c lo false j - 1 / 1000000000 * (walkWeight lo P + walkWeight lo Z)) ≤
      θ * walkWeight lo P + θ * walkWeight w Z := by
    rw [longRungs_weight H w hP, longRungs_weight H lo hZ, longRungs_weight H lo hP, longRungs_weight H w hZ]
    have a1 : ∑ i ∈ Finset.range (K + 1), ((longRungsUse c P (none, i) : ℝ) * rungsRung c w i + θ * ((longRungsUse c Z (none, i) : ℝ) * rungsRung c lo i)) ≤
        ∑ i ∈ Finset.range (K + 1), (θ * ((longRungsUse c P (none, i) : ℝ) * rungsRung c lo i) + θ * ((longRungsUse c Z (none, i) : ℝ) * rungsRung c w i)) := Finset.sum_le_sum fun i hi => by
      obtain ⟨r0, r1, r2⟩ := wr i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      have b1 := mul_le_mul_of_nonneg_left r2 (Nat.cast_nonneg (α := ℝ) (longRungsUse c P (none, i)))
      have b2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r1 (Nat.cast_nonneg (α := ℝ) (longRungsUse c Z (none, i)))) hθ0.le
      linarith
    have a2 : ∑ j ∈ Finset.range K, (((longRungsUse c P (some false, j) : ℝ) * rungsSide c w false j + (longRungsUse c P (some true, j) : ℝ) * rungsSide c w true j) +
          θ * ((longRungsUse c Z (some false, j) : ℝ) * rungsSide c lo false j + (longRungsUse c Z (some true, j) : ℝ) * rungsSide c lo true j) + 2 / 3 * (rungsSide c lo false j - (if j ∈ S then rungsSide c lo false j else 0) -
            1 / 1000000000 * (((longRungsUse c P (some false, j) : ℝ) * rungsSide c lo false j + (longRungsUse c P (some true, j) : ℝ) * rungsSide c lo true j) +
              ((longRungsUse c Z (some false, j) : ℝ) * rungsSide c lo false j + (longRungsUse c Z (some true, j) : ℝ) * rungsSide c lo true j)))) ≤
        ∑ j ∈ Finset.range K, (θ * ((longRungsUse c P (some false, j) : ℝ) * rungsSide c lo false j + (longRungsUse c P (some true, j) : ℝ) * rungsSide c lo true j) +
          θ * ((longRungsUse c Z (some false, j) : ℝ) * rungsSide c w false j + (longRungsUse c Z (some true, j) : ℝ) * rungsSide c w true j)) := Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      obtain ⟨f0, f1, f2⟩ := ws false j hj
      obtain ⟨t0, t1, t2⟩ := ws true j hj
      have used : ∀ {Q : List V}, ModesTour G B g e Q → longRungsUse c Q (some false, j) = 0 → (1 : ℝ) ≤ longRungsUse c Q (some true, j) := fun {Q} hQ h0 => by
        obtain ⟨a, ha⟩ := longRungs_gap H hQ hj
        cases a
        · exact absurd h0 ha
        · exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
      have up := used hP
      have uz := used hZ
      have n1 : (0 : ℝ) ≤ longRungsUse c P (some true, j) := Nat.cast_nonneg _
      have n2 : (0 : ℝ) ≤ longRungsUse c Z (some true, j) := Nat.cast_nonneg _
      have b1 := mul_le_mul_of_nonneg_left t2 n1
      have b2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 n2) hθ0.le
      have b3 := mul_nonneg n1 t0.le
      have b4 := mul_nonneg n2 t0.le
      have m1 : (0 : ℝ) ≤ longRungsUse c P (some false, j) := Nat.cast_nonneg _
      have m2 : (0 : ℝ) ≤ longRungsUse c Z (some false, j) := Nat.cast_nonneg _
      have b5 := mul_nonneg m1 f0.le
      have b6 := mul_nonneg m2 f0.le
      have b7 := mul_le_mul_of_nonneg_left f2 m1
      have b8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 m2) hθ0.le
      by_cases hjS : j ∈ S
      · rw [ite_eq_left hjS]; linarith
      rw [ite_eq_right hjS]
      have hsj := hs j hj hjS
      by_cases p0 : longRungsUse c P (some false, j) = 0
      · have := mul_le_mul_of_nonneg_right (up p0) t0.le
        linarith
      · by_cases z0 : longRungsUse c Z (some false, j) = 0
        · have := mul_le_mul_of_nonneg_right (uz z0) t0.le
          linarith
        · -- both walks use the short link
          have p1 : (1 : ℝ) ≤ longRungsUse c P (some false, j) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 p0
          have z1 : (1 : ℝ) ≤ longRungsUse c Z (some false, j) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z0
          have c1 := mul_le_mul_of_nonneg_right p1 (by linarith : 0 ≤ θ * rungsSide c lo false j - rungsSide c w false j)
          have c2 := mul_le_mul_of_nonneg_right z1 (mul_nonneg hθ0.le (by linarith : 0 ≤ rungsSide c w false j - rungsSide c lo false j))
          have c3 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ rungsSide c w false j - rungsSide c lo false j)
          have c4 := mul_le_mul_of_nonneg_right h1 f0.le
          linarith
    have aS : ∑ j ∈ Finset.range K, (if j ∈ S then rungsSide c lo false j else 0) = ∑ j ∈ S, rungsSide c lo false j := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]
    have a3 : ∀ Q : List V, 0 ≤ ∑ i ∈ Finset.range (K + 1), (longRungsUse c Q (none, i) : ℝ) * rungsRung c lo i := fun Q =>
      Finset.sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (wr i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).1.le
    have a4 := a3 P
    have a5 := a3 Z
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at a1 a2 ⊢
    rw [aS] at a2
    linarith
  have k4 := mul_le_mul_of_nonneg_left k1 hθ0.le
  have k5 : 0 ≤ walkWeight w Z := fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ.chain
  rcases le_total (walkWeight w Z) (2 * walkWeight lo P) with h | h
  · linarith
  · have a1 := mul_le_mul_of_nonneg_left h hθ0.le
    have a2 := mul_le_mul_of_nonneg_right h1 k5
    linarith

/-- **Ladders in which one side is short, up to light gaps.**  In every gap outside the set `S` the link of the side `true` has a lower end of at least `10⁹` times that of the other one, by any factor above that.  The gaps in `S` are
arbitrary, but their links on the side `false` together have at most `10⁻⁹` times the lower weight of any walk from `g` to `e` through all nodes.  The start `g` lies on the side `false`, or some way from `g` to that side has at most
`10⁻⁹` times that weight.  Nothing is asked of different gaps, of the rungs, of the number of columns, of the upper ends, or of the place of `e`. -/
def FanLadders (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (S : Finset ℕ), RungsLadder G B K c ∧ S ⊆ Finset.range K ∧ (∀ j < K, j ∉ S → 1000000000 * rungsSide c lo false j ≤ rungsSide c lo true j) ∧
    (∀ Q, ModesTour G B g e Q → 1000000000 * ∑ j ∈ S, rungsSide c lo false j ≤ walkWeight lo Q) ∧
      ∃ i ≤ K, ∃ l, LooksWay G B g (c false i) l ∧ ∀ Q, ModesTour G B g e Q → 1000000000 * walkWeight lo l ≤ walkWeight lo Q

/-- **One short side in every gap, `g` on it**: the case without exceptional gaps. -/
theorem fanLadders_steep {K : ℕ} {c : Bool → ℕ → V} (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hs : ∀ j < K, 1000000000 * rungsSide c lo false j ≤ rungsSide c lo true j)
    {i : ℕ} (hi : i ≤ K) : FanLadders G B lo (c false i) e :=
  ⟨K, c, ∅, H, Finset.empty_subset _, fun j hj _ => hs j hj, fun Q hQ => by simpa using fanLadders_nonneg hlo hQ.chain, i, hi, [c false i],
    ⟨rfl, rfl, by simp, by simpa using H.node false hi⟩, fun Q hQ => by simpa [walkWeight] using fanLadders_nonneg hlo hQ.chain⟩

/-- **One short side in every gap, `g` on the long side at a light rung.** -/
theorem fanLadders_door {K : ℕ} {c : Bool → ℕ → V} (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hs : ∀ j < K, 1000000000 * rungsSide c lo false j ≤ rungsSide c lo true j)
    {i : ℕ} (hi : i ≤ K) (hr : ∀ Q, ModesTour G B (c true i) e Q → 1000000000 * rungsRung c lo i ≤ walkWeight lo Q) : FanLadders G B lo (c true i) e :=
  ⟨K, c, ∅, H, Finset.empty_subset _, fun j hj _ => hs j hj, fun Q hQ => by simpa using fanLadders_nonneg hlo hQ.chain, i, hi, _, rungs_pair (H.rung true hi), fun Q hQ => by
    rw [rungs_pair_weight, Sym2.eq_swap]; exact hr Q hQ⟩

/-- **A light side**: no condition on single gaps, if one whole side has at most `10⁻⁹` times the lower weight of any walk. -/
theorem fanLadders_light {K : ℕ} {c : Bool → ℕ → V} (H : RungsLadder G B K c) (hs : ∀ Q, ModesTour G B g e Q → 1000000000 * ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ walkWeight lo Q)
    {i : ℕ} (hi : i ≤ K) {l : List V} (hl : LooksWay G B g (c false i) l) (hl' : ∀ Q, ModesTour G B g e Q → 1000000000 * walkWeight lo l ≤ walkWeight lo Q) : FanLadders G B lo g e :=
  ⟨K, c, Finset.range K, H, subset_rfl, fun _ hj h => absurd (Finset.mem_range.2 hj) h, hs, i, hi, l, hl, hl'⟩

/-- **A plan with ratio `θ - 10⁻⁹`** on these ladders, for `5/3 ≤ θ ≤ 2`, to any node `e`. -/
theorem FanLadders.plan [Fintype V] [DecidableEq V] (h : FanLadders G B lo g e) (he : e ∈ B) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / 1000000000) W := by
  classical
  obtain ⟨K, c, S, H, hS, hs, hSA, i, hi, x, hx, hxw⟩ := h
  obtain ⟨f, k, hk, rfl⟩ := (H.mem e).1 he
  have hT : ∃ l, ModesTour G B (c false i) (c f k) l := by
    obtain ⟨L, L1, L2, L3⟩ := longRungs_through H false f hi hk
    obtain ⟨M, M1, M2, -⟩ := L3 0 (Nat.zero_le K)
    refine ⟨_, (L1.glue M1).tour fun v hv => ?_⟩
    obtain ⟨a, m, hm, rfl⟩ := (H.mem v).1 hv
    rw [looks_glue_mem L1.last M1.head]
    cases a
    · exact Or.inl (L2 m hm)
    · exact Or.inr (M2 m hm)
  -- walks from `g` and walks from the node where the short side is reached
  have hT' : ∃ l, ModesTour G B g (c f k) l := by
    obtain ⟨T, hT⟩ := hT
    obtain ⟨M, m1, -, m3⟩ := longRungs_glue hx (looks_way hT)
    exact ⟨M, m1.tour fun v hv => (m3 v).2 (Or.inr ((hT.mem v).2 hv))⟩
  have back : ∀ Z, ModesTour G B g (c f k) Z → ∃ Z', ModesTour G B (c false i) (c f k) Z' ∧ ∀ w, walkWeight w Z' = walkWeight w x + walkWeight w Z := fun Z hZ => by
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (ladders_reverse hx) (looks_way hZ)
    exact ⟨M, m1.tour fun v hv => (m3 v).2 (Or.inr ((hZ.mem v).2 hv)), fun w => by rw [m2, looks_reverse]⟩
  obtain ⟨P, hP, hmin⟩ := chords_shortest hT' hlo
  set A := ∑ j ∈ Finset.range K, rungsSide c lo false j with hAdef
  by_cases hA : 1 / 100000000 * walkWeight lo P ≤ A
  · exact ⟨fun _ => P, modes_online_const _, fun _ => hP, fun w hw Z hZ => by linarith [fanLadders_share H h1 hlo hS hs hP hmin (hSA P hP) hA hw hZ]⟩
  · push Not at hA
    -- scan the short side, then use the plan for known rungs
    obtain ⟨l₀, a1, a2, a3⟩ := fanLadders_scan H hi
    obtain ⟨l, l1, l3, l4⟩ := longRungs_glue hx a1
    have l2 : ∀ m ≤ K, c false m ∈ l := fun m hm => (l4 _).2 (Or.inr (a2 m hm))
    obtain ⟨W, w1, w2, w3⟩ := looks_step (e := c f k) l1 (fun _ => 0) (Good := fun w L => (∀ v ∈ B, v ∈ L) ∧ (ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i) (c f k) Z →
        walkWeight w L ≤ walkWeight w l + (θ * walkWeight w Z + A - walkWeight w Z / 3000000))) fun ν => by
      by_cases hν : ∃ w₀, ChordsOk G B lo θ w₀ ∧ chordsSeen l (fun _ => 0) w₀ = ν
      · obtain ⟨w₀, hw₀, rfl⟩ := hν
        obtain ⟨W, w1, w2, w3⟩ := fanLadders_core H h1 h2 hlo hi hk hT hw₀
        refine ⟨W, w1, fun w => looks_way (w2 w), fun w hsw => ⟨fun v hv => (looks_glue_mem l1.last (w2 w).head v).2 (Or.inr (((w2 w).mem v).2 hv)), fun hw Z hZ => ?_⟩⟩
        have seen : ∀ m ≤ K, ∀ E, c false m ∈ E → w E = w₀ E := fun m hm E hE => by
          rw [← looks_seen (hi := fun _ => 0) (w := w) (l2 m hm) hE, hsw, looks_seen (l2 m hm) hE]
        have := w3 w hw (fun m hm => seen m hm _ (by simp)) (fun j hj => seen j hj.le _ (by simp)) Z hZ
        rw [looks_glue_weight w l1.last (w2 w).head]
        linarith
      · obtain ⟨T, hT⟩ := hT
        exact ⟨fun _ => T, modes_online_const _, fun _ => looks_way hT, fun w hsw => ⟨fun v hv => (looks_glue_mem l1.last hT.head v).2 (Or.inr ((hT.mem v).2 hv)), fun hw => absurd ⟨w, hw, hsw⟩ hν⟩⟩
    refine ⟨W, w1, fun w => (w2 w).tour (w3 w).1, fun w hw Z hZ => ?_⟩
    obtain ⟨Z', hZ', eZ⟩ := back Z hZ
    have k1 := (w3 w).2 hw Z' hZ'
    rw [eZ] at k1
    have x0 : 0 ≤ walkWeight w x := fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hx.chain
    have x1 : walkWeight w x ≤ θ * walkWeight lo x := walkWeight_le_mul (fun u v h => (hw u v h).2) x hx.chain
    have x2 := hxw Z hZ
    have x3 := fanLadders_nonneg hlo hx.chain
    have x4 := mul_le_mul_of_nonneg_right h2 x3
    have x5 := mul_le_mul_of_nonneg_right h2 x0
    have k2 : walkWeight w l ≤ walkWeight w x + 4 * A := by
      rw [l3, a3]
      have : ∑ j ∈ Finset.range K, rungsSide c w false j ≤ 2 * A := by
        rw [hAdef, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨f0, -, f2⟩ := (H.ok hlo hw).1 false j (Finset.mem_range.1 hj)
        exact f2.trans (mul_le_mul_of_nonneg_right h2 f0.le)
      linarith
    have k3 : walkWeight lo Z ≤ walkWeight w Z := by simpa using walkWeight_le_mul (c := 1) (fun u v h => by rw [one_mul]; exact (hw u v h).1) Z hZ.chain
    have k4 := hmin Z hZ
    have k5 : 0 ≤ A := Finset.sum_nonneg fun j hj => ((H.ok hlo hw).1 false j (Finset.mem_range.1 hj)).1.le
    linarith

end Ratio

/-! ## The start on the long side, every way to the short side dear -/

section Skip

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {φ : Sym2 V → ℝ}

/-- The nodes of the long side in the columns `g + 1, …, v`. -/
def FanLaddersPart (c : Bool → ℕ → V) (g v : ℕ) (x : V) : Prop := ∃ j, g < j ∧ j ≤ v ∧ x = c true j

omit [DecidableEq V] in
/-- A link out of this part is a rung, unless it is one of the two side links at the ends (one, if the part ends in the last column). -/
theorem fanLadders_part_link (H : RungsLadder G B K c) {g v : ℕ} (hv : v ≤ K) {x y : V} (hxy : BranchLink G B x y) (hx : FanLaddersPart c g v x) (hy : ¬ FanLaddersPart c g v y)
    (h1 : s(x, y) ≠ s(c true g, c true (g + 1))) (h2 : v < K → s(x, y) ≠ s(c true v, c true (v + 1))) : ∃ j, g < j ∧ j ≤ v ∧ x = c true j ∧ y = c false j := by
  obtain ⟨j', j1, j2, hj'⟩ := hx
  rcases (H.link x y).1 hxy with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hj (by omega) hj'
    exact ⟨j, j1, j2, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hj.le (by omega) hj'
    have : j = v := by
      by_contra h
      exact hy ⟨j + 1, by omega, by omega, rfl⟩
    exact absurd (by rw [this]) (h2 (this ▸ hj))
  · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hj (by omega) hj'
    have : j = g := by
      by_contra h
      exact hy ⟨j, by omega, by omega, rfl⟩
    exact absurd (by rw [this, Sym2.eq_swap]) h1

omit [DecidableEq V] in
/-- **A way along the short side costs at most the whole side, for all weights `≥ 0` at once.** -/
theorem fanLadders_hub_all (H : RungsLadder G B K c) {a b : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    ∃ l, LooksWay G B (c false a) (c false b) l ∧ ∀ ψ : Sym2 V → ℝ, (∀ x y, BranchLink G B x y → 0 ≤ ψ s(x, y)) → walkWeight ψ l ≤ ∑ j ∈ Finset.range K, rungsSide c ψ false j := by
  have sub : ∀ {i j} {ψ : Sym2 V → ℝ}, j ≤ K → (∀ x y, BranchLink G B x y → 0 ≤ ψ s(x, y)) → ∑ m ∈ Finset.Ico i j, rungsSide c ψ false m ≤ ∑ j ∈ Finset.range K, rungsSide c ψ false j := fun {i j ψ} hj hψ =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by rw [Finset.mem_Ico] at hm; exact Finset.mem_range.2 (by omega)) fun m hm _ => hψ _ _ (H.side false (Finset.mem_range.1 hm))
  rcases le_total a b with h | h
  · obtain ⟨l, h1, -, h3, -⟩ := fanLadders_leg H false h hb
    exact ⟨l, h1, fun ψ hψ => by rw [h3]; exact sub hb hψ⟩
  · obtain ⟨l, -, h2, h3, -⟩ := fanLadders_leg H false h ha
    exact ⟨_, h2, fun ψ hψ => by rw [looks_reverse, h3]; exact sub ha hψ⟩

omit [DecidableEq V] in
/-- A way along the short side costs at most the whole side. -/
theorem fanLadders_hub (H : RungsLadder G B K c) (hφ : ∀ a b, BranchLink G B a b → 0 < φ s(a, b)) {a b : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    ∃ l, LooksWay G B (c false a) (c false b) l ∧ walkWeight φ l ≤ ∑ j ∈ Finset.range K, rungsSide c φ false j := by
  obtain ⟨l, h1, h2⟩ := fanLadders_hub_all H ha hb
  exact ⟨l, h1, h2 φ fun x y h => (hφ x y h).le⟩

/-- **All visits of a part of the long side are left out** of a walk that reaches it only over rungs: each visit is replaced by a way along the short side.  A walk that begins in the part is cut at its first exit. -/
theorem fanLadders_skip (H : RungsLadder G B K c) (hφ : ∀ a b, BranchLink G B a b → 0 < φ s(a, b)) {g v : ℕ} (hv : v ≤ K) {R : ℝ} (hR : ∀ j, g < j → j ≤ v → R ≤ rungsRung c φ j)
    (hA : ∑ j ∈ Finset.range K, rungsSide c φ false j ≤ 2 * R) {e : V} (heB : e ∈ B) (he : ¬ FanLaddersPart c g v e) :
    ∀ (l : List V) (x : V), (x :: l).IsChain (BranchLink G B) → (x :: l).getLast? = some e → modesUse s(c true g, c true (g + 1)) (x :: l) = 0 → (v < K → modesUse s(c true v, c true (v + 1)) (x :: l) = 0) →
      (¬ FanLaddersPart c g v x → ∃ l', LooksWay G B x e l' ∧ (∀ y ∈ x :: l, ¬ FanLaddersPart c g v y → y ∈ l') ∧ walkWeight φ l' ≤ walkWeight φ (x :: l) ∧
        ((∃ y ∈ x :: l, FanLaddersPart c g v y) → walkWeight φ l' + 2 * R ≤ walkWeight φ (x :: l) + ∑ j ∈ Finset.range K, rungsSide c φ false j)) ∧
      (FanLaddersPart c g v x → ∃ b ≤ K, ∃ l', LooksWay G B (c false b) e l' ∧ (∀ y ∈ x :: l, ¬ FanLaddersPart c g v y → y ∈ l') ∧ walkWeight φ l' + R ≤ walkWeight φ (x :: l))
  | [], x, _, h2, _, _ => by
    obtain rfl : x = e := by simpa using h2
    refine ⟨fun _ => ⟨[x], ⟨rfl, rfl, by simp, by simpa using heB⟩, fun y hy _ => hy, le_rfl, ?_⟩, fun h => absurd h he⟩
    rintro ⟨y, hy, hN⟩
    obtain rfl : y = x := by simpa using hy
    exact absurd hN he
  | y :: l, x, h1, h2, h3, h4 => by
    rw [List.isChain_cons_cons] at h1
    rw [RowsEstimatesShortSides.shortSides_use] at h3
    simp only [RowsEstimatesShortSides.shortSides_use] at h4
    have e1 : s(x, y) ≠ s(c true g, c true (g + 1)) := fun h => by rw [ite_eq_left h] at h3; omega
    have e2 : v < K → s(x, y) ≠ s(c true v, c true (v + 1)) := fun hvK h => by have := h4 hvK; rw [ite_eq_left h] at this; omega
    obtain ⟨ih1, ih2⟩ := fanLadders_skip H hφ hv hR hA heB he l y h1.2 (by simpa using h2) (by omega) (fun hvK => by have := h4 hvK; omega)
    have w0 : walkWeight φ (x :: y :: l) = φ s(x, y) + walkWeight φ (y :: l) := rfl
    have p0 := hφ _ _ h1.1
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · by_cases hy : FanLaddersPart c g v y
      · obtain ⟨b, hb, l', a1, a2, a3⟩ := ih2 hy
        obtain ⟨j, j1, j2, rfl, rfl⟩ := fanLadders_part_link H hv h1.1.symm hy hx (by rwa [Sym2.eq_swap]) (fun hvK => by rw [Sym2.eq_swap]; exact e2 hvK)
        obtain ⟨m, m1, m2⟩ := fanLadders_hub H hφ (show j ≤ K by omega) hb
        obtain ⟨M, n1, n2, n3⟩ := longRungs_glue m1 a1
        have r := hR j j1 j2
        have r' : φ s(c false j, c true j) = rungsRung c φ j := rfl
        have key : walkWeight φ M + 2 * R ≤ walkWeight φ (c false j :: c true j :: l) + ∑ j ∈ Finset.range K, rungsSide c φ false j := by rw [n2, w0, r']; linarith
        refine ⟨M, n1, fun z hz hzN => ?_, by linarith, fun _ => key⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_of_mem_head? n1.head
        · exact (n3 z).2 (Or.inr (a2 z hz hzN))
      · obtain ⟨l', a1, a2, a3, a4⟩ := ih1 hy
        obtain ⟨M, n1, n2, n3⟩ := longRungs_glue (rungs_pair h1.1) a1
        have n2 := n2 φ
        rw [rungs_pair_weight] at n2
        refine ⟨M, n1, fun z hz hzN => ?_, by rw [n2, w0]; linarith, ?_⟩
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact List.mem_of_mem_head? n1.head
          · exact (n3 z).2 (Or.inr (a2 z hz hzN))
        · rintro ⟨z, hz, hzN⟩
          rcases List.mem_cons.1 hz with rfl | hz
          · exact absurd hzN hx
          · have := a4 ⟨z, hz, hzN⟩
            rw [n2, w0]; linarith
    · by_cases hy : FanLaddersPart c g v y
      · obtain ⟨b, hb, l', a1, a2, a3⟩ := ih2 hy
        refine ⟨b, hb, l', a1, fun z hz hzN => ?_, by rw [w0]; linarith⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hx hzN
        · exact a2 z hz hzN
      · obtain ⟨l', a1, a2, a3, -⟩ := ih1 hy
        obtain ⟨j, j1, j2, rfl, rfl⟩ := fanLadders_part_link H hv h1.1 hx hy e1 e2
        have r := hR j j1 j2
        have r' : φ s(c true j, c false j) = rungsRung c φ j := by rw [Sym2.eq_swap]; rfl
        refine ⟨j, by omega, l', a1, fun z hz hzN => ?_, by rw [w0, r']; linarith⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hx hzN
        · exact a2 z hz hzN

omit [DecidableEq V] in
/-- A round trip added to a walk at one of its nodes. -/
theorem fanLadders_add {x e y : V} {l m : List V} (hl : LooksWay G B x e l) (hy : y ∈ l) (hm : LooksWay G B y y m) :
    ∃ M, LooksWay G B x e M ∧ (∀ v, v ∈ M ↔ v ∈ l ∨ v ∈ m) ∧ walkWeight φ M = walkWeight φ l + walkWeight φ m := by
  classical
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
  have h1 : LooksWay G B x y (s ++ [y]) := ⟨by have := hl.head; cases s <;> simpa using this, by simp, ((modes_chain_mid _ _ _).1 hl.chain).1, fun v hv => hl.sub v (by simp at hv ⊢; tauto)⟩
  have h2 : LooksWay G B y e (y :: t) := ⟨rfl, by rw [← hl.last, modes_last_mid], ((modes_chain_mid _ _ _).1 hl.chain).2, fun v hv => hl.sub v (by simp at hv ⊢; tauto)⟩
  obtain ⟨M, m1, m2, m3⟩ := longRungs_glue h1 hm
  obtain ⟨N, n1, n2, n3⟩ := longRungs_glue m1 h2
  refine ⟨N, n1, fun v => ?_, by rw [n2, m2, modes_append_weight φ s t y]; ring⟩
  rw [n3, m3]; simp; tauto

/-- **Two long links left out.**  If a walk through all nodes leaves out the long links at the gaps `g < v`, starts and ends outside the columns between them, and the rungs there are long, then visiting these columns from column `g` is
cheaper. -/
theorem fanLadders_omit (H : RungsLadder G B K c) (hφ : ∀ a b, BranchLink G B a b → 0 < φ s(a, b)) {i k : ℕ} {f : Bool} (hi : i ≤ K) (hk : k ≤ K) {Q : List V} (hQ : ModesTour G B (c true i) (c f k) Q)
    {g v : ℕ} (hgv : g < v) (hv : v < K) (hig : i ≤ g ∨ v < i) (hkg : k ≤ g ∨ v < k) (h1 : longRungsUse c Q (some true, g) = 0) (h2 : longRungsUse c Q (some true, v) = 0)
    {R : ℝ} (hR : ∀ j, g < j → j ≤ v → R ≤ rungsRung c φ j) (hA : ∑ j ∈ Finset.range K, rungsSide c φ false j ≤ 2 * R) :
    ∃ Q', ModesTour G B (c true i) (c f k) Q' ∧ walkWeight φ Q' + 2 * R ≤ walkWeight φ Q + ∑ j ∈ Finset.range K, rungsSide c φ false j + 2 * ∑ j ∈ Finset.Ico g v, rungsSide c φ true j := by
  have out : ∀ {a : Bool} {m : ℕ}, m ≤ K → m ≤ g ∨ v < m → ¬ FanLaddersPart c g v (c a m) := fun {a m} hm h => by
    rintro ⟨j, j1, j2, hj⟩
    have := (H.inj _ _ _ _ hm (by omega) hj).2
    omega
  obtain ⟨Q', q1, q2, q3⟩ : ∃ l', LooksWay G B (c true i) (c f k) l' ∧ (∀ y ∈ Q, ¬ FanLaddersPart c g v y → y ∈ l') ∧ walkWeight φ l' + 2 * R ≤ walkWeight φ Q + ∑ j ∈ Finset.range K, rungsSide c φ false j := by
    have hQ' := hQ
    obtain ⟨hh, hl, hc, hm⟩ := hQ'
    cases Q with
    | nil => simp at hh
    | cons x l =>
      obtain rfl : x = c true i := by simpa using hh
      obtain ⟨l', a1, a2, -, a4⟩ := (fanLadders_skip H hφ hv.le hR hA (H.node f hk) (out hk hkg) l _ hc hl h1 fun _ => h2).1 (out hi hig)
      exact ⟨l', a1, a2, a4 ⟨c true v, (hm _).2 (H.node true hv.le), v, hgv, le_rfl, rfl⟩⟩
  obtain ⟨m, m1, m2, m3, m4⟩ := fanLadders_leg H true hgv.le hv.le
  obtain ⟨M, n1, n2, n3⟩ := longRungs_glue m1 m2
  obtain ⟨T, t1, t2, t3⟩ := fanLadders_add (φ := φ) q1 (q2 _ ((hQ.mem _).2 (H.node true (by omega))) (out (by omega) (Or.inl le_rfl))) n1
  refine ⟨T, t1.tour fun y hy => (t2 y).2 ?_, by rw [t3, n2, looks_reverse, m3]; linarith⟩
  by_cases hN : FanLaddersPart c g v y
  · obtain ⟨j, j1, j2, rfl⟩ := hN
    exact Or.inr ((n3 _).2 (Or.inl (m4 j j1.le j2)))
  · exact Or.inl (q2 y ((hQ.mem y).2 hy) hN)

end Skip

section Shared

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w φ : Sym2 V → ℝ} {θ : ℝ} {g e : V} {P Z : List V}

omit [DecidableEq V] in
/-- The price of a walk is linear in the price list. -/
theorem fanLadders_lin (a b : ℝ) (f h : Sym2 V → ℝ) : ∀ l : List V, walkWeight (fun E => a * f E + b * h E) l = a * walkWeight f l + b * walkWeight h l
  | [] => by simp [walkWeight]
  | [_] => by simp [walkWeight]
  | x :: y :: l => by
    have := fanLadders_lin a b f h (y :: l)
    simp only [walkWeight] at this ⊢
    rw [this]; ring

/-- Links that a walk uses are paid by it. -/
theorem fanLadders_used (H : RungsLadder G B K c) (hφ : ∀ a b, BranchLink G B a b → 0 ≤ φ s(a, b)) (hP : ModesTour G B g e P) (a : Bool) {F : Finset ℕ} (hF : F ⊆ Finset.range K)
    (h : ∀ j ∈ F, longRungsUse c P (some a, j) ≠ 0) : ∑ j ∈ F, rungsSide c φ a j ≤ walkWeight φ P := by
  rw [longRungs_weight H φ hP]
  have a1 : 0 ≤ ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * rungsRung c φ i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (hφ _ _ (H.rung false (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
  have n : ∀ f, ∀ j ∈ Finset.range K, 0 ≤ (longRungsUse c P (some f, j) : ℝ) * rungsSide c φ f j := fun f j hj => mul_nonneg (Nat.cast_nonneg _) (hφ _ _ (H.side f (Finset.mem_range.1 hj)))
  have a2 : ∑ j ∈ F, rungsSide c φ a j ≤ ∑ j ∈ Finset.range K, (longRungsUse c P (some a, j) : ℝ) * rungsSide c φ a j :=
    (Finset.sum_le_sum fun j hj => le_mul_of_one_le_left (hφ _ _ (H.side a (Finset.mem_range.1 (hF hj)))) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (h j hj))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hF fun j hj _ => n a j hj)
  have a3 := Finset.sum_nonneg (n false)
  have a4 := Finset.sum_nonneg (n true)
  rw [Finset.sum_add_distrib]
  cases a <;> linarith

/-- **Links that both walks use gain** the part `θ - 1` of their lower weight. -/
theorem fanLadders_both (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hw : ChordsOk G B lo θ w) (hP : ModesTour G B g e P) (hZ : ModesTour G B g e Z) (a : Bool) {F : Finset ℕ} (hF : F ⊆ Finset.range K)
    (h1 : ∀ j ∈ F, longRungsUse c P (some a, j) ≠ 0) (h2 : ∀ j ∈ F, longRungsUse c Z (some a, j) ≠ 0) :
    walkWeight w P + θ * walkWeight lo Z + (θ - 1) * ∑ j ∈ F, rungsSide c lo a j ≤ θ * walkWeight lo P + θ * walkWeight w Z := by
  have b1 := fanLadders_used (φ := fun E => θ * lo E + (-1) * w E) H (fun x y h => by linarith [(hw x y h).2]) hP a hF h1
  have b2 := fanLadders_used (φ := fun E => 1 * w E + (-1) * lo E) H (fun x y h => by linarith [(hw x y h).1]) hZ a hF h2
  rw [fanLadders_lin] at b1 b2
  have b3 : (θ - 1) * ∑ j ∈ F, rungsSide c lo a j ≤ ∑ j ∈ F, rungsSide c (fun E => θ * lo E + (-1) * w E) a j + θ * ∑ j ∈ F, rungsSide c (fun E => 1 * w E + (-1) * lo E) a j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have := (hw _ _ (H.side a (Finset.mem_range.1 (hF hj)))).1
    have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 hθ)
    simp only [rungsSide]
    linarith
  have := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ θ)
  linarith

end Shared

/-! ### Distances along the long side -/

section Ball

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w φ : Sym2 V → ℝ} {θ : ℝ} {i : ℕ}

/-- The lower weight of the long side between the columns `i` and `l`. -/
def fanLaddersDist (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (i l : ℕ) : ℝ := ∑ j ∈ Finset.Ico (min i l) (max i l), rungsSide c lo true j

/-- The distance from column `i` to the far end of the long link at the gap `j`. -/
def fanLaddersFar (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (i j : ℕ) : ℝ := if j < i then fanLaddersDist c lo i j else fanLaddersDist c lo i (j + 1)

omit [DecidableEq V] in
theorem fanLadders_dist_right {l : ℕ} (h : i ≤ l) : fanLaddersDist c lo i l = ∑ j ∈ Finset.Ico i l, rungsSide c lo true j := by rw [fanLaddersDist, min_eq_left h, max_eq_right h]

omit [DecidableEq V] in
theorem fanLadders_dist_left {l : ℕ} (h : l ≤ i) : fanLaddersDist c lo i l = ∑ j ∈ Finset.Ico l i, rungsSide c lo true j := by rw [fanLaddersDist, min_eq_right h, max_eq_left h]

omit [DecidableEq V] in
/-- A stretch inside another one is not longer. -/
theorem fanLadders_mono (hβ : ∀ j < K, 0 < rungsSide c lo true j) {a b a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') (hb' : b' ≤ K) :
    ∑ j ∈ Finset.Ico a b, rungsSide c lo true j ≤ ∑ j ∈ Finset.Ico a' b', rungsSide c lo true j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico ha hb) fun j hj _ => (hβ j (by rw [Finset.mem_Ico] at hj; omega)).le

omit [DecidableEq V] in
/-- One step changes the distance by at most the link. -/
theorem fanLadders_dist_step {j : ℕ} (h0 : 0 ≤ rungsSide c lo true j) : fanLaddersDist c lo i (j + 1) ≤ fanLaddersDist c lo i j + rungsSide c lo true j ∧ fanLaddersDist c lo i j ≤ fanLaddersDist c lo i (j + 1) + rungsSide c lo true j := by
  rcases Nat.lt_or_ge j i with h | h
  · rw [fanLadders_dist_left h.le, fanLadders_dist_left (show j + 1 ≤ i from h), Finset.sum_eq_sum_Ico_succ_bot h]
    constructor <;> linarith
  · rw [fanLadders_dist_right h, fanLadders_dist_right (show i ≤ j + 1 by omega), Finset.sum_Ico_succ_top h]
    constructor <;> linarith

omit [DecidableEq V] in
/-- On the way to column `l`, the links with far ends within `τ` have together at most the length `τ`. -/
theorem fanLadders_near (hβ : ∀ j < K, 0 < rungsSide c lo true j) (hi : i ≤ K) {l : ℕ} (hl : l ≤ K) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ j ∈ (Finset.Ico (min i l) (max i l)).filter (fun j => fanLaddersFar c lo i j ≤ τ), rungsSide c lo true j ≤ τ := by
  set S := (Finset.Ico (min i l) (max i l)).filter fun j => fanLaddersFar c lo i j ≤ τ with hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]; exact hτ
  have mS : ∀ j ∈ S, min i l ≤ j ∧ j < max i l ∧ fanLaddersFar c lo i j ≤ τ := fun j hj => by
    rw [hS, Finset.mem_filter, Finset.mem_Ico] at hj; exact ⟨hj.1.1, hj.1.2, hj.2⟩
  have pos : ∀ {a b : ℕ}, b ≤ K → ∀ j ∈ Finset.Ico a b, j ∉ S → 0 ≤ rungsSide c lo true j := fun hb j hj _ => (hβ j (by rw [Finset.mem_Ico] at hj; omega)).le
  rcases le_total i l with hil | hil
  · obtain ⟨m1, m2, m3⟩ := mS _ (S.max'_mem h)
    rw [fanLaddersFar, ite_eq_right (by omega), fanLadders_dist_right (by omega)] at m3
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (pos (by omega))).trans m3
    have := mS j hj
    have := S.le_max' j hj
    rw [Finset.mem_Ico]; omega
  · obtain ⟨m1, m2, m3⟩ := mS _ (S.min'_mem h)
    rw [fanLaddersFar, ite_eq_left (by omega), fanLadders_dist_left (by omega)] at m3
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (pos hi)).trans m3
    have := mS j hj
    have := S.min'_le j hj
    rw [Finset.mem_Ico]; omega

omit [DecidableEq V] in
/-- **A node at distance `D ≤ U` gives links with far ends in `(τ, U]`** of length at least `D - τ` together. -/
theorem fanLadders_band (hβ : ∀ j < K, 0 < rungsSide c lo true j) (hi : i ≤ K) {l : ℕ} (hl : l ≤ K) {τ U : ℝ} (hτ : 0 ≤ τ) (hU : fanLaddersDist c lo i l ≤ U) :
    fanLaddersDist c lo i l ≤ τ + ∑ j ∈ (Finset.range K).filter (fun j => τ < fanLaddersFar c lo i j ∧ fanLaddersFar c lo i j ≤ U), rungsSide c lo true j := by
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.Ico (min i l) (max i l)) (fun j => fanLaddersFar c lo i j ≤ τ) (rungsSide c lo true)
  have h2 := fanLadders_near hβ hi hl hτ
  have h3 : ∑ j ∈ (Finset.Ico (min i l) (max i l)).filter (fun j => ¬ fanLaddersFar c lo i j ≤ τ), rungsSide c lo true j ≤
      ∑ j ∈ (Finset.range K).filter (fun j => τ < fanLaddersFar c lo i j ∧ fanLaddersFar c lo i j ≤ U), rungsSide c lo true j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => (hβ j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)).le
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨⟨h4, h5⟩, h6⟩ := hj
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, not_le.1 h6, le_trans ?_ hU⟩
    rw [fanLaddersFar]
    split_ifs with h
    · rw [fanLadders_dist_left h.le, fanLadders_dist_left (show l ≤ i by omega)]; exact fanLadders_mono hβ (by omega) le_rfl hi
    · rw [fanLadders_dist_right (show i ≤ j + 1 by omega), fanLadders_dist_right (show i ≤ l by omega)]; exact fanLadders_mono hβ le_rfl (by omega) hl
  have h4 : fanLaddersDist c lo i l = ∑ j ∈ Finset.Ico (min i l) (max i l), rungsSide c lo true j := rfl
  linarith

/-- Four elements of a set of numbers, in order. -/
theorem fanLadders_four {S : Finset ℕ} (h : 4 ≤ S.card) : ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, ∃ e ∈ S, a < b ∧ b < d ∧ d < e := by
  refine ⟨_, S.orderEmbOfFin_mem rfl ⟨0, by omega⟩, _, S.orderEmbOfFin_mem rfl ⟨1, by omega⟩, _, S.orderEmbOfFin_mem rfl ⟨2, by omega⟩, _, S.orderEmbOfFin_mem rfl ⟨3, by omega⟩, ?_, ?_, ?_⟩ <;>
    exact (S.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])

/-- **A good walk leaves out at most three long links near its start**, if every way from the start to the short side is long: with four of them, one stretch between two of them holds neither end of the walk, and visiting it from its
end saves two rungs. -/
theorem fanLadders_few (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {k : ℕ} {f : Bool} (hi : i ≤ K) (hk : k ≤ K) {q : ℝ} (hq0 : 0 < q)
    (hq : ∀ l ≤ K, q ≤ rungsRung c lo l + fanLaddersDist c lo i l) (hA : 100 * ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ q) {Q : List V} (hQ : ModesTour G B (c true i) (c f k) Q)
    (h : 4 ≤ ((Finset.range K).filter fun j => longRungsUse c Q (some true, j) = 0 ∧ fanLaddersFar c lo i j ≤ q / 8).card) :
    ∃ Q', ModesTour G B (c true i) (c f k) Q' ∧ walkWeight lo Q' + q ≤ walkWeight lo Q := by
  have hβ : ∀ j < K, 0 < rungsSide c lo true j := fun j hj => hlo _ _ (H.side true hj)
  obtain ⟨a, ha, b, hb, d, hd, e, he, h1, h2, h3⟩ := fanLadders_four h
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb hd he
  obtain ⟨g, v, hgv, hv, u1, u2, f1, f2, hig, hkg⟩ : ∃ g v, g < v ∧ v < K ∧ longRungsUse c Q (some true, g) = 0 ∧ longRungsUse c Q (some true, v) = 0 ∧ fanLaddersFar c lo i g ≤ q / 8 ∧
      fanLaddersFar c lo i v ≤ q / 8 ∧ (i ≤ g ∨ v < i) ∧ (k ≤ g ∨ v < k) := by
    by_cases c1 : (i ≤ a ∨ b < i) ∧ (k ≤ a ∨ b < k)
    · exact ⟨a, b, h1, hb.1, ha.2.1, hb.2.1, ha.2.2, hb.2.2, c1⟩
    · by_cases c2 : (i ≤ b ∨ d < i) ∧ (k ≤ b ∨ d < k)
      · exact ⟨b, d, h2, hd.1, hb.2.1, hd.2.1, hb.2.2, hd.2.2, c2⟩
      · exact ⟨d, e, h3, he.1, hd.2.1, he.2.1, hd.2.2, he.2.2, by omega, by omega⟩
  -- the stretch is short, and its columns are near
  have key : ∑ j ∈ Finset.Ico g v, rungsSide c lo true j ≤ q / 8 ∧ ∀ j, g < j → j ≤ v → fanLaddersDist c lo i j ≤ q / 8 := by
    rcases hig with h | h
    · rw [fanLaddersFar, ite_eq_right (by omega), fanLadders_dist_right (by omega)] at f2
      exact ⟨(fanLadders_mono hβ h (by omega) (by omega)).trans f2, fun j j1 j2 => by rw [fanLadders_dist_right (by omega)]; exact (fanLadders_mono hβ le_rfl (by omega) (by omega)).trans f2⟩
    · rw [fanLaddersFar, ite_eq_left (by omega), fanLadders_dist_left (by omega)] at f1
      exact ⟨(fanLadders_mono hβ le_rfl (by omega) (by omega)).trans f1, fun j j1 j2 => by rw [fanLadders_dist_left (by omega)]; exact (fanLadders_mono hβ (by omega) le_rfl (by omega)).trans f1⟩
  obtain ⟨Q', q1, q2⟩ := fanLadders_omit H hlo hi hk hQ hgv hv hig hkg u1 u2 (R := 7 / 8 * q) (fun j j1 j2 => by linarith [hq j (by omega), key.2 j j1 j2]) (by linarith)
  exact ⟨Q', q1, by linarith [key.1]⟩

omit [DecidableEq V] in
/-- **A walk that leaves the columns `i₁, …, i₂` pays for its way out**: the price list `φ` counts at least `2/3` of the lower weight of every link at these columns, the rungs there and the distance to all other columns are at least `κ`. -/
theorem fanLadders_leave (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hφ : ∀ a b, BranchLink G B a b → 0 ≤ φ s(a, b)) (hi : i ≤ K) {i₁ i₂ : ℕ} {κ : ℝ}
    (hin : ∀ l, i₁ ≤ l → l ≤ i₂ → ∀ y, BranchLink G B (c true l) y → 2 / 3 * lo s(c true l, y) ≤ φ s(c true l, y)) (hr : ∀ l ≤ K, i₁ ≤ l → l ≤ i₂ → κ ≤ rungsRung c lo l)
    (hout : ∀ l ≤ K, ¬ (i₁ ≤ l ∧ l ≤ i₂) → κ ≤ fanLaddersDist c lo i l) :
    ∀ (l : List V) (j : ℕ), j ≤ K → (c true j :: l).IsChain (BranchLink G B) → (∃ m ≤ K, c false m ∈ l) → 2 / 3 * κ ≤ 2 / 3 * fanLaddersDist c lo i j + walkWeight φ (c true j :: l)
  | [], _, _, _, ⟨_, _, h⟩ => by simp at h
  | y :: l, j, hj, h1, ⟨m, hm, h2⟩ => by
    have n0 : 0 ≤ walkWeight φ (c true j :: y :: l) := by
      have := walkWeight_le_mul (f := fun _ => 0) (g := φ) (c := 1) (fun u v h => by rw [one_mul]; exact hφ u v h) _ h1
      have e0 : walkWeight (fun _ => (0 : ℝ)) (c true j :: y :: l) = 0 := by simpa using looks_weight_add (fun _ => (0 : ℝ)) (fun _ => 0) (c true j :: y :: l)
      linarith
    by_cases hX : i₁ ≤ j ∧ j ≤ i₂
    swap
    · linarith [hout j hj hX]
    rw [List.isChain_cons_cons] at h1
    have n1 : 0 ≤ walkWeight φ (y :: l) := by
      have := walkWeight_le_mul (f := fun _ => 0) (g := φ) (c := 1) (fun u v h => by rw [one_mul]; exact hφ u v h) _ h1.2
      have e0 : walkWeight (fun _ => (0 : ℝ)) (y :: l) = 0 := by simpa using looks_weight_add (fun _ => (0 : ℝ)) (fun _ => 0) (y :: l)
      linarith
    have w0 : walkWeight φ (c true j :: y :: l) = φ s(c true j, y) + walkWeight φ (y :: l) := rfl
    have p := hin j hX.1 hX.2 y h1.1
    have next : ∀ j' ≤ K, y = c true j' → fanLaddersDist c lo i j' ≤ fanLaddersDist c lo i j + lo s(c true j, y) → 2 / 3 * κ ≤ 2 / 3 * fanLaddersDist c lo i j + walkWeight φ (c true j :: y :: l) := by
      rintro j' hj' rfl h3
      have := fanLadders_leave H hlo hφ hi hin hr hout l j' hj' h1.2 ⟨m, hm, by
        rcases List.mem_cons.1 h2 with h | h
        · exact absurd (H.inj _ _ _ _ hm hj' h).1 (by simp)
        · exact h⟩
      rw [w0]; linarith
    rcases (H.link _ _).1 h1.1 with ⟨a, j', hj', h3, rfl⟩ | ⟨a, j', hj', ⟨h3, rfl⟩ | ⟨h3, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hj hj' h3
      have r := hr j hj hX.1 hX.2
      have e : lo s(c true j, c (!true) j) = rungsRung c lo j := by rw [Sym2.eq_swap]; rfl
      have d0 : 0 ≤ fanLaddersDist c lo i j := by
        rcases le_total i j with h | h
        · rw [fanLadders_dist_right h]; exact Finset.sum_nonneg fun x hx => (hlo _ _ (H.side true (by rw [Finset.mem_Ico] at hx; omega))).le
        · rw [fanLadders_dist_left h]; exact Finset.sum_nonneg fun x hx => (hlo _ _ (H.side true (by rw [Finset.mem_Ico] at hx; omega))).le
      rw [w0]; linarith
    · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hj hj'.le h3
      exact next (j + 1) hj' rfl (fanLadders_dist_step (hlo _ _ (H.side true hj')).le).1
    · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hj hj' h3
      exact next j' hj'.le rfl (by rw [Sym2.eq_swap]; exact (fanLadders_dist_step (hlo _ _ (H.side true hj')).le).2)

end Ball

/-! ### The plan -/

section Dear

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {i k : ℕ} {f : Bool}

/-- **Look around the start, then plan with what was seen.**  If the columns `i₁, …, i₂` around the start are within the distance `μ`, and the rungs there and all other columns are at least `100 μ` away, then the round trip through these
columns costs at most `8 μ`, and every offline walk pays `100 μ` for links that are known after it. -/
theorem fanLadders_look [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ l, ModesTour G B (c true i) (c f k) l)
    {i₁ i₂ : ℕ} (hi₁ : i₁ ≤ i) (hi₂ : i ≤ i₂) (hK : i₂ ≤ K) {μ : ℝ} (hμ : 0 ≤ μ) (d1 : fanLaddersDist c lo i i₁ ≤ μ) (d2 : fanLaddersDist c lo i i₂ ≤ μ)
    (hr : ∀ l ≤ K, i₁ ≤ l → l ≤ i₂ → 100 * μ ≤ rungsRung c lo l) (hout : ∀ l ≤ K, ¬ (i₁ ≤ l ∧ l ≤ i₂) → 100 * μ ≤ fanLaddersDist c lo i l) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c true i) (c f k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c true i) (c f k) Z →
      walkWeight w (W w) + 58 * μ ≤ θ * walkWeight w Z ∧ walkWeight w (W w) ≤ 8 * μ + θ * walkWeight lo Z := by
  classical
  have hi : i ≤ K := hi₂.trans hK
  obtain ⟨l1, a1, a2, a3, a4⟩ := fanLadders_leg H true hi₁ hi
  obtain ⟨l2, b1, b2, b3, b4⟩ := fanLadders_leg H true hi₂ hK
  obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue a2 a1
  obtain ⟨M2, n1, n2, n3⟩ := longRungs_glue b1 b2
  obtain ⟨l, l1', l2', l3'⟩ := longRungs_glue m1 n1
  have hmem : ∀ j, i₁ ≤ j → j ≤ i₂ → c true j ∈ l := fun j j1 j2 => by
    rcases le_total j i with h | h
    · exact (l3' _).2 (Or.inl ((m3 _).2 (Or.inr (a4 j j1 h))))
    · exact (l3' _).2 (Or.inr ((n3 _).2 (Or.inl (b4 j h j2))))
  have hcost : ∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ 8 * μ := fun w hw => by
    have up : ∀ {a b : ℕ}, b ≤ K → ∑ j ∈ Finset.Ico a b, rungsSide c w true j ≤ 2 * ∑ j ∈ Finset.Ico a b, rungsSide c lo true j := fun hb => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨f0, -, f2⟩ := (H.ok hlo hw).1 true j (by rw [Finset.mem_Ico] at hj; omega)
      exact f2.trans (mul_le_mul_of_nonneg_right h2 f0.le)
    rw [fanLadders_dist_left hi₁] at d1
    rw [fanLadders_dist_right hi₂] at d2
    rw [l2', m2, n2, looks_reverse, looks_reverse, a3, b3]
    linarith [up (a := i₁) hi, up (a := i) hK]
  obtain ⟨W, w1, w2, w3⟩ := looks_step (e := c f k) l1' (fun E => θ * lo E) (Good := fun w L => (∀ v ∈ B, v ∈ L) ∧ (ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c true i) (c f k) Z →
      walkWeight w L ≤ walkWeight w l + walkWeight (chordsSeen l (fun E => θ * lo E) w) Z)) fun ν => by
    by_cases hν : ∃ w₀, ChordsOk G B lo θ w₀ ∧ chordsSeen l (fun E => θ * lo E) w₀ = ν
    · obtain ⟨w₀, hw₀, rfl⟩ := hν
      obtain ⟨T, t1, t2⟩ := chords_shortest hT (u := chordsSeen l (fun E => θ * lo E) w₀) fun a b h => by
        rcases looks_seen_cases l (fun E => θ * lo E) w₀ s(a, b) with h' | ⟨-, h'⟩ <;> rw [h']
        · exact (hlo a b h).trans_le (hw₀ a b h).1
        · exact mul_pos (by linarith) (hlo a b h)
      refine ⟨fun _ => T, modes_online_const _, fun _ => looks_way t1, fun w hsw => ⟨fun v hv => (looks_glue_mem l1'.last t1.head v).2 (Or.inr ((t1.mem v).2 hv)), fun hw Z hZ => ?_⟩⟩
      rw [looks_glue_weight w l1'.last t1.head, hsw]
      have := t2 Z hZ
      have := walkWeight_le_mul (f := w) (g := chordsSeen l (fun E => θ * lo E) w) (c := 1) (fun a b h => by
        rw [one_mul]
        rcases looks_seen_cases l (fun E => θ * lo E) w s(a, b) with h' | ⟨-, h'⟩ <;> rw [h']
        exact (hw a b h).2) T t1.chain
      rw [hsw] at this
      linarith
    · obtain ⟨T, hT⟩ := hT
      exact ⟨fun _ => T, modes_online_const _, fun _ => looks_way hT, fun w hsw => ⟨fun v hv => (looks_glue_mem l1'.last hT.head v).2 (Or.inr ((hT.mem v).2 hv)), fun hw => absurd ⟨w, hw, hsw⟩ hν⟩⟩
  refine ⟨W, w1, fun w => (w2 w).tour (w3 w).1, fun w hw Z hZ => ?_⟩
  have k1 := (w3 w).2 hw Z hZ
  have k2 := hcost w hw
  have k3 : walkWeight (chordsSeen l (fun E => θ * lo E) w) Z ≤ θ * walkWeight lo Z := walkWeight_le_mul (fun a b h => by
    rcases looks_seen_cases l (fun E => θ * lo E) w s(a, b) with h' | ⟨-, h'⟩ <;> rw [h']
    exact (hw a b h).2) Z hZ.chain
  have k4 : 2 / 3 * (100 * μ) ≤ θ * walkWeight w Z + (-1) * walkWeight (chordsSeen l (fun E => θ * lo E) w) Z := by
    rw [← fanLadders_lin]
    have hZ' := hZ
    obtain ⟨hh, hl, hc, hm⟩ := hZ'
    cases Z with
    | nil => simp at hh
    | cons x l' =>
      obtain rfl : x = c true i := by simpa using hh
      have := fanLadders_leave (φ := fun E => θ * w E + (-1) * chordsSeen l (fun E => θ * lo E) w E) (i := i) H hlo (fun a b h => ?_) hi (i₁ := i₁) (i₂ := i₂) (κ := 100 * μ) (fun j j1 j2 y hy => ?_) hr hout l' i hi hc
        ⟨0, Nat.zero_le _, ?_⟩
      · rwa [fanLadders_dist_right le_rfl, Finset.Ico_self, Finset.sum_empty, mul_zero, zero_add] at this
      · have a0 := hlo a b h
        have a1 := hw a b h
        rcases looks_seen_cases l (fun E => θ * lo E) w s(a, b) with h' | ⟨-, h'⟩ <;> rw [h']
        · nlinarith
        · nlinarith
      · have a0 := hlo _ _ hy
        have a1 := hw _ _ hy
        rw [looks_seen (hmem j j1 j2) (by simp)]
        nlinarith
      · rcases List.mem_cons.1 ((hm _).2 (H.node false (Nat.zero_le K))) with h | h
        · exact absurd (H.inj _ _ _ _ (Nat.zero_le _) hi h).1 (by simp)
        · exact h
  constructor <;> linarith

/-- **A plan when every way from the start to the short side is dear** (more than `10⁻⁹` of the least lower weight `walkWeight lo P`) and that side is light (at most `10⁻¹¹`).  Seven scales around the start: if no column lies between
`μ` and `100 μ` for one of them, look around and plan again; otherwise the fixed walk `P` and every good offline walk share long links at one of the scales. -/
theorem fanLadders_dear [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hi : i ≤ K) (hk : k ≤ K) {P : List V}
    (hP : ModesTour G B (c true i) (c f k) P) (hmin : ∀ Q, ModesTour G B (c true i) (c f k) Q → walkWeight lo P ≤ walkWeight lo Q)
    (hq : ∀ l ≤ K, walkWeight lo P < 1000000000 * (rungsRung c lo l + fanLaddersDist c lo i l)) (hA : 100000000000 * ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ walkWeight lo P) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c true i) (c f k) (θ - 1 / 10 ^ 31) W := by
  classical
  have hβ : ∀ j < K, 0 < rungsSide c lo true j := fun j hj => hlo _ _ (H.side true hj)
  set O := walkWeight lo P with hO
  have hO0 : 0 < O := by
    obtain ⟨hh, -, hc, hm⟩ := hP
    have hf := (hm _).2 (H.node false (Nat.zero_le K))
    rcases P with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp at hh
    · obtain rfl : x = c true i := by simpa using hh
      exact absurd (H.inj _ _ _ _ (Nat.zero_le _) hi (List.mem_singleton.1 hf)).1 (by simp)
    · rw [List.isChain_cons_cons] at hc
      have a1 := hlo _ _ hc.1
      have a2 : walkWeight lo (x :: y :: l) = lo s(x, y) + walkWeight lo (y :: l) := rfl
      have a3 : 0 ≤ walkWeight lo (y :: l) := by
        have := walkWeight_le_mul (f := fun _ => 0) (g := lo) (c := 1) (fun u v h => by rw [one_mul]; exact (hlo u v h).le) _ hc.2
        have e0 : walkWeight (fun _ => (0 : ℝ)) (y :: l) = 0 := by simpa using looks_weight_add (fun _ => (0 : ℝ)) (fun _ => 0) (y :: l)
        linarith
      rw [hO, a2]; linarith
  obtain ⟨q, hqO⟩ : ∃ q, 1000000000 * q = O := ⟨O / 1000000000, by field_simp⟩
  have hq0 : 0 < q := by linarith
  have hq' : ∀ l ≤ K, q ≤ rungsRung c lo l + fanLaddersDist c lo i l := fun l hl => by linarith [hq l hl]
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀, 10 ^ 21 * μ₀ = q := ⟨q / 10 ^ 21, by field_simp⟩
  have hμ0 : 0 < μ₀ := by linarith
  set μ : ℕ → ℝ := fun n => 1000 ^ n * μ₀ with hμ
  have μb : ∀ n < 7, μ₀ ≤ μ n ∧ 100 * μ n ≤ q / 8 := fun n hn => by
    simp only [hμ]
    interval_cases n <;> constructor <;> norm_num <;> linarith
  have hZw : ∀ {w Z}, ChordsOk G B lo θ w → ModesTour G B (c true i) (c f k) Z → O ≤ walkWeight lo Z ∧ walkWeight lo Z ≤ walkWeight w Z := fun {w Z} hw hZ =>
    ⟨hmin Z hZ, by simpa using walkWeight_le_mul (c := 1) (fun u v h => by rw [one_mul]; exact (hw u v h).1) Z hZ.chain⟩
  have finish : ∀ {x z : ℝ}, O ≤ z → x + μ₀ / 3 ≤ θ * z → x ≤ q + θ * O → x ≤ (θ - 1 / 10 ^ 31) * z := fun {x z} hz a b => by
    rcases le_total z (2 * O) with h | h
    · linarith
    · have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ θ)
      have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ z)
      linarith
  by_cases hgap : ∃ n < 7, ∀ l ≤ K, fanLaddersDist c lo i l ≤ μ n ∨ 100 * μ n < fanLaddersDist c lo i l
  · -- a scale without columns
    obtain ⟨n, hn, hg⟩ := hgap
    obtain ⟨μ1, μ2⟩ := μb n hn
    set S := (Finset.range (K + 1)).filter fun l => fanLaddersDist c lo i l ≤ μ n with hS
    have mS : ∀ {l}, l ∈ S ↔ l ≤ K ∧ fanLaddersDist c lo i l ≤ μ n := fun {l} => by rw [hS, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    have hiS : i ∈ S := mS.2 ⟨hi, by rw [fanLadders_dist_right le_rfl, Finset.Ico_self, Finset.sum_empty]; linarith⟩
    have hne : S.Nonempty := ⟨i, hiS⟩
    obtain ⟨p1, p2⟩ := mS.1 (S.min'_mem hne)
    obtain ⟨p3, p4⟩ := mS.1 (S.max'_mem hne)
    have near : ∀ l ≤ K, S.min' hne ≤ l → l ≤ S.max' hne → fanLaddersDist c lo i l ≤ μ n := fun l hl q1 q2 => by
      rcases le_total i l with h | h
      · rw [fanLadders_dist_right (by omega)] at p4 ⊢
        exact (fanLadders_mono hβ le_rfl q2 p3).trans p4
      · rw [fanLadders_dist_left (by omega)] at p2 ⊢
        exact (fanLadders_mono hβ q1 le_rfl hi).trans p2
    obtain ⟨W, w1, w2, w3⟩ := fanLadders_look H h1 h2 hlo ⟨P, hP⟩ (S.min'_le i hiS) (S.le_max' i hiS) p3 (by linarith) p2 p4 (fun l hl q1 q2 => by linarith [hq' l hl, near l hl q1 q2]) fun l hl hN =>
      ((hg l hl).resolve_left fun h => hN ⟨S.min'_le l (mS.2 ⟨hl, h⟩), S.le_max' l (mS.2 ⟨hl, h⟩)⟩).le
    refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
    obtain ⟨z1, z2⟩ := hZw hw hZ
    have a1 := (w3 w hw Z hZ).1
    have a2 := (w3 w hw P hP).2
    exact finish (z1.trans z2) (by linarith) (by linarith)
  · -- columns at every scale
    push Not at hgap
    refine ⟨fun _ => P, modes_online_const _, fun _ => hP, fun w hw Z hZ => ?_⟩
    obtain ⟨z1, z2⟩ := hZw hw hZ
    have hwP : walkWeight w P ≤ θ * O := walkWeight_le_mul (fun u v h => (hw u v h).2) P hP.chain
    refine finish (z1.trans z2) ?_ (by linarith)
    set Om : List V → Finset ℕ := fun Q => (Finset.range K).filter fun j => longRungsUse c Q (some true, j) = 0 ∧ fanLaddersFar c lo i j ≤ q / 8 with hOm
    have few := fun {Q} (hQ : ModesTour G B (c true i) (c f k) Q) => fanLadders_few H hlo hi hk hq0 hq' (by linarith) hQ
    by_cases hcZ : 4 ≤ (Om Z).card
    · obtain ⟨Q', q1, q2⟩ := few hZ hcZ
      have := hmin Q' q1
      have := mul_le_mul_of_nonneg_left (show O + q ≤ walkWeight w Z by linarith) (by linarith : 0 ≤ θ)
      have := mul_le_mul_of_nonneg_right h1 hq0.le
      linarith
    have hcP : ¬ 4 ≤ (Om P).card := fun h => by
      obtain ⟨Q', q1, q2⟩ := few hP h
      linarith [hmin Q' q1]
    set F : ℕ → Finset ℕ := fun n => (Finset.range K).filter fun j => μ n / 2 < fanLaddersFar c lo i j ∧ fanLaddersFar c lo i j ≤ 100 * μ n with hF
    obtain ⟨n, hn, hfree⟩ : ∃ n < 7, ∀ j ∈ F n, j ∉ Om P ∪ Om Z := by
      by_contra hc
      push Not at hc
      choose! h a1 a2 using hc
      obtain ⟨n, hn, n', hn', hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range 7) (t := Om P ∪ Om Z) (f := h)
        (by have := Finset.card_union_le (Om P) (Om Z); rw [Finset.card_range]; omega) fun n hn => a2 n (Finset.mem_range.1 hn)
      rw [Finset.mem_range] at hn hn'
      have sep : ∀ m m', m < m' → m < 7 → m' < 7 → h m = h m' → False := fun m m' hm b1 b2 b3 => by
        have c1 := (Finset.mem_filter.1 (a1 m b1)).2.2
        have c2 := (Finset.mem_filter.1 (a1 m' b2)).2.1
        rw [b3] at c1
        have c3 : 1000 * μ m ≤ μ m' := by
          have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1000) (show m + 1 ≤ m' from hm)) hμ0.le
          simp only [hμ]
          rw [pow_succ] at this
          linarith
        linarith [(μb m b1).1]
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · exact sep n n' h' hn hn' he
      · exact sep n' n h' hn' hn he.symm
    obtain ⟨μ1, μ2⟩ := μb n hn
    obtain ⟨l, hl, l1, l2⟩ := hgap n hn
    have band := fanLadders_band hβ hi hl (τ := μ n / 2) (by linarith) l2
    have shared : ∀ j ∈ F n, longRungsUse c P (some true, j) ≠ 0 ∧ longRungsUse c Z (some true, j) ≠ 0 := fun j hj => by
      have a1 := hfree j hj
      obtain ⟨b1, b2, b3⟩ := Finset.mem_filter.1 hj
      rw [Finset.mem_union, not_or] at a1
      exact ⟨fun h => a1.1 (Finset.mem_filter.2 ⟨b1, h, by linarith⟩), fun h => a1.2 (Finset.mem_filter.2 ⟨b1, h, by linarith⟩)⟩
    have both := fanLadders_both H (by linarith) hw hP hZ true (F := F n) (Finset.filter_subset _ _) (fun j hj => (shared j hj).1) fun j hj => (shared j hj).2
    have a1 : μ n / 2 ≤ ∑ j ∈ F n, rungsSide c lo true j := by linarith
    have a2 := mul_le_mul (by linarith : (2 : ℝ) / 3 ≤ θ - 1) a1 (by linarith) (by linarith)
    have a3 := mul_le_mul_of_nonneg_left z1 (by linarith : 0 ≤ θ)
    linarith

/-- **Ladders in which one side is short, `g` and `e` anywhere.**  In every gap outside the set `S` the link of the side `true` has a lower end of at least `10¹³` times that of the other one, by any factor above that; the gaps in `S`
are arbitrary, but their links on the side `false` together have at most `10⁻¹³` times the lower weight of any walk from `g` to `e` through all nodes. -/
def FanLaddersAny (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (S : Finset ℕ), RungsLadder G B K c ∧ S ⊆ Finset.range K ∧ (∀ j < K, j ∉ S → 10000000000000 * rungsSide c lo false j ≤ rungsSide c lo true j) ∧
    ∀ Q, ModesTour G B g e Q → 10000000000000 * ∑ j ∈ S, rungsSide c lo false j ≤ walkWeight lo Q

/-- **If the short side is not light, the walk of least lower weight is good enough**, for `g` and `e` anywhere: a walk that leaves out a short link pays the long one, so both walks use most of the short side. -/
theorem fanLadders_heavy {g e : V} {P Z : List V} {w : Sym2 V → ℝ} (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {S : Finset ℕ} (hS : S ⊆ Finset.range K)
    (hs : ∀ j < K, j ∉ S → 10000000000000 * rungsSide c lo false j ≤ rungsSide c lo true j) (hP : ModesTour G B g e P) (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q)
    (hSA : 10000000000000 * ∑ j ∈ S, rungsSide c lo false j ≤ walkWeight lo P) (hA : walkWeight lo P ≤ 100000000000 * ∑ j ∈ Finset.range K, rungsSide c lo false j) (hw : ChordsOk G B lo θ w)
    (hZ : ModesTour G B g e Z) : walkWeight w P + 1 / 1000000000000 * walkWeight w Z ≤ θ * walkWeight w Z := by
  classical
  have nn : ∀ a, ∀ j ∈ Finset.range K, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a (Finset.mem_range.1 hj))
  have z1 := hmin Z hZ
  have z2 : walkWeight lo Z ≤ walkWeight w Z := by simpa using walkWeight_le_mul (c := 1) (fun u v h => by rw [one_mul]; exact (hw u v h).1) Z hZ.chain
  have z0 : 0 ≤ walkWeight lo P := fanLadders_nonneg hlo hP.chain
  have hwP : walkWeight w P ≤ θ * walkWeight lo P := walkWeight_le_mul (fun u v h => (hw u v h).2) P hP.chain
  rcases le_total (2 * walkWeight lo P) (walkWeight w Z) with h | h
  · have a1 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ θ)
    have a2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ walkWeight w Z)
    linarith
  -- short links that a walk leaves out
  have out : ∀ {Q}, ModesTour G B g e Q → 10000000000000 * ∑ j ∈ (Finset.range K).filter (fun j => j ∉ S ∧ longRungsUse c Q (some false, j) = 0), rungsSide c lo false j ≤ walkWeight lo Q := fun {Q} hQ => by
    refine le_trans ?_ (fanLadders_used (F := (Finset.range K).filter fun j => j ∉ S ∧ longRungsUse c Q (some false, j) = 0) H (fun a b h => (hlo a b h).le) hQ true (Finset.filter_subset _ _) fun j hj => ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact hs j hj.1 hj.2.1
    · rw [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨a, ha⟩ := longRungs_gap H hQ hj.1
      cases a
      · exact absurd hj.2.2 ha
      · exact ha
  set T := (Finset.range K).filter fun j => longRungsUse c P (some false, j) ≠ 0 ∧ longRungsUse c Z (some false, j) ≠ 0 with hT
  have both := fanLadders_both H (by linarith) hw hP hZ false (F := T) (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.1 hj).2.1) fun j hj => (Finset.mem_filter.1 hj).2.2
  have cover : ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ ∑ j ∈ S, rungsSide c lo false j + ∑ j ∈ (Finset.range K).filter (fun j => j ∉ S ∧ longRungsUse c P (some false, j) = 0), rungsSide c lo false j +
      ∑ j ∈ (Finset.range K).filter (fun j => j ∉ S ∧ longRungsUse c Z (some false, j) = 0), rungsSide c lo false j + ∑ j ∈ T, rungsSide c lo false j := by
    have eS : ∑ j ∈ S, rungsSide c lo false j = ∑ j ∈ Finset.range K, if j ∈ S then rungsSide c lo false j else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]
    rw [eS, Finset.sum_filter, Finset.sum_filter, hT, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have := nn false j hj
    split_ifs <;> first | linarith | (exfalso; tauto)
  have o1 := out hP
  have o2 := out hZ
  have t0 : 0 ≤ ∑ j ∈ T, rungsSide c lo false j := Finset.sum_nonneg fun j hj => (nn false j (Finset.mem_filter.1 hj).1).le
  have a2 := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) / 3 ≤ θ - 1) t0
  have a3 := mul_le_mul_of_nonneg_left z1 (by linarith : 0 ≤ θ)
  linarith

/-- **A plan with ratio `θ - 10⁻³¹`** on these ladders, for `5/3 ≤ θ ≤ 2`, between any two nodes. -/
theorem FanLaddersAny.plan [Fintype V] {g e : V} (h : FanLaddersAny G B lo g e) (hg : g ∈ B) (he : e ∈ B) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / 10 ^ 31) W := by
  classical
  obtain ⟨K, c, S, H, hS, hs, hSA⟩ := h
  obtain ⟨a, i, hi, rfl⟩ := (H.mem g).1 hg
  obtain ⟨f, k, hk, rfl⟩ := (H.mem e).1 he
  have hT : ∃ l, ModesTour G B (c a i) (c f k) l := by
    obtain ⟨L, L1, L2, L3⟩ := longRungs_through H a f hi hk
    obtain ⟨M, M1, M2, -⟩ := L3 0 (Nat.zero_le K)
    refine ⟨_, (L1.glue M1).tour fun v hv => ?_⟩
    obtain ⟨b, m, hm, rfl⟩ := (H.mem v).1 hv
    rw [looks_glue_mem L1.last M1.head]
    by_cases hb : b = a
    · subst hb; exact Or.inl (L2 m hm)
    · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      exact Or.inr (M2 m hm)
  obtain ⟨P, hP, hmin⟩ := chords_shortest hT hlo
  have weak : ∀ {γ : ℝ} {W}, 1 / 10 ^ 31 ≤ γ → ModesPlan G (ChordsOk G B lo θ) B (c a i) (c f k) (θ - γ) W → ModesPlan G (ChordsOk G B lo θ) B (c a i) (c f k) (θ - 1 / 10 ^ 31) W := fun hγ hW =>
    ⟨hW.online, hW.tour, fun w hw Z hZ => (hW.cost w hw Z hZ).trans (mul_le_mul_of_nonneg_right (by linarith) (fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ.chain))⟩
  rcases le_total (walkWeight lo P) (100000000000 * ∑ j ∈ Finset.range K, rungsSide c lo false j) with hA | hA
  · exact ⟨fun _ => P, weak (γ := 1 / 1000000000000) (by norm_num) ⟨modes_online_const _, fun _ => hP, fun w hw Z hZ => by linarith [fanLadders_heavy H h1 hlo hS hs hP hmin (hSA P hP) hA hw hZ]⟩⟩
  have p0 : 0 ≤ walkWeight lo P := fanLadders_nonneg hlo hP.chain
  have light : ∀ {j : ℕ} {l : List V}, j ≤ K → LooksWay G B (c a i) (c false j) l → 1000000000 * walkWeight lo l ≤ walkWeight lo P → ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c a i) (c f k) (θ - 1 / 10 ^ 31) W :=
    fun {j l} hj hl hl' => by
      obtain ⟨W, hW⟩ := (fanLadders_light H (fun Q hQ => by linarith [hmin Q hQ]) hj hl fun Q hQ => hl'.trans (hmin Q hQ)).plan he h1 h2 hlo
      exact ⟨W, weak (by norm_num) hW⟩
  cases a
  · exact light hi (l := [c false i]) ⟨rfl, rfl, by simp, by simpa using H.node false hi⟩ (by simpa [walkWeight] using p0)
  · by_cases hq : ∀ l ≤ K, walkWeight lo P < 1000000000 * (rungsRung c lo l + fanLaddersDist c lo i l)
    · exact fanLadders_dear H h1 h2 hlo hi hk hP hmin hq hA
    · push Not at hq
      obtain ⟨j, hj, hq⟩ := hq
      obtain ⟨l, l1, l2⟩ := fanLadders_exit H hi hj
      exact light hj l1 (by rw [l2]; exact hq)

end Dear

/-! ## Side links of any lengths: a plan that is compared rung by rung -/

section RunsPlan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {S : ℕ → Prop} {D : ℕ → ℝ} {g e : V} {P : List V}

open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides in
/-- **The last crossing of a piece, compared rung by rung**: as `shortSides_rung`, but only the side links between the two rungs count against the saving, not those of the whole piece. -/
theorem fanLadders_rung (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hP : ModesTour G B g e P) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ K)
    (hl : u = 0 ∨ ∃ j, j + 1 = u ∧ ∃ a, longRungsUse c P (some a, j) = 0) (hr : v = K ∨ ∃ a, longRungsUse c P (some a, v) = 0) :
    ∃ τ : (Sym2 V → ℝ) → ℝ, (∀ w, 0 ≤ τ w) ∧ (∃ i, u ≤ i ∧ i ≤ v ∧ longRungsUse c P (none, i) ≠ 0 ∧
      ∀ w, ∀ k, u ≤ k → k ≤ v → rungsRung c w i - rungsRung c w k - θ * ∑ j ∈ Finset.Ico (min i k) (max i k), rungsBoth c lo j ≤ τ w) ∧
      ∀ A x b R, P = A ++ x :: b :: R → ShortSidesRungs c u v s(x, b) → (∀ E, ShortSidesRungs c u v E → modesUse E (b :: R) = 0) →
        ∃ S : (Sym2 V → ℝ) → (Sym2 V → ℝ) → List V, (∀ ν, ModesOnline (S ν)) ∧ (∀ ν w, LooksWay G B x b (S ν w)) ∧
          ∀ w, ChordsOk G B lo θ w → walkWeight w (S (chordsSeen (A ++ [x]) (fun _ => 0) w) w) + τ w ≤ w s(x, b) := by
  classical
  have hit : ∃ E, ShortSidesRungs c u v E ∧ modesUse E P ≠ 0 := by
    obtain ⟨a, ha⟩ : ∃ a, v < K → longRungsUse c P (some a, v) = 0 := by
      rcases hr with h | ⟨a, h⟩
      · exact ⟨false, fun h' => by omega⟩
      · exact ⟨a, fun _ => h⟩
    obtain ⟨b, hb⟩ : ∃ b, ∀ j, j + 1 = u → longRungsUse c P (some b, j) = 0 := by
      rcases hl with h | ⟨j, hj, b, h⟩
      · exact ⟨false, fun j hj => by omega⟩
      · exact ⟨b, fun j' hj' => by rw [show j' = j by omega]; exact h⟩
    obtain ⟨k, k1, k2, k3⟩ := unevenSides_between H hP huv hv ha hb
    exact ⟨_, ⟨k, k1, k2, rfl⟩, k3⟩
  obtain ⟨A, x, b, R, hd, ⟨i, i1, i2, i3⟩, hlast⟩ := shortSides_last (ShortSidesRungs c u v) P hit
  obtain ⟨f₀, rfl, rfl⟩ : ∃ f₀, x = c f₀ i ∧ b = c (!f₀) i := by
    rcases Sym2.eq_iff.1 i3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, h1, h2⟩
    · exact ⟨true, h1, h2⟩
  have seen : ∀ k, u ≤ k → k ≤ v → c f₀ k ∈ A ++ [c f₀ i] := fun k k1 k2 =>
    shortSides_seen H hP hd i1 i2 hv hl hr (fun k k1 k2 => hlast _ ⟨k, k1, k2, rfl⟩) k1 k2
  set X : ℕ → ℝ := fun k => θ * ∑ j ∈ Finset.Ico (min i k) (max i k), rungsBoth c lo j with hX
  have hex : ∀ ν : Sym2 V → ℝ, ∃ k, (u ≤ k ∧ k ≤ v) ∧ ∀ j, u ≤ j → j ≤ v → rungsRung c ν k + X k ≤ rungsRung c ν j + X j := fun ν => by
    obtain ⟨k, hk, h⟩ := Finset.exists_min_image (Finset.Icc u v) (fun k => rungsRung c ν k + X k) ⟨u, Finset.mem_Icc.2 ⟨le_rfl, huv⟩⟩
    exact ⟨k, Finset.mem_Icc.1 hk, fun j j1 j2 => h j (Finset.mem_Icc.2 ⟨j1, j2⟩)⟩
  choose k hk hkm using hex
  have alt := fun k (hk : u ≤ k ∧ k ≤ v) => shortSides_detour (θ := θ) H hlo f₀ (min_le_left i k) (le_max_left i k) (min_le_right i k) (le_max_right i k) ((max_le i2 hk.2).trans hv)
  choose! N n1 n2 using alt
  set sn : (Sym2 V → ℝ) → Sym2 V → ℝ := chordsSeen (A ++ [c f₀ i]) (fun _ => 0) with hsn
  have sr : ∀ w j, u ≤ j → j ≤ v → rungsRung c (sn w) j = rungsRung c w j := fun w j j1 j2 => by
    have h : chordsSeen (A ++ [c f₀ i]) (fun _ => 0) w s(c false j, c true j) = w s(c false j, c true j) := looks_seen (seen j j1 j2) (by cases f₀ <;> simp)
    exact h
  refine ⟨fun w => max 0 (rungsRung c w i - rungsRung c w (k (sn w)) - X (k (sn w))), fun w => le_max_left _ _, ⟨i, i1, i2, ?_, fun w j j1 j2 => ?_⟩, fun A' x' b' R' hd' hx' hlast' => ?_⟩
  · have := shortSides_use_le (oppositeEdge c (none, i)) (c f₀ i :: c (!f₀) i :: R) A
    rw [← hd, shortSides_use, ite_eq_left i3] at this
    unfold longRungsUse
    omega
  · refine le_trans ?_ (le_max_right _ _)
    have h1 := hkm (sn w) j j1 j2
    rw [sr w _ (hk _).1 (hk _).2, sr w _ j1 j2] at h1
    linarith
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := shortSides_last_unique (ShortSidesRungs c u v) A A' _ _ x' b' R R' (hd.symm.trans hd') ⟨i, i1, i2, i3⟩ hx' hlast hlast'
    refine ⟨fun ν _ => if rungsRung c ν (k ν) + X (k ν) ≤ rungsRung c ν i then N (k ν) else [c f₀ i, c (!f₀) i], fun ν => modes_online_const _, fun ν _ => ?_, fun w hw => ?_⟩
    · show LooksWay G B _ _ (if rungsRung c ν (k ν) + X (k ν) ≤ rungsRung c ν i then N (k ν) else [c f₀ i, c (!f₀) i])
      split_ifs
      · exact n1 _ (hk ν)
      · exact rungs_pair (H.rung f₀ (i2.trans hv))
    · show walkWeight w (if rungsRung c (sn w) (k (sn w)) + X (k (sn w)) ≤ rungsRung c (sn w) i then N (k (sn w)) else [c f₀ i, c (!f₀) i]) + max 0 (rungsRung c w i - rungsRung c w (k (sn w)) - X (k (sn w))) ≤ _
      rw [sr w _ (hk _).1 (hk _).2, sr w _ i1 i2, rungs_rung w f₀ i]
      split_ifs with h
      · rw [max_eq_right (by linarith)]
        linarith [n2 _ (hk (sn w)) w hw]
      · rw [max_eq_left (by linarith), rungs_pair_weight, rungs_rung w f₀ i, add_zero]

open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides in
/-- **The plan with all savings, compared rung by rung**, for a fixed walk `P` between any two nodes: `shortSides_part` with the savings of `fanLadders_rung`.  `T i` is what the last crossing of the piece that ends in column `i` saves. -/
theorem fanLadders_part (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b))
    (hS : ∀ j < K, S j → ∀ i, i = j ∨ i = j + 1 → ∀ f, ∃ l, LooksWay G B (c f i) (c (!f) i) l ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ D j) (hP : ModesTour G B g e P) :
    ∃ (W : (Sym2 V → ℝ) → List V) (T : ℕ → (Sym2 V → ℝ) → ℝ), ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ (∀ i w, 0 ≤ T i w) ∧
      (∀ w, ChordsOk G B lo θ w → walkWeight w (W w) + (∑ i ∈ Finset.range (K + 1), T i w + ∑ j ∈ Finset.range K, unevenSidesSave S D c w (fun x i => longRungsUse c P (x, i)) j) ≤ walkWeight w P) ∧
      ∀ u v, u ≤ v → v ≤ K → (u = 0 ∨ ∃ i, i + 1 = u ∧ ∃ a, longRungsUse c P (some a, i) = 0) → (v = K ∨ ∃ a, longRungsUse c P (some a, v) = 0) →
        (∀ i, u ≤ i → i < v → ¬ ∃ a, longRungsUse c P (some a, i) = 0) → ∃ i, u ≤ i ∧ i ≤ v ∧ longRungsUse c P (none, i) ≠ 0 ∧
          ∀ w, ∀ k, u ≤ k → k ≤ v → rungsRung c w i - rungsRung c w k - θ * ∑ j ∈ Finset.Ico (min i k) (max i k), rungsBoth c lo j ≤ T v w := by
  classical
  set n : Option Bool → ℕ → ℕ := fun x i => longRungsUse c P (x, i) with hn
  set Q : ℕ → Prop := fun j => ∃ a, n (some a) j = 0 with hQ
  -- the piece that ends in column `v`
  have hU : ∀ v, ∃ u ≤ v, (u = 0 ∨ ∃ i, i + 1 = u ∧ Q i) ∧ ∀ i, u ≤ i → i < v → ¬ Q i := fun v => by
    obtain ⟨u, -, h2, h3, h4⟩ := unevenSides_before Q (Nat.zero_le v) (Or.inl rfl)
    exact ⟨u, h2, h3, h4⟩
  choose U u1 u2 u3 using hU
  have hT : ∀ v, ∃ τ : (Sym2 V → ℝ) → ℝ, (∀ w, 0 ≤ τ w) ∧ (¬ (v ≤ K ∧ (v = K ∨ Q v)) → ∀ w, τ w = 0) ∧ (v ≤ K → (v = K ∨ Q v) → (∃ i, U v ≤ i ∧ i ≤ v ∧ longRungsUse c P (none, i) ≠ 0 ∧
      ∀ w, ∀ k, U v ≤ k → k ≤ v → rungsRung c w i - rungsRung c w k - θ * ∑ j ∈ Finset.Ico (min i k) (max i k), rungsBoth c lo j ≤ τ w) ∧
      ∀ A x b R, P = A ++ x :: b :: R → ShortSidesRungs c (U v) v s(x, b) → (∀ E, ShortSidesRungs c (U v) v E → modesUse E (b :: R) = 0) →
        ∃ S : (Sym2 V → ℝ) → (Sym2 V → ℝ) → List V, (∀ ν, ModesOnline (S ν)) ∧ (∀ ν w, LooksWay G B x b (S ν w)) ∧
          ∀ w, ChordsOk G B lo θ w → walkWeight w (S (chordsSeen (A ++ [x]) (fun _ => 0) w) w) + τ w ≤ w s(x, b)) := fun v => by
    by_cases h : v ≤ K ∧ (v = K ∨ Q v)
    · obtain ⟨τ, t1, t2, t3⟩ := fanLadders_rung H hlo hP (u1 v) h.1 (u2 v) h.2
      exact ⟨τ, t1, fun h' => absurd h h', fun _ _ => ⟨t2, t3⟩⟩
    · exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose T t0 t1 t2 using hT
  have inj := opposite_edge_inj H
  have mr : ∀ {k}, k ≤ K → ((none : Option Bool), k) ∈ (oppositeLinks K : Set (Option Bool × ℕ)) := fun hk => Finset.mem_coe.2 (opposite_links.2 ⟨hk, Or.inl rfl⟩)
  have ms : ∀ {f j}, j < K → (some f, j) ∈ (oppositeLinks K : Set (Option Bool × ℕ)) := fun hj => Finset.mem_coe.2 (opposite_links.2 ⟨hj.le, Or.inr hj⟩)
  set I : Finset (ℕ ⊕ ℕ) := ((Finset.range (K + 1)).filter fun v => v = K ∨ Q v).disjSum ((Finset.range K).filter fun j => S j ∧ Q j) with hI
  let C : ℕ ⊕ ℕ → Sym2 V → Prop := Sum.elim (fun v => ShortSidesRungs c (U v) v) fun j E => ∃ f, E = oppositeEdge c (some f, j)
  let τ : ℕ ⊕ ℕ → (Sym2 V → ℝ) → ℝ := Sum.elim T fun j w => unevenSidesSave S D c w n j
  have il : ∀ {v}, Sum.inl v ∈ I ↔ v ≤ K ∧ (v = K ∨ Q v) := fun {v} => by rw [hI, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have ir : ∀ {j}, Sum.inr j ∈ I ↔ j < K ∧ S j ∧ Q j := fun {j} => by rw [hI, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_range]
  have disj : ∀ v v' k, v < v' → v ≤ K → v' ≤ K → (v = K ∨ Q v) → k ≤ v → U v' ≤ k → False := fun v v' k h1 h2 h3 h4 h5 h6 =>
    h4.elim (fun h => by omega) (u3 v' v (by omega) h1)
  have hC : ∀ z ∈ I, ∀ z' ∈ I, ∀ E, C z E → C z' E → z = z' := by
    rintro (v | j) hz (v' | j') hz' E h1 h2
    · obtain ⟨k, k1, k2, rfl⟩ := h1
      obtain ⟨k', k1', k2', h2⟩ := h2
      obtain ⟨a1, a2⟩ := il.1 hz
      obtain ⟨b1, b2⟩ := il.1 hz'
      obtain rfl : k = k' := (Prod.ext_iff.1 (inj (mr (k2.trans a1)) (mr (k2'.trans b1)) h2)).2
      rcases Nat.lt_trichotomy v v' with h | h | h
      · exact (disj v v' k h a1 b1 a2 k2 k1').elim
      · rw [h]
      · exact (disj v' v k h b1 a1 b2 k2' k1).elim
    · obtain ⟨k, k1, k2, rfl⟩ := h1
      obtain ⟨f, h2⟩ := h2
      exact absurd (Prod.ext_iff.1 (inj (mr (k2.trans (il.1 hz).1)) (ms (ir.1 hz').1) h2)).1 (by simp)
    · obtain ⟨f, rfl⟩ := h1
      obtain ⟨k, k1, k2, h2⟩ := h2
      exact absurd (Prod.ext_iff.1 (inj (ms (ir.1 hz).1) (mr (k2.trans (il.1 hz').1)) h2)).1 (by simp)
    · obtain ⟨f, rfl⟩ := h1
      obtain ⟨f', h2⟩ := h2
      rw [show j = j' from (Prod.ext_iff.1 (inj (ms (ir.1 hz).1) (ms (ir.1 hz').1) h2)).2]
  have step : ∀ z ∈ I, ∀ A x b R, P = A ++ x :: b :: R → C z s(x, b) → (∀ E, C z E → modesUse E (b :: R) = 0) →
      ∃ S : (Sym2 V → ℝ) → (Sym2 V → ℝ) → List V, (∀ ν, ModesOnline (S ν)) ∧ (∀ ν w, LooksWay G B x b (S ν w)) ∧
        ∀ w, ChordsOk G B lo θ w → walkWeight w (S (chordsSeen (A ++ [x]) (fun _ => 0) w) w) + τ z w ≤ w s(x, b) := by
    rintro (v | j) hz A x b R hd hx hlast
    · exact (t2 v (il.1 hz).1 (il.1 hz).2).2 A x b R hd hx hlast
    · obtain ⟨hj, hs, a, ha⟩ := ir.1 hz
      obtain ⟨f, hf⟩ := hx
      have hfu : n (some f) j ≠ 0 := by
        have := shortSides_use_le (oppositeEdge c (some f, j)) (x :: b :: R) A
        rw [← hd, shortSides_use, ite_eq_left hf] at this
        simp only [hn, longRungsUse]
        omega
      have hfa : n (some (!f)) j = 0 := by
        rcases Bool.eq_or_eq_not a f with rfl | rfl
        · exact absurd ha hfu
        · exact ha
      have sv : ∀ w, τ (Sum.inr j) w = rungsSide c w f j - min (rungsSide c w f j) (rungsSide c w (!f) j) - 2 * D j := fun w => by
        show unevenSidesSave S D c w n j = _
        unfold unevenSidesSave
        rw [ite_eq_left hs]
        cases f
        · exact ite_eq_left hfa
        · exact (ite_eq_right hfu).trans (ite_eq_left hfa)
      obtain ⟨l1, p1, p2⟩ := hS j hj hs j (Or.inl rfl) f
      obtain ⟨l2, q1, q2⟩ := hS j hj hs (j + 1) (Or.inr rfl) (!f)
      obtain ⟨l3, r1, r2⟩ := hS j hj hs (j + 1) (Or.inr rfl) f
      obtain ⟨l4, s1, s2⟩ := hS j hj hs j (Or.inl rfl) (!f)
      rw [Bool.not_not] at q1 s1
      rcases Sym2.eq_iff.1 hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨L, k1, k2, k3⟩ := shortSides_cross (H.side f hj) p1 (H.side (!f) hj) q1 p2 q2
        refine ⟨fun _ => L, fun _ => k1, fun _ => k2, fun w hw => ?_⟩
        have := k3 w hw
        rw [sv w]
        simp only [oppositeTail, oppositeHead]
        unfold rungsSide
        linarith
      · obtain ⟨L, k1, k2, k3⟩ := shortSides_cross (looks_symm (H.side f hj)) r1 (looks_symm (H.side (!f) hj)) s1 r2 s2
        refine ⟨fun _ => L, fun _ => k1, fun _ => k2, fun w hw => ?_⟩
        have := k3 w hw
        rw [sv w]
        simp only [oppositeTail, oppositeHead]
        rw [Sym2.eq_swap, Sym2.eq_swap (a := c (!f) (j + 1))] at this
        rw [Sym2.eq_swap (a := c f (j + 1))]
        unfold rungsSide
        linarith
  have hits : ∀ z ∈ I, ∃ E, C z E ∧ modesUse E P ≠ 0 := by
    rintro (v | j) hz
    · obtain ⟨⟨i, i1, i2, i3, -⟩, -⟩ := t2 v (il.1 hz).1 (il.1 hz).2
      exact ⟨_, ⟨i, i1, i2, rfl⟩, i3⟩
    · obtain ⟨a, ha⟩ := longRungs_gap H hP (ir.1 hz).1
      exact ⟨_, ⟨a, rfl⟩, ha⟩
  obtain ⟨W, w1, w2, w3, w4⟩ : ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B g e (W w)) ∧ (∀ w, ∀ v ∈ P, v ∈ W w) ∧
      ∀ w, ChordsOk G B lo θ w → walkWeight w (W w) + ∑ z ∈ I, τ z w ≤ walkWeight w P := by
    obtain ⟨l, rfl⟩ : ∃ l, P = g :: l := by
      have := hP.head
      cases P with
      | nil => simp at this
      | cons x l => exact ⟨l, by rw [show x = g by simpa using this]⟩
    obtain ⟨W, w1, w2, w3, w4⟩ := shortSides_walk hC step l [] g (fun _ => [g]) rfl (modes_online_const _)
      (fun _ => ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact (hP.mem g).1 (by simp)⟩) (fun _ v hv => hv) hP.chain hP.last
    refine ⟨W, w1, w2, w3, fun w hw => ?_⟩
    have := w4 w hw
    rw [Finset.filter_true_of_mem hits] at this
    simpa [walkWeight] using this
  refine ⟨W, T, w1, fun w => (w2 w).tour fun v hv => w3 w v ((hP.mem v).2 hv), t0, fun w hw => ?_, fun u v huv hv hu hv' hall => ?_⟩
  · refine le_trans (le_of_eq ?_) (w4 w hw)
    have e1 : ∑ i ∈ Finset.range (K + 1), T i w = ∑ i ∈ (Finset.range (K + 1)).filter fun v => v = K ∨ Q v, T i w := by
      refine (Finset.sum_filter_of_ne fun i _ h => ?_).symm
      by_contra h'
      exact h (t1 i (fun h'' => h' h''.2) w)
    have e2 : ∑ j ∈ Finset.range K, unevenSidesSave S D c w n j = ∑ j ∈ (Finset.range K).filter fun j => S j ∧ Q j, unevenSidesSave S D c w n j := by
      refine (Finset.sum_filter_of_ne fun j _ h => ?_).symm
      by_contra h'
      apply h
      unfold unevenSidesSave
      by_cases hs : S j
      · exact (ite_eq_left hs).trans ((ite_eq_right fun h => h' ⟨hs, _, h⟩).trans (ite_eq_right fun h => h' ⟨hs, _, h⟩))
      · exact ite_eq_right hs
    rw [e1, e2, hI, Finset.sum_disjSum]
    rfl
  · obtain rfl : u = U v := by
      rcases Nat.lt_trichotomy u (U v) with h | h | h
      · rcases u2 v with h0 | ⟨i, h1, h2⟩
        · omega
        · exact absurd h2 (hall i (by omega) (by have := u1 v; omega))
      · exact h
      · rcases hu with h0 | ⟨i, h1, h2⟩
        · omega
        · exact absurd h2 (u3 v i (by omega) (by omega))
    exact (t2 v hv hv').1

end RunsPlan

/-! ### Two walks meet between two gaps at which both leave out a side link -/

section Meet

/-- **Two partitions of the columns into pieces meet.**  `QP`, `QZ` are the gaps at which two walks leave out a side link, never both between the columns `s` and `v`; every piece of the first walk holds a column with `DP`, every
piece of the second one with `DZ`.  Then there are two such columns with no left-out link of either walk between them. -/
theorem fanLadders_meet {QP QZ DP DZ : ℕ → Prop} {v : ℕ}
    (hP : ∀ a b, a ≤ b → b ≤ v → (a = 0 ∨ ∃ m, m + 1 = a ∧ QP m) → (b = v ∨ QP b) → (∀ m, a ≤ m → m < b → ¬ QP m) → ∃ i, a ≤ i ∧ i ≤ b ∧ DP i)
    (hZ : ∀ a b, a ≤ b → b ≤ v → (a = 0 ∨ ∃ m, m + 1 = a ∧ QZ m) → (b = v ∨ QZ b) → (∀ m, a ≤ m → m < b → ¬ QZ m) → ∃ i, a ≤ i ∧ i ≤ b ∧ DZ i) :
    ∀ d s, s + d = v → (∀ m, s ≤ m → m < v → ¬ (QP m ∧ QZ m)) → (∃ a ≤ s, (a = 0 ∨ ∃ m, m + 1 = a ∧ QP m) ∧ ∀ m, a ≤ m → m < s → ¬ QP m ∧ ¬ DP m) →
      (∃ a ≤ s, (a = 0 ∨ ∃ m, m + 1 = a ∧ QZ m) ∧ ∀ m, a ≤ m → m < s → ¬ QZ m ∧ ¬ DZ m) →
        ∃ i k, s ≤ i ∧ i ≤ v ∧ s ≤ k ∧ k ≤ v ∧ DP i ∧ DZ k ∧ ∀ m, min i k ≤ m → m < max i k → ¬ QP m ∧ ¬ QZ m := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s hs hno ⟨a, a1, a2, a3⟩ ⟨a', b1, b2, b3⟩
    obtain ⟨x, x1, x2, x3, x4⟩ := unevenSides_after (fun m => QP m ∨ QZ m) (K := v) (v := v) (Or.inl rfl) d s hs
    have endP : (x = v ∨ QP x) → ∃ i, s ≤ i ∧ i ≤ x ∧ DP i := fun h => by
      obtain ⟨i, i1, i2, i3⟩ := hP a x (by omega) x2 a2 h fun m m1 m2 h' => by
        rcases Nat.lt_or_ge m s with h'' | h''
        · exact (a3 m m1 h'').1 h'
        · exact x4 m h'' m2 (Or.inl h')
      exact ⟨i, by by_contra h'; exact (a3 i i1 (by omega)).2 i3, i2, i3⟩
    have endZ : (x = v ∨ QZ x) → ∃ i, s ≤ i ∧ i ≤ x ∧ DZ i := fun h => by
      obtain ⟨i, i1, i2, i3⟩ := hZ a' x (by omega) x2 b2 h fun m m1 m2 h' => by
        rcases Nat.lt_or_ge m s with h'' | h''
        · exact (b3 m m1 h'').1 h'
        · exact x4 m h'' m2 (Or.inr h')
      exact ⟨i, by by_contra h'; exact (b3 i i1 (by omega)).2 i3, i2, i3⟩
    have fin : (∃ i, s ≤ i ∧ i ≤ x ∧ DP i) → (∃ i, s ≤ i ∧ i ≤ x ∧ DZ i) → ∃ i k, s ≤ i ∧ i ≤ v ∧ s ≤ k ∧ k ≤ v ∧ DP i ∧ DZ k ∧ ∀ m, min i k ≤ m → m < max i k → ¬ QP m ∧ ¬ QZ m := by
      rintro ⟨i, i1, i2, i3⟩ ⟨k, k1, k2, k3⟩
      exact ⟨i, k, i1, by omega, k1, by omega, i3, k3, fun m m1 m2 => not_or.1 (x4 m (by omega) (by omega))⟩
    by_cases hv : x = v
    · exact fin (endP (Or.inl hv)) (endZ (Or.inl hv))
    · have hxv : x < v := by omega
      have next : ∀ {i k}, x + 1 ≤ i → x + 1 ≤ k → s ≤ i ∧ s ≤ k := fun h1 h2 => ⟨by omega, by omega⟩
      rcases x3.resolve_left hv with h | h
      · have hn : ¬ QZ x := fun h' => hno x x1 hxv ⟨h, h'⟩
        by_cases hk : ∃ i, s ≤ i ∧ i ≤ x ∧ DZ i
        · exact fin (endP (Or.inr h)) hk
        · obtain ⟨i, k, h1, h2, h3, h4⟩ := ih (v - (x + 1)) (by omega) (x + 1) (by omega) (fun m m1 => hno m (by omega)) ⟨x + 1, le_rfl, Or.inr ⟨x, rfl, h⟩, fun m m1 m2 => by omega⟩
            ⟨a', by omega, b2, fun m m1 m2 => by
              rcases Nat.lt_or_ge m s with h'' | h''
              · exact b3 m m1 h''
              · refine ⟨fun h' => ?_, fun h' => hk ⟨m, h'', by omega, h'⟩⟩
                by_cases hm : m = x
                · exact hn (hm ▸ h')
                · exact x4 m h'' (by omega) (Or.inr h')⟩
          exact ⟨i, k, by omega, h2, by omega, h4⟩
      · have hn : ¬ QP x := fun h' => hno x x1 hxv ⟨h', h⟩
        by_cases hk : ∃ i, s ≤ i ∧ i ≤ x ∧ DP i
        · exact fin hk (endZ (Or.inr h))
        · obtain ⟨i, k, h1, h2, h3, h4⟩ := ih (v - (x + 1)) (by omega) (x + 1) (by omega) (fun m m1 => hno m (by omega)) ⟨a, by omega, a2, fun m m1 m2 => by
              rcases Nat.lt_or_ge m s with h'' | h''
              · exact a3 m m1 h''
              · refine ⟨fun h' => ?_, fun h' => hk ⟨m, h'', by omega, h'⟩⟩
                by_cases hm : m = x
                · exact hn (hm ▸ h')
                · exact x4 m h'' (by omega) (Or.inl h')⟩ ⟨x + 1, le_rfl, Or.inr ⟨x, rfl, h⟩, fun m m1 m2 => by omega⟩
          exact ⟨i, k, by omega, h2, by omega, h4⟩

/-- A sum over chosen different places is at most the whole sum. -/
theorem fanLadders_pick {ι : Type} {I : Finset ι} {p : ι → ℕ} {f : ℕ → ℝ} {N : ℕ} (h0 : ∀ i < N, 0 ≤ f i) (hp : ∀ v ∈ I, p v < N) (inj : ∀ v ∈ I, ∀ v' ∈ I, p v = p v' → v = v') :
    ∑ v ∈ I, f (p v) ≤ ∑ i ∈ Finset.range N, f i := by
  classical
  rw [← Finset.sum_image (f := f) (g := p) fun v hv v' hv' h => inj v hv v' hv' h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi; exact Finset.mem_range.2 (hp v hv)) fun i hi _ => h0 i (Finset.mem_range.1 hi)

/-- The same for sums over disjoint stretches. -/
theorem fanLadders_stretches {ι : Type} {I : Finset ι} {F : ι → Finset ℕ} {f : ℕ → ℝ} {N : ℕ} (h0 : ∀ i < N, 0 ≤ f i) (hp : ∀ v ∈ I, ∀ i ∈ F v, i < N) (inj : ∀ v ∈ I, ∀ v' ∈ I, ∀ i ∈ F v, i ∈ F v' → v = v') :
    ∑ v ∈ I, ∑ i ∈ F v, f i ≤ ∑ i ∈ Finset.range N, f i := by
  classical
  rw [← Finset.sum_biUnion fun v hv v' hv' h => Finset.disjoint_left.2 fun i h1 h2 => h (inj v hv v' hv' i h1 h2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by obtain ⟨v, hv, h⟩ := Finset.mem_biUnion.1 hi; exact Finset.mem_range.2 (hp v hv i h)) fun i hi _ => h0 i (Finset.mem_range.1 hi)

/-- **One gap.**  `A f`, `C f`: what the fixed and the offline walk leave of `θ` times the lower weight of the link on the side `f` (length `l f`, true weight `w f`); `s f ≥ 0` is what an exchange would save; `Sv` is the saving of the look, `D` its price. -/
theorem fanLadders_term {θ D Sv : ℝ} {l w A C h : Bool → ℝ} {n z : Bool → ℕ} {S : Prop} (h1 : 5 / 3 ≤ θ) (hl : ∀ f, 0 < l f) (hD : 12 * D = min (l false) (l true))
    (hn : ∃ f, n f ≠ 0) (hz : ∃ f, z f ≠ 0) (hA : ∀ f, 0 ≤ A f ∧ (n f ≠ 0 → θ * l f - w f ≤ A f)) (hC : ∀ f, 0 ≤ C f ∧ (z f ≠ 0 → w f - h f ≤ C f)) (hh : ∀ f, h f ≤ l f) (hS : S → ∀ f, h f ≤ l (!f) + 2 * D)
    (s1 : S → ∀ f, n (!f) = 0 → n f ≠ 0 → Sv = w f - min (w f) (w (!f)) - 2 * D) (s2 : ¬ S ∨ (∀ f, n f ≠ 0) → Sv = 0) :
    0 ≤ A false + A true + (C false + C true) + Sv ∧ ((S ∨ ∃ f, n f ≠ 0 ∧ z f ≠ 0) → min (l false) (l true) ≤ 3 * (A false + A true + (C false + C true) + Sv)) ∧
      ((∀ f, n f ≠ 0 ∧ z f ≠ 0) → 2 * (l false + l true) ≤ 3 * (A false + A true + (C false + C true) + Sv)) := by
  have m1 := min_le_left (l false) (l true)
  have m2 := min_le_right (l false) (l true)
  have m0 : 0 < min (l false) (l true) := lt_min (hl _) (hl _)
  -- one side `f` is used by the fixed walk
  have one : ∀ f, n f ≠ 0 → n (!f) = 0 → S → min (l false) (l true) ≤ 3 * (A f + A (!f) + (C f + C (!f)) + Sv) := fun f f1 f2 hs => by
    have b1 := (hA f).2 f1
    have b2 := (hA (!f)).1
    have b3 := s1 hs f f2 f1
    have b4 := min_le_left (w f) (w (!f))
    have b5 := min_le_right (w f) (w (!f))
    have b6 := (hC f).1
    have b7 := (hC (!f)).1
    have b8 := mul_le_mul_of_nonneg_right h1 (hl f).le
    have b9 : min (l false) (l true) ≤ l f := by cases f <;> assumption
    by_cases hzf : z f = 0
    · have hz' : z (!f) ≠ 0 := by
        obtain ⟨f', hf'⟩ := hz
        rcases Bool.eq_or_eq_not f' f with rfl | rfl
        · exact absurd hzf hf'
        · exact hf'
      have b10 := (hC (!f)).2 hz'
      have b11 := hS hs (!f)
      rw [Bool.not_not] at b11
      linarith
    · have b10 := (hC f).2 hzf
      have b11 := hh f
      linarith
  have sh : ∀ f, n f ≠ 0 → z f ≠ 0 → 2 * l f ≤ 3 * (A f + C f) := fun f f1 f2 => by
    have b1 := (hA f).2 f1
    have b2 := (hC f).2 f2
    have b3 := hh f
    have b8 := mul_le_mul_of_nonneg_right h1 (hl f).le
    linarith
  have a0 := (hA false).1
  have a1 := (hA true).1
  have c0 := (hC false).1
  have c1 := (hC true).1
  have l0 := hl false
  have l1 := hl true
  by_cases hs : S ∧ ∃ f, n f = 0
  · obtain ⟨hs, f, hf⟩ := hs
    have hf' : n (!f) ≠ 0 := by
      obtain ⟨f', hf'⟩ := hn
      rcases Bool.eq_or_eq_not f' f with rfl | rfl
      · exact absurd hf hf'
      · exact hf'
    have := one (!f) hf' (by rwa [Bool.not_not]) hs
    rw [Bool.not_not] at this
    have key : min (l false) (l true) ≤ 3 * (A false + A true + (C false + C true) + Sv) := by cases f <;> simp only [Bool.not_false, Bool.not_true] at this <;> linarith
    exact ⟨by linarith, fun _ => key, fun h => absurd hf (h f).1⟩
  · have hv : Sv = 0 := s2 (by
      by_cases h : S
      · exact Or.inr fun f hf => hs ⟨h, f, hf⟩
      · exact Or.inl h)
    refine ⟨by linarith, fun h => ?_, fun h => ?_⟩
    · obtain ⟨f, f1, f2⟩ : ∃ f, n f ≠ 0 ∧ z f ≠ 0 := by
        rcases h with h | h
        · obtain ⟨f, hf⟩ := hz
          exact ⟨f, fun hf' => hs ⟨h, f, hf'⟩, hf⟩
        · exact h
      have := sh f f1 f2
      cases f <;> linarith
    · have := sh false (h false).1 (h false).2
      have := sh true (h true).1 (h true).2
      linarith

end Meet

/-! ### The gain by runs -/

section Runs

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ ρ : ℝ} {S : ℕ → Prop} {g e : V} {P : List V}

/-- **The gain for ladders with side links of any lengths**, on any side and in any order: `1/(17 ρ)` times the sum of the shorter side links.  Every gap has short ways across at both ends (`S j`: at most `1/12` of its shorter link), or
its shorter link is at most `ρ` times every rung on its left, or at most `ρ` times every rung on its right.  Nothing is asked of the quotient of the two side links of a gap. -/
theorem fanLadders_runs (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hρ : 1 ≤ ρ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b))
    (hS : ∀ j < K, S j → ∀ i, i = j ∨ i = j + 1 → ∀ f, ∃ l, LooksWay G B (c f i) (c (!f) i) l ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ unevenSidesMin c lo j / 12)
    (hr : ∀ j < K, ¬ S j → (∀ k ≤ j, unevenSidesMin c lo j ≤ ρ * rungsRung c lo k) ∨ ∀ k, j < k → k ≤ K → unevenSidesMin c lo j ≤ ρ * rungsRung c lo k)
    (hP : ModesTour G B g e P) (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z →
      walkWeight w (W w) + 1 / (17 * ρ) * ∑ j ∈ Finset.range K, unevenSidesMin c lo j ≤ θ * walkWeight w Z := by
  classical
  have hθ0 : 0 < θ := by linarith
  set D : ℕ → ℝ := fun j => unevenSidesMin c lo j / 12 with hD
  obtain ⟨W, T, w1, w2, t0, wc, wp⟩ := fanLadders_part (D := D) H hlo hS hP
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  obtain ⟨os, or⟩ := H.ok hlo hw
  have hlow : ChordsOk G B lo θ lo := fun a b h => ⟨le_rfl, le_mul_of_one_le_left (hlo a b h).le (by linarith)⟩
  have hlow1 : ChordsOk G B lo 1 lo := fun a b h => ⟨le_rfl, (one_mul _).ge⟩
  set QP : ℕ → Prop := fun j => ∃ a, longRungsUse c P (some a, j) = 0 with hQP
  set QZ : ℕ → Prop := fun j => ∃ a, longRungsUse c Z (some a, j) = 0 with hQZ
  have bpos : ∀ j < K, 0 < rungsBoth c lo j := fun j hj => add_pos (os false j hj).1 (os true j hj).1
  -- blocks between two gaps at which both walks leave out a side link
  have hU : ∀ v, ∃ u ≤ v, (u = 0 ∨ ∃ i, i + 1 = u ∧ (QP i ∧ QZ i)) ∧ ∀ i, u ≤ i → i < v → ¬ (QP i ∧ QZ i) := fun v => by
    obtain ⟨u, -, h2, h3, h4⟩ := unevenSides_before (fun j => QP j ∧ QZ j) (Nat.zero_le v) (Or.inl rfl)
    exact ⟨u, h2, h3, h4⟩
  choose U u1 u2 u3 using hU
  set I : Finset ℕ := (Finset.range (K + 1)).filter fun v => v = K ∨ (QP v ∧ QZ v) with hI
  have mI : ∀ {v}, v ∈ I ↔ v ≤ K ∧ (v = K ∨ (QP v ∧ QZ v)) := fun {v} => by rw [hI, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have disj : ∀ v ∈ I, ∀ v' ∈ I, v < v' → v < U v' := fun v hv v' hv' h => by
    by_contra h'
    exact u3 v' v (not_lt.1 h') h ((mI.1 hv).2.resolve_left (by have := (mI.1 hv').1; omega))
  have same : ∀ v ∈ I, ∀ v' ∈ I, ∀ m, U v ≤ m → m ≤ v → U v' ≤ m → m ≤ v' → v = v' := fun v hv v' hv' m m1 m2 m3 m4 => by
    rcases Nat.lt_trichotomy v v' with h | h | h
    · have := disj v hv v' hv' h; omega
    · exact h
    · have := disj v' hv' v hv h; omega
  have coin : ∀ v ∈ I, ∃ i k x, (U v ≤ i ∧ i ≤ v) ∧ (U v ≤ k ∧ k ≤ v) ∧ (U v ≤ x ∧ x ≤ v) ∧ longRungsUse c P (none, i) ≠ 0 ∧ longRungsUse c Z (none, k) ≠ 0 ∧
      (∀ m, min i k ≤ m → m < max i k → ¬ QP m ∧ ¬ QZ m) ∧ rungsRung c w i - rungsRung c w k - θ * ∑ j ∈ Finset.Ico (min i k) (max i k), rungsBoth c lo j ≤ T x w := fun v hv => by
    obtain ⟨hvK, hv⟩ := mI.1 hv
    obtain ⟨i, k, i1, i2, k1, k2, ⟨i3, x, x1, x2, a, a1, a2, x3, x4⟩, k3, hm⟩ := fanLadders_meet (QP := QP) (QZ := QZ) (v := v)
      (DP := fun i => longRungsUse c P (none, i) ≠ 0 ∧ ∃ x, i ≤ x ∧ x ≤ v ∧ ∃ a ≤ i, (a = 0 ∨ ∃ m, m + 1 = a ∧ QP m) ∧ (x = K ∨ QP x) ∧
        ∀ k, a ≤ k → k ≤ x → rungsRung c w i - rungsRung c w k - θ * ∑ j ∈ Finset.Ico (min i k) (max i k), rungsBoth c lo j ≤ T x w)
      (DZ := fun k => longRungsUse c Z (none, k) ≠ 0)
      (fun a b ab hb ha hb' hab => by
        have hb'' : b = K ∨ QP b := by
          rcases hb' with rfl | h
          · exact hv.imp_right And.left
          · exact Or.inr h
        obtain ⟨i, i1, i2, i3, i4⟩ := wp a b ab (hb.trans hvK) ha hb'' hab
        exact ⟨i, i1, i2, i3, b, i2, hb, a, i1, ha, hb'', i4 w⟩)
      (fun a b ab hb ha hb' _ => by
        have hb'' : b = K ∨ QZ b := by
          rcases hb' with rfl | h
          · exact hv.imp_right And.right
          · exact Or.inr h
        obtain ⟨p, hp⟩ : ∃ p, b < K → longRungsUse c Z (some p, b) = 0 := by
          rcases hb'' with h | ⟨p, h⟩
          · exact ⟨false, fun h' => by omega⟩
          · exact ⟨p, fun _ => h⟩
        obtain ⟨q, hq⟩ : ∃ q, ∀ j, j + 1 = a → longRungsUse c Z (some q, j) = 0 := by
          rcases ha with h | ⟨j, hj, q, h⟩
          · exact ⟨false, fun j hj => by omega⟩
          · exact ⟨q, fun j' hj' => by rw [show j' = j by omega]; exact h⟩
        exact unevenSides_between H hZ ab (hb.trans hvK) hp hq)
      (v - U v) (U v) (Nat.add_sub_cancel' (u1 v)) (u3 v) ⟨U v, le_rfl, (u2 v).imp_right fun ⟨m, m1, m2⟩ => ⟨m, m1, m2.1⟩, fun m m1 m2 => by omega⟩
      ⟨U v, le_rfl, (u2 v).imp_right fun ⟨m, m1, m2⟩ => ⟨m, m1, m2.2⟩, fun m m1 m2 => by omega⟩
    refine ⟨i, k, x, ⟨i1, i2⟩, ⟨k1, k2⟩, ⟨by omega, x2⟩, i3, k3, hm, x4 k ?_ ?_⟩
    · by_contra h
      rcases a2 with h0 | ⟨m, m1, m2⟩
      · omega
      · exact (hm m (by omega) (by omega)).1 m2
    · by_contra h
      rcases x3 with h0 | h0
      · omega
      · exact (hm x (by omega) (by omega)).1 h0
  choose! ii kk xx p1 p2 p3 p4 p5 p6 p7 using coin
  -- the exchanged offline walk
  obtain ⟨ι, hι, hιK⟩ : ∃ ι : ℕ → ℕ, (∀ v ∈ I, ι (kk v) = ii v) ∧ ∀ k ≤ K, ι k ≤ K := by
    refine ⟨fun k => if h : ∃ v ∈ I, kk v = k then ii (Classical.choose h) else k, fun v hv => ?_, fun k hk => ?_⟩
    · have h : ∃ v' ∈ I, kk v' = kk v := ⟨v, hv, rfl⟩
      have h' := Classical.choose_spec h
      have e0 : Classical.choose h = v := by
        have a1 := p2 _ h'.1
        have a2 := h'.2
        exact same _ h'.1 _ hv (kk v) (by omega) (by omega) (p2 v hv).1 (p2 v hv).2
      show (if h : ∃ v' ∈ I, kk v' = kk v then ii (Classical.choose h) else kk v) = ii v
      rw [dite_eq_left h, e0]
    · show (if h : ∃ v ∈ I, kk v = k then ii (Classical.choose h) else k) ≤ K
      split_ifs with h
      · have h' := (Classical.choose_spec h).1
        exact (p1 _ h').2.trans (mI.1 h').1
      · exact hk
  set hR : ℕ → ℝ := fun k => min (rungsRung c lo k) (rungsRung c lo (ι k) + ∑ j ∈ Finset.Ico (min k (ι k)) (max k (ι k)), rungsBoth c lo j) with hhR
  set hs : Bool → ℕ → ℝ := fun f j => if S j then min (rungsSide c lo f j) (rungsSide c lo (!f) j + 2 * D j) else rungsSide c lo f j with hhs
  obtain ⟨Q, q1, q2⟩ := unevenSides_exchange (lo := lo) H hZ (fun x => match x.1 with | none => hR x.2 | some f => hs f x.2) fun x hx => by
    obtain ⟨x, j⟩ := x
    obtain ⟨x1, x2⟩ := opposite_links.1 hx
    rcases x with _ | f
    · show ∃ l, LooksWay G B (c false j) (c true j) l ∧ walkWeight lo l ≤ hR j
      rcases le_total (rungsRung c lo j) (rungsRung c lo (ι j) + ∑ m ∈ Finset.Ico (min j (ι j)) (max j (ι j)), rungsBoth c lo m) with h | h
      · exact ⟨_, rungs_pair (H.rung false x1), by rw [rungs_pair_weight]; simp only [hhR]; rw [min_eq_left h]; exact le_rfl⟩
      · obtain ⟨l, l1, l2⟩ := RowsEstimatesShortSides.shortSides_detour (θ := 1) H hlo false (min_le_left j (ι j)) (le_max_left j (ι j)) (min_le_right j (ι j)) (le_max_right j (ι j)) (max_le x1 (hιK j x1))
        have := l2 lo hlow1
        exact ⟨l, l1, by simp only [hhR]; rw [min_eq_right h]; linarith⟩
    · have hj : j < K := by simpa using x2
      show ∃ l, LooksWay G B (c f j) (c f (j + 1)) l ∧ walkWeight lo l ≤ hs f j
      have base : ∃ l, LooksWay G B (c f j) (c f (j + 1)) l ∧ walkWeight lo l ≤ rungsSide c lo f j := ⟨_, rungs_pair (H.side f hj), by rw [rungs_pair_weight]; exact le_rfl⟩
      by_cases h : S j
      · simp only [hhs, ite_eq_left h]
        rcases le_total (rungsSide c lo f j) (rungsSide c lo (!f) j + 2 * D j) with h' | h'
        · rw [min_eq_left h']; exact base
        · rw [min_eq_right h']
          obtain ⟨l1, a1, a2⟩ := hS j hj h j (Or.inl rfl) f
          obtain ⟨l2, b1, b2⟩ := hS j hj h (j + 1) (Or.inr rfl) (!f)
          rw [Bool.not_not] at b1
          obtain ⟨M, m1, m2, -⟩ := longRungs_glue a1 (rungs_pair (H.side (!f) hj))
          obtain ⟨N, n1, n2, -⟩ := longRungs_glue m1 b1
          refine ⟨N, n1, ?_⟩
          have a3 := a2 lo hlow
          have b3 := b2 lo hlow
          have e0 : lo s(c (!f) j, c (!f) (j + 1)) = rungsSide c lo (!f) j := rfl
          rw [n2, m2, rungs_pair_weight, e0]
          simp only [hD]
          linarith
      · simp only [hhs, ite_eq_right h]; exact base
  have hq := (hmin Q q1).trans q2
  simp only at hq
  have hRle : ∀ k, hR k ≤ rungsRung c lo k := fun k => min_le_left _ _
  have hsle : ∀ f j, hs f j ≤ rungsSide c lo f j := fun f j => by
    simp only [hhs]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  -- what is left at the rungs and at the side links
  set A : ℕ → ℝ := fun i => (longRungsUse c P (none, i) : ℝ) * (θ * rungsRung c lo i - rungsRung c w i) with hA
  set C : ℕ → ℝ := fun i => (longRungsUse c Z (none, i) : ℝ) * (θ * (rungsRung c w i - hR i)) with hC
  set As : Bool → ℕ → ℝ := fun f j => (longRungsUse c P (some f, j) : ℝ) * (θ * rungsSide c lo f j - rungsSide c w f j) with hAs
  set Cs : Bool → ℕ → ℝ := fun f j => (longRungsUse c Z (some f, j) : ℝ) * (θ * (rungsSide c w f j - hs f j)) with hCs
  set Sv : ℕ → ℝ := unevenSidesSave S D c w (fun x i => longRungsUse c P (x, i)) with hSv
  have times : ∀ {n : ℕ} {x : ℝ}, 0 ≤ x → 0 ≤ (n : ℝ) * x ∧ (n ≠ 0 → x ≤ (n : ℝ) * x) := fun {n x} hx =>
    ⟨mul_nonneg (Nat.cast_nonneg _) hx, fun h => le_mul_of_one_le_left hx (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h)⟩
  have up : ∀ {x : ℝ}, 0 ≤ x → x ≤ θ * x := fun hx => le_mul_of_one_le_left hx (by linarith)
  have A0 : ∀ i < K + 1, 0 ≤ A i ∧ (longRungsUse c P (none, i) ≠ 0 → θ * rungsRung c lo i - rungsRung c w i ≤ A i) := fun i hi =>
    times (sub_nonneg.2 (or i (Nat.lt_succ_iff.1 hi)).2.2)
  have C0 : ∀ i < K + 1, 0 ≤ C i ∧ (longRungsUse c Z (none, i) ≠ 0 → rungsRung c w i - hR i ≤ C i) := fun i hi => by
    have a1 : 0 ≤ rungsRung c w i - hR i := by linarith [hRle i, (or i (Nat.lt_succ_iff.1 hi)).2.1]
    obtain ⟨b1, b2⟩ := times (n := longRungsUse c Z (none, i)) (mul_nonneg hθ0.le a1)
    exact ⟨b1, fun h => (up a1).trans (b2 h)⟩
  set SS := ∑ j ∈ Finset.range K, (As false j + As true j + (Cs false j + Cs true j) + Sv j) with hSS
  have term : ∀ j < K, 0 ≤ As false j + As true j + (Cs false j + Cs true j) + Sv j ∧
      ((S j ∨ ∃ f, longRungsUse c P (some f, j) ≠ 0 ∧ longRungsUse c Z (some f, j) ≠ 0) → unevenSidesMin c lo j ≤ 3 * (As false j + As true j + (Cs false j + Cs true j) + Sv j)) ∧
        ((∀ f, longRungsUse c P (some f, j) ≠ 0 ∧ longRungsUse c Z (some f, j) ≠ 0) → 2 * rungsBoth c lo j ≤ 3 * (As false j + As true j + (Cs false j + Cs true j) + Sv j)) := fun j hj =>
    fanLadders_term (D := D j) (Sv := Sv j) (l := fun f => rungsSide c lo f j) (w := fun f => rungsSide c w f j) (A := fun f => As f j) (C := fun f => Cs f j) (h := fun f => hs f j)
      (n := fun f => longRungsUse c P (some f, j)) (z := fun f => longRungsUse c Z (some f, j)) (S := S j) h1 (fun f => (os f j hj).1) (by simp only [hD]; unfold unevenSidesMin; ring)
      (longRungs_gap H hP hj) (longRungs_gap H hZ hj) (fun f => times (sub_nonneg.2 (os f j hj).2.2)) (fun f => by
        have a1 : 0 ≤ rungsSide c w f j - hs f j := by linarith [hsle f j, (os f j hj).2.1]
        obtain ⟨b1, b2⟩ := times (n := longRungsUse c Z (some f, j)) (mul_nonneg hθ0.le a1)
        exact ⟨b1, fun h => (up a1).trans (b2 h)⟩) (fun f => hsle f j) (fun h f => by simp only [hhs, ite_eq_left h]; exact min_le_right _ _)
      (fun h f f1 f2 => by
        simp only [hSv]; unfold unevenSidesSave
        rw [ite_eq_left h]
        cases f
        · exact ite_eq_left f1
        · exact (ite_eq_right f2).trans (ite_eq_left f1))
      fun h => by
        simp only [hSv]; unfold unevenSidesSave
        rcases h with h | h
        · exact ite_eq_right h
        · by_cases hs : S j
          · exact (ite_eq_left hs).trans ((ite_eq_right (h true)).trans (ite_eq_right (h false)))
          · exact ite_eq_right hs
  -- the whole account
  have total : walkWeight w (W w) + (∑ i ∈ Finset.range (K + 1), A i + ∑ i ∈ Finset.range (K + 1), C i + ∑ i ∈ Finset.range (K + 1), T i w) + SS ≤ θ * walkWeight w Z := by
    have b1 := wc w hw
    have b2 := mul_le_mul_of_nonneg_left hq hθ0.le
    rw [longRungs_weight H lo hP] at b2
    rw [longRungs_weight H w hP] at b1
    rw [longRungs_weight H w hZ]
    have e1 : ∑ i ∈ Finset.range (K + 1), A i = θ * ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * rungsRung c lo i - ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * rungsRung c w i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by simp only [hA]; ring
    have e2 : ∑ i ∈ Finset.range (K + 1), C i = θ * ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * rungsRung c w i - θ * ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * hR i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by simp only [hC]; ring
    have e3 : SS = θ * ∑ j ∈ Finset.range K, ((longRungsUse c P (some false, j) : ℝ) * rungsSide c lo false j + (longRungsUse c P (some true, j) : ℝ) * rungsSide c lo true j) -
        ∑ j ∈ Finset.range K, ((longRungsUse c P (some false, j) : ℝ) * rungsSide c w false j + (longRungsUse c P (some true, j) : ℝ) * rungsSide c w true j) +
        (θ * ∑ j ∈ Finset.range K, ((longRungsUse c Z (some false, j) : ℝ) * rungsSide c w false j + (longRungsUse c Z (some true, j) : ℝ) * rungsSide c w true j) -
          θ * ∑ j ∈ Finset.range K, ((longRungsUse c Z (some false, j) : ℝ) * hs false j + (longRungsUse c Z (some true, j) : ℝ) * hs true j)) + ∑ j ∈ Finset.range K, Sv j := by
      rw [hSS, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [hAs, hCs]; ring
    rw [e1, e2, e3]
    linarith
  -- one rung of the fixed walk for every block
  have shared : ∀ v ∈ I, ∀ m ∈ Finset.Ico (min (ii v) (kk v)) (max (ii v) (kk v)), m < K ∧ (U v ≤ m ∧ m ≤ v) ∧ 2 * rungsBoth c lo m ≤ 3 * (As false m + As true m + (Cs false m + Cs true m) + Sv m) := fun v hv m hm => by
    rw [Finset.mem_Ico] at hm
    have a1 := p1 v hv
    have a2 := p2 v hv
    have a3 := (mI.1 hv).1
    have hmK : m < K := by omega
    obtain ⟨b1, b2⟩ := p6 v hv m hm.1 hm.2
    exact ⟨hmK, by omega, (term m hmK).2.2 fun f => ⟨fun h => b1 ⟨f, h⟩, fun h => b2 ⟨f, h⟩⟩⟩
  have hX : ∑ v ∈ I, ∑ m ∈ Finset.Ico (min (ii v) (kk v)) (max (ii v) (kk v)), rungsBoth c lo m ≤ 3 / 2 * SS := by
    have b1 := fanLadders_stretches (I := I) (F := fun v => Finset.Ico (min (ii v) (kk v)) (max (ii v) (kk v))) (N := K) (fun j hj => (term j hj).1) (fun v hv m hm => (shared v hv m hm).1)
      fun v hv v' hv' m m1 m2 => same v hv v' hv' m (shared v hv m m1).2.1.1 (shared v hv m m1).2.1.2 (shared v' hv' m m2).2.1.1 (shared v' hv' m m2).2.1.2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b1 (by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm => by linarith [(shared v hv m hm).2.2]
  have one : ∀ v ∈ I, 2 / 3 * rungsRung c lo (ii v) ≤ A (ii v) + C (kk v) + T (xx v) w + 3 * ∑ m ∈ Finset.Ico (min (ii v) (kk v)) (max (ii v) (kk v)), rungsBoth c lo m := fun v hv => by
    have a3 := (mI.1 hv).1
    have b1 := (A0 (ii v) (by have := p1 v hv; omega)).2 (p4 v hv)
    have b2 := (C0 (kk v) (by have := p2 v hv; omega)).2 (p5 v hv)
    have b3 := p7 v hv
    have b4 : hR (kk v) ≤ rungsRung c lo (ii v) + ∑ m ∈ Finset.Ico (min (ii v) (kk v)) (max (ii v) (kk v)), rungsBoth c lo m := by
      have : hR (kk v) ≤ rungsRung c lo (ι (kk v)) + ∑ m ∈ Finset.Ico (min (kk v) (ι (kk v))) (max (kk v) (ι (kk v))), rungsBoth c lo m := min_le_right _ _
      rwa [hι v hv, min_comm (kk v), max_comm (kk v)] at this
    have b5 : 0 ≤ ∑ m ∈ Finset.Ico (min (ii v) (kk v)) (max (ii v) (kk v)), rungsBoth c lo m := Finset.sum_nonneg fun m hm => (bpos m (shared v hv m hm).1).le
    have b6 := mul_le_mul_of_nonneg_right h1 (or (ii v) (by have := p1 v hv; omega)).1.le
    -- the price of the way between the two rungs, at upper prices
    have b7 : θ * ∑ m ∈ Finset.Ico (min (ii v) (kk v)) (max (ii v) (kk v)), rungsBoth c lo m ≤ 2 * ∑ m ∈ Finset.Ico (min (ii v) (kk v)) (max (ii v) (kk v)), rungsBoth c lo m := mul_le_mul_of_nonneg_right h2 b5
    linarith
  have hRs : ∑ v ∈ I, rungsRung c lo (ii v) ≤ 3 / 2 * (∑ i ∈ Finset.range (K + 1), A i + ∑ i ∈ Finset.range (K + 1), C i + ∑ i ∈ Finset.range (K + 1), T i w) + 27 / 4 * SS := by
    have c1 := fanLadders_pick (I := I) (p := ii) (N := K + 1) (fun i hi => (A0 i hi).1) (fun v hv => by have := p1 v hv; have := (mI.1 hv).1; omega) fun v hv v' hv' h =>
      same v hv v' hv' (ii v) (p1 v hv).1 (p1 v hv).2 (h ▸ (p1 v' hv').1) (h ▸ (p1 v' hv').2)
    have c2 := fanLadders_pick (I := I) (p := kk) (N := K + 1) (fun i hi => (C0 i hi).1) (fun v hv => by have := p2 v hv; have := (mI.1 hv).1; omega) fun v hv v' hv' h =>
      same v hv v' hv' (kk v) (p2 v hv).1 (p2 v hv).2 (h ▸ (p2 v' hv').1) (h ▸ (p2 v' hv').2)
    have c3 := fanLadders_pick (I := I) (p := xx) (f := fun i => T i w) (N := K + 1) (fun i _ => t0 i w) (fun v hv => by have := p3 v hv; have := (mI.1 hv).1; omega) fun v hv v' hv' h =>
      same v hv v' hv' (xx v) (p3 v hv).1 (p3 v hv).2 (h ▸ (p3 v' hv').1) (h ▸ (p3 v' hv').2)
    have c4 := Finset.sum_le_sum one
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at c4
    linarith
  -- every gap is paid by itself or by the block on one side of it
  have hnx : ∀ j, ∃ v, j < K → (j < v ∧ v ∈ I ∧ ∀ i, j < i → i < v → ¬ (QP i ∧ QZ i)) := fun j => by
    by_cases hj : j < K
    · obtain ⟨v, v1, v2, v3, v4⟩ := unevenSides_after (fun j => QP j ∧ QZ j) (K := K) (v := K) (Or.inl rfl) (K - (j + 1)) (j + 1) (by omega)
      exact ⟨v, fun _ => ⟨v1, mI.2 ⟨v2, v3⟩, fun i i1 => v4 i i1⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose nx nx' using hnx
  have rpos : ∀ v ∈ I, 0 ≤ rungsRung c lo (ii v) := fun v hv => (or (ii v) ((p1 v hv).2.trans (mI.1 hv).1)).1.le
  set J : Finset ℕ := (Finset.range K).filter fun j => QP j ∧ QZ j with hJ
  have mJ : ∀ {j}, j ∈ J ↔ j < K ∧ (QP j ∧ QZ j) := fun {j} => by rw [hJ, Finset.mem_filter, Finset.mem_range]
  have r1 : ∑ j ∈ J, rungsRung c lo (ii j) ≤ ∑ v ∈ I, rungsRung c lo (ii v) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => mI.2 ⟨(mJ.1 hj).1.le, Or.inr (mJ.1 hj).2⟩) fun v hv _ => rpos v hv
  have r2 : ∑ j ∈ J, rungsRung c lo (ii (nx j)) ≤ ∑ v ∈ I, rungsRung c lo (ii v) := by
    have lt : ∀ j ∈ J, ∀ j' ∈ J, j < j' → nx j < nx j' := fun j hj j' hj' h => by
      by_contra h'
      have a1 := nx' j (mJ.1 hj).1
      have a2 := nx' j' (mJ.1 hj').1
      exact a1.2.2 j' h (by omega) (mJ.1 hj').2
    rw [← Finset.sum_image (f := fun v => rungsRung c lo (ii v)) (g := nx) fun j hj j' hj' h => by
      rcases Nat.lt_trichotomy j j' with h' | h' | h'
      · have := lt j hj j' hj' h'; omega
      · exact h'
      · have := lt j' hj' j hj h'; omega]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => by obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv; exact (nx' j (mJ.1 hj).1).2.1) fun v hv _ => rpos v hv
  have gaps : ∑ j ∈ Finset.range K, unevenSidesMin c lo j ≤ 3 * SS + ρ * (∑ j ∈ J, rungsRung c lo (ii j) + ∑ j ∈ J, rungsRung c lo (ii (nx j))) := by
    rw [← Finset.sum_add_distrib, hJ, Finset.sum_filter, hSS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    obtain ⟨a1, a2, -⟩ := term j hj
    by_cases hQ : QP j ∧ QZ j
    · rw [ite_eq_left hQ]
      have b1 : j ∈ I := mI.2 ⟨hj.le, Or.inr hQ⟩
      obtain ⟨b2, b3, -⟩ := nx' j hj
      have c1 := mul_nonneg (by linarith : 0 ≤ ρ) (rpos j b1)
      have c2 := mul_nonneg (by linarith : 0 ≤ ρ) (rpos _ b3)
      by_cases hs : S j
      · have := a2 (Or.inl hs)
        linarith
      · rcases hr j hj hs with h | h
        · have := h (ii j) (p1 j b1).2
          linarith
        · have := h (ii (nx j)) ((disj j b1 _ b3 b2).trans_le (p1 _ b3).1) ((p1 _ b3).2.trans (mI.1 b3).1)
          linarith
    · rw [ite_eq_right hQ, mul_zero, add_zero]
      refine a2 (Or.inr ?_)
      obtain ⟨f, hf⟩ := longRungs_gap H hP hj
      obtain ⟨f', hf'⟩ := longRungs_gap H hZ hj
      by_contra hc
      push Not at hc
      exact hQ ⟨⟨f', by by_contra h; exact hf' (hc f' h)⟩, ⟨f, hc f hf⟩⟩
  have SS0 : 0 ≤ SS := Finset.sum_nonneg fun j hj => (term j (Finset.mem_range.1 hj)).1
  have SR0 : 0 ≤ ∑ i ∈ Finset.range (K + 1), A i + ∑ i ∈ Finset.range (K + 1), C i + ∑ i ∈ Finset.range (K + 1), T i w :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun i hi => (A0 i (Finset.mem_range.1 hi)).1) (Finset.sum_nonneg fun i hi => (C0 i (Finset.mem_range.1 hi)).1)) (Finset.sum_nonneg fun i _ => t0 i w)
  set SR := ∑ i ∈ Finset.range (K + 1), A i + ∑ i ∈ Finset.range (K + 1), C i + ∑ i ∈ Finset.range (K + 1), T i w with hSR
  have fin : ∑ j ∈ Finset.range K, unevenSidesMin c lo j ≤ 17 * ρ * (SR + SS) := by
    have d1 := mul_le_mul_of_nonneg_left (show ∑ j ∈ J, rungsRung c lo (ii j) + ∑ j ∈ J, rungsRung c lo (ii (nx j)) ≤ 3 * SR + 27 / 2 * SS by linarith) (by linarith : 0 ≤ ρ)
    have d2 := mul_le_mul_of_nonneg_right hρ SS0
    have d3 := mul_nonneg (by linarith : 0 ≤ ρ) SR0
    have d4 := mul_nonneg (by linarith : 0 ≤ ρ) SS0
    linarith
  have : 1 / (17 * ρ) * ∑ j ∈ Finset.range K, unevenSidesMin c lo j ≤ SR + SS := by
    rw [one_div, inv_mul_le_iff₀ (by linarith)]; exact fin
  linarith

end Runs

section NoPeak

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ ρ : ℝ} {g e : V}

/-- **Rungs without a peak**: no rung is longer than `ρ` times some rung on its left and also longer than `ρ` times some rung on its right.  Examples: all rungs within the factor `ρ`; rungs that grow, or shrink, from left to right; rungs that shrink and
then grow. -/
def FanLaddersFlat (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) (ρ : ℝ) : Prop :=
  ∀ k i l, k ≤ i → i ≤ l → l ≤ K → rungsRung c lo i ≤ ρ * rungsRung c lo k ∨ rungsRung c lo i ≤ ρ * rungsRung c lo l

omit [DecidableEq V] in
/-- Rungs within the factor `ρ` of each other. -/
theorem fanLadders_flat (h : ∀ i ≤ K, ∀ k ≤ K, rungsRung c lo i ≤ ρ * rungsRung c lo k) : FanLaddersFlat c lo K ρ := fun k i _ h1 h2 h3 => Or.inl (h i (h2.trans h3) k (h1.trans (h2.trans h3)))

/-- **The gain when the rungs have no peak**: `1/(408 ρ)` times the sum of the shorter side links.  Nothing is asked of the side links. -/
theorem fanLadders_flat_gain (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hρ : 1 ≤ ρ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hf : FanLaddersFlat c lo K ρ) {P : List V} (hP : ModesTour G B g e P)
    (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z →
      walkWeight w (W w) + 1 / (408 * ρ) * ∑ j ∈ Finset.range K, unevenSidesMin c lo j ≤ θ * walkWeight w Z := by
  have := fanLadders_runs (ρ := 24 * ρ) (S := fun j => 24 * rungsRung c lo j ≤ unevenSidesMin c lo j ∧ 24 * rungsRung c lo (j + 1) ≤ unevenSidesMin c lo j) H h1 h2 (by linarith) hlo
    (fun j hj hs i hi f => ?_) (fun j hj hs => ?_) hP hmin
  · rwa [show 17 * (24 * ρ) = 408 * ρ by ring] at this
  · have hiK : i ≤ K := by omega
    refine ⟨_, rungs_pair (H.rung f hiK), fun w hw => ?_⟩
    obtain ⟨r0, -, r2⟩ := (H.ok hlo hw).2 i hiK
    have := mul_le_mul_of_nonneg_right h2 r0.le
    rw [rungs_pair_weight, rungs_rung w f i]
    rcases hi with rfl | rfl
    · linarith [hs.1]
    · linarith [hs.2]
  · by_contra hc
    push Not at hc
    obtain ⟨⟨k, k1, k2⟩, l, l1, l2, l3⟩ := hc
    obtain ⟨i, i1, i2, i3⟩ : ∃ i, k ≤ i ∧ i ≤ l ∧ unevenSidesMin c lo j < 24 * rungsRung c lo i := by
      by_cases h : 24 * rungsRung c lo j ≤ unevenSidesMin c lo j
      · exact ⟨j + 1, by omega, by omega, not_le.1 fun h' => hs ⟨h, h'⟩⟩
      · exact ⟨j, k1, l1.le, not_le.1 h⟩
    rcases hf k i l i1 i2 l2 with h | h <;> linarith

/-- **A plan when the shorter side links are not light together** (at least `1/N` of the least lower weight), the rungs have no peak, and the short side changes from gap to gap in any way: ratio `θ - 1/(1632 ρ N)`. -/
theorem fanLadders_flat_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hρ : 1 ≤ ρ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hf : FanLaddersFlat c lo K ρ) {P : List V} (hP : ModesTour G B g e P)
    (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q) {N : ℝ} (hN : 1 ≤ N) (hA : walkWeight lo P ≤ N * ∑ j ∈ Finset.range K, unevenSidesMin c lo j) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / (1632 * ρ * N)) W := by
  obtain ⟨W, w1, w2, w3⟩ := fanLadders_flat_gain H h1 h2 hρ hlo hf hP hmin
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  set A := ∑ j ∈ Finset.range K, unevenSidesMin c lo j with hAdef
  have hρN : 1 ≤ ρ * N := one_le_mul_of_one_le_of_one_le hρ hN
  have A0 : 0 ≤ A := Finset.sum_nonneg fun j hj => le_min (hlo _ _ (H.side false (Finset.mem_range.1 hj))).le (hlo _ _ (H.side true (Finset.mem_range.1 hj))).le
  have z0 : 0 ≤ walkWeight w Z := fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ.chain
  have p0 : 0 ≤ walkWeight lo P := fanLadders_nonneg hlo hP.chain
  have a1 := w3 w hw Z hZ
  have a2 := w3 w hw P hP
  have a3 : walkWeight w P ≤ θ * walkWeight lo P := walkWeight_le_mul (fun u v h => (hw u v h).2) P hP.chain
  have g0 : 0 ≤ 1 / (408 * ρ) * A := mul_nonneg (by positivity) A0
  have key : 1 / (1632 * ρ * N) * walkWeight w Z ≤ θ * walkWeight w Z - walkWeight w (W w) := by
    rcases le_total (walkWeight w Z) (4 * walkWeight lo P) with h | h
    · have b1 : 1 / (1632 * ρ * N) * walkWeight w Z ≤ 1 / (1632 * ρ * N) * (4 * (N * A)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have b2 : 1 / (1632 * ρ * N) * (4 * (N * A)) = 1 / (408 * ρ) * A := by field_simp; ring
      linarith
    · have b1 : 1 / (1632 * ρ * N) ≤ 1 / 1632 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have b2 := mul_le_mul_of_nonneg_right b1 z0
      have b3 := mul_le_mul_of_nonneg_right h1 z0
      have b4 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ θ)
      have b5 : θ * (θ * walkWeight lo P) ≤ 4 * walkWeight lo P := by
        have c1 := mul_le_mul_of_nonneg_right h2 p0
        have c2 := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ θ)
        linarith
      linarith
  linarith

/-- **Ladders with one short side, by any factor in every gap, and rungs without a peak.**  In every gap the link on the side `false` is at most as long as the other one; the quotient may be `1` in one gap and arbitrarily large in the next one. -/
def FanLaddersMixed (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (ρ : ℝ) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V), RungsLadder G B K c ∧ (∀ j < K, rungsSide c lo false j ≤ rungsSide c lo true j) ∧ FanLaddersFlat c lo K ρ

/-- **A plan with ratio `θ - 1/(10³¹ ρ)`** on these ladders, for `5/3 ≤ θ ≤ 2`, between any two nodes. -/
theorem FanLaddersMixed.plan [Fintype V] (h : FanLaddersMixed G B lo ρ) (hg : g ∈ B) (he : e ∈ B) (hρ : 1 ≤ ρ) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / (10 ^ 31 * ρ)) W := by
  classical
  obtain ⟨K, c, H, hs, hf⟩ := h
  have weak : ∀ {γ : ℝ} {W}, 1 / (10 ^ 31 * ρ) ≤ γ → ModesPlan G (ChordsOk G B lo θ) B g e (θ - γ) W → ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / (10 ^ 31 * ρ)) W := fun hγ hW =>
    ⟨hW.online, hW.tour, fun w hw Z hZ => (hW.cost w hw Z hZ).trans (mul_le_mul_of_nonneg_right (by linarith) (fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ.chain))⟩
  have emin : ∑ j ∈ Finset.range K, unevenSidesMin c lo j = ∑ j ∈ Finset.range K, rungsSide c lo false j := Finset.sum_congr rfl fun j hj => min_eq_left (hs j (Finset.mem_range.1 hj))
  by_cases hA : ∀ Q, ModesTour G B g e Q → 10000000000000 * ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ walkWeight lo Q
  · obtain ⟨W, hW⟩ := FanLaddersAny.plan (θ := θ) (g := g) (e := e) ⟨K, c, Finset.range K, H, subset_rfl, fun j hj h => absurd (Finset.mem_range.2 hj) h, hA⟩ hg he h1 h2 hlo
    exact ⟨W, weak (one_div_le_one_div_of_le (by norm_num) (by linarith)) hW⟩
  · push Not at hA
    obtain ⟨Q, hQ, hA⟩ := hA
    obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨Q, hQ⟩ hlo
    obtain ⟨W, hW⟩ := fanLadders_flat_plan H h1 h2 hρ hlo hf hP hmin (N := 10000000000000) (by norm_num) (by rw [emin]; exact (hmin Q hQ).trans hA.le)
    exact ⟨W, weak (one_div_le_one_div_of_le (by linarith) (by linarith)) hW⟩

end NoPeak

/-! ## One rule for all instances -/

section Rule

open Classical in
/-- **The rule** for the gain `γ`: follow a plan with ratio `ϑ - γ` if there is one, otherwise `oppositeRule`. -/
noncomputable def fanLaddersRule (γ : ℝ) : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K (K.vartheta - γ) W then modesFollow K (Classical.choose h) v else oppositeRule.next K v

variable {I : Instance} {γ : ℝ}

/-- Where a plan exists the rule has its ratio. -/
theorem fanLaddersRule_plan (hγ : γ < 1) (hex : ∃ W, ModesGlobal I.known (I.known.vartheta - γ) W) : Solves (fanLaddersRule γ) I ∧ ratio (fanLaddersRule γ) I ≤ I.known.vartheta - γ := by
  have hW := Classical.choose_spec hex
  obtain ⟨h1, h2⟩ := modes_follow (A := fanLaddersRule γ) hW.online (hW.tour I.w) fun v => by
    simp only [fanLaddersRule]; exact dite_eq_left hex
  exact ⟨h1, lowTheta_ratio_of_tours (by linarith [chords_one_le I.known]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **On every instance** the rule explores the graph and has ratio at most `ϑ`. -/
theorem fanLaddersRule_solves (h0 : 0 ≤ γ) (hγ : γ < 1) (I : Instance) : Solves (fanLaddersRule γ) I ∧ ratio (fanLaddersRule γ) I ≤ I.known.vartheta := by
  by_cases h : ∃ W, ModesGlobal I.known (I.known.vartheta - γ) W
  · obtain ⟨h1, h2⟩ := fanLaddersRule_plan hγ h
    exact ⟨h1, by linarith⟩
  · have hr : run (fanLaddersRule γ) I = run oppositeRule I := lowTheta_run_eq fun v => by
      simp only [fanLaddersRule]; exact dite_eq_right h
    exact ⟨(lowTheta_same hr).1.2 (oppositeRule_solves I).1, by rw [(lowTheta_same hr).2]; exact (oppositeRule_solves I).2⟩

/-- **The ratio on ladders with one short side**: at most `min(ϑ, 2) - 10⁻⁹` for `5/3 ≤ ϑ ≤ 2`, whatever the number of columns, the rungs, the factor between the side links of a gap (from `10⁹` on), the lengths of different
gaps, and the place of `t`; `s` lies on the short side or has a light way to it.  Gaps with other factors may be mixed in if their links on the short side are light together. -/
theorem fanLadders_ratio (h : FanLadders I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 1000000000)) I ≤ min I.known.vartheta 2 - 1 / 1000000000 := by
  rw [min_eq_left h2]
  obtain ⟨W, hW⟩ := h.plan (Finset.mem_univ I.known.t) h1 h2 fun a b hab => I.known.lo_pos _ hab.1
  exact (fanLaddersRule_plan (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩).2

/-- **One rule and one gain for both kinds of ladders**: the side links of every gap within the factor `10⁹` (`ShortSides`, #7574, any `s` and `t`), or one side shorter by at least that factor in every gap up to light ones (`s` on it or with a light way to it).  The gain
is a number: it depends neither on the factor nor on the number of columns.  Ladders in which gaps of the first kind are mixed in and are not light are not covered. -/
theorem fanLadders_either (h : RowsEstimatesShortSides.ShortSides I.known.G Finset.univ I.known.lo 1000000000 ∨ FanLadders I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta)
    (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / (2700000 * (1 + 1000000000) ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (2700000 * (1 + 1000000000) ^ 2) := by
  rw [min_eq_left h2]
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  have hOk : ∀ w, (∀ e ∈ I.known.G.edgeSet, I.known.lo e ≤ w e ∧ w e ≤ I.known.hi e) → ChordsOk I.known.G Finset.univ I.known.lo I.known.vartheta w :=
    fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩
  refine (fanLaddersRule_plan (by norm_num) ?_).2
  rcases h with h | h
  · obtain ⟨W, hW⟩ := h.plan (Finset.mem_univ I.known.s) (Finset.mem_univ I.known.t) (by linarith) (by norm_num) hlo
    exact ⟨W, opposite_global (by linarith [RowsEstimatesShortSides.shortSides_gain_num (ρ := 1000000000) (by norm_num) h1 h2]) hW hOk⟩
  · obtain ⟨W, hW⟩ := h.plan (Finset.mem_univ I.known.t) h1 h2 hlo
    have hnum : (1 : ℝ) / (2700000 * (1 + 1000000000) ^ 2) ≤ 1 / 1000000000 := by norm_num
    exact ⟨W, opposite_global (by linarith) hW hOk⟩

/-- **The ratio on ladders with one short side, `s` and `t` anywhere**: at most `min(ϑ, 2) - 10⁻³¹` for `5/3 ≤ ϑ ≤ 2`, whatever the number of columns, the rungs, the factor between the side links of a gap (from `10¹³` on) and the
lengths of different gaps.  Gaps with other factors may be mixed in if their links on the short side are light together. -/
theorem fanLadders_any_ratio (h : FanLaddersAny I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ 31)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 31 := by
  rw [min_eq_left h2]
  obtain ⟨W, hW⟩ := h.plan (Finset.mem_univ I.known.s) (Finset.mem_univ I.known.t) h1 h2 fun a b hab => I.known.lo_pos _ hab.1
  exact (fanLaddersRule_plan (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩).2

/-- **One rule and one gain for both kinds of ladders, `s` and `t` anywhere**: the side links of every gap within the factor `10¹³` (#7574), or one side shorter by at least that factor in every gap up to light ones.  Ladders in which gaps of
the first kind are mixed in and are not light are not covered. -/
theorem fanLadders_any_either (h : RowsEstimatesShortSides.ShortSides I.known.G Finset.univ I.known.lo 10000000000000 ∨ FanLaddersAny I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta)
    (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / (2700000 * (1 + 10000000000000) ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (2700000 * (1 + 10000000000000) ^ 2) := by
  rw [min_eq_left h2]
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  have hOk : ∀ w, (∀ e ∈ I.known.G.edgeSet, I.known.lo e ≤ w e ∧ w e ≤ I.known.hi e) → ChordsOk I.known.G Finset.univ I.known.lo I.known.vartheta w :=
    fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩
  refine (fanLaddersRule_plan (by norm_num) ?_).2
  rcases h with h | h
  · obtain ⟨W, hW⟩ := h.plan (Finset.mem_univ I.known.s) (Finset.mem_univ I.known.t) (by linarith) (by norm_num) hlo
    exact ⟨W, opposite_global (by linarith [RowsEstimatesShortSides.shortSides_gain_num (ρ := 10000000000000) (by norm_num) h1 h2]) hW hOk⟩
  · obtain ⟨W, hW⟩ := h.plan (Finset.mem_univ I.known.s) (Finset.mem_univ I.known.t) h1 h2 hlo
    have hnum : (1 : ℝ) / (2700000 * (1 + 10000000000000) ^ 2) ≤ 1 / 10 ^ 31 := by norm_num
    exact ⟨W, opposite_global (by linarith) hW hOk⟩

/-- **The ratio on ladders with one short side and rungs without a peak, `s` and `t` anywhere**: at most `min(ϑ, 2) - 1/(10³¹ ρ)` for `5/3 ≤ ϑ ≤ 2`, whatever the number of columns and the quotients of the side links; gaps with side links of about the
same length and gaps with very uneven ones may be mixed in any order and with any weights.  The gain depends on the rungs through `ρ`, not on the side links. -/
theorem fanLadders_mixed_ratio {ρ : ℝ} (h : FanLaddersMixed I.known.G Finset.univ I.known.lo ρ) (hρ : 1 ≤ ρ) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 31 * ρ))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 31 * ρ) := by
  rw [min_eq_left h2]
  obtain ⟨W, hW⟩ := h.plan (Finset.mem_univ I.known.s) (Finset.mem_univ I.known.t) hρ h1 h2 fun a b hab => I.known.lo_pos _ hab.1
  exact (fanLaddersRule_plan ((div_lt_one (by linarith)).2 (by linarith)) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩).2

end Rule

/-! ## Example: a fan with short links of any small length -/

section Example

variable {K : ℕ}

/-- The links of the short side. -/
def fanLaddersShort (K : ℕ) (E : Sym2 (Fin (2 * (K + 1)))) : Prop := ∃ j < K, E = s(rungsNode K false j, rungsNode K false (j + 1))

/-- **Short links `1/M`, all other links `1`**, factor `θ`, `s` at the left end of the short side and `t` at the right end of either side: `ϑ = θ`, and the instance is in the class for every `M ≥ 10⁹`. -/
theorem fanLadders_example (hK : 1 ≤ K) (b : Bool) {θ M : ℝ} (hθ : 1 ≤ θ) (hM : 1000000000 ≤ M) (hv : 0 < 1 / M) :
    (oppositeKnown K hK b (fanLaddersShort K) θ (1 / M) hθ hv).vartheta = θ ∧
      FanLadders (oppositeKnown K hK b (fanLaddersShort K) θ (1 / M) hθ hv).G Finset.univ (oppositeKnown K hK b (fanLaddersShort K) θ (1 / M) hθ hv).lo (oppositeKnown K hK b (fanLaddersShort K) θ (1 / M) hθ hv).s
        (oppositeKnown K hK b (fanLaddersShort K) θ (1 / M) hθ hv).t := by
  classical
  refine ⟨oppositeKnown_vartheta hK b _ hθ _, fanLadders_steep (rungsGraph_ladder K) (fun a b hab => Known.lo_pos _ _ hab.1) (fun j hj => ?_) (Nat.zero_le _)⟩
  have e1 : fanLaddersShort K s(rungsNode K false j, rungsNode K false (j + 1)) := ⟨j, hj, rfl⟩
  have e2 : ¬ fanLaddersShort K s(rungsNode K true j, rungsNode K true (j + 1)) := by
    rintro ⟨i, hi, h⟩
    rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact absurd (rungsNode_inj hj.le hi.le h3).1 (by simp)
    · exact absurd (rungsNode_inj hj.le hi h3).1 (by simp)
  simp only [oppositeKnown, rungsSide, ite_eq_left e1, ite_eq_right e2]
  rw [mul_one_div, div_le_one (by linarith)]
  exact hM

/-- **The ratio on it** is at most `min(θ, 2) - 10⁻⁹` for `5/3 ≤ θ ≤ 2`, for every number of columns, every `M ≥ 10⁹` and all true weights. -/
theorem fanLadders_example_ratio (hK : 1 ≤ K) (b : Bool) {θ M : ℝ} (hθ : 1 ≤ θ) (hM : 1000000000 ≤ M) (hv : 0 < 1 / M) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (I : Instance)
    (hI : I.known = oppositeKnown K hK b (fanLaddersShort K) θ (1 / M) hθ hv) : ratio (fanLaddersRule (1 / 1000000000)) I ≤ min θ 2 - 1 / 1000000000 := by
  obtain ⟨k1, k2⟩ := fanLadders_example hK b hθ hM hv
  rw [← hI] at k1 k2
  have := fanLadders_ratio k2 (by rw [k1]; exact h1) (by rw [k1]; exact h2)
  rwa [k1] at this

/-- The links of the short side in every second gap. -/
def fanLaddersSecond (K : ℕ) (E : Sym2 (Fin (2 * (K + 1)))) : Prop := ∃ j < K, j % 2 = 0 ∧ E = s(rungsNode K false j, rungsNode K false (j + 1))

/-- **Very uneven and even gaps in turn**: short links `v ≤ 1` in every second gap, all other links `1`.  For small `v` the quotient of the side links is `1/v` in one gap and `1` in the next one.  It lies in the class `FanLaddersMixed` with `ρ = 1`. -/
theorem fanLadders_mixed_example (hK : 1 ≤ K) (b : Bool) {θ v : ℝ} (hθ : 1 ≤ θ) (hv : 0 < v) (hv1 : v ≤ 1) :
    FanLaddersMixed (oppositeKnown K hK b (fanLaddersSecond K) θ v hθ hv).G Finset.univ (oppositeKnown K hK b (fanLaddersSecond K) θ v hθ hv).lo 1 := by
  classical
  refine ⟨K, rungsNode K, rungsGraph_ladder K, fun j hj => ?_, fanLadders_flat fun i hi k hk => ?_⟩
  · have e2 : ¬ fanLaddersSecond K s(rungsNode K true j, rungsNode K true (j + 1)) := by
      rintro ⟨i, hi, -, h⟩
      rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact absurd (rungsNode_inj hj.le hi.le h3).1 (by simp)
      · exact absurd (rungsNode_inj hj.le hi h3).1 (by simp)
    simp only [oppositeKnown, rungsSide, ite_eq_right e2]
    split_ifs <;> linarith
  · have e : ∀ i ≤ K, ¬ fanLaddersSecond K s(rungsNode K false i, rungsNode K true i) := by
      rintro i hi ⟨j, hj, -, h⟩
      rcases Sym2.eq_iff.1 h with ⟨-, h3⟩ | ⟨-, h3⟩
      · exact absurd (rungsNode_inj hi hj h3).1 (by simp)
      · exact absurd (rungsNode_inj hi hj.le h3).1 (by simp)
    simp only [oppositeKnown, rungsRung, ite_eq_right (e i hi), ite_eq_right (e k hk)]
    norm_num

/-- **The ratio on it** is at most `min(θ, 2) - 10⁻³¹` for `5/3 ≤ θ ≤ 2`, for every `K ≥ 1`, every `v ∈ (0, 1]` and all true weights. -/
theorem fanLadders_mixed_example_ratio (hK : 1 ≤ K) (b : Bool) {θ v : ℝ} (hθ : 1 ≤ θ) (hv : 0 < v) (hv1 : v ≤ 1) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (I : Instance)
    (hI : I.known = oppositeKnown K hK b (fanLaddersSecond K) θ v hθ hv) : ratio (fanLaddersRule (1 / (10 ^ 31 * 1))) I ≤ min θ 2 - 1 / (10 ^ 31 * 1) := by
  have k1 := oppositeKnown_vartheta hK b (fanLaddersSecond K) hθ hv
  have k2 := fanLadders_mixed_example hK b hθ hv hv1
  rw [← hI] at k1 k2
  have := fanLadders_mixed_ratio k2 le_rfl (by rw [k1]; exact h1) (by rw [k1]; exact h2)
  rwa [k1] at this

end Example

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
