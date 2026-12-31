module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorInner
public import MobilityMatters.Survey.OnlineExploration.Shared.DupDoorcutsSeq

@[expose] public section

/-!
# Online exploration, variant `estimates`: nested rows with full cuts and cuts with three links, any depth, growth at least `2 (1 + 10^-10)`, at `ϑ = 2`

Hub task #7705 (continues #7693, `EstimatesDoorInner`, item 1 of its LEFT list), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**The task is solved in part**: full cuts may stand anywhere, in any number; cuts with three links are allowed in a run that also has a full cut, and one alone in a run of pairs.  Runs without a full cut and with two or more cuts with three links are not covered.

`o` is the lower end of the cuts of a row.  A *pair* has two links that join the ports of two neighbouring parts one to one, a *full cut* all four, a *cut with three links* all but one.  A *run* is the part of a row between two neighbouring single links.

## Results

1. **A row is a part again** (`doorCuts_row`, `doorCuts_layout`), with the invariant `DoorInnerCosts` of `EstimatesDoorInner`.  The row has a single link at both ends and at most `10^9` cuts.  Between the ends stand single links, pairs and full cuts in any order; for cuts with three links see `DoorCutsOrder`.
2. **So for nested rows of any depth** (`doorCuts_nest`, `doorCuts_plan`), for growth at least `2 (1 + 10^-10)` from level to level.
3. **Instances** (`doorCuts_tree`, `doorCuts_levels`): each such tree is an instance with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights.  This is the constant of `EstimatesDoorInner`, and it does not depend on the depth.
4. **They exist at every depth** (`doorCuts_exists`) for any allowed cuts, for example with full inner cuts only (`doorCuts_pattern`) or with one cut with three links in each row (`doorCuts_pattern_three`).  The order contains that of `EstimatesDoorInner` (`doorCuts_order_inner`), and a row with a short run of pairs and a run with a full cut is in neither `DoorInnerOrder` nor `DoorNoFullOrder` (`doorCuts_new_mixed`).
5. **No family of these instances proves row E2 at `ϑ = 2`** (`doorCuts_no_family`).

## Why it works

*Savings on two sides* (`doorCutsCap`).  Offline may serve a part by two closed tours, and the cuts beside it pay for this.  In `EstimatesDoorInner` one number per cut was enough, because a pair is used in the same way on both sides.  Two passages over a full cut can start at one port and end at both ports of the next part.  So each cut has one number for each side.
Then two passages save at most `2 o` and three or more at most `4 o`, as for a pair, and `doorInner_charge` can still be used at each part (`doorCuts_loss_sum`).

*The robot takes the least link at its port* (`doorCutsLow`).  Over a full cut it may do so because it can walk through or go round the next part from either port.  With this choice a full cut costs no more than a pair, on a walk and on a round trip (`doorCuts_walk_low`, `doorCuts_round_low`).
After a part it knows all links of the cut behind it (`doorCuts_seq`), so on a round trip it can choose the way out and the way back together (`doorCuts_round_step_two`).

*One cut without a choice* (`e = 1`).  A single link fixes the port at the end of a run.  So there is one cut in the run at which the robot must reach a given port.  This costs up to `o` more than a pair in each comparison but walk against walk.  The number of these cuts is less than the number of single links (`doorCuts_walk`, `doorCuts_round`), and the single links pay for them.

*A cut with three links.*  From the port with one link to the other port with one link there is no direct link.  If a full cut stands in the run, the robot can avoid this.  If not, it passes all three links, and this counts `2 o` in the choice of the best sides (`doorCutsPen`).  One such cut in a run loses at most `o` on a walk against a walk, which the single link pays.  With two such cuts in a run this account fails.

All bounds are proved; no computation, search or simulation was used for this file.

## Status

"Links" is `DoorCutsLinks` (the links of the kinds `κ i` are there, all weights in `[o, 2 (1 + 10^-10) o]`), "thin" is `DoorCutsThin` (no other links, and two ports beside each cut that is no single link), "runs" is `DoorCutsRuns` (single links at both ends, and the condition on cuts with three links), "sides" is `DoorCutsSides`, "costs" is `DoorInnerCosts`, "good" is `DoorInnerGood`, "run" is `ClosedRun` with one lower end `o`, "weights" is `DoorCutsNum` (in `[o, 2 (1 + 10^-10) o]`), "growth" is `2 (1 + 10^-10) ≤ o 0` and `2 (1 + 10^-10) o n ≤ o (n + 1)`.

| Source | Lean | Status |
|---|---|---|
| (none) kinds of cuts, and from the other end | `doorCuts_mask_rev`, `doorCuts_solo_rev`, `doorCuts_tri_rev`, `doorCuts_rev_eq`, `doorCuts_not_solo`, `doorCuts_kinds`, `doorCuts_three_of` | PROVED (hypotheses: none; for `doorCuts_not_solo` the kind; for the last a full cut or three links, and a port without some link) |
| (none) **passages of an open cut against its savings** | `doorCuts_cap_le`, `doorCuts_over_ge`, `doorCuts_some`, `doorCuts_odd`, `doorCuts_odd_bad`, `doorCuts_even` | PROVED (hypotheses: weights, `o > 0`, passages on links only, the parity, some passage; for `doorCuts_odd_bad` three links and odd numbers at both bad ports; for the first only `o > 0`) |
| (none) one open cut, offline against the robot | `doorCuts_cut_odd`, `doorCuts_cut_even` | PROVED (hypotheses: as above, `DoorCutsWalkOk` and `DoorCutsRoundOk` for the prices; for the second the cut has a link) |
| (none) prices of a walk | `doorCuts_walk_free`, `doorCuts_walk_low`, `doorCuts_walk_hub`, `doorCuts_walk_forced`, `doorCuts_walk_given`, `doorCuts_walk_bad` | PROVED (hypotheses: weights, `o > 0`; for the first four the cut is not lone; for `doorCuts_walk_low` no single link; for `doorCuts_walk_given` the link is there) |
| (none) prices of a round trip | `DoorCutsRoundOk.max`, `DoorCutsRoundOk.le`, `doorCuts_low_le`, `doorCuts_low_get`, `doorCuts_low_num`, `doorCuts_round_low`, `doorCuts_round_row`, `doorCuts_round_col`, `doorCuts_cross_key`, `doorCuts_cross_get`, `doorCuts_round_cross`, `doorCuts_pay_ok` | PROVED (hypotheses: weights, `o > 0`, no single link; for row and column both links are there; for low and pay `e ≥ 0`, and `e ≥ 1` at a lone cut) |
| (none) **a second plan that knows all weights at the nodes of the first one** | `doorCuts_seq` | PROVED (hypotheses: the two plans) |
| (none) one step of a plan | `doorCuts_rest_step`, `doorCuts_branch`, `doorCuts_known`, `doorCuts_go`, `doorCuts_after`, `doorCuts_walk_step`, `doorCuts_walk_step_bad`, `doorCuts_detour`, `doorCuts_round_step_low`, `doorCuts_round_step_at`, `doorCuts_round_step_two` | PROVED (hypotheses: links, costs of all parts, the row in `B`, plans for the rest of the row; for `doorCuts_round_step_low` also `o > 0`) |
| (none) runs and lone cuts | `doorCuts_solos_step`, `doorCuts_extend`, `DoorCutsAft.step`, `DoorCutsLone.not_aft`, `doorCuts_pen_of` | PROVED (hypotheses: the cut is in the row; the kind of the cut) |
| (none) **plans through a row, fewer cuts without a choice than single links** | `doorCuts_walk`, `doorCuts_round`, `doorCuts_plans` | PROVED (hypotheses: links, runs, costs of all parts, `o > 0`, `N > 0`, sides, one node as port at the end; for the last at both ends) |
| (none) the row from the other end | `DoorCutsWalkOk.rev`, `DoorCutsRoundOk.rev`, `DoorCutsLinks.rev`, `DoorCutsSides.rev`, `DoorCutsRuns.rev`, `DoorCutsLone.back`, `DoorCutsLone.fore`, `doorCuts_same_back`, `doorCuts_same_fore`, `doorCuts_back_back`, `doorCuts_solos_rev`, `doorCuts_pen_rev`, `doorCuts_rest_rev` | PROVED (hypotheses: the same for the row) |
| (none) the condition `DoorCutsThin` at one cut (#7994) | `DoorCutsThinAt`, `DoorCutsThin.cut` | definition; PROVED (hypotheses: `DoorCutsThin`, the cut is in the row) |
| (none) passages of one cut, without a condition on the others (#7994) | `doorCuts_open_at`, `doorCuts_solo_at`, `doorCuts_save_open_at`, `doorCuts_save_solo_at` | PROVED (hypotheses: run, `DoorCutsThinAt`, the cut is in the row, the kind of the cut) |
| (none) passages of the cuts of a row | `doorCuts_sum_ports`, `doorCuts_open`, `doorCuts_solo`, `doorCuts_save_open`, `doorCuts_save_solo` | PROVED (hypotheses: run, thin, the kind of the cut; for the first a sum with two places that count) |
| (none) **who pays for two closed tours in a part** | `doorCuts_loss_sum` | PROVED (hypotheses: run, `o > 0`, inner parts have two ports) |
| (none) the parts against offline, for any names of the sides that follow the parities (#7994) | `doorCuts_parts_of` | PROVED (hypotheses: run, costs, inner parts have two ports, `Q = 0` at both ends, weights in the intervals, at every port that is not the only one of its part the sides are the parities of the passages) |
| (none) the parts and the cuts against offline | `doorCuts_parts`, `doorCuts_one_odd`, `doorCuts_one_even` | PROVED (hypotheses: run, thin; for the parts costs, inner parts have two ports, `Q = 0` at both ends, weights in the intervals; for the cuts `o > 0`, weights, allowed prices, the parity) |
| (none) best sides; counts | `doorCuts_best`, `doorCuts_aim_congr`, `doorCuts_pen_congr`, `doorCuts_count`, `doorCuts_solos_two` | PROVED (hypotheses: the value looks at the parts `0, …, N` only; equal sides there; none; runs and `2 ≤ N`) |
| (none) **a row of parts is a part** | `doorCuts_row` | PROVED (hypotheses: `MissFrame` with one lower end `o`, links, thin, runs, costs of all parts, `2 ≤ N ≤ 10^9` cuts, inner parts have two ports, `Q = 0` at both ends, `2 (1 + 10^-10) o ≤ H'`) |
| (none) **the same for the layout of `EstimatesDoorPairs`** | `doorCuts_named_three`, `doorCuts_layout` | PROVED (hypotheses: a cut with three links; `DoorPairsLayout DoorCutsOrder`, `2 ≤ N`, `2 (1 + 10^-10) o ≤ H'`, good parts) |
| (none) **nested rows of any depth; the plan** | `doorCuts_nest`, `doorCuts_plan` | PROVED (hypothesis: `DoorShortNest DoorCutsOrder`, which contains the growth) |
| (none) **instances with `ϑ = 2`, ratio `≤ 2 - 1/(1.5 · 10^11)`, any depth** | `doorCuts_tree_plan`, `doorCuts_tree` | PROVED (hypothesis: `DoorShortTree DoorCutsOrder o X`; for the first a copy on `Fin m`) |
| (none) levels | `doorCuts_levels_tree`, `doorCuts_levels` | PROVED (hypotheses: growth, `DoorPairsLevels DoorCutsOrder o n X`) |
| (none) which rows are allowed, and a new one | `doorCuts_order_inner`, `doorCuts_between`, `doorCuts_pattern`, `doorCuts_pattern_three`, `doorCuts_new_mixed` | PROVED (hypotheses: `DoorInnerOrder`; `1 ≤ M`; also `M + 1 ≤ 10^9` and no cuts with three links; `0 < c < M` and `M + 1 ≤ 10^9`; none) |
| (none) **boxes of all levels with such cuts** | `doorCuts_exists` | PROVED (hypotheses: growth, `1 ≤ ℓ n`, allowed cuts `κ n`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorCuts_no_family` | PROVED (hypothesis: every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) runs without a full cut and with two or more cuts with three links | none | NOT STATED |
| (none) the same for rows with more than `10^9` cuts, or for growth in `[9/5, 2 (1 + 10^-10))` | none | NOT STATED |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Runs without a full cut and with two or more cuts with three links.**  At each of them offline can pass all three links and save `4 o`, and the account here allows this loss once in a run.  Such rows are neither solved nor refuted.
* Rows with more than `10^9` cuts: each cut loses up to `5 · 10^-10 o`, and the single links at the ends pay for it.
* Rows whose first cut is not `into` or whose last cut is not `out`, but for the single link between two nodes; and inner `into` and `out` cuts.
* Trees that mix these rows with rows of the older orders (`DoorPairsOrder`, `DoorNoFullOrder`) that are not in `DoorCutsOrder`.
* Growth in `[9/5, 2 (1 + 10^-10))` from one level to the next.
* Intervals of a cut outside `[o, 2 (1 + 10^-10) o]`, cuts of different weights in one row, and links other than those between the ports of neighbouring parts.
* `ϑ` other than `2`.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorCuts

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
open MobilityMatters.Survey.OnlineExploration.EstimatesMissingLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesThreeRow
open MobilityMatters.Survey.OnlineExploration.EstimatesClosedTours
open MobilityMatters.Survey.OnlineExploration.EstimatesPortPlans
open MobilityMatters.Survey.OnlineExploration.EstimatesFullCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesRowLengths
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSided
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedNest
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedMix
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorRuns
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorWalks
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorAny
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorPairs
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorAlone
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorBoth
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorNoFull
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorShort
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorInner

/-! ## One open cut, in numbers -/

section Numbers

/-- The links of a cut between two parts with ports `false` and `true`: a single link from `a` to `b`, a pair (like to like), all links but that from `u` to `v`, or all links. -/
inductive DoorCutsKind
  | one (a b : Bool) | pair | three (u v : Bool) | full

/-- The links that a cut has. -/
def DoorCutsKind.mask : DoorCutsKind → Bool → Bool → Bool
  | .one a b, x, y => x == a && y == b
  | .pair, x, y => x == y
  | .three u v, x, y => !(x == u && y == v)
  | .full, _, _ => true

/-- The same cut read from the other end. -/
def DoorCutsKind.rev : DoorCutsKind → DoorCutsKind
  | .one a b => .one b a
  | .pair => .pair
  | .three u v => .three v u
  | .full => .full

/-- A single link. -/
def DoorCutsKind.Solo (κ : DoorCutsKind) : Prop := ∃ a b, κ = .one a b

/-- All links but one. -/
def DoorCutsKind.Tri (κ : DoorCutsKind) : Prop := ∃ u v, κ = .three u v

theorem doorCuts_mask_rev (κ : DoorCutsKind) (a b : Bool) : κ.rev.mask a b = κ.mask b a := by
  cases κ <;> simp only [DoorCutsKind.mask, DoorCutsKind.rev]
  · exact Bool.and_comm _ _
  · cases a <;> cases b <;> rfl
  · rw [Bool.and_comm]

theorem doorCuts_solo_rev {κ : DoorCutsKind} : κ.rev.Solo ↔ κ.Solo := by
  cases κ <;> simp [DoorCutsKind.Solo, DoorCutsKind.rev]

theorem doorCuts_tri_rev {κ : DoorCutsKind} : κ.rev.Tri ↔ κ.Tri := by
  cases κ <;> simp [DoorCutsKind.Tri, DoorCutsKind.rev]

variable {κ : DoorCutsKind} {L : Prop} {x : Bool → Bool → ℝ} {n : Bool → Bool → ℕ} {o e π c d : ℝ}

/-- The weights of the links of a cut are in `[o, 2 (1 + 10^-10) o]`. -/
def DoorCutsNum (κ : DoorCutsKind) (o : ℝ) (x : Bool → Bool → ℝ) : Prop := ∀ a b, κ.mask a b = true → o ≤ x a b ∧ x a b ≤ 2 * fullCutsBand * o

/-- **What the robot may pay at an open cut on a walk** (`c`).  `e` is `1` at the one cut of a run where it has no choice of the port, `π` is `2 o` if it has to pass a three-link cut three times.
`L` says that the cut is the only one with three links in a run without full cuts. -/
structure DoorCutsWalkOk (κ : DoorCutsKind) (L : Prop) (o e π c : ℝ) (x : Bool → Bool → ℝ) : Prop where
  link : ∀ a b, κ.mask a b = true → c ≤ 2 * x a b + π + e * o + 4 / 10000000000 * o
  both : ∀ s, κ.mask false s = true → κ.mask true (!s) = true → c + 3 * o ≤ 2 * (x false s + x true !s) + π + e * o + 4 / 10000000000 * o
  lone : L → ∀ u v, κ = .three u v → c + 2 * o ≤ 2 * (x u (!v) + x (!u) v + x (!u) !v) - 4 * o + π + e * o + 4 / 10000000000 * o

/-- **What the robot may pay at an open cut on a round trip.** -/
structure DoorCutsRoundOk (κ : DoorCutsKind) (L : Prop) (o e c : ℝ) (x : Bool → Bool → ℝ) : Prop where
  link : ∀ a b, κ.mask a b = true → c ≤ 2 * x a b + o + e * o + 4 / 10000000000 * o
  both : ∀ s, κ.mask false s = true → κ.mask true (!s) = true → c + 2 * o ≤ 2 * (x false s + x true !s) + e * o + 4 / 10000000000 * o
  lone : L → ∀ u v, κ = .three u v → c + 2 * o ≤ 2 * (x u (!v) + x (!u) v + x (!u) !v) - 4 * o + o + e * o + 4 / 10000000000 * o

theorem DoorCutsRoundOk.max (h : DoorCutsRoundOk κ L o e c x) (h' : DoorCutsRoundOk κ L o e d x) : DoorCutsRoundOk κ L o e (max c d) x := by
  rcases max_choice c d with e | e <;> rw [e] <;> assumption

/-- What two closed tours in the parts beside a cut may save there: one number for each side. -/
noncomputable def doorCutsCap (o : ℝ) (n : Bool → Bool → ℕ) : ℝ :=
  doorInnerCap o (n false false + n false true) (n true false + n true true) + doorInnerCap o (n false false + n true false) (n false true + n true true)

/-- The weight of all passages of a cut. -/
noncomputable def doorCutsOver (n : Bool → Bool → ℕ) (x : Bool → Bool → ℝ) : ℝ := n false false * x false false + n false true * x false true + n true false * x true false + n true true * x true true

/-- The number of passages. -/
def doorCutsAll (n : Bool → Bool → ℕ) : ℕ := n false false + n false true + n true false + n true true

theorem doorCuts_cap_le {A B : ℕ} (o0 : 0 < o) : doorInnerCap o A B ≤ 2 * o := by unfold doorInnerCap; split_ifs <;> linarith

theorem doorCuts_over_ge (hx : DoorCutsNum κ o x) (hn : ∀ a b, n a b ≠ 0 → κ.mask a b = true) {a b : Bool} (h : n a b ≠ 0) : x a b + (doorCutsAll n - 1) * o ≤ doorCutsOver n x := by
  have t : ∀ a b, (n a b : ℝ) * o ≤ n a b * x a b := fun a b => by
    by_cases z : n a b = 0
    · rw [z]; simp
    · exact mul_le_mul_of_nonneg_left (hx a b (hn a b z)).1 (Nat.cast_nonneg _)
  have s : x a b + (n a b - 1) * o ≤ n a b * x a b := by
    have h1 : (1 : ℝ) ≤ n a b := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have h2 := (hx a b (hn a b h)).1
    nlinarith
  have t1 := t false false
  have t2 := t false true
  have t3 := t true false
  have t4 := t true true
  unfold doorCutsOver doorCutsAll
  push_cast
  cases a <;> cases b <;> linarith

theorem doorCuts_some (h : doorCutsAll n ≠ 0) : ∃ a b, n a b ≠ 0 := by
  by_contra c
  push Not at c
  exact h (by simp [doorCutsAll, c])

/-- **An odd number of passages**: twice their weight, less the savings, is at least twice one link. -/
theorem doorCuts_odd (hx : DoorCutsNum κ o x) (o0 : 0 < o) (hn : ∀ a b, n a b ≠ 0 → κ.mask a b = true) (h : Odd (doorCutsAll n)) : ∃ a b, κ.mask a b = true ∧ 2 * x a b + doorCutsCap o n ≤ 2 * doorCutsOver n x := by
  obtain ⟨a, b, hab⟩ := doorCuts_some h.pos.ne'
  refine ⟨a, b, hn a b hab, ?_⟩
  have ge := doorCuts_over_ge hx hn hab
  by_cases c : doorCutsAll n = 1
  · have cap : doorCutsCap o n = 0 := by
      unfold doorCutsAll at c
      unfold doorCutsCap doorInnerCap
      rw [ite_eq_left (by omega), ite_eq_left (by omega), add_zero]
    rw [c] at ge; rw [cap]; push_cast at ge; linarith
  · have : (3 : ℝ) ≤ doorCutsAll n := by exact_mod_cast (show 3 ≤ doorCutsAll n by obtain ⟨m, hm⟩ := h; omega)
    have cap : doorCutsCap o n ≤ 4 * o := by unfold doorCutsCap; linarith [doorCuts_cap_le (A := n false false + n false true) (B := n true false + n true true) o0, doorCuts_cap_le (A := n false false + n true false) (B := n false true + n true true) o0]
    nlinarith

/-- **From the bad port to the bad port of a three-link cut**: offline passes all three links. -/
theorem doorCuts_odd_bad (hx : DoorCutsNum κ o x) (o0 : 0 < o) (hn : ∀ a b, n a b ≠ 0 → κ.mask a b = true) (h : Odd (doorCutsAll n)) {u v : Bool} (hk : κ = .three u v) (h1 : Odd (n u false + n u true)) (h2 : Odd (n false v + n true v)) :
    2 * (x u (!v) + x (!u) v + x (!u) !v) - 4 * o + doorCutsCap o n ≤ 2 * doorCutsOver n x := by
  have z : n u v = 0 := by_contra fun c => by have := hn u v c; rw [hk] at this; simp [DoorCutsKind.mask] at this
  have cap : doorCutsCap o n ≤ 4 * o := by unfold doorCutsCap; linarith [doorCuts_cap_le (A := n false false + n false true) (B := n true false + n true true) o0, doorCuts_cap_le (A := n false false + n true false) (B := n false true + n true true) o0]
  have t : ∀ a b, ¬ (a = u ∧ b = v) → Odd (n a b) → x a b ≤ n a b * x a b := fun a b hab ho => by
    have := (hx a b (hn a b ho.pos.ne')).1
    have := doorInner_times (x := x a b) (show 1 ≤ n a b from ho.pos) (by linarith)
    simpa using this
  have o1 : Odd (n u !v) := by cases v <;> simp_all
  have o2 : Odd (n (!u) v) := by cases u <;> simp_all
  have o3 : Odd (n (!u) !v) := by
    unfold doorCutsAll at h
    rw [Nat.odd_iff] at *
    cases u <;> cases v <;> simp only [Bool.not_false, Bool.not_true] at * <;> omega
  have t1 := t _ _ (by simp) o1
  have t2 := t _ _ (by simp) o2
  have t3 := t _ _ (by simp) o3
  unfold doorCutsOver
  cases u <;> cases v <;> simp only [Bool.not_false, Bool.not_true] at t1 t2 t3 z ⊢ <;> rw [z] <;> push_cast <;> linarith

/-- **An even number of passages.** -/
theorem doorCuts_even (hx : DoorCutsNum κ o x) (o0 : 0 < o) (hn : ∀ a b, n a b ≠ 0 → κ.mask a b = true) (h : Even (doorCutsAll n)) (h0 : doorCutsAll n ≠ 0) :
    (∃ a b, κ.mask a b = true ∧ 2 * x a b + o + doorCutsCap o n ≤ 2 * doorCutsOver n x) ∨ ∃ s, κ.mask false s = true ∧ κ.mask true (!s) = true ∧ 2 * (x false s + x true !s) - 2 * o + doorCutsCap o n ≤ 2 * doorCutsOver n x := by
  by_cases c : doorCutsAll n = 2
  · by_cases m : ∃ s, n false s = 1 ∧ n true (!s) = 1
    · obtain ⟨s, m1, m2⟩ := m
      refine Or.inr ⟨s, hn _ _ (by omega), hn _ _ (by omega), ?_⟩
      unfold doorCutsAll at c
      unfold doorCutsOver doorCutsCap
      have g1 : ∀ A B : ℕ, A = 1 → B = 1 → doorInnerCap o A B = o := fun A B hA hB => by subst hA hB; simp [doorInnerCap]
      cases s <;> simp only [Bool.not_false, Bool.not_true] at m1 m2 ⊢ <;> rw [g1 _ _ (by omega) (by omega), g1 _ _ (by omega) (by omega), m1, m2]
      · rw [show n false true = 0 by omega, show n true false = 0 by omega]; push_cast; linarith
      · rw [show n false false = 0 by omega, show n true true = 0 by omega]; push_cast; linarith
    · obtain ⟨a, b, hab⟩ := doorCuts_some h0
      have ge := doorCuts_over_ge hx hn hab
      refine Or.inl ⟨a, b, hn a b hab, ?_⟩
      have cap : doorCutsCap o n ≤ o := by
        push Not at m
        have m1 := m false
        have m2 := m true
        simp only [Bool.not_false, Bool.not_true] at m1 m2
        unfold doorCutsAll at c
        unfold doorCutsCap doorInnerCap
        have e1 : n false false + n false true ≠ 0 → n true false + n true true ≠ 0 → n false false + n false true = 1 ∧ n true false + n true true = 1 := fun _ _ => by omega
        have e2 : n false false + n true false ≠ 0 → n false true + n true true ≠ 0 → n false false + n true false = 1 ∧ n false true + n true true = 1 := fun _ _ => by omega
        by_cases c1 : n false false + n false true = 0 ∨ n true false + n true true = 0
        · rw [ite_eq_left c1]
          by_cases c2 : n false false + n true false = 0 ∨ n false true + n true true = 0
          · rw [ite_eq_left c2]; linarith
          · rw [ite_eq_right c2]
            obtain ⟨f1, f2⟩ := e2 (fun h => c2 (Or.inl h)) fun h => c2 (Or.inr h)
            rw [f1, f2]; simp
        · obtain ⟨f1, f2⟩ := e1 (fun h => c1 (Or.inl h)) fun h => c1 (Or.inr h)
          have z : n false false + n true false = 0 ∨ n false true + n true true = 0 := by omega
          rw [ite_eq_left z, ite_eq_right c1, f1, f2]; simp
      have hxa := (hx a b (hn a b hab)).1
      by_cases two : n a b = 2
      · have cap0 : doorCutsCap o n = 0 := by
          unfold doorCutsAll at c
          unfold doorCutsCap doorInnerCap
          rw [ite_eq_left (by cases a <;> cases b <;> omega), ite_eq_left (by cases a <;> cases b <;> omega), add_zero]
        rw [cap0]; rw [c] at ge; push_cast at ge; linarith
      · rw [c] at ge; push_cast at ge; linarith
  · obtain ⟨a, b, hab⟩ := doorCuts_some h0
    refine Or.inl ⟨a, b, hn a b hab, ?_⟩
    have ge := doorCuts_over_ge hx hn hab
    have : (4 : ℝ) ≤ doorCutsAll n := by exact_mod_cast (show 4 ≤ doorCutsAll n by obtain ⟨m, hm⟩ := h; omega)
    have cap : doorCutsCap o n ≤ 4 * o := by unfold doorCutsCap; linarith [doorCuts_cap_le (A := n false false + n false true) (B := n true false + n true true) o0, doorCuts_cap_le (A := n false false + n true false) (B := n false true + n true true) o0]
    nlinarith

/-- **An open cut that offline passes an odd number of times.**  `d` is what offline gains behind the cut if it goes from the bad port to the bad port. -/
theorem doorCuts_cut_odd {e' t : ℝ} (hx : DoorCutsNum κ o x) (o0 : 0 < o) (hn : ∀ a b, n a b ≠ 0 → κ.mask a b = true) (h : Odd (doorCutsAll n)) (W : DoorCutsWalkOk κ L o e π c x) (R : DoorCutsRoundOk κ L o e' t x)
    (hd : d = 0 ∨ (d = 2 * o ∧ L ∧ ∃ u v, κ = .three u v ∧ Odd (n u false + n u true) ∧ Odd (n false v + n true v))) :
    c + doorCutsCap o n + d ≤ 2 * doorCutsOver n x + π + e * o + 4 / 10000000000 * o ∧ t + doorCutsCap o n + d ≤ 2 * doorCutsOver n x + o + e' * o + 4 / 10000000000 * o := by
  rcases hd with rfl | ⟨rfl, hL, u, v, hk, h1, h2⟩
  · obtain ⟨a, b, m, hab⟩ := doorCuts_odd hx o0 hn h
    have := W.link a b m
    have := R.link a b m
    constructor <;> linarith
  · have := doorCuts_odd_bad hx o0 hn h hk h1 h2
    have := W.lone hL u v hk
    have := R.lone hL u v hk
    constructor <;> linarith

/-- **An open cut that offline passes an even number of times**; `61/10 o` is the price of leaving it out. -/
theorem doorCuts_cut_even {e' t : ℝ} (hx : DoorCutsNum κ o x) (o0 : 0 < o) (hn : ∀ a b, n a b ≠ 0 → κ.mask a b = true) (h : Even (doorCutsAll n)) (W : DoorCutsWalkOk κ L o e π c x) (R : DoorCutsRoundOk κ L o e' t x) (some : ∃ a b, κ.mask a b = true) :
    c + doorCutsCap o n + o ≤ 2 * doorCutsOver n x + π + e * o + 4 / 10000000000 * o + (if doorCutsAll n = 0 then 61 / 10 * o else 0) ∧
      t + doorCutsCap o n ≤ 2 * doorCutsOver n x + e' * o + 4 / 10000000000 * o + (if doorCutsAll n = 0 then 61 / 10 * o else 0) := by
  by_cases h0 : doorCutsAll n = 0
  · obtain ⟨a, b, m⟩ := some
    have z : ∀ a b, n a b = 0 := fun a b => by unfold doorCutsAll at h0; cases a <;> cases b <;> omega
    have := W.link a b m
    have := R.link a b m
    have b2 := (hx a b m).2
    unfold fullCutsBand at b2
    rw [ite_eq_left h0]
    simp only [doorCutsCap, doorCutsOver, z, doorInnerCap, add_zero, true_or, ite_true, Nat.cast_zero, zero_mul]
    constructor <;> linarith
  · rw [ite_eq_right h0]
    rcases doorCuts_even hx o0 hn h h0 with ⟨a, b, m, hab⟩ | ⟨s, m1, m2, hs⟩
    · have := W.link a b m
      have := R.link a b m
      constructor <;> linarith
    · have := W.both s m1 m2
      have := R.both s m1 m2
      constructor <;> linarith

/-! ### What the robot pays -/

/-- The least link at the port `a` of the part before the cut. -/
noncomputable def doorCutsLow (κ : DoorCutsKind) (x : Bool → Bool → ℝ) (a : Bool) : ℝ := if κ.mask a false = true then (if κ.mask a true = true then min (x a false) (x a true) else x a false) else x a true

theorem doorCuts_low_le {a b : Bool} (h : κ.mask a b = true) : doorCutsLow κ x a ≤ x a b := by
  unfold doorCutsLow
  cases b
  · rw [ite_eq_left h]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  · rw [ite_eq_left h]; split_ifs <;> [exact min_le_right _ _; exact le_rfl]

theorem doorCuts_low_get (hs : ¬ κ.Solo) (x : Bool → Bool → ℝ) (a : Bool) : ∃ b, κ.mask a b = true ∧ x a b = doorCutsLow κ x a := by
  have some : κ.mask a false = true ∨ κ.mask a true = true := by
    cases κ with
    | one a b => exact absurd ⟨a, b, rfl⟩ hs
    | pair => cases a <;> simp [DoorCutsKind.mask]
    | three u v => cases a <;> cases u <;> cases v <;> simp [DoorCutsKind.mask]
    | full => simp [DoorCutsKind.mask]
  unfold doorCutsLow
  split_ifs with h1 h2
  · rcases min_choice (x a false) (x a true) with e | e
    exacts [⟨false, h1, e.symm⟩, ⟨true, h2, e.symm⟩]
  · exact ⟨false, h1, rfl⟩
  · exact ⟨true, some.resolve_left h1, rfl⟩

theorem doorCuts_low_num (hs : ¬ κ.Solo) (hx : DoorCutsNum κ o x) (a : Bool) : o ≤ doorCutsLow κ x a ∧ doorCutsLow κ x a ≤ 2 * fullCutsBand * o := by
  obtain ⟨b, h, e⟩ := doorCuts_low_get hs x a
  rw [← e]; exact hx a b h

/-- **A walk with a choice**: it pays the least link at some port. -/
theorem doorCuts_walk_free (hx : DoorCutsNum κ o x) (o0 : 0 < o) (hL : ¬ L) (h1 : c ≤ 2 * fullCutsBand * o) (h2 : ∀ s, κ.mask false s = true → κ.mask true (!s) = true → c ≤ x false s ∨ c ≤ x true !s) : DoorCutsWalkOk κ L o 0 0 c x := by
  unfold fullCutsBand at h1
  refine ⟨fun a b m => ?_, fun s m1 m2 => ?_, fun h => absurd h hL⟩
  · have := (hx a b m).1; linarith
  · have := (hx _ _ m1).1
    have := (hx _ _ m2).1
    rcases h2 s m1 m2 with h | h <;> linarith

theorem doorCuts_walk_low (hs : ¬ κ.Solo) (hx : DoorCutsNum κ o x) (o0 : 0 < o) (hL : ¬ L) : DoorCutsWalkOk κ L o 0 0 (max (doorCutsLow κ x false) (doorCutsLow κ x true)) x := by
  refine doorCuts_walk_free hx o0 hL (max_le (doorCuts_low_num hs hx _).2 (doorCuts_low_num hs hx _).2) fun s m1 m2 => ?_
  rcases max_choice (doorCutsLow κ x false) (doorCutsLow κ x true) with e | e <;> rw [e]
  exacts [Or.inl (doorCuts_low_le m1), Or.inr (doorCuts_low_le m2)]

/-- A three-link cut to the port that has one link only. -/
theorem doorCuts_walk_hub {u v : Bool} (hx : DoorCutsNum (.three u v) o x) (o0 : 0 < o) (hL : ¬ L) : DoorCutsWalkOk (.three u v) L o 0 0 (x (!u) v) x := by
  refine doorCuts_walk_free hx o0 hL (hx _ _ (by simp [DoorCutsKind.mask])).2 fun s m1 m2 => ?_
  cases u <;> cases v <;> cases s <;> simp_all [DoorCutsKind.mask]

theorem doorCuts_walk_forced (hx : DoorCutsNum κ o x) (o0 : 0 < o) (hL : ¬ L) : DoorCutsWalkOk κ L o 1 0 (2 * fullCutsBand * o) x := by
  unfold fullCutsBand
  refine ⟨fun a b m => ?_, fun s m1 m2 => ?_, fun h => absurd h hL⟩
  · have := (hx a b m).1; linarith
  · have := (hx _ _ m1).1
    have := (hx _ _ m2).1
    linarith

/-- A three-link cut over one given link. -/
theorem doorCuts_walk_given {u v a b : Bool} (hx : DoorCutsNum (.three u v) o x) (o0 : 0 < o) (m : (DoorCutsKind.three u v).mask a b = true) : DoorCutsWalkOk (.three u v) L o 1 0 (x a b) x := by
  have m1 := hx u (!v) (by simp [DoorCutsKind.mask])
  have m2 := hx (!u) v (by simp [DoorCutsKind.mask])
  have m3 := hx (!u) (!v) (by simp [DoorCutsKind.mask])
  have m4 := hx a b m
  unfold fullCutsBand at *
  refine ⟨fun a' b' m' => ?_, fun s n1 n2 => ?_, fun _ u' v' e => ?_⟩
  · have := (hx a' b' m').1; linarith
  · have := (hx _ _ n1).1
    have := (hx _ _ n2).1
    linarith
  · obtain ⟨rfl, rfl⟩ : u = u' ∧ v = v' := by simpa using e
    cases a <;> cases b <;> cases u <;> cases v <;> simp only [DoorCutsKind.mask, Bool.not_false, Bool.not_true] at * <;> first | (exact absurd m (by decide)) | linarith

/-- A three-link cut from the bad port to the bad port: three passages. -/
theorem doorCuts_walk_bad {u v : Bool} (hx : DoorCutsNum (.three u v) o x) (o0 : 0 < o) : DoorCutsWalkOk (.three u v) L o 1 (2 * o) (x u (!v) + x (!u) v + x (!u) !v) x := by
  have m1 := hx u (!v) (by simp [DoorCutsKind.mask])
  have m2 := hx (!u) v (by simp [DoorCutsKind.mask])
  have m3 := hx (!u) (!v) (by simp [DoorCutsKind.mask])
  unfold fullCutsBand at *
  refine ⟨fun a b m => ?_, fun s n1 n2 => ?_, fun _ u' v' e => ?_⟩
  · cases a <;> cases b <;> cases u <;> cases v <;> simp only [DoorCutsKind.mask, Bool.not_false, Bool.not_true] at * <;> first | (exact absurd m (by decide)) | linarith
  · cases s <;> cases u <;> cases v <;> simp only [DoorCutsKind.mask, Bool.not_false, Bool.not_true] at * <;> first | (exact absurd n1 (by decide)) | (exact absurd n2 (by decide)) | linarith
  · obtain ⟨rfl, rfl⟩ : u = u' ∧ v = v' := by simpa using e
    linarith

/-- **A round trip over the least links**: `doorInnerPay` of the least links at both ports. -/
theorem doorCuts_round_low (hs : ¬ κ.Solo) (hx : DoorCutsNum κ o x) (o0 : 0 < o) (he : 0 ≤ e) (hL : L → 1 ≤ e) : DoorCutsRoundOk κ L o e (doorInnerPay o (doorCutsLow κ x false) (doorCutsLow κ x true)) x := by
  have p1 : doorInnerPay o (doorCutsLow κ x false) (doorCutsLow κ x true) ≤ _ := min_le_left _ _
  have p2 : doorInnerPay o (doorCutsLow κ x false) (doorCutsLow κ x true) ≤ _ := min_le_right _ _
  have a1 := doorCuts_low_num hs hx false
  have a2 := doorCuts_low_num hs hx true
  have eo : 0 ≤ e * o := by positivity
  refine ⟨fun a b m => ?_, fun s m1 m2 => ?_, fun h u v hk => ?_⟩
  · have := doorCuts_low_le (x := x) m
    have : min (doorCutsLow κ x false) (doorCutsLow κ x true) ≤ doorCutsLow κ x a := by cases a; exacts [min_le_left _ _, min_le_right _ _]
    linarith
  · have h1 := doorCuts_low_le (x := x) m1
    have h2 := doorCuts_low_le (x := x) m2
    have := (hx _ _ m1).1
    have := (hx _ _ m2).1
    have : max (doorCutsLow κ x false) (doorCutsLow κ x true) ≤ x false s + x true (!s) - o := max_le (by linarith) (by linarith)
    linarith
  · have eo' : o ≤ e * o := by nlinarith [hL h]
    have m1 : κ.mask u (!v) = true := by rw [hk]; simp [DoorCutsKind.mask]
    have m2 : κ.mask (!u) v = true := by rw [hk]; simp [DoorCutsKind.mask]
    have m3 : κ.mask (!u) (!v) = true := by rw [hk]; simp [DoorCutsKind.mask]
    have h1 := doorCuts_low_le (x := x) m1
    have h2 := doorCuts_low_le (x := x) m2
    have := (hx _ _ m1).1
    have := (hx _ _ m2).1
    have := (hx _ _ m3).1
    have : max (doorCutsLow κ x false) (doorCutsLow κ x true) ≤ x u (!v) + x (!u) v + x (!u) (!v) - 2 * o := by cases u <;> simp only [Bool.not_false, Bool.not_true] at * <;> exact max_le (by linarith) (by linarith)
    linarith

/-- **A round trip over two links at one port** of the part before the cut. -/
theorem doorCuts_round_row {a : Bool} (hx : DoorCutsNum κ o x) (o0 : 0 < o) (m1 : κ.mask a false = true) (m2 : κ.mask a true = true) : DoorCutsRoundOk κ L o 1 (x a false + x a true) x := by
  have h1 := hx _ _ m1
  have h2 := hx _ _ m2
  unfold fullCutsBand at *
  refine ⟨fun a' b m => ?_, fun s n1 n2 => ?_, fun _ u v hk => ?_⟩
  · have := (hx a' b m).1; linarith
  · have := (hx _ _ n1).1
    have := (hx _ _ n2).1
    cases a <;> cases s <;> simp only [Bool.not_false, Bool.not_true] at * <;> linarith
  · subst hk
    have := (hx (!u) v (by simp [DoorCutsKind.mask])).1
    have := (hx u (!v) (by simp [DoorCutsKind.mask])).1
    cases a <;> cases u <;> cases v <;> simp only [DoorCutsKind.mask, Bool.not_false, Bool.not_true] at * <;> first | (exact absurd m1 (by decide)) | (exact absurd m2 (by decide)) | linarith

/-- **A round trip over two links at one port** of the part behind the cut. -/
theorem doorCuts_round_col {b : Bool} (hx : DoorCutsNum κ o x) (o0 : 0 < o) (m1 : κ.mask false b = true) (m2 : κ.mask true b = true) : DoorCutsRoundOk κ L o 1 (x false b + x true b) x := by
  have h1 := hx _ _ m1
  have h2 := hx _ _ m2
  unfold fullCutsBand at *
  refine ⟨fun a b' m => ?_, fun s n1 n2 => ?_, fun _ u v hk => ?_⟩
  · have := (hx a b' m).1; linarith
  · have := (hx _ _ n1).1
    have := (hx _ _ n2).1
    cases b <;> cases s <;> simp only [Bool.not_false, Bool.not_true] at * <;> linarith
  · subst hk
    have := (hx (!u) v (by simp [DoorCutsKind.mask])).1
    have := (hx u (!v) (by simp [DoorCutsKind.mask])).1
    cases b <;> cases u <;> cases v <;> simp only [DoorCutsKind.mask, Bool.not_false, Bool.not_true] at * <;> first | (exact absurd m1 (by decide)) | (exact absurd m2 (by decide)) | linarith

/-- The cheaper way out over one link and back over another one between other ports. -/
noncomputable def doorCutsCross (κ : DoorCutsKind) (x : Bool → Bool → ℝ) : ℝ :=
  if κ.mask false false = true ∧ κ.mask true true = true then (if κ.mask false true = true ∧ κ.mask true false = true then min (x false false + x true true) (x false true + x true false) else x false false + x true true) else x false true + x true false

theorem doorCuts_cross_key (hs : ¬ κ.Solo) (x : Bool → Bool → ℝ) : ∃ s, κ.mask false s = true ∧ κ.mask true (!s) = true ∧ doorCutsCross κ x = x false s + x true (!s) ∧
    ∀ t, κ.mask false t = true → κ.mask true (!t) = true → x false s + x true (!s) ≤ x false t + x true !t := by
  unfold doorCutsCross
  split_ifs with h1 h2
  · rcases le_total (x false false + x true true) (x false true + x true false) with h | h
    · exact ⟨false, h1.1, h1.2, min_eq_left h, fun t _ _ => by cases t <;> simp [h]⟩
    · exact ⟨true, h2.1, h2.2, min_eq_right h, fun t _ _ => by cases t <;> simp [h]⟩
  · exact ⟨false, h1.1, h1.2, rfl, fun t t1 t2 => by cases t; exacts [le_rfl, absurd ⟨t1, t2⟩ h2]⟩
  · have : κ.mask false true = true ∧ κ.mask true false = true := by
      cases κ with
      | one a b => exact absurd ⟨a, b, rfl⟩ hs
      | pair => simp [DoorCutsKind.mask] at h1
      | three u v => cases u <;> cases v <;> simp_all [DoorCutsKind.mask]
      | full => simp [DoorCutsKind.mask]
    exact ⟨true, this.1, this.2, rfl, fun t t1 t2 => by cases t; exacts [absurd ⟨t1, t2⟩ h1, le_rfl]⟩

theorem doorCuts_cross_get (hs : ¬ κ.Solo) (x : Bool → Bool → ℝ) (a : Bool) : ∃ s, κ.mask a s = true ∧ κ.mask (!a) (!s) = true ∧ x a s + x (!a) (!s) ≤ doorCutsCross κ x := by
  obtain ⟨s, m1, m2, e, -⟩ := doorCuts_cross_key hs x
  cases a
  · exact ⟨s, m1, m2, e.ge⟩
  · exact ⟨!s, m2, by simpa using m1, by simpa [add_comm] using e.ge⟩

/-- **A round trip out at one port and back at the other one**, from one port to the other behind the cut. -/
theorem doorCuts_round_cross (hs : ¬ κ.Solo) (hx : DoorCutsNum κ o x) (o0 : 0 < o) : DoorCutsRoundOk κ L o 1 (doorCutsCross κ x) x := by
  obtain ⟨s, m1, m2, e, best⟩ := doorCuts_cross_key hs x
  rw [e]
  have h1 := hx _ _ m1
  have h2 := hx _ _ m2
  unfold fullCutsBand at *
  refine ⟨fun a b m => ?_, fun t n1 n2 => ?_, fun _ u v hk => ?_⟩
  · have := (hx a b m).1; linarith
  · have := best t n1 n2
    have := (hx _ _ n1).1
    have := (hx _ _ n2).1
    linarith
  · subst hk
    have := (hx (!u) (!v) (by simp [DoorCutsKind.mask])).1
    cases s <;> cases u <;> cases v <;> simp only [DoorCutsKind.mask, Bool.not_false, Bool.not_true] at * <;> first | (exact absurd m1 (by decide)) | (exact absurd m2 (by decide)) | linarith

end Numbers

/-! ## Plans of the robot through a row -/

section Seq

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {Kn : (Sym2 V → ℝ) → Prop} {a b c : V} {U U₁ U₂ : Finset V} {C C₁ : (Sym2 V → ℝ) → ℝ}

/-- **Two plans one after the other**: the second one may depend on the weights at all nodes that the first one visits. -/
theorem doorCuts_seq (h1 : GrowthPlan G B Kn a b U₁ C₁)
    (h2 : ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => Kn w ∧ ∀ e, (∃ v ∈ U₁, v ∈ e) → w e = ν e) b c U₂ fun w => C w - C₁ w) (hU : ∀ v ∈ U, v ∈ U₁ ∨ v ∈ U₂) :
    GrowthPlan G B Kn a c U C := MobilityMatters.Survey.OnlineExploration.DupDoorcutsSeq.doorDup_seq h1 h2 hU

end Seq

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {B : Finset V} {o : ℝ}
variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorCutsKind} {l r : ℕ → Bool} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {c : Bool}

/-- **The cuts of a row**: cut `i` has the links of the kind `κ i`, with weights in `[o, 2 (1 + 10^-10) o]`. -/
structure DoorCutsLinks (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (p q : ℕ → V) (o : ℝ) (κ : ℕ → DoorCutsKind) : Prop where
  adj : ∀ i < N, ∀ a b, (κ i).mask a b = true → G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b)
  num : ∀ i < N, ∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) →
    o ≤ lo s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) ∧ hi s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) ≤ 2 * fullCutsBand * o

/-- The weights of the links of cut `i`. -/
def doorCutsX (p q : ℕ → V) (i : ℕ) (w : Sym2 V → ℝ) (a b : Bool) : ℝ := w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b)

/-- **The sides of a tour**: it enters part `i` at the port `l i` and leaves it at `r i`.  A single link fixes both sides if the tour walks (`c`), and a closed tour is at `false` there; a pair keeps the side; full cuts and cuts with three links fix nothing. -/
def DoorCutsSides (N : ℕ) (κ : ℕ → DoorCutsKind) (c : Bool) (l r : ℕ → Bool) : Prop :=
  ∀ i < N, (∀ a b, κ i = .one a b → r i = (c && a) ∧ l (i + 1) = (c && b)) ∧ (κ i = .pair → r i = l (i + 1))

/-- The cuts `i` and `j` are in the same run: no single link is between them. -/
def DoorCutsSame (κ : ℕ → DoorCutsKind) (i j : ℕ) : Prop := ∀ t, min i j ≤ t → t ≤ max i j → ¬ (κ t).Solo

/-- Cut `j` has three links, and all other cuts of its run are pairs. -/
def DoorCutsLone (N : ℕ) (κ : ℕ → DoorCutsKind) (j : ℕ) : Prop := (κ j).Tri ∧ ∀ i < N, i ≠ j → DoorCutsSame κ i j → κ i = .pair

/-- **The runs of a row**: the first and the last cut are single links, and the run of a cut with three links has a full cut or no other cut than pairs. -/
structure DoorCutsRuns (N : ℕ) (κ : ℕ → DoorCutsKind) : Prop where
  first : (κ 0).Solo
  last : (κ (N - 1)).Solo
  tri : ∀ j < N, (κ j).Tri → DoorCutsLone N κ j ∨ ∃ i < N, κ i = .full ∧ DoorCutsSame κ i j

open Classical in
/-- The price of the sides from bad port to bad port at a lone three-link cut. -/
noncomputable def doorCutsPen (N : ℕ) (κ : ℕ → DoorCutsKind) (o : ℝ) (l r : ℕ → Bool) (j : ℕ) : ℝ := if DoorCutsLone N κ j ∧ κ j = .three (r j) (l (j + 1)) then 2 * o else 0

open Classical in
/-- The number of single links from cut `i` on. -/
noncomputable def doorCutsSolos (N : ℕ) (κ : ℕ → DoorCutsKind) (i : ℕ) : ℕ := ∑ j ∈ Finset.Ico i N, if (κ j).Solo then 1 else 0

/-- What cut `j` may cost a walk, as a function `k` of its weights. -/
def DoorCutsWalkCut (N : ℕ) (κ : ℕ → DoorCutsKind) (o : ℝ) (l r : ℕ → Bool) (j e : ℕ) (k : (Bool → Bool → ℝ) → ℝ) : Prop :=
  (∀ a b, κ j = .one a b → e = 0 ∧ ∀ x, k x = x a b) ∧ (¬ (κ j).Solo → ∀ x, DoorCutsNum (κ j) o x → DoorCutsWalkOk (κ j) (DoorCutsLone N κ j) o e (doorCutsPen N κ o l r j) (k x) x)

/-- What cut `j` may cost a round trip. -/
def DoorCutsRoundCut (N : ℕ) (κ : ℕ → DoorCutsKind) (o : ℝ) (j e : ℕ) (k : (Bool → Bool → ℝ) → ℝ) : Prop :=
  (∀ a b, κ j = .one a b → e = 0 ∧ ∀ x, k x = 2 * x a b) ∧ (¬ (κ j).Solo → ∀ x, DoorCutsNum (κ j) o x → DoorCutsRoundOk (κ j) (DoorCutsLone N κ j) o e (k x) x)

/-- What the row costs from part `i` on: the parts with the sides `l`, `r`, and the cuts with the prices `C`. -/
noncomputable def doorCutsRest (N : ℕ) (p q : ℕ → V) (l r : ℕ → Bool) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (C : ℕ → (Bool → Bool → ℝ) → ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.Ico i N, C j (doorCutsX p q j w)

/-- A walk from the port `x` of part `i` to the end. -/
def DoorCutsWalkTail (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (l r : ℕ → Bool) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (C : ℕ → (Bool → Bool → ℝ) → ℝ) (i : ℕ) (x : Bool) : Prop :=
  GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) (p N) (doorInnerTail N S i) (doorCutsRest N p q l r F R C i)

/-- A round trip from the port `x` of part `i` through the rest of the row, back to `x`, or to the other port if `t`. -/
def DoorCutsRoundTail (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (l r : ℕ → Bool) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (C : ℕ → (Bool → Bool → ℝ) → ℝ) (i : ℕ) (t x : Bool) : Prop :=
  GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) (doorInnerPort (p i) (q i) (x ^^ t)) (doorInnerTail N S i) (doorCutsRest N p q l r F R C i)

omit [DecidableEq V] in
theorem doorCuts_rest_step {C : ℕ → (Bool → Bool → ℝ) → ℝ} {k : (Bool → Bool → ℝ) → ℝ} {i : ℕ} (hi' : i < N) (w : Sym2 V → ℝ) :
    doorCutsRest N p q l r F R (Function.update C i k) i w = doorInnerMode F R l r i w + (k (doorCutsX p q i w) + doorCutsRest N p q l r F R C (i + 1) w) := by
  unfold doorCutsRest
  have e : ∑ j ∈ Finset.Ico (i + 1) N, Function.update C i k j (doorCutsX p q j w) = ∑ j ∈ Finset.Ico (i + 1) N, C j (doorCutsX p q j w) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (by have := Finset.mem_Ico.1 hj; omega)]
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < N + 1), Finset.sum_eq_sum_Ico_succ_bot hi', Function.update_self, e]
  ring

section Row

variable (K : DoorCutsLinks G lo hi N p q o κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hB : growthNodes N S ⊆ B) (o0 : 0 < o)

include K P hB

theorem doorCuts_branch {i : ℕ} (hi' : i < N) {a b : Bool} (h : (κ i).mask a b = true) : BranchLink G B (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) :=
  doorInner_branch P hB hi' (K.adj i hi' a b h)

theorem doorCuts_known {i : ℕ} (hi' : i < N) {w : Sym2 V → ℝ} (hw : GrowthOk G B lo hi w) : DoorCutsNum (κ i) o (doorCutsX p q i w) := fun a b h => by
  have h1 := hw _ _ (doorCuts_branch K P hB hi' h)
  have h2 := K.num i hi' a b (K.adj i hi' a b h)
  exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

omit K in
/-- Through part `i` with the given mode. -/
theorem doorCuts_go {i : ℕ} (hi' : i ≤ N) (x : Bool) : GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) (doorInnerPort (p i) (q i) (x ^^ (l i ^^ r i))) (S i) (doorInnerMode F R l r i) := by
  refine ((P i hi').go ((growth_sub hi' S).trans hB) x (x ^^ (l i ^^ r i))).mono (fun _ h => h) subset_rfl fun w _ => le_of_eq ?_
  unfold doorInnerMode
  cases x <;> cases l i <;> cases r i <;> rfl

omit K in
/-- **After part `i` the robot knows all links of cut `i`.** -/
theorem doorCuts_after {C : (Sym2 V → ℝ) → ℝ} {k : (Bool → Bool → ℝ) → ℝ} {i : ℕ} (hi' : i < N) (x : Bool) {e : V}
    (h : ∀ X : Bool → Bool → ℝ, GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ doorCutsX p q i w = X) (doorInnerPort (p i) (q i) (x ^^ (l i ^^ r i))) e (doorInnerTail N S (i + 1)) fun w => k (doorCutsX p q i w) + C w) :
    GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) e (doorInnerTail N S i) fun w => doorInnerMode F R l r i w + (k (doorCutsX p q i w) + C w) := by
  refine doorCuts_seq (doorCuts_go (l := l) (r := r) P hB hi'.le x) (fun ν => (h (doorCutsX p q i ν)).mono (fun w hw => ⟨hw.1, ?_⟩) subset_rfl fun w _ => by linarith) fun _ h => doorInner_tail_step h
  funext a b
  exact hw.2 _ ⟨_, (P i hi'.le).port a, Sym2.mem_mk_left _ _⟩

/-- **One step of a walk**: over a link that may depend on all weights of the cut. -/
theorem doorCuts_walk_step {C : ℕ → (Bool → Bool → ℝ) → ℝ} {k : (Bool → Bool → ℝ) → ℝ} {i : ℕ} (hi' : i < N) {x : Bool}
    (h : ∀ X : Bool → Bool → ℝ, ∃ c, (κ i).mask (x ^^ (l i ^^ r i)) c = true ∧ DoorCutsWalkTail G B lo hi N S p q l r F R C (i + 1) c ∧ X (x ^^ (l i ^^ r i)) c ≤ k X) :
    DoorCutsWalkTail G B lo hi N S p q l r F R (Function.update C i k) i x := by
  refine (doorCuts_after (l := l) (r := r) P hB hi' x (k := k) (C := doorCutsRest N p q l r F R C (i + 1)) fun X => ?_).mono (fun _ h => h) subset_rfl fun w _ => (doorCuts_rest_step hi' w).ge
  obtain ⟨c, m, T, hc⟩ := h X
  exact oneSidedNest_then (oneSidedNest_cross (doorCuts_branch K P hB hi' m)) (T.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl) (fun _ h => Or.inr h) fun w hw => by
    rw [← hw.2] at hc
    exact add_le_add hc le_rfl

/-- **From the bad port to the bad port of a three-link cut**: over all its links. -/
theorem doorCuts_walk_step_bad {C : ℕ → (Bool → Bool → ℝ) → ℝ} {i : ℕ} (hi' : i < N) {x u v : Bool} (hk : κ i = .three u v) (hx : (x ^^ (l i ^^ r i)) = u) (T : DoorCutsWalkTail G B lo hi N S p q l r F R C (i + 1) v) :
    DoorCutsWalkTail G B lo hi N S p q l r F R (Function.update C i fun x => x u (!v) + x (!u) v + x (!u) !v) i x := by
  refine (doorCuts_after (l := l) (r := r) P hB hi' x (k := fun x => x u (!v) + x (!u) v + x (!u) !v) (C := doorCutsRest N p q l r F R C (i + 1)) fun X => ?_).mono (fun _ h => h) subset_rfl fun w _ => (doorCuts_rest_step (k := fun x => x u (!v) + x (!u) v + x (!u) !v) hi' w).ge
  rw [hx]
  have b1 := doorCuts_branch K P hB hi' (a := u) (b := !v) (by rw [hk]; simp [DoorCutsKind.mask])
  have b2 := doorCuts_branch K P hB hi' (a := !u) (b := !v) (by rw [hk]; simp [DoorCutsKind.mask])
  have b3 := doorCuts_branch K P hB hi' (a := !u) (b := v) (by rw [hk]; simp [DoorCutsKind.mask])
  refine oneSidedNest_then (oneSidedNest_cross b1) (oneSidedNest_then (oneSidedNest_cross b2.symm) (oneSidedNest_then (oneSidedNest_cross b3) (T.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl)
    (U := doorInnerTail N S (i + 1)) (fun _ h => Or.inr h) fun _ _ => le_rfl) (U := doorInnerTail N S (i + 1)) (fun _ h => Or.inr h) fun _ _ => le_rfl) (fun _ h => Or.inr h) fun w _ => ?_
  rw [Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) !v)]
  unfold doorCutsX
  linarith

/-- Out over the least link at the port `a`, round the rest of the row, and back. -/
theorem doorCuts_detour {C : ℕ → (Bool → Bool → ℝ) → ℝ} {i : ℕ} (hi' : i < N) (hs : ¬ (κ i).Solo) (T : ∀ c, DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) false c) (a : Bool) :
    GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) a) (doorInnerPort (p i) (q i) a) (doorInnerTail N S (i + 1)) fun w => 2 * doorCutsLow (κ i) (doorCutsX p q i w) a + doorCutsRest N p q l r F R C (i + 1) w := by
  refine growth_look (hB (growth_sub hi'.le S ((P i hi'.le).port a))) fun ν => ?_
  obtain ⟨b, m, hb⟩ := doorCuts_low_get hs (doorCutsX p q i ν) a
  have t := T b
  unfold DoorCutsRoundTail at t
  rw [Bool.xor_false] at t
  refine ((doorInner_detour (doorCuts_branch K P hB hi' m) t).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).mono (fun _ h => h) subset_rfl fun w hw => ?_
  have e : ∀ b, doorCutsX p q i w a b = doorCutsX p q i ν a b := fun b => hw.2 _ (Sym2.mem_mk_left _ _)
  have : doorCutsLow (κ i) (doorCutsX p q i w) a = doorCutsLow (κ i) (doorCutsX p q i ν) a := by unfold doorCutsLow; rw [e, e]
  rw [this, ← hb, ← e]
  exact le_rfl

include o0

/-- **One step of a round trip that comes back over the port where it left**: it leaves at the first port if the least link there weighs at most `3/2 o`, and else at the other one. -/
theorem doorCuts_round_step_low {C : ℕ → (Bool → Bool → ℝ) → ℝ} {k : (Bool → Bool → ℝ) → ℝ} {i : ℕ} (hi' : i < N) (hs : ¬ (κ i).Solo) (T : ∀ c, DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) false c)
    (hk : ∀ X, doorInnerPay o (doorCutsLow (κ i) X false) (doorCutsLow (κ i) X true) ≤ k X) (x : Bool) : DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (l i ^^ r i) x := by
  have D := doorCuts_detour K P hB hi' hs T
  refine growth_look (hB (growth_sub hi'.le S ((P i hi'.le).port x))) fun ν => ?_
  have go := (doorCuts_go (l := l) (r := r) P hB hi'.le x).mono (Kn' := fun w => GrowthOk G B lo hi w ∧ ∀ e, doorInnerPort (p i) (q i) x ∈ e → w e = ν e) (fun _ h => h.1) subset_rfl fun _ _ => le_rfl
  have key : ∀ w, GrowthOk G B lo hi w → o ≤ doorCutsLow (κ i) (doorCutsX p q i w) x ∧ o ≤ doorCutsLow (κ i) (doorCutsX p q i w) (!x) ∧ doorCutsLow (κ i) (doorCutsX p q i w) (!x) ≤ 2 * fullCutsBand * o ∧
      doorInnerPay o (doorCutsLow (κ i) (doorCutsX p q i w) x) (doorCutsLow (κ i) (doorCutsX p q i w) !x) ≤ k (doorCutsX p q i w) := fun w hw => by
    have n := doorCuts_low_num hs (doorCuts_known K P hB hi' hw)
    refine ⟨(n x).1, (n _).1, (n _).2, ?_⟩
    cases x
    · exact hk _
    · rw [doorInner_pay_comm]; exact hk _
  have low : ∀ w, (∀ e, doorInnerPort (p i) (q i) x ∈ e → w e = ν e) → doorCutsLow (κ i) (doorCutsX p q i w) x = doorCutsLow (κ i) (doorCutsX p q i ν) x := fun w hw => by
    have e : ∀ b, doorCutsX p q i w x b = doorCutsX p q i ν x b := fun b => hw _ (Sym2.mem_mk_left _ _)
    unfold doorCutsLow; rw [e, e]
  by_cases h : doorCutsLow (κ i) (doorCutsX p q i ν) x ≤ 3 / 2 * o
  · refine oneSidedNest_insert go ((D x).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl) ((P i hi'.le).port x) (fun _ h => doorInner_tail_step h) fun w hw => ?_
    obtain ⟨n1, n2, n3, n4⟩ := key w hw.1
    rw [← low w hw.2] at h
    have := doorCuts_rest_step (l := l) (r := r) (F := F) (R := R) (p := p) (q := q) (C := C) (k := k) hi' w
    have : 2 * doorCutsLow (κ i) (doorCutsX p q i w) x ≤ doorInnerPay o (doorCutsLow (κ i) (doorCutsX p q i w) x) (doorCutsLow (κ i) (doorCutsX p q i w) !x) :=
      le_min (by linarith [le_max_left (doorCutsLow (κ i) (doorCutsX p q i w) x) (doorCutsLow (κ i) (doorCutsX p q i w) !x)]) (by linarith [le_min n1 n2])
    linarith
  · refine oneSidedNest_insert go ((D !x).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl) ((P i hi'.le).port _) (fun _ h => doorInner_tail_step h) fun w hw => ?_
    obtain ⟨n1, n2, n3, n4⟩ := key w hw.1
    rw [← low w hw.2, not_le] at h
    unfold fullCutsBand at n3
    have := doorCuts_rest_step (l := l) (r := r) (F := F) (R := R) (p := p) (q := q) (C := C) (k := k) hi' w
    have : 2 * doorCutsLow (κ i) (doorCutsX p q i w) (!x) ≤ doorInnerPay o (doorCutsLow (κ i) (doorCutsX p q i w) x) (doorCutsLow (κ i) (doorCutsX p q i w) !x) := by
      refine le_min (by linarith [le_max_right (doorCutsLow (κ i) (doorCutsX p q i w) x) (doorCutsLow (κ i) (doorCutsX p q i w) !x)]) ?_
      rcases min_cases (doorCutsLow (κ i) (doorCutsX p q i w) x) (doorCutsLow (κ i) (doorCutsX p q i w) !x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
    linarith

omit o0

/-- **One step of a round trip that leaves and comes back at the same port `a`**, over the links to `b` and `b'`. -/
theorem doorCuts_round_step_at {C : ℕ → (Bool → Bool → ℝ) → ℝ} {k : (Bool → Bool → ℝ) → ℝ} {i : ℕ} (hi' : i < N) {a b b' : Bool} (m1 : (κ i).mask a b = true) (m2 : (κ i).mask a b' = true)
    (T : DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) (b ^^ b') b) (hk : ∀ X, X a b + X a b' ≤ k X) (x : Bool) : DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (l i ^^ r i) x := by
  unfold DoorCutsRoundTail at T
  rw [show (b ^^ (b ^^ b')) = b' by cases b <;> cases b' <;> rfl] at T
  have L := oneSidedNest_then (oneSidedNest_then (oneSidedNest_cross (doorCuts_branch K P hB hi' m1)) T (U := doorInnerTail N S (i + 1)) (fun _ h => Or.inr h) fun _ _ => le_rfl) (oneSidedNest_cross (doorCuts_branch K P hB hi' m2).symm)
    (U := doorInnerTail N S (i + 1)) (fun _ h => Or.inl h) fun _ _ => le_rfl
  refine oneSidedNest_insert (doorCuts_go (l := l) (r := r) P hB hi'.le x) L ((P i hi'.le).port a) (fun _ h => doorInner_tail_step h) fun w _ => ?_
  rw [doorCuts_rest_step hi' w, Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) b')]
  have := hk (doorCutsX p q i w)
  unfold doorCutsX at this ⊢
  linarith

/-- **One step of a round trip that leaves at one port and comes back at the other one.** -/
theorem doorCuts_round_step_two {C : ℕ → (Bool → Bool → ℝ) → ℝ} {k : (Bool → Bool → ℝ) → ℝ} {i : ℕ} (hi' : i < N)
    (h : ∀ X : Bool → Bool → ℝ, ∀ a, ∃ b b', (κ i).mask a b = true ∧ (κ i).mask (!a) b' = true ∧ DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) (b ^^ b') b ∧ X a b + X (!a) b' ≤ k X) (x : Bool) :
    DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (!(l i ^^ r i)) x := by
  refine (doorCuts_after (l := l) (r := r) P hB hi' x (k := k) (C := doorCutsRest N p q l r F R C (i + 1)) fun X => ?_).mono (fun _ h => h) subset_rfl fun w _ => (doorCuts_rest_step hi' w).ge
  obtain ⟨b, b', m1, m2, T, hc⟩ := h X (x ^^ (l i ^^ r i))
  unfold DoorCutsRoundTail at T
  rw [show (b ^^ (b ^^ b')) = b' by cases b <;> cases b' <;> rfl] at T
  rw [show (x ^^ !(l i ^^ r i)) = !(x ^^ (l i ^^ r i)) by cases x <;> cases l i <;> cases r i <;> rfl]
  refine oneSidedNest_then (oneSidedNest_then (oneSidedNest_cross (doorCuts_branch K P hB hi' m1)) (T.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl) (U := doorInnerTail N S (i + 1)) (fun _ h => Or.inr h) fun _ _ => le_rfl)
    (oneSidedNest_cross (doorCuts_branch K P hB hi' m2).symm) (fun _ h => Or.inl h) fun w hw => ?_
  rw [Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) b')]
  rw [← hw.2] at hc
  unfold doorCutsX at hc ⊢
  linarith

end Row

/-! ### All cuts of a row -/

/-- A cut that is no pair comes in the run of part `i`, at or behind cut `i`. -/
def DoorCutsAft (N : ℕ) (κ : ℕ → DoorCutsKind) (i : ℕ) : Prop := ∃ j, i ≤ j ∧ j < N ∧ κ j ≠ .pair ∧ ∀ t, i ≤ t → t ≤ j → ¬ (κ t).Solo

theorem doorCuts_solos_step {i : ℕ} (hi' : i < N) : ((κ i).Solo → doorCutsSolos N κ i = 1 + doorCutsSolos N κ (i + 1)) ∧ (¬ (κ i).Solo → doorCutsSolos N κ i = doorCutsSolos N κ (i + 1)) := by
  unfold doorCutsSolos
  rw [Finset.sum_eq_sum_Ico_succ_bot hi']
  exact ⟨fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right h, zero_add]⟩

/-- One more cut before the others. -/
theorem doorCuts_extend {Φ : ℕ → ℕ → ((Bool → Bool → ℝ) → ℝ) → Prop} {C : ℕ → (Bool → Bool → ℝ) → ℝ} {E : ℕ → ℕ} {i e : ℕ} {k : (Bool → Bool → ℝ) → ℝ} (hi' : i < N) (h : ∀ j, i + 1 ≤ j → j < N → Φ j (E j) (C j)) (h' : Φ i e k) :
    (∀ j, i ≤ j → j < N → Φ j (Function.update E i e j) (Function.update C i k j)) ∧ ∑ j ∈ Finset.Ico i N, Function.update E i e j = e + ∑ j ∈ Finset.Ico (i + 1) N, E j := by
  constructor
  · intro j h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · rw [Function.update_self, Function.update_self]; exact h'
    · rw [Function.update_of_ne h1.ne', Function.update_of_ne h1.ne']; exact h j h1 h2
  · rw [Finset.sum_eq_sum_Ico_succ_bot hi', Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (by have := Finset.mem_Ico.1 hj; omega)])

theorem DoorCutsAft.step {i : ℕ} (h : DoorCutsAft N κ (i + 1)) (hs : ¬ (κ i).Solo) : DoorCutsAft N κ i := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  refine ⟨j, by omega, h2, h3, fun t t1 t2 => ?_⟩
  rcases t1.eq_or_lt with rfl | t1
  exacts [hs, h4 t t1 t2]

/-- In the run of a lone three-link cut no other cut is open but the pairs. -/
theorem DoorCutsLone.not_aft {i : ℕ} (h : DoorCutsLone N κ i) : ¬ DoorCutsAft N κ (i + 1) := fun ⟨j, h1, h2, h3, h4⟩ => by
  refine h3 (h.2 j h2 (by omega) fun t t1 t2 => ?_)
  rw [min_eq_right (by omega)] at t1
  rw [max_eq_left (by omega)] at t2
  rcases t1.eq_or_lt with rfl | t1
  · obtain ⟨u, v, e⟩ := h.1
    rintro ⟨a, b, e'⟩
    rw [e] at e'; cases e'
  · exact h4 t t1 t2

theorem doorCuts_not_solo {κ : DoorCutsKind} : (κ = .pair ∨ κ = .full ∨ κ.Tri) → ¬ κ.Solo := by
  rintro (rfl | rfl | ⟨u, v, rfl⟩) ⟨a, b, h⟩ <;> cases h

theorem doorCuts_kinds (κ : DoorCutsKind) : κ.Solo ∨ κ = .pair ∨ κ = .full ∨ κ.Tri := by
  cases κ with
  | one a b => exact Or.inl ⟨a, b, rfl⟩
  | pair => exact Or.inr (Or.inl rfl)
  | full => exact Or.inr (Or.inr (Or.inl rfl))
  | three u v => exact Or.inr (Or.inr (Or.inr ⟨u, v, rfl⟩))

/-- A port that not all ports of the other side are joined to. -/
theorem doorCuts_three_of {κ : DoorCutsKind} {x : Bool} (hk : κ = .full ∨ κ.Tri) (h : ¬ ∀ a, κ.mask a x = true) : ∃ u, κ = .three u x := by
  rcases hk with rfl | ⟨u, v, rfl⟩
  · exact absurd (fun _ => rfl) h
  · refine ⟨u, ?_⟩
    by_cases e : x = v
    · rw [e]
    · exact absurd (fun a => by simp [DoorCutsKind.mask, e]) h

theorem doorCuts_pen_of (h : ¬ DoorCutsLone N κ i) : doorCutsPen N κ o l r i = 0 := by unfold doorCutsPen; exact ite_eq_right fun c => h c.1

/-- **The walk through a whole row**: there are prices of all cuts, and fewer cuts without a choice than single links. -/
theorem doorCuts_walk (K : DoorCutsLinks G lo hi N p q o κ) (Z : DoorCutsRuns N κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hB : growthNodes N S ⊆ B) (o0 : 0 < o)
    (N0 : 0 < N) (hN : p N = q N) (T : DoorCutsSides N κ true l r) :
    ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, 0 ≤ j → j < N → DoorCutsWalkCut N κ o l r j (E j) (C j)) ∧ ∑ j ∈ Finset.Ico 0 N, E j + 1 ≤ doorCutsSolos N κ 0 ∧ ∃ x, DoorCutsWalkTail G B lo hi N S p q l r F R C 0 x := by
  have claim : ∀ n i, i + n = N → ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, i ≤ j → j < N → DoorCutsWalkCut N κ o l r j (E j) (C j)) ∧
      ((∑ j ∈ Finset.Ico i N, E j ≤ doorCutsSolos N κ i ∧ (∀ x, DoorCutsWalkTail G B lo hi N S p q l r F R C i x) ∧ (i = N ∨ DoorCutsAft N κ i)) ∨
        (∑ j ∈ Finset.Ico i N, E j + 1 ≤ doorCutsSolos N κ i ∧ (∀ j, i ≤ j → j < N → (∀ t, i ≤ t → t ≤ j → ¬ (κ t).Solo) → κ j ≠ .full) ∧
          ∃ x, DoorCutsWalkTail G B lo hi N S p q l r F R C i x ∧ ((∀ j < i, κ j = .full → ¬ ∀ t, j ≤ t → t < i → ¬ (κ t).Solo) → x = l i)) ∨
        (∑ j ∈ Finset.Ico i N, E j ≤ doorCutsSolos N κ i ∧ DoorCutsWalkTail G B lo hi N S p q l r F R C i (l i) ∧ DoorCutsAft N κ i ∧ ∀ j < i, (∀ t, j ≤ t → t < i → ¬ (κ t).Solo) → κ j = .pair)) := by
    intro n
    induction n with
    | zero =>
      rintro i rfl
      refine ⟨fun _ _ => 0, fun _ => 0, fun j h1 h2 => by omega, Or.inl ⟨by simp, fun x => ?_, Or.inl rfl⟩⟩
      have h := doorCuts_go (l := l) (r := r) P hB (Nat.le_add_right i 0) x
      simp only [Nat.add_zero] at *
      unfold DoorCutsWalkTail
      rw [doorInner_tail_last]
      rw [← hN, doorInner_port_self, doorInner_port_self] at *
      exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp [doorCutsRest]
    | succ n ih =>
      intro i hin
      have hi' : i < N := by omega
      obtain ⟨C, E, ok, st⟩ := ih (i + 1) (by omega)
      obtain ⟨t1, t2⟩ := T i hi'
      have solo := doorCuts_solos_step (κ := κ) hi'
      have back : ∀ {a b : Bool}, ((a ^^ (l i ^^ r i)) ^^ (l i ^^ r i)) = a := fun {a _} => by cases a <;> cases l i <;> cases r i <;> rfl
      have lr : (l i ^^ (l i ^^ r i)) = r i := by cases l i <;> cases r i <;> rfl
      rcases doorCuts_kinds (κ i) with ⟨a, b, hk⟩ | hk | hk
      · -- a single link
        have hs : (κ i).Solo := ⟨a, b, hk⟩
        obtain ⟨e1, e2⟩ := t1 a b hk
        rw [Bool.true_and] at e1 e2
        have tb : DoorCutsWalkTail G B lo hi N S p q l r F R C (i + 1) b ∧ ∑ j ∈ Finset.Ico (i + 1) N, E j ≤ doorCutsSolos N κ (i + 1) := by
          rcases st with ⟨s1, s2, -⟩ | ⟨s1, -, x, s2, s3⟩ | ⟨s1, s2, -, -⟩
          · exact ⟨s2 b, s1⟩
          · have := s3 fun j hj _ h => h i (by omega) (by omega) hs
            rw [this, e2] at s2
            exact ⟨s2, by omega⟩
          · rw [e2] at s2; exact ⟨s2, s1⟩
        obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorCutsWalkCut N κ o l r) (e := 0) (k := fun x => x a b) hi' ok ⟨fun a' b' h => by rw [hk] at h; cases h; exact ⟨rfl, fun _ => rfl⟩, fun h => absurd hs h⟩
        refine ⟨_, _, x1, Or.inr (Or.inl ⟨by rw [x2, solo.1 hs]; omega, fun j h1 _ h => absurd hs (h i le_rfl h1), l i, ?_, fun _ => rfl⟩)⟩
        exact doorCuts_walk_step K P hB hi' fun X => ⟨b, by rw [lr, e1, hk]; simp [DoorCutsKind.mask], tb.1, by rw [lr, e1]⟩
      · -- a pair
        have hs := doorCuts_not_solo (Or.inl hk)
        have nl : ¬ DoorCutsLone N κ i := fun h => by obtain ⟨u, v, e⟩ := h.1; rw [hk] at e; cases e
        obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorCutsWalkCut N κ o l r) (e := 0) (k := fun x => max (doorCutsLow (κ i) x false) (doorCutsLow (κ i) x true)) hi' ok
          ⟨fun a' b' h => absurd ⟨a', b', h⟩ hs, fun _ x hx => by rw [doorCuts_pen_of nl, Nat.cast_zero]; exact doorCuts_walk_low hs hx o0 nl⟩
        have m : ∀ a, (κ i).mask a a = true := fun a => by rw [hk]; simp [DoorCutsKind.mask]
        have low : ∀ X : Bool → Bool → ℝ, ∀ a, X a a ≤ max (doorCutsLow (κ i) X false) (doorCutsLow (κ i) X true) := fun X a => by
          rw [hk]; cases a <;> simp [doorCutsLow, DoorCutsKind.mask]
        have go : ∀ {x}, DoorCutsWalkTail G B lo hi N S p q l r F R C (i + 1) (x ^^ (l i ^^ r i)) → DoorCutsWalkTail G B lo hi N S p q l r F R (Function.update C i fun x => max (doorCutsLow (κ i) x false) (doorCutsLow (κ i) x true)) i x :=
          fun {x} h => doorCuts_walk_step K P hB hi' fun X => ⟨_, m _, h, low X _⟩
        have ext : ∀ {j}, j < i → (∀ t, j ≤ t → t < i → ¬ (κ t).Solo) → ∀ t, j ≤ t → t < i + 1 → ¬ (κ t).Solo := fun {j} _ h t h1 h2 => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
          exacts [h t h1 h2, hs]
        refine ⟨_, _, x1, ?_⟩
        rw [x2, solo.2 hs, zero_add]
        rcases st with ⟨s1, s2, s3⟩ | ⟨s1, sf, x, s2, s3⟩ | ⟨s1, s2, s4, s3⟩
        · refine Or.inl ⟨s1, fun x => go (s2 _), Or.inr ?_⟩
          rcases s3 with rfl | s3
          · exact absurd Z.last hs
          · exact s3.step hs
        · refine Or.inr (Or.inl ⟨s1, fun j h1 h2 h3 => ?_, x ^^ (l i ^^ r i), go (by rw [back (b := false)]; exact s2), fun h => ?_⟩)
          · rcases h1.eq_or_lt with rfl | h1
            · rw [hk]; simp
            · exact sf j h1 h2 fun t t1 t2 => h3 t (by omega) t2
          · rw [s3 fun j hj hf hh => ?_, ← t2 hk]
            · cases l i <;> cases r i <;> rfl
            · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
              · exact h j hj hf fun t h1 h2 => hh t h1 (by omega)
              · rw [hk] at hf; cases hf
        · refine Or.inr (Or.inr ⟨s1, go (by rw [lr, t2 hk]; exact s2), s4.step hs, fun j hj h => s3 j (by omega) (ext hj h)⟩)
      · -- a full cut or a cut with three links
        have hs := doorCuts_not_solo (Or.inr hk)
        have np : κ i ≠ .pair := fun e => by rw [e] at hk; rcases hk with h | ⟨u, v, h⟩ <;> cases h
        have aft : DoorCutsAft N κ i := ⟨i, le_rfl, hi', np, fun t t1 t2 => by rw [show t = i by omega]; exact hs⟩
        rcases st with ⟨s1, s2, s3⟩ | ⟨s1, sf, x, s2, s3⟩ | ⟨-, -, -, s3⟩
        · -- the robot has a choice
          have nl : ¬ DoorCutsLone N κ i := fun h => by
            rcases s3 with rfl | s3
            exacts [hs Z.last, h.not_aft s3]
          obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorCutsWalkCut N κ o l r) (e := 0) (k := fun x => max (doorCutsLow (κ i) x false) (doorCutsLow (κ i) x true)) hi' ok
            ⟨fun a' b' h => absurd ⟨a', b', h⟩ hs, fun _ x hx => by rw [doorCuts_pen_of nl, Nat.cast_zero]; exact doorCuts_walk_low hs hx o0 nl⟩
          refine ⟨_, _, x1, Or.inl ⟨by rw [x2, solo.2 hs, zero_add]; exact s1, fun x => doorCuts_walk_step K P hB hi' fun X => ?_, Or.inr aft⟩⟩
          obtain ⟨b, m, hb⟩ := doorCuts_low_get hs X (x ^^ (l i ^^ r i))
          refine ⟨b, m, s2 b, hb.le.trans ?_⟩
          cases x ^^ (l i ^^ r i)
          exacts [le_max_left _ _, le_max_right _ _]
        · by_cases L : DoorCutsLone N κ i
          · -- a lone cut with three links: the sides are given
            obtain ⟨u, v, e⟩ := L.1
            have hx : x = l (i + 1) := s3 fun j hj hf hh => by
              rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
              · have := L.2 j (by omega) (by omega) fun t t1 t2 => hh t (by rwa [min_eq_left (by omega)] at t1) (by rw [max_eq_right (by omega)] at t2; omega)
                rw [hf] at this; cases this
              · rw [e] at hf; cases hf
            rw [hx] at s2
            have tame : ∀ j < i, (∀ t, j ≤ t → t < i → ¬ (κ t).Solo) → κ j = .pair := fun j hj h => L.2 j (by omega) (by omega) fun t t1 t2 => by
              rw [min_eq_left (by omega)] at t1
              rw [max_eq_right (by omega)] at t2
              rcases t2.eq_or_lt with rfl | t2
              exacts [hs, h t t1 t2]
            by_cases bad : r i = u ∧ l (i + 1) = v
            · obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorCutsWalkCut N κ o l r) (e := 1) (k := fun x => x u (!v) + x (!u) v + x (!u) !v) hi' ok
                ⟨fun a' b' h => absurd ⟨a', b', h⟩ hs, fun _ x hx => by
                  have : doorCutsPen N κ o l r i = 2 * o := by unfold doorCutsPen; exact ite_eq_left ⟨L, by rw [bad.1, bad.2, e]⟩
                  rw [this, Nat.cast_one]
                  rw [e] at hx ⊢
                  exact doorCuts_walk_bad hx o0⟩
              refine ⟨_, _, x1, Or.inr (Or.inr ⟨by rw [x2, solo.2 hs]; omega, doorCuts_walk_step_bad K P hB hi' e (by rw [lr, bad.1]) (bad.2 ▸ s2), aft, tame⟩)⟩
            · have m : (κ i).mask (r i) (l (i + 1)) = true := by rw [e]; simp only [DoorCutsKind.mask, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact not_and_or.1 bad
              obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorCutsWalkCut N κ o l r) (e := 1) (k := fun x => x (r i) (l (i + 1))) hi' ok
                ⟨fun a' b' h => absurd ⟨a', b', h⟩ hs, fun _ x hx => by
                  have : doorCutsPen N κ o l r i = 0 := by unfold doorCutsPen; exact ite_eq_right fun h => bad (by have := h.2; rw [e] at this; cases this; exact ⟨rfl, rfl⟩)
                  rw [this, Nat.cast_one]
                  rw [e] at hx m ⊢
                  exact doorCuts_walk_given hx o0 m⟩
              exact ⟨_, _, x1, Or.inr (Or.inr ⟨by rw [x2, solo.2 hs]; omega, doorCuts_walk_step K P hB hi' fun X => ⟨_, by rw [lr]; exact m, s2, by rw [lr]⟩, aft, tame⟩)⟩
          · by_cases all : ∀ a, (κ i).mask a x = true
            · -- the last cut with a choice of the port before it
              obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorCutsWalkCut N κ o l r) (e := 1) (k := fun X => max (X false x) (X true x)) hi' ok
                ⟨fun a' b' h => absurd ⟨a', b', h⟩ hs, fun _ y hy => by
                  rw [doorCuts_pen_of L, Nat.cast_one]
                  have f := doorCuts_walk_forced hy o0 L
                  have le : max (y false x) (y true x) ≤ 2 * fullCutsBand * o := max_le (hy _ _ (all _)).2 (hy _ _ (all _)).2
                  exact ⟨fun a b m => le.trans (f.link a b m), fun s m1 m2 => by have := f.both s m1 m2; linarith, fun h => absurd h L⟩⟩
              refine ⟨_, _, x1, Or.inl ⟨by rw [x2, solo.2 hs]; omega, fun y => doorCuts_walk_step K P hB hi' fun X => ⟨x, all _, s2, ?_⟩, Or.inr aft⟩⟩
              cases y ^^ (l i ^^ r i)
              exacts [le_max_left _ _, le_max_right _ _]
            · -- a cut with three links, to the port with one link
              obtain ⟨u, e⟩ := doorCuts_three_of hk all
              obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorCutsWalkCut N κ o l r) (e := 0) (k := fun y => y (!u) x) hi' ok
                ⟨fun a' b' h => absurd ⟨a', b', h⟩ hs, fun _ y hy => by
                  rw [doorCuts_pen_of L, Nat.cast_zero]
                  have := @doorCuts_walk_hub (DoorCutsLone N κ i) y o u x (by rw [← e]; exact hy) o0 L
                  rwa [← e] at this⟩
              refine ⟨_, _, x1, Or.inr (Or.inl ⟨by rw [x2, solo.2 hs, zero_add]; exact s1, fun j h1 h2 h3 => ?_, (!u) ^^ (l i ^^ r i), ?_, fun h => ?_⟩)⟩
              · rcases h1.eq_or_lt with rfl | h1
                · rw [e]; simp
                · exact sf j h1 h2 fun t t1 t2 => h3 t (by omega) t2
              · exact doorCuts_walk_step K P hB hi' fun X => ⟨x, by rw [back (b := false), e]; simp [DoorCutsKind.mask], s2, by rw [back (b := false)]⟩
              · obtain ⟨j, hj, hf, hh⟩ := (Z.tri i hi' ⟨u, x, e⟩).resolve_left L
                rcases Nat.lt_trichotomy j i with c | rfl | c
                · exact absurd (fun t t1 t2 => hh t (by rw [min_eq_left (by omega)]; exact t1) (by rw [max_eq_right (by omega)]; omega)) (h j c hf)
                · rw [hf] at e; cases e
                · exact absurd hf (sf j c hj fun t t1 t2 => hh t (by rw [min_eq_right (by omega)]; omega) (by rw [max_eq_left (by omega)]; exact t2))
        · exact absurd (s3 i (by omega) fun t t1 t2 => by rw [show t = i by omega]; exact hs) np
  obtain ⟨C, E, ok, st⟩ := claim N 0 (by omega)
  have no : ¬ DoorCutsAft N κ 0 := fun ⟨_, h1, _, _, h4⟩ => h4 0 le_rfl h1 Z.first
  rcases st with ⟨-, -, s3⟩ | ⟨s1, -, x, s2, -⟩ | ⟨-, -, s3, -⟩
  · exact (s3.resolve_left N0.ne |> no).elim
  · exact ⟨C, E, ok, s1, x, s2⟩
  · exact (no s3).elim

theorem DoorCutsRoundOk.le {κ : DoorCutsKind} {L : Prop} {e c d : ℝ} {x : Bool → Bool → ℝ} (h : DoorCutsRoundOk κ L o e c x) (hd : d ≤ c) : DoorCutsRoundOk κ L o e d x :=
  ⟨fun a b m => hd.trans (h.link a b m), fun s m1 m2 => (by linarith [h.both s m1 m2]), fun hL u v e => (by linarith [h.lone hL u v e])⟩

/-- The price of a round trip with a choice. -/
noncomputable def doorCutsPay (κ : DoorCutsKind) (o : ℝ) (x : Bool → Bool → ℝ) : ℝ := max (doorInnerPay o (doorCutsLow κ x false) (doorCutsLow κ x true)) (doorCutsLow κ x false + doorCutsLow κ x true)

theorem doorCuts_pay_ok {κ : DoorCutsKind} {L : Prop} {e : ℝ} {x : Bool → Bool → ℝ} (hs : ¬ κ.Solo) (hx : DoorCutsNum κ o x) (o0 : 0 < o) (he : 0 ≤ e) (hL : L → 1 ≤ e) : DoorCutsRoundOk κ L o e (doorCutsPay κ o x) x := by
  have a1 := doorCuts_low_num hs hx false
  have a2 := doorCuts_low_num hs hx true
  exact (doorCuts_round_low hs hx o0 he hL).le (max_le le_rfl (doorInner_pay_sum o0 a1.1 a2.1 a1.2 a2.2))

/-- **The round trip through a whole row.** -/
theorem doorCuts_round (K : DoorCutsLinks G lo hi N p q o κ) (Z : DoorCutsRuns N κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hB : growthNodes N S ⊆ B) (o0 : 0 < o)
    (N0 : 0 < N) (hN : p N = q N) (T : DoorCutsSides N κ false l r) :
    ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, 0 ≤ j → j < N → DoorCutsRoundCut N κ o j (E j) (C j)) ∧ ∑ j ∈ Finset.Ico 0 N, E j + 1 ≤ doorCutsSolos N κ 0 ∧ ∃ t, ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C 0 t x := by
  have claim : ∀ n i, i + n = N → ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, i ≤ j → j < N → DoorCutsRoundCut N κ o j (E j) (C j)) ∧
      ((∑ j ∈ Finset.Ico i N, E j ≤ doorCutsSolos N κ i ∧ (∀ t x, DoorCutsRoundTail G B lo hi N S p q l r F R C i t x) ∧ (i = N ∨ DoorCutsAft N κ i)) ∨
        (∑ j ∈ Finset.Ico i N, E j + 1 ≤ doorCutsSolos N κ i ∧ ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C i (l i) x)) := by
    intro n
    induction n with
    | zero =>
      rintro i rfl
      refine ⟨fun _ _ => 0, fun _ => 0, fun j h1 h2 => by omega, Or.inl ⟨by simp, fun t x => ?_, Or.inl rfl⟩⟩
      have h := doorCuts_go (l := l) (r := r) P hB (Nat.le_add_right i 0) x
      simp only [Nat.add_zero] at *
      unfold DoorCutsRoundTail
      rw [doorInner_tail_last]
      rw [← hN, doorInner_port_self, doorInner_port_self] at *
      exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp [doorCutsRest]
    | succ n ih =>
      intro i hin
      have hi' : i < N := by omega
      obtain ⟨C, E, ok, st⟩ := ih (i + 1) (by omega)
      obtain ⟨t1, t2⟩ := T i hi'
      have solo := doorCuts_solos_step (κ := κ) hi'
      have types : ∀ t : Bool, t = (l i ^^ r i) ∨ t = !(l i ^^ r i) := fun t => by cases t <;> cases l i <;> cases r i <;> simp
      by_cases hs : (κ i).Solo
      · obtain ⟨a, b, hk⟩ := hs
        have hs : (κ i).Solo := ⟨a, b, hk⟩
        obtain ⟨e1, e2⟩ := t1 a b hk
        rw [Bool.false_and] at e1 e2
        have tb : DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) (b ^^ b) b ∧ ∑ j ∈ Finset.Ico (i + 1) N, E j ≤ doorCutsSolos N κ (i + 1) := by
          rw [Bool.xor_self]
          rcases st with ⟨s1, s2, -⟩ | ⟨s1, s2⟩
          · exact ⟨s2 _ b, s1⟩
          · rw [e2] at s2; exact ⟨s2 b, by omega⟩
        obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorCutsRoundCut N κ o) (e := 0) (k := fun x => 2 * x a b) hi' ok ⟨fun a' b' h => by rw [hk] at h; cases h; exact ⟨rfl, fun _ => rfl⟩, fun h => absurd hs h⟩
        refine ⟨_, _, x1, Or.inr ⟨by rw [x2, solo.1 hs]; omega, fun x => ?_⟩⟩
        have m : (κ i).mask a b = true := by rw [hk]; simp [DoorCutsKind.mask]
        have := doorCuts_round_step_at K P hB hi' m m tb.1 (k := fun x => 2 * x a b) (fun X => by linarith) x
        rwa [e1, Bool.xor_false] at this
      · -- with a choice of the port behind the cut
        have free : ∀ {e : ℕ}, (DoorCutsLone N κ i → 1 ≤ e) → DoorCutsRoundCut N κ o i e (doorCutsPay (κ i) o) := fun {e} he =>
          ⟨fun a' b' h => absurd ⟨a', b', h⟩ hs, fun _ x hx => doorCuts_pay_ok hs hx o0 (Nat.cast_nonneg _) fun h => by exact_mod_cast he h⟩
        have one : (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) false x) → ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i (doorCutsPay (κ i) o)) i (l i ^^ r i) x := fun h x =>
          doorCuts_round_step_low K P hB o0 hi' hs h (fun X => le_max_left _ _) x
        have sum : ∀ (X : Bool → Bool → ℝ) (a : Bool), doorCutsLow (κ i) X a + doorCutsLow (κ i) X (!a) ≤ doorCutsPay (κ i) o X := fun X a => by
          refine le_trans (le_of_eq ?_) (le_max_right _ _)
          cases a
          exacts [rfl, add_comm _ _]
        rcases st with ⟨s1, s2, s3⟩ | ⟨s1, s2⟩
        · have nl : ¬ DoorCutsLone N κ i := fun h => by
            rcases s3 with rfl | s3
            exacts [hs Z.last, h.not_aft s3]
          obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorCutsRoundCut N κ o) (e := 0) hi' ok (free fun h => absurd h nl)
          refine ⟨_, _, x1, Or.inl ⟨by rw [x2, solo.2 hs, zero_add]; exact s1, fun t x => ?_, Or.inr ?_⟩⟩
          · rcases types t with rfl | rfl
            · exact one (s2 _) x
            · refine doorCuts_round_step_two K P hB hi' (fun X a => ?_) x
              obtain ⟨b, m, hb⟩ := doorCuts_low_get hs X a
              obtain ⟨b', m', hb'⟩ := doorCuts_low_get hs X !a
              exact ⟨b, b', m, m', s2 _ _, by rw [hb, hb']; exact sum X a⟩
          · rcases s3 with rfl | s3
            · exact absurd Z.last hs
            · exact s3.step hs
        · by_cases hk : κ i = .pair
          · have nl : ¬ DoorCutsLone N κ i := fun h => by obtain ⟨u, v, e⟩ := h.1; rw [hk] at e; cases e
            obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorCutsRoundCut N κ o) (e := 0) hi' ok (free fun h => absurd h nl)
            refine ⟨_, _, x1, Or.inr ⟨by rw [x2, solo.2 hs, zero_add]; exact s1, ?_⟩⟩
            rw [← t2 hk] at s2
            cases hr : r i
            · rw [hr] at s2
              have := one s2
              rwa [hr, Bool.xor_false] at this
            · rw [hr] at s2
              have : ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i (doorCutsPay (κ i) o)) i (!(l i ^^ r i)) x := doorCuts_round_step_two K P hB hi' fun X a => by
                have m : ∀ a, (κ i).mask a a = true := fun a => by rw [hk]; simp [DoorCutsKind.mask]
                refine ⟨a, !a, m _, m _, by rw [show (a ^^ !a) = true by cases a <;> rfl]; exact s2 a, ?_⟩
                have low : ∀ a, X a a = doorCutsLow (κ i) X a := fun a => by rw [hk]; cases a <;> simp [doorCutsLow, DoorCutsKind.mask]
                rw [low, low]; exact sum X a
              rw [hr] at this
              simpa using this
          · -- the port behind the cut is given: both types of round trips
            have hk' : κ i = .full ∨ (κ i).Tri := ((doorCuts_kinds (κ i)).resolve_left hs).resolve_left hk
            have aft : DoorCutsAft N κ i := ⟨i, le_rfl, hi', hk, fun t t1 t2 => by rw [show t = i by omega]; exact hs⟩
            have row : ∃ a, (κ i).mask a false = true ∧ (κ i).mask a true = true := by
              rcases hk' with e | ⟨u, v, e⟩ <;> rw [e]
              · exact ⟨false, rfl, rfl⟩
              · exact ⟨!u, by simp [DoorCutsKind.mask], by simp [DoorCutsKind.mask]⟩
            have col : ∃ b, (κ i).mask false b = true ∧ (κ i).mask true b = true := by
              rcases hk' with e | ⟨u, v, e⟩ <;> rw [e]
              · exact ⟨false, rfl, rfl⟩
              · exact ⟨!v, by simp [DoorCutsKind.mask], by simp [DoorCutsKind.mask]⟩
            have done : ∀ k : (Bool → Bool → ℝ) → ℝ, (∀ x, DoorCutsNum (κ i) o x → DoorCutsRoundOk (κ i) (DoorCutsLone N κ i) o 1 (k x) x) → (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (l i ^^ r i) x) →
                (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (!(l i ^^ r i)) x) → ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, i ≤ j → j < N → DoorCutsRoundCut N κ o j (E j) (C j)) ∧
                ((∑ j ∈ Finset.Ico i N, E j ≤ doorCutsSolos N κ i ∧ (∀ t x, DoorCutsRoundTail G B lo hi N S p q l r F R C i t x) ∧ (i = N ∨ DoorCutsAft N κ i)) ∨
                  (∑ j ∈ Finset.Ico i N, E j + 1 ≤ doorCutsSolos N κ i ∧ ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C i (l i) x)) := fun k h0 h1 h2 => by
              obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorCutsRoundCut N κ o) (e := 1) (k := k) hi' ok ⟨fun a' b' h => absurd ⟨a', b', h⟩ hs, fun _ x hx => by rw [Nat.cast_one]; exact h0 x hx⟩
              refine ⟨_, _, x1, Or.inl ⟨by rw [x2, solo.2 hs]; omega, fun t x => ?_, Or.inr aft⟩⟩
              rcases types t with rfl | rfl
              exacts [h1 x, h2 x]
            obtain ⟨a, a1, a2⟩ := row
            obtain ⟨b, b1, b2⟩ := col
            cases hl : l (i + 1)
            · rw [hl] at s2
              refine done (fun x => max (doorCutsPay (κ i) o x) (x false b + x true b)) (fun x hx => (doorCuts_pay_ok hs hx o0 zero_le_one fun _ => le_rfl).max (doorCuts_round_col hx o0 b1 b2))
                (doorCuts_round_step_low K P hB o0 hi' hs s2 fun X => (le_max_left _ _).trans (le_max_left _ _)) (doorCuts_round_step_two K P hB hi' fun X c => ?_)
              have m : ∀ c, (κ i).mask c b = true := fun c => by cases c; exacts [b1, b2]
              refine ⟨b, b, m _, m _, by rw [Bool.xor_self]; exact s2 b, le_trans (le_of_eq ?_) (le_max_right _ _)⟩
              cases c
              exacts [rfl, add_comm _ _]
            · rw [hl] at s2
              refine done (fun x => max (x a false + x a true) (doorCutsCross (κ i) x)) (fun x hx => (doorCuts_round_row hx o0 a1 a2).max (doorCuts_round_cross hs hx o0))
                (doorCuts_round_step_at K P hB hi' a1 a2 (s2 false) fun X => le_max_left _ _) (doorCuts_round_step_two K P hB hi' fun X c => ?_)
              obtain ⟨s, m1, m2, h⟩ := doorCuts_cross_get hs X c
              exact ⟨s, !s, m1, m2, by rw [show (s ^^ !s) = true by cases s <;> rfl]; exact s2 s, h.trans (le_max_right _ _)⟩
  obtain ⟨C, E, ok, st⟩ := claim N 0 (by omega)
  have no : ¬ DoorCutsAft N κ 0 := fun ⟨_, h1, _, _, h4⟩ => h4 0 le_rfl h1 Z.first
  rcases st with ⟨-, -, s3⟩ | ⟨s1, s2⟩
  · exact (s3.resolve_left N0.ne |> no).elim
  · exact ⟨C, E, ok, s1, _, s2⟩

end Plans

/-! ## The row from the other end -/

section Rev

variable {V : Type} {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {p q : ℕ → V} {κ : ℕ → DoorCutsKind} {l r : ℕ → Bool} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {c : Bool} {o : ℝ}

theorem DoorCutsWalkOk.rev {κ : DoorCutsKind} {L L' : Prop} {e π c : ℝ} {x : Bool → Bool → ℝ} (h : DoorCutsWalkOk κ.rev L' o e π c fun a b => x b a) (hL : L → L') : DoorCutsWalkOk κ L o e π c x := by
  refine ⟨fun a b m => h.link b a (by rw [doorCuts_mask_rev]; exact m), fun s m1 m2 => ?_, fun g u v e => ?_⟩
  · have := h.both s (by rw [doorCuts_mask_rev]; cases s; exacts [m1, m2]) (by rw [doorCuts_mask_rev]; cases s; exacts [m2, m1])
    cases s <;> simp only [Bool.not_false, Bool.not_true] at * <;> linarith
  · have := h.lone (hL g) v u (by rw [e]; rfl)
    linarith

theorem DoorCutsRoundOk.rev {κ : DoorCutsKind} {L L' : Prop} {e c : ℝ} {x : Bool → Bool → ℝ} (h : DoorCutsRoundOk κ.rev L' o e c fun a b => x b a) (hL : L → L') : DoorCutsRoundOk κ L o e c x := by
  refine ⟨fun a b m => h.link b a (by rw [doorCuts_mask_rev]; exact m), fun s m1 m2 => ?_, fun g u v e => ?_⟩
  · have := h.both s (by rw [doorCuts_mask_rev]; cases s; exacts [m1, m2]) (by rw [doorCuts_mask_rev]; cases s; exacts [m2, m1])
    cases s <;> simp only [Bool.not_false, Bool.not_true] at * <;> linarith
  · have := h.lone (hL g) v u (by rw [e]; rfl)
    linarith

/-- The kinds of the cuts read from the other end. -/
def doorCutsBack (N : ℕ) (κ : ℕ → DoorCutsKind) (j : ℕ) : DoorCutsKind := (κ (N - 1 - j)).rev

theorem doorCuts_rev_eq {κ κ' : DoorCutsKind} : κ.rev = κ' ↔ κ = κ'.rev := by
  constructor
  · rintro rfl; cases κ <;> rfl
  · rintro rfl; cases κ' <;> rfl

theorem DoorCutsLinks.rev (K : DoorCutsLinks G lo hi N p q o κ) : DoorCutsLinks G lo hi N (fun j => p (N - j)) (fun j => q (N - j)) o (doorCutsBack N κ) := by
  have e : ∀ {i}, i < N → N - i = N - 1 - i + 1 ∧ N - (i + 1) = N - 1 - i ∧ N - 1 - i < N := fun hi => ⟨by omega, by omega, by omega⟩
  refine ⟨fun i hi' a b h => ?_, fun i hi' a b h => ?_⟩ <;> obtain ⟨e1, e2, e3⟩ := e hi'
  · simp only [e1, e2]
    unfold doorCutsBack at h
    rw [doorCuts_mask_rev] at h
    exact (K.adj _ e3 b a h).symm
  · simp only [e1, e2] at h ⊢
    rw [Sym2.eq_swap]; exact K.num _ e3 b a h.symm

theorem DoorCutsSides.rev (T : DoorCutsSides N κ c l r) : DoorCutsSides N (doorCutsBack N κ) c (fun j => r (N - j)) fun j => l (N - j) := by
  intro i hi'
  have e1 : N - i = N - 1 - i + 1 := by omega
  have e2 : N - (i + 1) = N - 1 - i := by omega
  obtain ⟨a, b⟩ := T (N - 1 - i) (by omega)
  simp only [e1, e2]
  unfold doorCutsBack
  exact ⟨fun u v h => (a v u (doorCuts_rev_eq.1 h)).symm, fun h => (b (doorCuts_rev_eq.1 h)).symm⟩

theorem doorCuts_same_back {i j : ℕ} (hi' : i < N) (hj : j < N) (h : DoorCutsSame κ (N - 1 - i) (N - 1 - j)) : DoorCutsSame (doorCutsBack N κ) i j := fun t t1 t2 => by
  unfold doorCutsBack
  rw [doorCuts_solo_rev]
  exact h _ (by omega) (by omega)

theorem doorCuts_back_back {i : ℕ} (hi' : i < N) : doorCutsBack N (doorCutsBack N κ) i = κ i := by
  unfold doorCutsBack
  rw [show N - 1 - (N - 1 - i) = i by omega]
  cases κ i <;> rfl

theorem doorCuts_same_fore {i j : ℕ} (hi' : i < N) (hj : j < N) (h : DoorCutsSame (doorCutsBack N κ) (N - 1 - i) (N - 1 - j)) : DoorCutsSame κ i j := fun t t1 t2 => by
  have := h (N - 1 - t) (by omega) (by omega)
  unfold doorCutsBack at this
  rwa [doorCuts_solo_rev, show N - 1 - (N - 1 - t) = t by omega] at this

/-- A lone three-link cut is one from the other end. -/
theorem DoorCutsLone.back {j : ℕ} (hj : j < N) (h : DoorCutsLone N κ j) : DoorCutsLone N (doorCutsBack N κ) (N - 1 - j) := by
  refine ⟨by unfold doorCutsBack; rw [doorCuts_tri_rev, show N - 1 - (N - 1 - j) = j by omega]; exact h.1, fun i hi' ne s => ?_⟩
  have := h.2 (N - 1 - i) (by omega) (by omega) (doorCuts_same_fore (by omega) hj (by rwa [show N - 1 - (N - 1 - i) = i by omega]))
  unfold doorCutsBack; rw [this]; rfl

theorem DoorCutsLone.fore {j : ℕ} (hj : j < N) (h : DoorCutsLone N (doorCutsBack N κ) j) : DoorCutsLone N κ (N - 1 - j) := by
  refine ⟨by have := h.1; unfold doorCutsBack at this; rwa [doorCuts_tri_rev] at this, fun i hi' ne s => ?_⟩
  have := h.2 (N - 1 - i) (by omega) (by omega) (doorCuts_same_back (by omega) hj (by rwa [show N - 1 - (N - 1 - i) = i by omega]))
  unfold doorCutsBack at this
  rw [show N - 1 - (N - 1 - i) = i by omega] at this
  exact doorCuts_rev_eq.1 this

theorem DoorCutsRuns.rev (Z : DoorCutsRuns N κ) : DoorCutsRuns N (doorCutsBack N κ) := by
  refine ⟨?_, ?_, fun j hj h => ?_⟩
  · unfold doorCutsBack; rw [doorCuts_solo_rev]; exact Z.last
  · unfold doorCutsBack; rw [doorCuts_solo_rev, Nat.sub_self]; exact Z.first
  · unfold doorCutsBack at h
    rw [doorCuts_tri_rev] at h
    rcases Z.tri _ (by omega) h with L | ⟨i, hi', e, s⟩
    · have := L.back (by omega)
      rw [show N - 1 - (N - 1 - j) = j by omega] at this
      exact Or.inl this
    · exact Or.inr ⟨N - 1 - i, by omega, by unfold doorCutsBack; rw [show N - 1 - (N - 1 - i) = i by omega, e]; rfl, doorCuts_same_back (by omega) hj (by rwa [show N - 1 - (N - 1 - i) = i by omega])⟩

theorem doorCuts_solos_rev : doorCutsSolos N (doorCutsBack N κ) 0 = doorCutsSolos N κ 0 := by
  unfold doorCutsSolos
  rw [← Finset.range_eq_Ico, ← Finset.sum_range_reflect _ N]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  have e : (doorCutsBack N κ (N - 1 - j)).Solo ↔ (κ j).Solo := by unfold doorCutsBack; rw [doorCuts_solo_rev, show N - 1 - (N - 1 - j) = j by omega]
  by_cases h : (κ j).Solo
  · rw [ite_eq_left h]; exact ite_eq_left (e.2 h)
  · rw [ite_eq_right h]; exact ite_eq_right fun h' => h (e.1 h')

theorem doorCuts_pen_rev {j : ℕ} (hj : j < N) : doorCutsPen N (doorCutsBack N κ) o (fun j => r (N - j)) (fun j => l (N - j)) (N - 1 - j) = doorCutsPen N κ o l r j := by
  have e1 : N - (N - 1 - j) = j + 1 := by omega
  have e2 : N - (N - 1 - j + 1) = j := by omega
  have e3 : N - 1 - (N - 1 - j) = j := by omega
  have e : (DoorCutsLone N (doorCutsBack N κ) (N - 1 - j) ∧ doorCutsBack N κ (N - 1 - j) = .three (l (N - (N - 1 - j))) (r (N - (N - 1 - j + 1)))) ↔ DoorCutsLone N κ j ∧ κ j = .three (r j) (l (j + 1)) := by
    refine and_congr ⟨fun h => by have := h.fore (by omega); rwa [e3] at this, fun h => h.back hj⟩ ?_
    rw [e1, e2]
    unfold doorCutsBack
    rw [e3, doorCuts_rev_eq]
    rfl
  unfold doorCutsPen
  by_cases h : DoorCutsLone N κ j ∧ κ j = .three (r j) (l (j + 1))
  · rw [ite_eq_left h]; exact ite_eq_left (e.2 h)
  · rw [ite_eq_right h]; exact ite_eq_right fun h' => h (e.1 h')

theorem doorCuts_rest_rev {C : ℕ → (Bool → Bool → ℝ) → ℝ} (w : Sym2 V → ℝ) :
    doorCutsRest N (fun j => p (N - j)) (fun j => q (N - j)) (fun j => r (N - j)) (fun j => l (N - j)) (fun j => F (N - j)) (fun j => R (N - j)) C 0 w = doorCutsRest N p q l r F R (fun j x => C (N - 1 - j) fun a b => x b a) 0 w := by
  unfold doorCutsRest
  rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico, ← growth_sum_rev N fun j => doorInnerMode F R l r j w, ← Finset.sum_range_reflect _ N]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by simp only [doorInnerMode, eq_comm]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    refine congrArg _ (funext fun a => funext fun b => ?_)
    unfold doorCutsX
    simp only [show N - (N - 1 - j) = j + 1 by omega, show N - (N - 1 - j + 1) = j by omega]
    rw [Sym2.eq_swap]

variable [DecidableEq V] {B : Finset V} {S : ℕ → Finset V} {H g Q : ℕ → ℝ} {l' r' : ℕ → Bool}

/-- **All plans of a row**: a walk from each end, and a round trip from each end.  The prices of the cuts may depend on the end. -/
theorem doorCuts_plans (K : DoorCutsLinks G lo hi N p q o κ) (Z : DoorCutsRuns N κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (o0 : 0 < o)
    (N0 : 0 < N) (h0 : p 0 = q 0) (hN : p N = q N) (T : DoorCutsSides N κ true l r) (T' : DoorCutsSides N κ false l' r') :
    ∀ a : Bool, (∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j < N, DoorCutsWalkCut N κ o l r j (E j) (C j)) ∧ ∑ j ∈ Finset.range N, E j + 1 ≤ doorCutsSolos N κ 0 ∧
        ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (bif a then p N else p 0) (bif a then p 0 else p N) (growthNodes N S) (doorCutsRest N p q l r F R C 0)) ∧
      ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j < N, DoorCutsRoundCut N κ o j (E j) (C j)) ∧ ∑ j ∈ Finset.range N, E j + 1 ≤ doorCutsSolos N κ 0 ∧
        ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (bif a then p N else p 0) (bif a then p N else p 0) (growthNodes N S) (doorCutsRest N p q l' r' F R C 0) := by
  have wide : ∀ {B : Finset V} {a b : V} {C : (Sym2 V → ℝ) → ℝ}, growthNodes N S ⊆ B → GrowthPlan G (growthNodes N S) (GrowthOk G (growthNodes N S) lo hi) a b (growthNodes N S) C → GrowthPlan G B (GrowthOk G B lo hi) a b (growthNodes N S) C :=
    fun {B a b C} hB h => fullCuts_plan_sub h (fun x y hxy => ⟨hxy.1, hB hxy.2.1, hB hxy.2.2⟩) hB fun w hw x y hxy => hw x y ⟨hxy.1, hB hxy.2.1, hB hxy.2.2⟩
  have port0 : ∀ x, doorInnerPort (p 0) (q 0) x = p 0 := fun x => by rw [← h0, doorInner_port_self]
  have portN : ∀ x, doorInnerPort (p N) (q N) x = p N := fun x => by rw [← hN, doorInner_port_self]
  rintro (_ | _)
  · obtain ⟨C, E, c1, c2, x, c3⟩ := doorCuts_walk K Z P subset_rfl o0 N0 hN T
    obtain ⟨C', E', d1, d2, t, d3⟩ := doorCuts_round K Z P subset_rfl o0 N0 hN T'
    have d3 := d3 false
    unfold DoorCutsWalkTail at c3
    unfold DoorCutsRoundTail at d3
    rw [port0, doorInner_tail_zero] at c3
    rw [port0, port0, doorInner_tail_zero] at d3
    rw [← Finset.range_eq_Ico] at c2 d2
    exact ⟨⟨C, E, fun j hj => c1 j (Nat.zero_le _) hj, c2, fun B hB => wide hB c3⟩, C', E', fun j hj => d1 j (Nat.zero_le _) hj, d2, fun B hB => wide hB d3⟩
  · have nodes := firstLinks_nodes_rev N S
    have P' : ∀ i ≤ N, DoorInnerCosts G lo hi (S (N - i)) (p (N - i)) (q (N - i)) (H (N - i)) (g (N - i)) (Q (N - i)) (F (N - i)) (R (N - i)) := fun i _ => P (N - i) (by omega)
    obtain ⟨C, E, c1, c2, x, c3⟩ := doorCuts_walk K.rev Z.rev P' (B := growthNodes N S) nodes.le o0 N0 (by simpa using h0) T.rev
    obtain ⟨C', E', d1, d2, t, d3⟩ := doorCuts_round K.rev Z.rev P' (B := growthNodes N S) nodes.le o0 N0 (by simpa using h0) T'.rev
    have d3 := d3 false
    unfold DoorCutsWalkTail at c3
    unfold DoorCutsRoundTail at d3
    simp only [Nat.sub_zero, Nat.sub_self] at c3 d3
    rw [portN, doorInner_tail_zero, nodes] at c3
    rw [portN, portN, doorInner_tail_zero, nodes] at d3
    rw [← Finset.range_eq_Ico, doorCuts_solos_rev] at c2 d2
    have back : ∀ {j}, j < N → N - 1 - (N - 1 - j) = j := fun hj => by omega
    refine ⟨⟨fun j x => C (N - 1 - j) fun a b => x b a, fun j => E (N - 1 - j), fun j hj => ⟨fun a b h => ?_, fun hs x hx => ?_⟩, by rwa [Finset.sum_range_reflect], fun B hB => wide hB (c3.mono (fun _ h => h) subset_rfl fun w _ => (doorCuts_rest_rev w).le)⟩,
      fun j x => C' (N - 1 - j) fun a b => x b a, fun j => E' (N - 1 - j), fun j hj => ⟨fun a b h => ?_, fun hs x hx => ?_⟩, by rwa [Finset.sum_range_reflect], fun B hB => wide hB (d3.mono (fun _ h => h) subset_rfl fun w _ => (doorCuts_rest_rev w).le)⟩
    · obtain ⟨z1, z2⟩ := (c1 (N - 1 - j) (Nat.zero_le _) (by omega)).1 b a (by unfold doorCutsBack; rw [back hj, h]; rfl)
      exact ⟨z1, fun x => z2 _⟩
    · have := (c1 (N - 1 - j) (Nat.zero_le _) (by omega)).2 (by unfold doorCutsBack; rw [back hj, doorCuts_solo_rev]; exact hs) (fun a b => x b a) (fun a b m => hx b a (by unfold doorCutsBack at m; rwa [back hj, doorCuts_mask_rev] at m))
      rw [doorCuts_pen_rev hj] at this
      have e : doorCutsBack N κ (N - 1 - j) = (κ j).rev := by unfold doorCutsBack; rw [back hj]
      rw [e] at this
      exact this.rev fun h => h.back hj
    · obtain ⟨z1, z2⟩ := (d1 (N - 1 - j) (Nat.zero_le _) (by omega)).1 b a (by unfold doorCutsBack; rw [back hj, h]; rfl)
      exact ⟨z1, fun x => z2 _⟩
    · have := (d1 (N - 1 - j) (Nat.zero_le _) (by omega)).2 (by unfold doorCutsBack; rw [back hj, doorCuts_solo_rev]; exact hs) (fun a b => x b a) (fun a b m => hx b a (by unfold doorCutsBack at m; rwa [back hj, doorCuts_mask_rev] at m))
      have e : doorCutsBack N κ (N - 1 - j) = (κ j).rev := by unfold doorCutsBack; rw [back hj]
      rw [e] at this
      exact this.rev fun h => h.back hj

end Rev

/-! ## Offline: what a tour leaves in the cuts and parts -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {κ : ℕ → DoorCutsKind} {l r : ℕ → Bool}
  {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}

/-- **No other links**: the links of a cut are those of its kind, and the parts beside a cut that is no single link have two ports. -/
structure DoorCutsThin (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (κ : ℕ → DoorCutsKind) : Prop where
  solo : ∀ i < N, ∀ a b, κ i = .one a b → ∀ a' b', G.Adj (doorInnerPort (p i) (q i) a') (doorInnerPort (p (i + 1)) (q (i + 1)) b') →
    doorInnerPort (p i) (q i) a' = doorInnerPort (p i) (q i) a ∧ doorInnerPort (p (i + 1)) (q (i + 1)) b' = doorInnerPort (p (i + 1)) (q (i + 1)) b
  open_ : ∀ i < N, ¬ (κ i).Solo → ∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) → (κ i).mask a b = true
  two : ∀ i < N, ¬ (κ i).Solo → p i ≠ q i ∧ p (i + 1) ≠ q (i + 1)

/-- **`DoorCutsThin` at one cut `i`**, of the kind `κ`. -/
structure DoorCutsThinAt (G : SimpleGraph V) (p q : ℕ → V) (κ : DoorCutsKind) (i : ℕ) : Prop where
  solo : ∀ a b, κ = .one a b → ∀ a' b', G.Adj (doorInnerPort (p i) (q i) a') (doorInnerPort (p (i + 1)) (q (i + 1)) b') →
    doorInnerPort (p i) (q i) a' = doorInnerPort (p i) (q i) a ∧ doorInnerPort (p (i + 1)) (q (i + 1)) b' = doorInnerPort (p (i + 1)) (q (i + 1)) b
  open_ : ¬ κ.Solo → ∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) → κ.mask a b = true
  two : ¬ κ.Solo → p i ≠ q i ∧ p (i + 1) ≠ q (i + 1)

omit [DecidableEq V] in
theorem DoorCutsThin.cut (T : DoorCutsThin G N p q κ) {i : ℕ} (hi' : i < N) : DoorCutsThinAt G p q (κ i) i := ⟨T.solo i hi', T.open_ i hi', T.two i hi'⟩

/-- The passages of the links of cut `i`. -/
def doorCutsN (p q : ℕ → V) (μ : Sym2 V → ℕ) (i : ℕ) (a b : Bool) : ℕ := μ s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b)

/-- What closed tours may save at cut `i`: one number for the part before it, one for the part behind it. -/
noncomputable def doorCutsSave (o : ℝ) (S : ℕ → Finset V) (p q : ℕ → V) (μ : Sym2 V → ℕ) (i : ℕ) : ℝ :=
  (if p i = q i then 0 else doorInnerCap o (closedOut S μ i (p i)) (closedOut S μ i (q i))) + if p (i + 1) = q (i + 1) then 0 else doorInnerCap o (closedInn S μ i (p (i + 1))) (closedInn S μ i (q (i + 1)))

theorem doorCuts_sum_ports {M : Type} [AddCommMonoid M] (f : V → M) {A : Finset V} {p q : V} (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) (h : ∀ x ∈ A, f x ≠ 0 → x = p ∨ x = q) : ∑ x ∈ A, f x = f p + f q := by
  classical
  rw [← Finset.sum_pair ne]
  refine (Finset.sum_subset (fun x hx => ?_) fun x hx hn => ?_).symm
  · rcases Finset.mem_insert.1 hx with rfl | hx
    exacts [hp, Finset.mem_singleton.1 hx ▸ hq]
  · by_contra c
    exact hn (by rcases h x hx c with rfl | rfl <;> simp)

section At

variable {κ : DoorCutsKind} {i : ℕ} (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (T : DoorCutsThinAt G p q κ i)

include C T

/-- **The passages of an open cut.** -/
theorem doorCuts_open_at (hi' : i < N) (hs : ¬ κ.Solo) (w : Sym2 V → ℝ) :
    ((∀ a, closedOut S μ i (doorInnerPort (p i) (q i) a) = doorCutsN p q μ i a false + doorCutsN p q μ i a true) ∧ ∀ b, closedInn S μ i (doorInnerPort (p (i + 1)) (q (i + 1)) b) = doorCutsN p q μ i false b + doorCutsN p q μ i true b) ∧
      closedBetween μ (S i) (S (i + 1)) = doorCutsAll (doorCutsN p q μ i) ∧ closedOver S μ w i = doorCutsOver (doorCutsN p q μ i) (doorCutsX p q i w) ∧ ∀ a b, doorCutsN p q μ i a b ≠ 0 → κ.mask a b = true := by
  obtain ⟨n1, n2⟩ := T.two hs
  have m1 := doorInner_member C hi'.le
  have m2 := doorInner_member C hi'
  have left : ∀ x ∈ S i, ∀ y ∈ S (i + 1), μ s(x, y) ≠ 0 → x = p i ∨ x = q i := fun x hx y hy h => (C.link (Nat.lt_succ_self i) hi' hx hy h).2.2.1
  have right : ∀ x ∈ S i, ∀ y ∈ S (i + 1), μ s(x, y) ≠ 0 → y = p (i + 1) ∨ y = q (i + 1) := fun x hx y hy h => (C.link (Nat.lt_succ_self i) hi' hx hy h).2.2.2
  have out : ∀ {M : Type} [AddCommMonoid M] (f : V → V → M), (∀ x y, f x y ≠ 0 → μ s(x, y) ≠ 0) → ∀ x ∈ S i, ∑ y ∈ S (i + 1), f x y = f x (p (i + 1)) + f x (q (i + 1)) := fun f hf x hx =>
    doorCuts_sum_ports (f x) (m2 false) (m2 true) n2 fun y hy h => right x hx y hy (hf x y h)
  have all : ∀ {M : Type} [AddCommMonoid M] (f : V → V → M), (∀ x y, f x y ≠ 0 → μ s(x, y) ≠ 0) → ∑ x ∈ S i, ∑ y ∈ S (i + 1), f x y = (f (p i) (p (i + 1)) + f (p i) (q (i + 1))) + (f (q i) (p (i + 1)) + f (q i) (q (i + 1))) := fun f hf => by
    have g : ∀ x ∈ S i, ∑ y ∈ S (i + 1), f x y ≠ 0 → x = p i ∨ x = q i := fun x hx h => by
      obtain ⟨y, hy, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact left x hx y hy (hf x y h)
    rw [doorCuts_sum_ports (fun x => ∑ y ∈ S (i + 1), f x y) (m1 false) (m1 true) n1 g, out f hf _ (m1 false), out f hf _ (m1 true)]
    rfl
  refine ⟨⟨fun a => out (fun x y => μ s(x, y)) (fun _ _ h => h) _ (m1 a), fun b => doorCuts_sum_ports (fun x => μ s(x, doorInnerPort (p (i + 1)) (q (i + 1)) b)) (m1 false) (m1 true) n1 fun x hx h => left x hx _ (m2 b) h⟩, ?_, ?_, fun a b h => ?_⟩
  · refine (all (fun x y => μ s(x, y)) fun _ _ h => h).trans ?_
    unfold doorCutsAll; rw [← add_assoc]; rfl
  · refine (all (fun x y => (μ s(x, y) : ℝ) * w s(x, y)) fun x y h e => h (by simp [e])).trans ?_
    unfold doorCutsOver; rw [← add_assoc]; rfl
  · exact T.open_ hs a b (C.link (Nat.lt_succ_self i) hi' (m1 a) (m2 b) h).2.1

/-- **The passages of a single link.** -/
theorem doorCuts_solo_at (hi' : i < N) {a b : Bool} (hk : κ = .one a b) (w : Sym2 V → ℝ) :
    ((∀ x, doorInnerPort (p i) (q i) x ≠ doorInnerPort (p i) (q i) a → closedOut S μ i (doorInnerPort (p i) (q i) x) = 0) ∧
        ∀ x, doorInnerPort (p (i + 1)) (q (i + 1)) x ≠ doorInnerPort (p (i + 1)) (q (i + 1)) b → closedInn S μ i (doorInnerPort (p (i + 1)) (q (i + 1)) x) = 0) ∧
      (closedOut S μ i (doorInnerPort (p i) (q i) a) = closedBetween μ (S i) (S (i + 1)) ∧ closedInn S μ i (doorInnerPort (p (i + 1)) (q (i + 1)) b) = closedBetween μ (S i) (S (i + 1))) ∧
      closedOver S μ w i = closedBetween μ (S i) (S (i + 1)) * doorCutsX p q i w a b := by
  have m1 := doorInner_member C hi'.le
  have m2 := doorInner_member C hi'
  have off : ∀ x ∈ S i, ∀ y ∈ S (i + 1), ¬ (x = doorInnerPort (p i) (q i) a ∧ y = doorInnerPort (p (i + 1)) (q (i + 1)) b) → μ s(x, y) = 0 := fun x hx y hy h => by_contra fun h' => by
    obtain ⟨a', b', h1, h2, h3⟩ := doorInner_support C hi' hx hy h'
    obtain ⟨e1, e2⟩ := T.solo a b hk a' b' h3
    exact h ⟨h1.trans e1, h2.trans e2⟩
  have e : closedBetween μ (S i) (S (i + 1)) = μ s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) := doorInner_sum_one (fun x y => μ s(x, y)) (m1 a) (m2 b) off
  rw [e]
  refine ⟨⟨fun x hx => Finset.sum_eq_zero fun y hy => off _ (m1 x) y hy fun h => hx h.1, fun x hx => Finset.sum_eq_zero fun y hy => off y hy _ (m2 x) fun h => hx h.2⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Finset.sum_eq_single_of_mem _ (m2 b) fun y hy hn => off _ (m1 _) y hy fun h => hn h.2
  · exact Finset.sum_eq_single_of_mem _ (m1 a) fun x hx hn => off x hx _ (m2 _) fun h => hn h.1
  · exact doorInner_sum_one (fun x y => (μ s(x, y) : ℝ) * w s(x, y)) (m1 a) (m2 b) fun x hx y hy h => by rw [off x hx y hy h]; simp

theorem doorCuts_save_open_at (hi' : i < N) (hs : ¬ κ.Solo) : doorCutsSave o S p q μ i = doorCutsCap o (doorCutsN p q μ i) := by
  obtain ⟨n1, n2⟩ := T.two hs
  obtain ⟨⟨h1, h2⟩, -⟩ := doorCuts_open_at C T hi' hs fun _ => 0
  unfold doorCutsSave doorCutsCap
  rw [ite_eq_right n1, ite_eq_right n2, ← h1, ← h1, ← h2, ← h2]; rfl

theorem doorCuts_save_solo_at (hi' : i < N) (hs : κ.Solo) : doorCutsSave o S p q μ i = 0 := by
  obtain ⟨a, b, hk⟩ := hs
  obtain ⟨⟨h1, h2⟩, -⟩ := doorCuts_solo_at C T hi' hk fun _ => 0
  have z1 : (if p i = q i then 0 else doorInnerCap o (closedOut S μ i (p i)) (closedOut S μ i (q i))) = 0 := by
    split_ifs with e
    · rfl
    · refine ite_eq_left ?_
      cases a
      exacts [Or.inr (h1 true fun h => e h.symm), Or.inl (h1 false e)]
  have z2 : (if p (i + 1) = q (i + 1) then 0 else doorInnerCap o (closedInn S μ i (p (i + 1))) (closedInn S μ i (q (i + 1)))) = 0 := by
    split_ifs with e
    · rfl
    · refine ite_eq_left ?_
      cases b
      exacts [Or.inr (h2 true fun h => e h.symm), Or.inl (h2 false e)]
  unfold doorCutsSave
  rw [z1, z2, add_zero]

end At

variable (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (T : DoorCutsThin G N p q κ)

include C T

/-- `doorCuts_open_at` in a row. -/
theorem doorCuts_open {i : ℕ} (hi' : i < N) (hs : ¬ (κ i).Solo) (w : Sym2 V → ℝ) :
    ((∀ a, closedOut S μ i (doorInnerPort (p i) (q i) a) = doorCutsN p q μ i a false + doorCutsN p q μ i a true) ∧ ∀ b, closedInn S μ i (doorInnerPort (p (i + 1)) (q (i + 1)) b) = doorCutsN p q μ i false b + doorCutsN p q μ i true b) ∧
      closedBetween μ (S i) (S (i + 1)) = doorCutsAll (doorCutsN p q μ i) ∧ closedOver S μ w i = doorCutsOver (doorCutsN p q μ i) (doorCutsX p q i w) ∧ ∀ a b, doorCutsN p q μ i a b ≠ 0 → (κ i).mask a b = true := doorCuts_open_at C (T.cut hi') hi' hs w

/-- `doorCuts_solo_at` in a row. -/
theorem doorCuts_solo {i : ℕ} (hi' : i < N) {a b : Bool} (hk : κ i = .one a b) (w : Sym2 V → ℝ) :
    ((∀ x, doorInnerPort (p i) (q i) x ≠ doorInnerPort (p i) (q i) a → closedOut S μ i (doorInnerPort (p i) (q i) x) = 0) ∧
        ∀ x, doorInnerPort (p (i + 1)) (q (i + 1)) x ≠ doorInnerPort (p (i + 1)) (q (i + 1)) b → closedInn S μ i (doorInnerPort (p (i + 1)) (q (i + 1)) x) = 0) ∧
      (closedOut S μ i (doorInnerPort (p i) (q i) a) = closedBetween μ (S i) (S (i + 1)) ∧ closedInn S μ i (doorInnerPort (p (i + 1)) (q (i + 1)) b) = closedBetween μ (S i) (S (i + 1))) ∧
      closedOver S μ w i = closedBetween μ (S i) (S (i + 1)) * doorCutsX p q i w a b := doorCuts_solo_at C (T.cut hi') hi' hk w

theorem doorCuts_save_open {i : ℕ} (hi' : i < N) (hs : ¬ (κ i).Solo) : doorCutsSave o S p q μ i = doorCutsCap o (doorCutsN p q μ i) := doorCuts_save_open_at C (T.cut hi') hi' hs

theorem doorCuts_save_solo {i : ℕ} (hi' : i < N) (hs : (κ i).Solo) : doorCutsSave o S p q μ i = 0 := doorCuts_save_solo_at C (T.cut hi') hi' hs

open Classical in
omit T in
/-- **All savings of a row**, against what the cuts pay on both sides. -/
theorem doorCuts_loss_sum (o0 : 0 < o) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) :
    ∑ i ∈ Finset.range (N + 1), doorInnerLoss o S p q μ i ≤ ∑ i ∈ Finset.range N, doorCutsSave o S p q μ i + N * (1 / 10000000000 * o) + ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := C.frame.some; omega⟩
  let A : ℕ → ℝ := fun i => if p i = q i then 0 else doorInnerCap o (closedOut S μ i (p i)) (closedOut S μ i (q i))
  let D : ℕ → ℝ := fun i => if p (i + 1) = q (i + 1) then 0 else doorInnerCap o (closedInn S μ i (p (i + 1))) (closedInn S μ i (q (i + 1)))
  have A0 : ∀ i, 0 ≤ A i := fun i => by simp only [A]; split_ifs; exacts [le_rfl, doorInner_cap_nonneg o0]
  have D0 : ∀ i, 0 ≤ D i := fun i => by simp only [D]; split_ifs; exacts [le_rfl, doorInner_cap_nonneg o0]
  have one : ∀ i ∈ Finset.range n, doorInnerLoss o S p q μ (i + 1) ≤ D i + A (i + 1) + 1 / 10000000000 * o + if ClosedBad S p q μ i then 2 * o else 0 := fun i hi => by
    have hi' : i + 1 < n + 1 := by have := Finset.mem_range.1 hi; omega
    have ne := hne (i + 1) (by omega) hi'
    have s1 := D0 i
    have s2 := A0 (i + 1)
    unfold doorInnerLoss
    split_ifs with h hb hb
    · linarith
    · have e1 := doorInner_even_p C hi'
      have e2 := C.even_q hi'
      rw [add_assoc, Nat.even_add] at e1 e2
      have h2 := ((C.part hi'.le).ports (C.mem _ hi'.le).1 (C.mem _ hi'.le).2 ne).1 h.1
      have := doorInner_charge o0 (e1.1 h.1) (e2.1 h2) (by
        by_contra c
        rw [not_or, not_and_or, not_and_or, not_not, not_not, not_not, not_not] at c
        exact hb ⟨ne, c.1, c.2, h.2⟩)
      simp only [A, D, ite_eq_right ne]
      linarith
    · positivity
    · positivity
  have sum := Finset.sum_le_sum one
  have split : ∑ i ∈ Finset.range (n + 1), doorCutsSave o S p q μ i = ∑ i ∈ Finset.range (n + 1), A i + ∑ i ∈ Finset.range (n + 1), D i := by rw [← Finset.sum_add_distrib]; rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ', doorInner_loss_end C.frame.first, doorInner_loss_end C.frame.last, Nat.add_sub_cancel, split, Finset.sum_range_succ', Finset.sum_range_succ D]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  have s1 := A0 0
  have s2 := D0 n
  push_cast
  linarith

open Classical in
omit T in
/-- **The parts of a row, for any sides `l'`, `r'` of the tour that follow the parity of its passages** at the parts with two ports. -/
theorem doorCuts_parts_of {l' r' : ℕ → Bool} (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (out : ∀ i < N, p i ≠ q i → (r' i = true ↔ Odd (closedOut S μ i (q i)))) (inn : ∀ i < N, p (i + 1) ≠ q (i + 1) → (l' (i + 1) = true ↔ Odd (closedInn S μ i (q (i + 1))))) (l r : ℕ → Bool) :
    ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w + ∑ i ∈ Finset.range (N + 1), g i + doorInnerAim N Q l r ≤
      2 * ∑ i ∈ Finset.range (N + 1), closedCost (S i) μ w + ∑ i ∈ Finset.range (N + 1), doorInnerLoss o S p q μ i + doorInnerAim N Q l' r' := by
  have one : ∀ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w + g i + (if l i = r i then 0 else Q i) ≤ 2 * closedCost (S i) μ w + doorInnerLoss o S p q μ i + if l' i = r' i then 0 else Q i := fun i hi' => by
    have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
    have hw' := port_row_sub hi' hw
    have U := C.part hi'
    have hH : H i ≤ o := by
      rcases hi'.eq_or_lt with rfl | h
      · have := (C.frame.heavy (i - 1) (by have := C.frame.some; omega)).2
        rwa [Nat.sub_add_cancel C.frame.some] at this
      · exact (C.frame.heavy i h).1
    by_cases ne : p i = q i
    · have q0 : Q i = 0 := by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · exact hQ.1
        · rcases hi'.eq_or_lt with rfl | h'
          exacts [hQ.2, absurd ne (hne i h h')]
      have ev : Even (closedDeg (S i) μ (p i)) := by have := U; rw [← ne] at this; exact this.port (C.mem i hi').1
      obtain ⟨a, b⟩ := (P i hi').even w hw' μ U ev fun A _ _ hA => ne ▸ hA
      rw [doorInner_loss_end ne, q0]
      unfold doorInnerMode
      split_ifs <;> linarith
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by
        have : i ≠ 0 := fun e => ne (by rw [e]; exact C.frame.first)
        omega⟩
      have hN : n + 1 < N := lt_of_le_of_ne hi' fun e => ne (by rw [e]; exact C.frame.last)
      have od := closed_xor_even (C.even_q hN) (inn n (by omega) ne) (out (n + 1) hN ne)
      have por := U.ports (C.mem _ hi').1 (C.mem _ hi').2 ne
      have sw : l' (n + 1) = r' (n + 1) ↔ Even (closedDeg (S (n + 1)) μ (p (n + 1))) := by
        rw [por, ← Nat.not_odd_iff_even, ← od]
        cases l' (n + 1) <;> cases r' (n + 1) <;> simp
      unfold doorInnerMode doorInnerLoss
      by_cases ev : Even (closedDeg (S (n + 1)) μ (p (n + 1)))
      · rw [ite_eq_left (sw.2 ev)]
        by_cases J : ClosedJoin (S (n + 1)) (p (n + 1)) (q (n + 1)) μ
        · obtain ⟨a, b⟩ := (P _ hi').even w hw' μ U ev J
          have hJ : ¬ (Even (closedDeg (S (n + 1)) μ (p (n + 1))) ∧ ¬ ClosedJoin (S (n + 1)) (p (n + 1)) (q (n + 1)) μ) := fun h => h.2 J
          rw [ite_eq_right hJ]
          split_ifs <;> linarith
        · obtain ⟨a, b⟩ := (P _ hi').split w hw' μ U ev
          have hJ : Even (closedDeg (S (n + 1)) μ (p (n + 1))) ∧ ¬ ClosedJoin (S (n + 1)) (p (n + 1)) (q (n + 1)) μ := ⟨ev, J⟩
          rw [ite_eq_left hJ]
          split_ifs <;> linarith
      · obtain ⟨a, b⟩ := (P _ hi').odd w hw' μ U (Nat.not_even_iff_odd.1 ev)
        have hJ : ¬ (Even (closedDeg (S (n + 1)) μ (p (n + 1))) ∧ ¬ ClosedJoin (S (n + 1)) (p (n + 1)) (q (n + 1)) μ) := fun h => ev h.1
        have hs : ¬ l' (n + 1) = r' (n + 1) := fun h => ev (sw.1 h)
        rw [ite_eq_right hs, ite_eq_right hJ]
        split_ifs <;> linarith
  have := Finset.sum_le_sum one
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at this
  unfold doorInnerAim
  linarith

open Classical in
/-- **The parts of a row**: whatever sides the robot takes (`l`, `r`), the tour takes sides of its own, and the difference counts with `Q`.  `r' i` and `l' (i + 1)` are the ports with an odd number of passages if the tour walks. -/
theorem doorCuts_parts (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (hw : GrowthOk G (growthNodes N S) lo hi w) :
    ∃ l' r', DoorCutsSides N κ (decide (Odd (closedDeg (growthNodes N S) μ (p 0)))) l' r' ∧
      (∀ i < N, ¬ (κ i).Solo → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1))))) ∧ ∀ l r,
      ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w + ∑ i ∈ Finset.range (N + 1), g i + doorInnerAim N Q l r ≤
        2 * ∑ i ∈ Finset.range (N + 1), closedCost (S i) μ w + ∑ i ∈ Finset.range (N + 1), doorInnerLoss o S p q μ i + doorInnerAim N Q l' r' := by
  let c := decide (Odd (closedDeg (growthNodes N S) μ (p 0)))
  let r' : ℕ → Bool := fun i => match κ i with
    | .one a _ => c && a
    | _ => decide (Odd (closedOut S μ i (q i)))
  let l' : ℕ → Bool := fun i => match i with
    | 0 => false
    | i + 1 => match κ i with
      | .one _ b => c && b
      | _ => decide (Odd (closedInn S μ i (q (i + 1))))
  have ro : ∀ i a b, κ i = .one a b → r' i = (c && a) ∧ l' (i + 1) = (c && b) := fun i a b h => by simp only [r', l', h, and_self]
  have rs : ∀ i, ¬ (κ i).Solo → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1)))) := fun i h => by
    cases hk : κ i with
    | one a b => exact absurd ⟨a, b, hk⟩ h
    | _ => simp only [r', l', hk, and_self]
  have par : ∀ i < N, Odd (closedBetween μ (S i) (S (i + 1))) ↔ c = true := fun i hi' => by
    rw [← Nat.not_even_iff_odd, C.parity hi', Nat.not_even_iff_odd]; simp [c]
  have out : ∀ i < N, p i ≠ q i → (r' i = true ↔ Odd (closedOut S μ i (q i))) := fun i hi' ne => by
    by_cases hs : (κ i).Solo
    · obtain ⟨a, b, hk⟩ := hs
      obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ := doorCuts_solo C T hi' hk fun _ => 0
      rw [(ro i a b hk).1]
      cases a
      · have : closedOut S μ i (q i) = 0 := h1 true fun e => ne e.symm
        simp [this]
      · rw [show closedOut S μ i (q i) = _ from h2, par i hi']; simp
    · rw [(rs i hs).1]; simp
  have inn : ∀ i < N, p (i + 1) ≠ q (i + 1) → (l' (i + 1) = true ↔ Odd (closedInn S μ i (q (i + 1)))) := fun i hi' ne => by
    by_cases hs : (κ i).Solo
    · obtain ⟨a, b, hk⟩ := hs
      obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, -⟩ := doorCuts_solo C T hi' hk fun _ => 0
      rw [(ro i a b hk).2]
      cases b
      · have : closedInn S μ i (q (i + 1)) = 0 := h1 true fun e => ne e.symm
        simp [this]
      · rw [show closedInn S μ i (q (i + 1)) = _ from h2, par i hi']; simp
    · rw [(rs i hs).2]; simp
  refine ⟨l', r', fun i hi' => ⟨fun a b hk => ro i a b hk, fun hk => ?_⟩, fun i _ hs => rs i hs, fun l r => ?_⟩
  · have hs := doorCuts_not_solo (Or.inl hk)
    obtain ⟨⟨h1, h2⟩, -, -, m⟩ := doorCuts_open C T hi' hs fun _ => 0
    have z : ∀ a : Bool, doorCutsN p q μ i a (!a) = 0 := fun a => by_contra fun h => by have := m _ _ h; rw [hk] at this; cases a <;> simp [DoorCutsKind.mask] at this
    have e : closedOut S μ i (q i) = closedInn S μ i (q (i + 1)) := by
      refine (h1 true).trans (Eq.trans ?_ (h2 true).symm)
      have z1 := z true
      have z2 := z false
      simp only [Bool.not_true, Bool.not_false] at z1 z2
      rw [z1, z2]
    rw [(rs i hs).1, (rs i hs).2, e]
  · exact doorCuts_parts_of C P hne hQ hw out inn l r

open Classical in
/-- **One cut, for a tour that walks.** -/
theorem doorCuts_one_odd {i e e' : ℕ} {c t : (Bool → Bool → ℝ) → ℝ} {l' r' : ℕ → Bool} (o0 : 0 < o) (hi' : i < N) (hx : DoorCutsNum (κ i) o (doorCutsX p q i w)) (W : DoorCutsWalkCut N κ o l r i e c) (Y : DoorCutsRoundCut N κ o i e' t)
    (h : Odd (closedDeg (growthNodes N S) μ (p 0))) (hs : ¬ (κ i).Solo → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1))))) :
    c (doorCutsX p q i w) + doorCutsSave o S p q μ i + doorCutsPen N κ o l' r' i + (if (κ i).Solo then o else 0) ≤ 2 * closedOver S μ w i + doorCutsPen N κ o l r i + e * o + 4 / 10000000000 * o ∧
      t (doorCutsX p q i w) + doorCutsSave o S p q μ i + doorCutsPen N κ o l' r' i ≤ 2 * closedOver S μ w i + (if (κ i).Solo then 0 else o) + e' * o + 4 / 10000000000 * o := by
  have h : Odd (closedBetween μ (S i) (S (i + 1))) := by rw [← Nat.not_even_iff_odd] at h ⊢; exact fun h' => h ((C.parity hi').1 h')
  by_cases solo : (κ i).Solo
  · obtain ⟨a, b, hk⟩ := solo
    have solo : (κ i).Solo := ⟨a, b, hk⟩
    have nl : ¬ DoorCutsLone N κ i := fun h => by obtain ⟨u, v, e⟩ := h.1; rw [hk] at e; cases e
    obtain ⟨n1, n2⟩ := hx a b (by rw [hk]; simp [DoorCutsKind.mask])
    obtain ⟨u1, u2⟩ := (doorInner_single_num o0 n1 n2).1 h
    rw [doorCuts_save_solo C T hi' solo, doorCuts_pen_of nl, doorCuts_pen_of nl, (W.1 a b hk).2, (Y.1 a b hk).2, (W.1 a b hk).1, (Y.1 a b hk).1, (doorCuts_solo C T hi' hk w).2.2, ite_eq_left solo, ite_eq_left solo]
    push_cast
    constructor <;> linarith
  · obtain ⟨⟨h1, h2⟩, e1, e2, m⟩ := doorCuts_open C T hi' solo w
    rw [e1] at h
    obtain ⟨s1, s2⟩ := hs solo
    have hd : doorCutsPen N κ o l' r' i = 0 ∨ (doorCutsPen N κ o l' r' i = 2 * o ∧ DoorCutsLone N κ i ∧ ∃ u v, κ i = .three u v ∧ Odd (doorCutsN p q μ i u false + doorCutsN p q μ i u true) ∧ Odd (doorCutsN p q μ i false v + doorCutsN p q μ i true v)) := by
      unfold doorCutsPen
      by_cases L : DoorCutsLone N κ i ∧ κ i = .three (r' i) (l' (i + 1))
      · refine Or.inr ⟨ite_eq_left L, L.1, _, _, L.2, ?_, ?_⟩
        · have a1 : closedOut S μ i (q i) = _ := h1 true
          rw [s1, a1]
          unfold doorCutsAll at h
          by_cases c : Odd (doorCutsN p q μ i true false + doorCutsN p q μ i true true)
          · rw [decide_eq_true c]; exact c
          · rw [decide_eq_false c]; rw [Nat.odd_iff] at *; omega
        · have a1 : closedInn S μ i (q (i + 1)) = _ := h2 true
          rw [s2, a1]
          unfold doorCutsAll at h
          by_cases c : Odd (doorCutsN p q μ i false true + doorCutsN p q μ i true true)
          · rw [decide_eq_true c]; exact c
          · rw [decide_eq_false c]; rw [Nat.odd_iff] at *; omega
      · exact Or.inl (ite_eq_right L)
    obtain ⟨a, b⟩ := doorCuts_cut_odd hx o0 m h (W.2 solo _ hx) (Y.2 solo _ hx) hd
    rw [doorCuts_save_open C T hi' solo, e2, ite_eq_right solo, ite_eq_right solo]
    constructor <;> linarith

open Classical in
/-- **One cut, for a closed tour.** -/
theorem doorCuts_one_even {i e e' : ℕ} {c t : (Bool → Bool → ℝ) → ℝ} (o0 : 0 < o) (hi' : i < N) (hx : DoorCutsNum (κ i) o (doorCutsX p q i w)) (W : DoorCutsWalkCut N κ o l r i e c) (Y : DoorCutsRoundCut N κ o i e' t)
    (h : Even (closedDeg (growthNodes N S) μ (p 0))) :
    c (doorCutsX p q i w) + doorCutsSave o S p q μ i + (if (κ i).Solo then 3 * o else 0) + (if (κ i).Solo then 0 else o) ≤ 2 * closedOver S μ w i + doorCutsPen N κ o l r i + e * o + 4 / 10000000000 * o + (if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) ∧
      t (doorCutsX p q i w) + doorCutsSave o S p q μ i + (if (κ i).Solo then 2 * o else 0) ≤ 2 * closedOver S μ w i + e' * o + 4 / 10000000000 * o + (if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) := by
  have h := (C.parity hi').2 h
  by_cases solo : (κ i).Solo
  · obtain ⟨a, b, hk⟩ := solo
    have solo : (κ i).Solo := ⟨a, b, hk⟩
    have nl : ¬ DoorCutsLone N κ i := fun h => by obtain ⟨u, v, e⟩ := h.1; rw [hk] at e; cases e
    obtain ⟨n1, n2⟩ := hx a b (by rw [hk]; simp [DoorCutsKind.mask])
    obtain ⟨u1, u2⟩ := (doorInner_single_num o0 n1 n2).2 h
    rw [doorCuts_save_solo C T hi' solo, doorCuts_pen_of nl, (W.1 a b hk).2, (Y.1 a b hk).2, (W.1 a b hk).1, (Y.1 a b hk).1, (doorCuts_solo C T hi' hk w).2.2, ite_eq_left solo, ite_eq_left solo, ite_eq_left solo]
    push_cast
    constructor <;> linarith
  · obtain ⟨-, e1, e2, m⟩ := doorCuts_open C T hi' solo w
    rw [e1] at h
    obtain ⟨a, b⟩ := doorCuts_cut_even hx o0 m h (W.2 solo _ hx) (Y.2 solo _ hx) (by obtain ⟨b, m, -⟩ := doorCuts_low_get solo (fun _ _ => 0) false; exact ⟨_, _, m⟩)
    rw [doorCuts_save_open C T hi' solo, e1, e2, ite_eq_right solo, ite_eq_right solo, ite_eq_right solo]
    constructor <;> linarith

end Offline

/-! ## A row is a part -/

section Rows

variable {V : Type} {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {κ : ℕ → DoorCutsKind}

/-- **The best sides**: a value that looks at the sides of the parts `0, …, N` only has a largest one among all sides that a tour of one parity can take. -/
theorem doorCuts_best (N : ℕ) (κ : ℕ → DoorCutsKind) (c : Bool) (Y : (ℕ → Bool) → (ℕ → Bool) → ℝ) (hY : ∀ l r l' r', (∀ i ≤ N, l i = l' i ∧ r i = r' i) → Y l r = Y l' r') :
    ∃ l r, DoorCutsSides N κ c l r ∧ ∀ l' r', DoorCutsSides N κ c l' r' → Y l' r' ≤ Y l r := by
  classical
  let f : (Fin (N + 1) → Bool) → ℕ → Bool := fun u i => if h : i < N + 1 then u ⟨i, h⟩ else false
  have ff : ∀ (l : ℕ → Bool), ∀ i ≤ N, f (fun j => l j) i = l i := fun l i hi => by simp only [f]; rw [dite_eq_left (by omega)]
  have same : ∀ l r, DoorCutsSides N κ c l r → DoorCutsSides N κ c (f fun j => l j) (f fun j => r j) := fun l r h i hi => by
    rw [ff r i hi.le, ff l (i + 1) hi]; exact h i hi
  obtain ⟨l₀, r₀, some⟩ : ∃ l r, DoorCutsSides N κ c l r := ⟨fun i => match i with | 0 => false | i + 1 => match κ i with | .one _ b => (c && b) | _ => false, fun i => match κ i with | .one a _ => (c && a) | _ => false,
    fun i _ => ⟨fun a b h => by simp [h], fun h => by simp [h]⟩⟩
  let A := (Finset.univ : Finset ((Fin (N + 1) → Bool) × (Fin (N + 1) → Bool))).filter fun u => DoorCutsSides N κ c (f u.1) (f u.2)
  obtain ⟨u, hu, best⟩ := Finset.exists_max_image A (fun u => Y (f u.1) (f u.2)) ⟨(fun j => l₀ j, fun j => r₀ j), Finset.mem_filter.2 ⟨Finset.mem_univ _, same _ _ some⟩⟩
  refine ⟨f u.1, f u.2, (Finset.mem_filter.1 hu).2, fun l' r' h => ?_⟩
  have := best (fun j => l' j, fun j => r' j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, same _ _ h⟩)
  rwa [hY _ _ l' r' fun i hi => ⟨ff l' i hi, ff r' i hi⟩] at this

theorem doorCuts_aim_congr {l r l' r' : ℕ → Bool} (h : ∀ i ≤ N, l i = l' i ∧ r i = r' i) : doorInnerAim N Q l r = doorInnerAim N Q l' r' :=
  Finset.sum_congr rfl fun i hi => by obtain ⟨a, b⟩ := h i (by have := Finset.mem_range.1 hi; omega); rw [a, b]

theorem doorCuts_pen_congr {l r l' r' : ℕ → Bool} (h : ∀ i ≤ N, l i = l' i ∧ r i = r' i) : ∑ i ∈ Finset.range N, doorCutsPen N κ o l r i = ∑ i ∈ Finset.range N, doorCutsPen N κ o l' r' i :=
  Finset.sum_congr rfl fun i hi => by have hi := Finset.mem_range.1 hi; unfold doorCutsPen; rw [(h i hi.le).2, (h (i + 1) hi).1]

open Classical in
/-- Sums over the single links and over the other cuts. -/
theorem doorCuts_count (c : ℝ) : (∑ i ∈ Finset.range N, if (κ i).Solo then c else 0) = doorCutsSolos N κ 0 * c ∧ (∑ i ∈ Finset.range N, if (κ i).Solo then 0 else c) = (N - doorCutsSolos N κ 0) * c := by
  have a : (∑ i ∈ Finset.range N, if (κ i).Solo then c else 0) = doorCutsSolos N κ 0 * c := by
    unfold doorCutsSolos
    rw [← Finset.range_eq_Ico]; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  refine ⟨a, ?_⟩
  have : (∑ i ∈ Finset.range N, if (κ i).Solo then c else 0) + (∑ i ∈ Finset.range N, if (κ i).Solo then 0 else c) = N * c := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => (show ((if (κ i).Solo then c else 0) + if (κ i).Solo then 0 else c) = c by split_ifs <;> simp)]
    simp
  rw [a] at this; linarith

theorem doorCuts_solos_two (Z : DoorCutsRuns N κ) (N2 : 2 ≤ N) : 2 ≤ doorCutsSolos N κ 0 := by
  classical
  have := Finset.sum_le_sum_of_subset (s := {0, N - 1}) (t := Finset.Ico 0 N) (f := fun i => if (κ i).Solo then 1 else 0) (fun i hi' => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'; exact Finset.mem_Ico.2 (by omega))
  rw [Finset.sum_pair (by omega), ite_eq_left Z.first, ite_eq_left Z.last] at this
  unfold doorCutsSolos
  convert this

/-- **A row of parts is a part**: the inner cuts are single links, pairs, full cuts and cuts with three links as in `DoorCutsRuns`, at most `10^9` cuts in all, and the next cut weighs at least `2 (1 + 10^-10) o`. -/
theorem doorCuts_row [DecidableEq V] (E : MissFrame G lo N S p q H (fun _ => o) k H') (K : DoorCutsLinks G lo hi N p q o κ) (T : DoorCutsThin G N p q κ) (Z : DoorCutsRuns N κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i))
    (N2 : 2 ≤ N) (hN : N ≤ 10 ^ 9) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (grow : 2 * fullCutsBand * o ≤ H') :
    ∃ g' Q' F' R', DoorInnerCosts G lo hi (growthNodes N S) (p 0) (p N) H' g' Q' F' R' := by
  classical
  have o0 : 0 < o := E.pos 0 E.some
  have hN' : (N : ℝ) ≤ 1000000000 := by exact_mod_cast hN
  have mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(P i hi').memp, (P i hi').memq⟩
  obtain ⟨l, r, s1, b1⟩ := doorCuts_best N κ true (fun l r => doorInnerAim N Q l r - ∑ i ∈ Finset.range N, doorCutsPen N κ o l r i) fun l r l' r' h => by rw [doorCuts_aim_congr h, doorCuts_pen_congr h]
  obtain ⟨l', r', s2, b2⟩ := doorCuts_best N κ false (fun l r => doorInnerAim N Q l r) fun l r l' r' h => doorCuts_aim_congr h
  have plans := doorCuts_plans K Z P o0 E.some E.first E.last s1 s2
  obtain ⟨⟨C₁, E₁, c1, c2, c3⟩, C₂, E₂, d1, d2, d3⟩ := plans false
  obtain ⟨⟨C₃, E₃, c4, c5, c6⟩, C₄, E₄, d4, d5, d6⟩ := plans true
  have S2 : (2 : ℝ) ≤ doorCutsSolos N κ 0 := by exact_mod_cast doorCuts_solos_two Z N2
  have SN : (doorCutsSolos N κ 0 : ℝ) ≤ N := by
    have : doorCutsSolos N κ 0 ≤ N := by
      unfold doorCutsSolos
      refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => by split_ifs <;> omega).trans (by simp)
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = doorCutsSolos N κ 0 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i ∈ Finset.range N, doorCutsPen N κ o l r i := ⟨_, rfl⟩
  have num : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ i < N, DoorCutsNum (κ i) o (doorCutsX p q i w) := fun w hw i hi' => doorCuts_known K P subset_rfl hi' hw
  have small : (N : ℝ) * (4 / 10000000000 * o) ≤ 4 / 10 * o := by nlinarith
  have small' : (N : ℝ) * (1 / 10000000000 * o) ≤ 1 / 10 * o := by nlinarith
  have h2 : 2 * o ≤ H' := (doorWalks_band o0).1.trans grow
  have g0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), g i := Finset.sum_nonneg fun i hi' => (P i (by have := Finset.mem_range.1 hi'; omega)).posg
  have so : 2 * o ≤ s * o := mul_le_mul_of_nonneg_right (hs ▸ S2) o0.le
  have cnt := fun c => doorCuts_count (N := N) (κ := κ) c
  rw [← hs] at cnt
  have few : ∀ {E : ℕ → ℕ}, ∑ j ∈ Finset.range N, E j + 1 ≤ doorCutsSolos N κ 0 → (∑ j ∈ Finset.range N, (E j : ℝ)) * o ≤ s * o - o := fun {E} h => by
    have : (∑ j ∈ Finset.range N, (E j : ℝ)) + 1 ≤ s := by rw [hs]; exact_mod_cast h
    nlinarith
  -- each pair of a walk and a round trip
  have main : ∀ {C C' : ℕ → (Bool → Bool → ℝ) → ℝ} {E₁ E₂ : ℕ → ℕ}, (∀ j < N, DoorCutsWalkCut N κ o l r j (E₁ j) (C j)) → ∑ j ∈ Finset.range N, E₁ j + 1 ≤ doorCutsSolos N κ 0 →
      (∀ j < N, DoorCutsRoundCut N κ o j (E₂ j) (C' j)) → ∑ j ∈ Finset.range N, E₂ j + 1 ≤ doorCutsSolos N κ 0 → ∀ w, GrowthOk G (growthNodes N S) lo hi w →
      (doorCutsRest N p q l r F R C 0 w ≤ 100000000000 * (∑ i ∈ Finset.range (N + 1), g i + o / 10) ∧ doorCutsRest N p q l' r' F R C' 0 w ≤ 100000000000 * (∑ i ∈ Finset.range (N + 1), g i + o / 10)) ∧
      ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
        (Odd (closedDeg (growthNodes N S) μ (p 0)) → doorCutsRest N p q l r F R C 0 w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) ≤ 2 * closedCost (growthNodes N S) μ w ∧
          doorCutsRest N p q l' r' F R C' 0 w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) ≤ 2 * closedCost (growthNodes N S) μ w + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N - s) * o + (s * o - o) + 3 / 4 * o)) ∧
        (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z, 0 ≤ z ∧ z ≤ 61 / 10 * o ∧ (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z = 0) ∧
          doorCutsRest N p q l r F R C 0 w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N - s) * o + (s * o - o) + 3 / 4 * o) + 5 / 2 * o ≤ 2 * closedCost (growthNodes N S) μ w + z ∧
          doorCutsRest N p q l' r' F R C' 0 w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) + 12 / 5 * o ≤ 2 * closedCost (growthNodes N S) μ w + z) := by
    intro C C' E₁ E₂ w1 w2 y1 y2 w hw
    have f1 := few w2
    have f2 := few y2
    have rest : ∀ l r C, doorCutsRest N p q l r F R C 0 w = ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w + ∑ i ∈ Finset.range N, C i (doorCutsX p q i w) := fun l r C => by unfold doorCutsRest; rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    rw [rest, rest]
    refine ⟨?_, fun μ U => ?_⟩
    · have caps : ∀ l r, ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i := fun l r => by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi' => ?_
        have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
        unfold doorInnerMode
        split_ifs
        exacts [(P i hi').capR w (port_row_sub hi' hw), (P i hi').capF w (port_row_sub hi' hw)]
      have b := (doorWalks_band o0).2
      have cut : ∀ i ∈ Finset.range N, C i (doorCutsX p q i w) ≤ 8 * o + E₁ i * o ∧ C' i (doorCutsX p q i w) ≤ 8 * o + E₂ i * o := fun i hi' => by
        have hi' := Finset.mem_range.1 hi'
        have hx := num w hw i hi'
        by_cases solo : (κ i).Solo
        · obtain ⟨a, b', hk⟩ := solo
          have n := hx a b' (by rw [hk]; simp [DoorCutsKind.mask])
          rw [((w1 i hi').1 a b' hk).2, ((y1 i hi').1 a b' hk).2, ((w1 i hi').1 a b' hk).1, ((y1 i hi').1 a b' hk).1]
          push_cast
          constructor <;> linarith [n.2]
        · obtain ⟨b', m, -⟩ := doorCuts_low_get solo (fun _ _ => 0) false
          have n := hx _ _ m
          have a1 := ((w1 i hi').2 solo _ hx).link _ _ m
          have a2 := ((y1 i hi').2 solo _ hx).link _ _ m
          have a3 : doorCutsPen N κ o l r i ≤ 2 * o := by unfold doorCutsPen; split_ifs <;> linarith
          constructor <;> linarith [n.2]
      have a1 := Finset.sum_le_sum fun i hi' => (cut i hi').1
      have a2 := Finset.sum_le_sum fun i hi' => (cut i hi').2
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a1 a2
      have sN : s * o ≤ N * o := mul_le_mul_of_nonneg_right (hs ▸ SN) o0.le
      have No : (N : ℝ) * o ≤ 1000000000 * o := mul_le_mul_of_nonneg_right hN' o0.le
      have u1 := caps l r
      have u2 := caps l' r'
      constructor <;> linarith
    · have D : ClosedRun G lo N S p q H (fun _ => o) k H' μ := ⟨E, mem, U⟩
      obtain ⟨u, v, t, odd, key⟩ := doorCuts_parts D T P hne hQ hw
      have loss := doorCuts_loss_sum D o0 hne
      have k1 := key l r
      have k2 := key l' r'
      rw [D.weight w]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [decide_eq_true h] at t
        have ap := (doorInner_apart D o0).1 (U.join_of_odd h)
        have z' : 0 ≤ ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have one := fun i (hi' : i ∈ Finset.range N) => have hi' := Finset.mem_range.1 hi'; doorCuts_one_odd D T o0 hi' (num w hw i hi') (w1 i hi') (y1 i hi') h (odd i hi')
        have a := Finset.sum_le_sum fun i hi' => (one i hi').1
        have b := Finset.sum_le_sum fun i hi' => (one i hi').2
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a b
        rw [(cnt o).1] at a
        rw [(cnt o).2] at b
        rw [← hX] at a
        have := b1 u v t
        rw [← hX] at this
        constructor <;> linarith
      · rw [decide_eq_false (Nat.not_odd_iff_even.2 h)] at t
        have ap := doorInner_apart D o0
        have z' : 0 ≤ ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have z'' : 0 ≤ ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have one := fun i (hi' : i ∈ Finset.range N) => have hi' := Finset.mem_range.1 hi'; doorCuts_one_even D T o0 hi' (num w hw i hi') (w1 i hi') (y1 i hi') h
        have a := Finset.sum_le_sum fun i hi' => (one i hi').1
        have b := Finset.sum_le_sum fun i hi' => (one i hi').2
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a b
        rw [(cnt (3 * o)).1, (cnt o).2, ← hX] at a
        rw [(cnt (2 * o)).1] at b
        have := b2 u v t
        refine ⟨_, add_nonneg z' z'', ap.2, ap.1, ?_, ?_⟩ <;> linarith
  have m1 := main c1 c2 d1 d2
  have m2 := main c4 c5 d4 d5
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + o / 10, doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N - s) * o + (s * o - o) + 3 / 4 * o,
    fun w => max (doorCutsRest N p q l r F R C₁ 0 w) (doorCutsRest N p q l r F R C₃ 0 w), fun w => max (doorCutsRest N p q l' r' F R C₂ 0 w) (doorCutsRest N p q l' r' F R C₄ 0 w),
    growth_sub (Nat.zero_le _) S (mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (mem N le_rfl).1, by linarith, fun B hB => (c3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (c6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _,
    fun B hB => (d3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (d6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_, fun w hw => max_le (m1 w hw).1.1 (m2 w hw).1.1, fun w hw => max_le (m1 w hw).1.2 (m2 w hw).1.2⟩
  · obtain ⟨a1, a2⟩ := ((m1 w hw).2 μ U).1 h
    obtain ⟨a3, a4⟩ := ((m2 w hw).2 μ U).1 h
    constructor
    · rcases max_choice (doorCutsRest N p q l r F R C₁ 0 w) (doorCutsRest N p q l r F R C₃ 0 w) with e | e <;> rw [e] <;> assumption
    · rcases max_choice (doorCutsRest N p q l' r' F R C₂ 0 w) (doorCutsRest N p q l' r' F R C₄ 0 w) with e | e <;> rw [e] <;> assumption
  · obtain ⟨z, -, -, z1, a1, a2⟩ := ((m1 w hw).2 μ U).2 h
    obtain ⟨z', -, -, z2, a3, a4⟩ := ((m2 w hw).2 μ U).2 h
    rw [z1 J] at a1 a2
    rw [z2 J] at a3 a4
    constructor
    · rcases max_choice (doorCutsRest N p q l r F R C₁ 0 w) (doorCutsRest N p q l r F R C₃ 0 w) with e | e <;> rw [e] <;> linarith
    · rcases max_choice (doorCutsRest N p q l' r' F R C₂ 0 w) (doorCutsRest N p q l' r' F R C₄ 0 w) with e | e <;> rw [e] <;> linarith
  · obtain ⟨z, -, z1, -, a1, a2⟩ := ((m1 w hw).2 μ U).2 h
    obtain ⟨z', -, z2, -, a3, a4⟩ := ((m2 w hw).2 μ U).2 h
    constructor
    · rcases max_choice (doorCutsRest N p q l r F R C₁ 0 w) (doorCutsRest N p q l r F R C₃ 0 w) with e | e <;> rw [e] <;> linarith
    · rcases max_choice (doorCutsRest N p q l' r' F R C₂ 0 w) (doorCutsRest N p q l' r' F R C₄ 0 w) with e | e <;> rw [e] <;> linarith

/-! ### Rows of the layout -/

/-- The cuts `i` and `j` are in the same run: no single link is between them. -/
def DoorCutsRun (k : ℕ → MissKind) (i j : ℕ) : Prop := ∀ t, min i j ≤ t → t ≤ max i j → k t ≠ .one

/-- **The order of the cuts** `0, …, M` of a row: one single cut (a link between two nodes), or one link at both ends and between them single links, pairs, full cuts and cuts with three links, at most `10^9` cuts in all.
Full cuts may stand anywhere.  The run of a cut with three links has a full cut, or its other cuts are pairs. -/
def DoorCutsOrder (M : ℕ) (k : ℕ → MissKind) : Prop :=
  (M = 0 ∧ k 0 = .full) ∨ (1 ≤ M ∧ M + 1 ≤ 10 ^ 9 ∧ k 0 = .into ∧ k M = .out ∧ (∀ i, 0 < i → i < M → k i = .pair ∨ k i = .one ∨ k i = .full ∨ k i = .three) ∧
    ∀ j, 0 < j → j < M → k j = .three → (∃ i, 0 < i ∧ i < M ∧ k i = .full ∧ DoorCutsRun k i j) ∨ ∀ i, 0 < i → i < M → i ≠ j → DoorCutsRun k i j → k i = .pair)

/-- The rows of `EstimatesDoorInner` have this order. -/
theorem doorCuts_order_inner {M : ℕ} {k : ℕ → MissKind} (h : DoorInnerOrder M k) : DoorCutsOrder M k := by
  rcases h with h | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, h4, fun i i0 i1 => (h5 i i0 i1).imp id Or.inl, fun j j0 j1 e => by rcases h5 j j0 j1 with h | h <;> rw [e] at h <;> cases h⟩

/-- The links of cut `i` in the names `f`, by its kind. -/
def DoorCutsNamed (G : SimpleGraph V) (p q : ℕ → V) (f : ℕ → Bool) (i : ℕ) (k : MissKind) (κ : DoorCutsKind) : Prop :=
  (((k = .into ∨ k = .out ∨ k = .one) ∧ ∃ a b, κ = .one a b ∧ DoorShortSingle G p q i (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1)))) ∨
    ((k = .pair ∧ κ = .pair) ∨ (k = .full ∧ κ = .full) ∨ (k = .three ∧ κ.Tri)) ∧ ∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ κ.mask a b = true)

theorem doorCuts_named_three {f : ℕ → Bool} {i : ℕ} (h : MissCut G p q i .three) : ∃ κ, DoorCutsNamed G p q f i .three κ := by
  obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨c, rfl, rfl⟩ := doorInner_pair_port h1
  obtain ⟨d, rfl, rfl⟩ := doorInner_pair_port h2
  refine ⟨.three (!c ^^ f i) (!d ^^ f (i + 1)), Or.inr ⟨Or.inr (Or.inr ⟨rfl, _, _, rfl⟩), fun a b => ?_⟩⟩
  have key : ∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) ↔ ¬ (a = !c ∧ b = !d) := fun a b => by
    cases c <;> cases d <;> cases a <;> cases b <;> simp_all
  rw [key]
  cases a <;> cases b <;> cases c <;> cases d <;> cases f i <;> cases f (i + 1) <;> simp [DoorCutsKind.mask]

/-- **A row with this order is a part if its parts are**, for growth at least `2 (1 + 10^-10)`. -/
theorem doorCuts_layout [DecidableEq V] (X : DoorPairsLayout DoorCutsOrder G lo hi N S p q H o k H') (long : 2 ≤ N) (grow : 2 * fullCutsBand * o ≤ H') (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) :
    DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  classical
  obtain ⟨N9, k0, k1, kk, tri⟩ : N ≤ 10 ^ 9 ∧ k 0 = .into ∧ k (N - 1) = .out ∧ (∀ i, 0 < i → i < N - 1 → k i = .pair ∨ k i = .one ∨ k i = .full ∨ k i = .three) ∧
      ∀ j, 0 < j → j < N - 1 → k j = .three → (∃ i, 0 < i ∧ i < N - 1 ∧ k i = .full ∧ DoorCutsRun k i j) ∨ ∀ i, 0 < i → i < N - 1 → i ≠ j → DoorCutsRun k i j → k i = .pair := by
    rcases X.order with ⟨a, -⟩ | ⟨-, a, b⟩
    · omega
    · exact ⟨by omega, b⟩
  have E := X.frame
  obtain ⟨f, hf⟩ := doorInner_align E.cut
  have E' := doorInner_frame E f
  have h' : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (doorInnerPort (p i) (q i) (f i)) (doorInnerPort (p i) (q i) !f i) (H i) := fun i hi' => by
    cases f i
    exacts [h i hi', (h i hi').flip]
  choose! g Q F R P PQ using h'
  have single : ∀ i < N, (k i = .into ∨ k i = .out ∨ k i = .one) → ((k i = .into ∧ p i = q i) ∨ (k i = .out ∧ p (i + 1) = q (i + 1)) ∨ k i = .one) → ∃ κ, DoorCutsNamed G p q f i (k i) κ := fun i hi' h1 h2 => by
    obtain ⟨c, d, hs⟩ := doorShort_single (E.cut i hi') h2
    obtain ⟨a, ha⟩ := doorInner_port_of hs.1
    obtain ⟨b, hb⟩ := doorInner_port_of hs.2.1
    exact ⟨.one (a ^^ f i) (b ^^ f (i + 1)), Or.inl ⟨h1, _, _, rfl, by simpa [← ha, ← hb] using hs⟩⟩
  have named : ∀ i, ∃ κ, i < N → DoorCutsNamed G p q f i (k i) κ := fun i => by
    by_cases hi' : i < N
    · suffices ∃ κ, DoorCutsNamed G p q f i (k i) κ from this.imp fun _ h _ => h
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact single 0 hi' (Or.inl k0) (Or.inl ⟨k0, E.first⟩)
      · rcases Nat.lt_or_ge i (N - 1) with t | t
        · rcases kk i i0 t with e | e | e | e
          · exact ⟨.pair, Or.inr ⟨Or.inl ⟨e, rfl⟩, fun a b => (hf i hi' e a b).trans (by simp [DoorCutsKind.mask])⟩⟩
          · exact single i hi' (Or.inr (Or.inr e)) (Or.inr (Or.inr e))
          · have c := E.cut i hi'
            rw [e] at c ⊢
            have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
              cases a
              exacts [Or.inl rfl, Or.inr rfl]
            exact ⟨.full, Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun a b => ⟨fun _ => rfl, fun _ => c _ _ (po _ _) (po _ _)⟩⟩⟩
          · have c := E.cut i hi'
            rw [e] at c ⊢
            exact doorCuts_named_three c
        · obtain rfl : i = N - 1 := by omega
          exact single _ hi' (Or.inr (Or.inl k1)) (Or.inr (Or.inl ⟨k1, by rw [Nat.sub_add_cancel E.some]; exact E.last⟩))
    · exact ⟨.pair, fun a => absurd a hi'⟩
  choose κ hκ using named
  have sol : ∀ i < N, ((κ i).Solo ↔ i = 0 ∨ i = N - 1 ∨ k i = .one) := fun i hi' => by
    constructor
    · intro hs
      by_contra c
      push Not at c
      rcases hκ i hi' with ⟨h, -⟩ | ⟨h, -⟩
      · rcases kk i (by omega) (by omega) with e | e | e | e
        · rw [e] at h; simp at h
        · exact c.2.2 e
        · rw [e] at h; simp at h
        · rw [e] at h; simp at h
      · exact doorCuts_not_solo (by rcases h with h | h | h; exacts [Or.inl h.2, Or.inr (Or.inl h.2), Or.inr (Or.inr h.2)]) hs
    · intro hs
      rcases hκ i hi' with ⟨-, a, b, h, -⟩ | ⟨h, -⟩
      · exact ⟨a, b, h⟩
      · exfalso
        rcases hs with rfl | rfl | hs
        · rw [k0] at h; simp at h
        · rw [k1] at h; simp at h
        · rw [hs] at h; simp at h
  have kinds : ∀ i, 0 < i → i < N - 1 → (k i = .pair → κ i = .pair) ∧ (k i = .full → κ i = .full) ∧ ((κ i).Tri → k i = .three) := fun i i0 i1 => by
    rcases hκ i (by omega) with ⟨h, a, b, e, -⟩ | ⟨h, -⟩
    · refine ⟨fun c => ?_, fun c => ?_, fun ⟨u, v, c⟩ => (by rw [e] at c; cases c)⟩ <;> rw [c] at h <;> simp at h
    · rcases h with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
      · exact ⟨fun _ => e, fun c => (by rw [h] at c; cases c), fun ⟨u, v, c⟩ => (by rw [e] at c; cases c)⟩
      · exact ⟨fun c => (by rw [h] at c; cases c), fun _ => e, fun ⟨u, v, c⟩ => (by rw [e] at c; cases c)⟩
      · exact ⟨fun c => (by rw [h] at c; cases c), fun c => (by rw [h] at c; cases c), fun _ => h⟩
  have Z : DoorCutsRuns N κ := by
    refine ⟨(sol 0 E.some).2 (Or.inl rfl), (sol (N - 1) (by omega)).2 (Or.inr (Or.inl rfl)), fun j hj ht => ?_⟩
    have hs := doorCuts_not_solo (Or.inr (Or.inr ht))
    rw [sol j hj] at hs
    push Not at hs
    rcases tri j (by omega) (by omega) ((kinds j (by omega) (by omega)).2.2 ht) with ⟨i, i0, i1, e, s⟩ | L
    · refine Or.inr ⟨i, by omega, (kinds i i0 i1).2.1 e, fun t t1 t2 => ?_⟩
      rw [sol t (by omega)]
      have := s t t1 t2
      push Not
      exact ⟨by omega, by omega, this⟩
    · refine Or.inl ⟨ht, fun i hi' ne s => ?_⟩
      have hi2 := s i (min_le_left _ _) (le_max_left _ _)
      rw [sol i hi'] at hi2
      push Not at hi2
      refine (kinds i (by omega) (by omega)).1 (L i (by omega) (by omega) ne fun t t1 t2 c => ?_)
      exact s t t1 t2 ((sol t (by omega)).2 (Or.inr (Or.inr c)))
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  have K : DoorCutsLinks G lo hi N (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) o κ := by
    refine ⟨fun i hi' a b m => ?_, fun i hi' a b => ?_⟩ <;> simp only [doorInner_port_xor]
    · rcases hκ i hi' with ⟨-, a', b', e, hs⟩ | ⟨-, hs⟩
      · rw [e] at m
        simp only [DoorCutsKind.mask, Bool.and_eq_true, beq_iff_eq] at m
        rw [m.1, m.2]; exact hs.2.2.1
      · exact (hs a b).2 m
    · exact fun hab => ⟨E.low i hi' _ _ (po _ _) (po _ _) hab, X.high i hi' _ _ (po _ _) (po _ _) hab⟩
  have T : DoorCutsThin G N (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) κ := by
    refine ⟨fun i hi' a b e a' b' => ?_, fun i hi' hs a b => ?_, fun i hi' hs => ?_⟩
    · simp only [doorInner_port_xor]
      rcases hκ i hi' with ⟨-, a'', b'', e', hs⟩ | ⟨h, -⟩
      · rw [e] at e'; cases e'
        exact hs.2.2.2 _ _ (po _ _) (po _ _)
      · exact absurd ⟨a, b, e⟩ (doorCuts_not_solo (by rcases h with h | h | h; exacts [Or.inl h.2, Or.inr (Or.inl h.2), Or.inr (Or.inr h.2)]))
    · simp only [doorInner_port_xor]
      rcases hκ i hi' with ⟨-, a'', b'', e', -⟩ | ⟨-, h⟩
      · exact absurd ⟨_, _, e'⟩ hs
      · exact (h a b).1
    · rw [sol i hi'] at hs
      push Not at hs
      exact ⟨fun e => X.two i (by omega) hi' (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm]), fun e => X.two (i + 1) (by omega) (by omega) (by cases hh : f (i + 1) <;> rw [hh] at e; exacts [e, e.symm])⟩
  obtain ⟨g', Q', F', R', Y⟩ := doorCuts_row E' K T Z P long N9 (fun i i0 i1 e => X.two i i0 i1 (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm]))
    ⟨PQ 0 (Nat.zero_le _) E'.first, PQ N le_rfl E'.last⟩ grow
  have e0 : doorInnerPort (p 0) (q 0) (f 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have eN : doorInnerPort (p N) (q N) (f N) = p N := by rw [← E.last, doorInner_port_self]
  simp only [e0, eN] at Y
  exact ⟨g', Q', F', R', Y, fun e => absurd e fun e => Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (e0 ▸ (P 0 (Nat.zero_le _)).memp) (e ▸ (eN ▸ (P N le_rfl).memp))⟩

end Rows

/-! ## Nested rows -/

section Nests

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H : ℝ}

/-- **Every nested row of any depth is a part**: the rows have the order `DoorCutsOrder`, and the growth is at least `2 (1 + 10^-10)`. -/
theorem doorCuts_nest (h : DoorShortNest DoorCutsOrder G lo hi S p q H) : DoorInnerGood G lo hi S p q H := by
  induction h with
  | node v hH => exact ⟨_, _, _, _, doorInner_node v hH, fun _ => rfl⟩
  | flip _ ih => exact ih.flip
  | @row N S p q H o k H' X grow h ih =>
    have E := X.frame
    by_cases long : 2 ≤ N
    · exact doorCuts_layout X long grow ih
    · obtain rfl : N = 1 := by have := E.some; omega
      have k0 : k 0 = .full := by
        rcases X.order with ⟨-, a⟩ | ⟨a, -⟩
        · exact a
        · omega
      have c := E.cut 0 one_pos
      rw [k0] at c
      have ad : G.Adj (p 0) (p 1) := c _ _ (Or.inl rfl) (Or.inl rfl)
      have e : growthNodes 1 S = {p 0, p 1} := by
        ext v
        rw [closed_nodes]
        have s0 := doorInner_nest_node (h 0 (by omega)) E.first
        have s1 := doorInner_nest_node (h 1 le_rfl) E.last
        constructor
        · rintro ⟨i, hi', hv⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi' with rfl | rfl
          · rw [s0] at hv; simp [Finset.mem_singleton.1 hv]
          · rw [s1] at hv; simp [Finset.mem_singleton.1 hv]
        · intro hv
          rcases Finset.mem_insert.1 hv with rfl | hv
          · exact ⟨0, by omega, by rw [s0]; simp⟩
          · exact ⟨1, le_rfl, by rw [s1]; exact hv⟩
      rw [e]
      exact ⟨_, _, _, _, doorInner_link ad (E.pos 0 one_pos) (E.low 0 one_pos _ _ (Or.inl rfl) (Or.inl rfl) ad) (X.high 0 one_pos _ _ (Or.inl rfl) (Or.inl rfl) ad) grow, fun e => absurd e ad.ne⟩

/-- **A plan for a nested row**, from one end to the other, with the ratio `fullCutsRatio`. -/
theorem doorCuts_plan (h : DoorShortNest DoorCutsOrder G lo hi S p q H) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q fullCutsRatio T := by
  obtain ⟨g, Q, F, R, P, Q0⟩ := doorCuts_nest h
  obtain ⟨T, t1, t2⟩ := P.thru S subset_rfl
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw L hL => ((t2 w).2.2 hw).trans ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := closed_tour (w := w) hL
  have g0 := P.posg
  have cap := P.capF w hw
  rw [← c3]
  unfold fullCutsRatio
  by_cases e : p = q
  · subst e
    have := (P.even w hw _ c1 (c1.port P.memp) c2).1
    rw [Q0 rfl] at this
    linarith
  · have := (P.odd w hw _ c1 (c4 e)).1
    linarith

end Nests

/-! ## Trees and levels -/

section Boxes

variable {o : ℝ} {X : GrowthBox}

/-- **Every copy of a tree has a plan with the ratio `fullCutsRatio`.** -/
theorem doorCuts_tree_plan (h : DoorShortTree DoorCutsOrder o X) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b)
    (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) : ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e (X.port false)) (e (X.port true)) fullCutsRatio T := by
  let fX : Fintype X.V := X.fin
  let dX : DecidableEq X.V := X.dec
  have Z : DoorShortNest DoorCutsOrder G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) o :=
    DoorShortNest.copy e.toEmbedding (show DoorShortNest DoorCutsOrder X.G X.lo X.hi Finset.univ (X.port false) (X.port true) o from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Z
  exact doorCuts_plan Z

/-- **Trees of rows of any depth, with the order `DoorCutsOrder` in every row**; the growth is at least `2 (1 + 10^-10)`.
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorCuts_tree (h : DoorShortTree DoorCutsOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | row => exact rowLengths_link _ _ _
  refine ⟨doorPairs_known_of h.pairs.good.2.1 h.pairs.good.2.2 (fun e _ _ _ h1 h2 => ?_) link, fun I hI => ?_⟩
  · obtain ⟨T, hT⟩ := doorCuts_tree_plan h e h1 h2
    exact ⟨T, hT.tour⟩
  · refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
    obtain ⟨e, h1, h2, h3, h4⟩ := hI
    obtain ⟨T, hT⟩ := doorCuts_tree_plan h e h1 h2
    rw [← h3, ← h4] at hT
    have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
      funext a b; simp [BranchLink]
    have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
      ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
    exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

theorem doorCuts_levels_tree {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorCutsOrder o n X) : DoorShortTree DoorCutsOrder (o n) X := by
  have b : (2 : ℝ) ≤ 2 * fullCutsBand := by unfold fullCutsBand; norm_num
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => exact (mul_pos (by linarith) ih).trans_le (h1 n)
  induction h with
  | zero => exact .row one_pos (fun j => j.elim0) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩ (by rw [mul_one]; exact h0)
  | flip _ ih => exact .flip ih
  | @succ n _ _ _ _ _ hc _ hκ ih => exact .row (pos n) ih hc hκ (h1 n)

/-- **Levels of every depth.**  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`; the constant does not depend on `n`. -/
theorem doorCuts_levels {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorCutsOrder o n X) : FullCutsSolved n X := by
  obtain ⟨⟨K, h2, h3⟩, h4⟩ := doorCuts_tree (doorCuts_levels_tree h0 h1 h)
  refine ⟨⟨K, h2, h3, ?_⟩, h4⟩
  obtain ⟨e, -⟩ := h2
  have := doorPairs_card h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- One link at both ends and the cuts `z` between them. -/
def doorCutsBetween (z : ℕ → MissKind) (M i : ℕ) : MissKind := if i = 0 then .into else if i = M then .out else z i

theorem doorCuts_between {z : ℕ → MissKind} {M : ℕ} (M1 : 1 ≤ M) : doorCutsBetween z M 0 = .into ∧ doorCutsBetween z M M = .out ∧ ∀ i, 0 < i → i < M → doorCutsBetween z M i = z i :=
  ⟨by simp [doorCutsBetween], by simp [doorCutsBetween, show M ≠ 0 by omega], fun i i0 i1 => by simp [doorCutsBetween, show i ≠ 0 by omega, show i ≠ M by omega]⟩

/-- **Without cuts with three links every order is allowed**: single links, pairs and full cuts between the two single links at the ends. -/
theorem doorCuts_pattern {z : ℕ → MissKind} {M : ℕ} (M1 : 1 ≤ M) (hM : M + 1 ≤ 10 ^ 9) (hz : ∀ i, 0 < i → i < M → z i = .pair ∨ z i = .one ∨ z i = .full) : DoorPairsPattern DoorCutsOrder M (doorCutsBetween z M) := by
  obtain ⟨k0, k1, k2⟩ := doorCuts_between (z := z) M1
  refine ⟨fun i hi' => ?_, Or.inr ⟨M1, hM, k0, k1, fun i i0 i1 => ?_, fun j j0 j1 e => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact Or.inr (Or.inl ⟨k0, by omega⟩)
    · rcases hi'.eq_or_lt with rfl | t
      exacts [Or.inr (Or.inr (Or.inl ⟨k1, i0⟩)), Or.inr (Or.inr (Or.inr ⟨i0, t⟩))]
  · rw [k2 i i0 i1]
    rcases hz i i0 i1 with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  · rw [k2 j j0 j1] at e
    rcases hz j j0 j1 with h | h | h <;> rw [e] at h <;> cases h

/-- **One cut with three links between pairs**, at any place `c` of the run. -/
theorem doorCuts_pattern_three {M c : ℕ} (c0 : 0 < c) (c1 : c < M) (hM : M + 1 ≤ 10 ^ 9) : DoorPairsPattern DoorCutsOrder M (doorCutsBetween (fun i => if i = c then .three else .pair) M) := by
  obtain ⟨k0, k1, k2⟩ := doorCuts_between (z := fun i => if i = c then .three else .pair) (M := M) (by omega)
  refine ⟨fun i hi' => ?_, Or.inr ⟨by omega, hM, k0, k1, fun i i0 i1 => ?_, fun j j0 j1 e => Or.inr fun i i0 i1 ne _ => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact Or.inr (Or.inl ⟨k0, by omega⟩)
    · rcases hi'.eq_or_lt with rfl | t
      exacts [Or.inr (Or.inr (Or.inl ⟨k1, i0⟩)), Or.inr (Or.inr (Or.inr ⟨i0, t⟩))]
  · rw [k2 i i0 i1]
    by_cases h : i = c <;> simp [h]
  · rw [k2 j j0 j1] at e
    have hj : j = c := by by_contra h; simp [h] at e
    rw [k2 i i0 i1]
    simp [show i ≠ c by omega]

/-- **A row that no older file covers**: its cuts are `into`, `pair`, `one`, `full`, `out`.  The first run is a short run without a full cut, the second one has a full cut. -/
theorem doorCuts_new_mixed : DoorPairsPattern DoorCutsOrder 4 (doorCutsBetween (fun i => if i = 1 then .pair else if i = 2 then .one else .full) 4) ∧
    ¬ DoorPairsPattern DoorNoFullOrder 4 (doorCutsBetween (fun i => if i = 1 then .pair else if i = 2 then .one else .full) 4) ∧ ¬ DoorPairsPattern DoorInnerOrder 4 (doorCutsBetween (fun i => if i = 1 then .pair else if i = 2 then .one else .full) 4) := by
  refine ⟨doorCuts_pattern (by omega) (by omega) fun i _ _ => ?_, fun bad => ?_, fun bad => ?_⟩
  · by_cases h : i = 1
    · simp [h]
    · by_cases h' : i = 2 <;> simp [h, h']
  · have k1 : doorCutsBetween (fun i => if i = 1 then .pair else if i = 2 then .one else .full) 4 1 = .pair := by simp [doorCutsBetween]
    rcases bad.order.rich 0 2 (by omega) ⟨Or.inr (by simp [doorCutsBetween]), Or.inl (by simp [doorCutsBetween]), by omega, fun l l0 l1 => Or.inr (Or.inl (by rw [show l = 1 by omega]; exact k1))⟩ with h | h
    · refine h.ne' (Finset.sum_eq_zero fun n hn => ?_)
      have := Finset.mem_range.1 hn
      rw [show 0 + 1 + n = 1 by omega, k1]; rfl
    · omega
  · rcases bad.order with ⟨h, -⟩ | ⟨-, -, -, -, h⟩
    · omega
    · have := h 3 (by omega) (by omega)
      simp [doorCutsBetween] at this

/-- **Boxes of all levels**: `Y (n + 1)` is a row of `ℓ n` copies of `Y n` with any allowed cuts `κ n`.  All of them are solved with the same constant. -/
theorem doorCuts_exists {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (ℓ : ℕ → ℕ) (κ : ℕ → ℕ → MissKind) (hℓ : ∀ n, 1 ≤ ℓ n ∧ DoorPairsPattern DoorCutsOrder (ℓ n) (κ n)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (κ n)) ∧ ∀ n, DoorPairsLevels DoorCutsOrder o n (Y n) ∧ FullCutsSolved n (Y n) := by
  let Y : ℕ → GrowthBox := fun n => Nat.rec oneSidedBase (fun n B => missBox (fun _ : Fin (ℓ n) => B) (o n) (fun _ => 1) (κ n)) n
  have lev : ∀ n, DoorPairsLevels DoorCutsOrder o n (Y n) := fun n => by
    induction n with
    | zero => exact .zero
    | succ n ih => exact .succ (hℓ n).1 (X := fun _ => Y n) (fun _ => ih) (c := fun _ => 1) (fun _ => rowLengths_one) (hℓ n).2
  exact ⟨Y, rfl, fun _ => rfl, fun n => ⟨lev n, doorCuts_levels h0 h1 (lev n)⟩⟩

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorCuts_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (o : ℝ), DoorShortTree DoorCutsOrder o X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, o, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorCuts_tree h1).2 I h2)

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorCuts
