module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorAlone

@[expose] public section

/-!
# Online exploration, variant `estimates`: runs of open cuts with a door at both ends and a single link beside them, at `ϑ = 2`, for any length and any depth

Hub task #7672 (continues #7646, `EstimatesDoorAlone`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.

A cut is *open* if it is full, a pair or has three links (`ThreeOpen`).  A *door* is a port at which a part with two ports is entered by a single link, or a port right behind an inner `into` cut (right before an inner `out` cut) without a link of its own.
A *two-door run* (`DoorBothRun`) has two parts or more, open cuts between them, and a door at both ends.  The field `once` of `DoorAloneOrder` allows none.  Here `once` is replaced by two weaker conditions (`DoorBothOrder`), so that the runs of item (a), a single link at both ends, and of item (b), a single link at one end and none at the other, are allowed **if they have enough full cuts**.
Item (c), no link at both ends, is not covered.

`o` is the lower end of the cuts, `t = 2 (1 + 10^-10) o` the upper end.

Hub task #7675 made the parts of this file more general and left its results as they were: `DoorBothLink` no longer asks for a full cut (the theorems that need one name it), and the block inside a row, the rows and the layers above them are stated for any condition that is enough for the block of a run (`DoorBothFits`, ending `_of`).
`EstimatesDoorNoFull` uses this for runs without a full cut, and removes the bound on the length for runs with one.

## Results

1. **A two-door run with a single link behind it is a block with the reserve `6/10^5 o` of a single link** (`doorBoth_block`): parts of any depth, any number `M` of cuts, if one cut is full and `M ≤ 10^6 + 1000 f`, where `f` is the number of full cuts.
2. **Rows** (`doorBoth_good`, `doorBoth_sound`): `once` is replaced by `DoorBothOrder`.  Its field `full` is the condition in 1; its field `link` says that each two-door run has a single link in front of it or behind it which no other two-door run uses.  Any number of two-door runs may follow each other.
3. **Trees and levels** (`doorBoth_tree`, `doorBoth_levels`): `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on all of them, at any depth and any growth `≥ 9/5`.  Every tree of `EstimatesDoorAlone` is one of them (`doorBoth_tree_alone`).
4. **The new rows exist** (`doorBoth_into`, `doorBoth_outward`, `doorBoth_repeat`, `doorBoth_exists`): every row of full cuts, single links and inner `into` cuts, in any order, and the mirror image with `out` cuts, for all lengths and at every depth.  They are no patterns of `EstimatesDoorAlone` as soon as they have a two-door run.
5. **No family of these instances proves row E2 at `ϑ = 2`** (`doorBoth_no_family`).

## Why it works

*Offline.*  Fix the weights.  Give the last part a second link to the node behind the single link, of weight `t` (`doorBothGraph`, `doorBothWeight`).  An offline walk has more ways then, so its cost does not grow; and now the run is a run from a door to a node, for which `EstimatesDoorRuns` has the bounds (`doorBoth_off`).  The robot does not use this link; it only occurs in the bounds.

*Walks.*  Behind a full cut the robot can come home from both ports of a part, for one constant `o` (`doorBoth_home`).  The single link has a weight `x` with `x + o ≤ 2 min(x, 9/5 o)`, so it pays this constant (`doorBoth_walks`).

*Round trips.*  Behind the last cut `j` that is no pair the way of the robot is forced; at `j` it can turn at either port (`doorBoth_turn`).  Against the least links this costs a constant `4 o` (`doorBoth_reach`).  Against a closed tour cut `j` costs `402/100 o`, and the single link, which is passed twice, pays `6/5 o` of it (`doorBoth_ratio`).

*Length.*  Each part gains at least about `2/10^5 o`, and a round trip costs about `o` more in each cut, times `2/10^5`.  What is left are errors of `10^-10 o` in each part and the constants; a full cut has a bonus of `1/20 o`.  This gives the bound on `M`.

## Status

"Fits" is `GrowthOk` for the weights.  "Run" is: `DoorRunsCuts`, parts `MixedRun` with nodes in `B`.  "Core" is `ThreeRowCore` with the lower ends `o`.  "Last" is: `j < N`, cut `j` open and no pair, all later cuts pairs.  "Layout" is `DoorRunsLayout`, parts `ClosedPart`, and weights that fit.
"Link" is `DoorBothLink`: `DoorRunsCuts` for the parts `0, …, M`, all cuts open, two ports in each part, the ports in the parts, part `M + 1` a single node outside them, whose only link into the run ends at `q M` and has its interval in `[o, t]`.  "Pieces" is: parts with `OneSidedMixPiece`.

| Source | Lean | Status |
|---|---|---|
| (none) home from both ports behind a full cut | `doorBoth_home_gain`, `doorBoth_home_straight`, `doorBoth_home` | PROVED (hypotheses: run, open cuts; for the first and the third a full cut `f < N`; for the second only for its second half) |
| (none) one step of a sum | `doorBoth_straight_succ` | PROVED (no hypothesis) |
| (none) the last cut that is no pair | `doorBoth_last`, `doorBoth_rev_pair` | PROVED (hypotheses: a cut that is no pair; a kind that is no pair) |
| (none) turn at the last cut that is no pair | `doorBoth_turn` | PROVED (hypotheses: `DoorRunsWay`, `MissCut` at all cuts, last, `K i` pays the later cuts (`DoorRunsPays`), `K j` pays any two links of cut `j`) |
| (none) round trip against the least links | `doorBoth_reach` | PROVED (hypotheses: core with upper ends `t`; the last part can be passed from both sides; `t ≤ 201/100 o`; open cuts; one that is no pair) |
| (none) round trip for any payments | `doorBoth_circle` | PROVED (hypotheses: `DoorRunsRow`, `MissCut` at all cuts, last, `K j` pays any two links of cut `j`) |
| (none) payments against a closed tour, from the door and from the node | `doorBoth_tour`, `doorBoth_tour_rev` | PROVED (hypotheses: layout, `W i` bounded by the numbers of the parts, `K i` bounded by twice the least links (`K1`) and by the two ports (`K2`), an even and joined use; for the second also `0 < N`, and `K2` not at its first cut) |
| (none) the same with any `ρ` in place of `9/8 o` | `doorBoth_tour_any`, `doorBoth_tour_rev_any` | PROVED (hypotheses: the same with `ρ`, and `0 ≤ ρ ≤ β o`) |
| (none) the second link | `doorBoth_weight_new`, `doorBoth_weight_old`, `doorBoth_adj`, `doorBoth_old`, `doorBoth_missWeight`, `doorBoth_cut`, `doorBoth_cost`, `doorBoth_part` | PROVED (hypotheses: another pair than the new one, except for the first; for `doorBoth_adj` no old link there; for `doorBoth_cut`, `doorBoth_cost`, `doorBoth_part` the same links, or weights, at the cut, on the use, in the part; a `MissCut`, a `ClosedPart` with weights that fit) |
| (none) the run with the second link | `DoorBothLink.none`, `.ne`, `.bound`, `.layout`, `.weight`, `.miss`, `.miss_last`, `.parts`, `.tour` | PROVED (hypotheses: link; indices in the run; weights that fit for `.bound`, `.layout`, `.miss_last`, `.parts`; parts `ClosedPart` for `.parts`; a `ClosedUse` for `.tour`) |
| (none) the offline bounds of a two-door run and its link | `doorBoth_low_le`, `doorBoth_off` | PROVED (hypotheses: link; for the second also `0 < M`, `κ i ≥ -o` for `i ≤ M`, `κ (M + 1) = 0`, parts `ClosedPart` with these numbers) |
| (none) the payment `402/100 o` | `doorBoth_pay_le` | PROVED (hypotheses: `0 < o`, the two numbers of the cut in `[o, 201/100 o]`, `m` at least the least of them with the cap `9/5 o`) |
| (none) round trip with these payments | `doorBoth_trip` | PROVED (hypotheses: `DoorRunsCuts`, ports in the parts, nodes in `B`, plans through the parts, last) |
| (none) round trips against closed tours | `doorBoth_ratio` | PROVED (hypotheses: link, pieces, `j < M`, weights that fit, an even and joined use) |
| (none) the same for any payments `W i`, `K i`, `K' i` | `doorBoth_ratio_any` | PROVED (hypotheses: link, `0 ≤ ρ ≤ β o`, parts `ClosedPart`, weights that fit, an even and joined use; `W i` bounded by the numbers of the parts, `K i` and `K' i` by the links of the cut, `c` by the single link, as the statement says) |
| (none) plans for both round trips with a ratio (`DoorBothRound`) | `doorBoth_round` | PROVED (hypotheses: link, a cut that is no pair, pieces) |
| (none) the run from the other end; over the link | `doorBoth_low_rev`, `doorBoth_back`, `DoorBothLink.nodes`, `.joined`, `.branch`, `.pays`, `.detour`, `.outside` | PROVED (hypotheses: none for the first; parts `MixedRun` for the second; else link; nodes in `B` for `.branch`, `.pays`, `.detour`, `.outside`; weights that fit for `.pays`; a plan through the last part, or through the run, for the last two) |
| (none) walks in both directions; round trips from both ends | `doorBoth_walks`, `doorBoth_trips` | PROVED (hypotheses: link, parts `MixedRun`, nodes in `B`, `f` at least the cost named in the statement; a full cut for the first, a cut that is no pair for the second) |
| (none) what a part gains; the bonus of a full cut | `doorBoth_gain`, `doorBoth_walk_gain`, `doorBoth_one_bonus` | PROVED (hypotheses: `OneSidedMixInv`, for the first also `0 < o`; none for the third) |
| (none) the least links of a cut and of a run | `doorBoth_miss_nonneg`, `doorBoth_low_sum` | PROVED (hypotheses: link, weights that fit; for the first `j < M`) |
| (none) the block from any plans | `doorBoth_make_of`, `doorBoth_make_low` | PROVED (hypotheses: for the first `0 < o`, pieces, an offline bound `Φ` (and `Φh`) with its `ClosedPart`, walks, round trips and `DoorBothRound` as in the statement, and the inequalities between the numbers; for the second link, `0 < M`, pieces with `OneSidedMixInv`, `κ (M + 1) = 0`, such plans against `doorBothLow`, and two inequalities) |
| (none) one choice of numbers for all parts | `doorBoth_choose` | PROVED (hypothesis: parts `OneSidedMixGood`) |
| (none) the block from its numbers | `doorBoth_make` | PROVED (hypotheses: link, a full cut, pieces with `OneSidedMixInv`, `κ (M + 1) = 0`, and the inequalities between `g'`, `C` and the sums that the statement names) |
| (none) **a two-door run and a single link: reserve `6/10^5 o`** | `doorBoth_block` | PROVED (hypotheses: link, a full cut, parts `OneSidedMixGood`, `M ≤ 10^6 + 1000 f`) |
| (none) that this is a condition as in `DoorBothFits` | `doorBoth_fits` | PROVED (no hypothesis) |
| (none) the ports of a two-door run, named along the run | `doorBoth_link_make` | PROVED (hypotheses: as for `doorBoth_link_run`, but for the parts only that their ports are in them, and without `C`) |
| (none) the same inside a row, from any port of the first part | `doorBoth_cut_ports`, `doorBoth_link_run` | PROVED (hypotheses: for the first a `MissCut` and the same ports in another order; for the second `0 < o`, `D ≥ 1`, parts `OneSidedMixGood` with two ports, open cuts, a condition `C` with `DoorBothFits C` that holds for `D` and `f`, intervals in `[o, t]`, disjoint parts with edges between neighbours at the ports only, `h` outside the parts with one link into them, at a port of the last) |
| (none) a cut with one link | `doorBoth_single` | PROVED (hypotheses: a `MissCut` of kind `one`, or `out` into a node) |
| (none) **a row with `DoorBothOrder` is a part** | `doorBoth_good`, `doorBoth_sound` | PROVED (hypotheses: `DoorPairsLayout DoorBothOrder`, `OneSidedMixSpan`, parts `OneSidedMixGood`; none for the second) |
| (none) the same for any condition with `DoorBothFits` | `doorBoth_good_of`, `doorBoth_sound_of` | PROVED (hypotheses: `DoorBothFits C`; for the first also as for `doorBoth_good`, with `DoorBothOrderOf C`) |
| (none) `DoorAloneOrder` allows no two-door run, and implies `DoorBothOrder`; the trees | `doorBoth_not_alone`, `doorBoth_order`, `doorBoth_tree_alone` | PROVED (hypotheses: a two-door run up to cut `j ≤ M`; `DoorAloneOrder`; `DoorPairsTree DoorAloneOrder`) |
| (none) **trees, ratio `≤ 2 - 1/(1.5 · 10^11)`** | `doorBoth_tree` | PROVED (hypothesis: `DoorPairsTree DoorBothOrder`) |
| (none) **levels** | `doorBoth_levels` | PROVED (hypotheses: `9/5 ≤ o 0`, `9/5 o n ≤ o (n + 1)`, `DoorPairsLevels DoorBothOrder`) |
| (none) rows without `out` cuts, or without `into` cuts | `doorBoth_pattern` | PROVED (hypotheses: first and last cut full; no `out`, or no `into`; the field `full` of `DoorBothOrder`) |
| (none) **items (a) and (b) for full cuts**, and that these rows are new | `doorBoth_into`, `doorBoth_outward`, `doorBoth_count_full` | PROVED (hypotheses: first and last cut full, all cuts `full`, `one` or `into` (`out`); new if there is a two-door run; for the third all cuts of the run full) |
| (none) `n + 1` runs in a row, each with `m + 1` full cuts and a single link at both ends | `doorBoth_repeat` | PROVED (no hypothesis) |
| (none) the rows occur at every depth and length | `doorBoth_exists` | PROVED (hypotheses: growth as for the levels, `1 ≤ M`, a pattern with `DoorBothOrder`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorBoth_no_family` | PROVED (hypothesis: every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) items (a), (b) for runs without a full cut, or with fewer full cuts than `full` asks | none here | NOT STATED here; see `EstimatesDoorNoFull` for one full cut at every length, and for at least `10^10` cuts of any kinds |
| (none) item (c): no link at both ends | none | NOT STATED |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Item (c): a two-door run from an inner `into` cut to an inner `out` cut, without a single link beside it.
* Two-door runs that would have to share a single link: for example a run from an `into` cut to a single link, followed by a run from this link to an `out` cut.  In general, a chain of such runs that begins with `into` and ends with `out`.
* Two-door runs without a full cut (only pairs and cuts with three links), and runs with more than `10^6 + 1000 f` cuts, where `f` is the number of full cuts.  `EstimatesDoorNoFull` covers most of these.
* Growth below `9/5` from one level to the next.
* Intervals of a cut outside `[o, 2 (1 + 10^-10) o]`, cuts of different weights in one row, and links other than those between the ports of neighbouring parts.
* `ϑ` other than `2`.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorBoth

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

/-! ## Ways home through a run with two ports at both ends -/

section Walk

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o : ℝ} {k : ℕ → MissKind} {i j f : ℕ} {a a' x y : V} {w : Sym2 V → ℝ}

variable (X : DoorRunsCuts G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B)

include X P hB

/-- **Behind a full cut `f` the robot can come home to `p 0` from both ports**, and every part gains as much as in `ThreeRowCore.onward`; the price is one constant `o`. -/
theorem doorBoth_home_gain (T : ∀ i < N, ThreeOpen (k i)) (hf : f < N) (kf : k f = .full) : ∀ d, f + 1 + d ≤ N → ∀ a, (a = p (f + 1 + d) ∨ a = q (f + 1 + d)) →
    GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes (f + 1 + d) S) fun w => doorAloneBack G p q A L g Y o (f + 1 + d) w + o := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := doorAlone_core X P hB
  have step : ∀ i < N, (∀ a, (a = p i ∨ a = q i) → GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes i S) fun w => doorAloneBack G p q A L g Y o i w + o) →
      ∀ a, (a = p (i + 1) ∨ a = q (i + 1)) → GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes (i + 1) S) fun w => doorAloneBack G p q A L g Y o (i + 1) w + o := fun i hN F a ha => by
    refine (doorWalks_back_both (S := S) o0 (T i hN) (X.cut i hN) (fun x y hx hy h => R.range i hN x y hx hy h) (fun a h => R.mem _ hN.le a h) (hB _ hN) (P _ hN) F ha).mono (fun _ h => h) (fun v hv => Finset.mem_union.2 (doorWalks_nodes_succ S v hv)) fun w _ => ?_
    rw [doorAlone_back_succ (i := i)]; linarith
  intro d
  induction d with
  | succ d ih => exact fun hd => step (f + 1 + d) (by omega) (ih (by omega))
  | zero =>
    intro _ a ha
    rcases doorAlone_back X P hB T f hf with ⟨h, hh, F⟩ | F
    swap
    · exact step f hf F a ha
    obtain ⟨a', hp⟩ := oneSided_other ha
    have full := X.cut f hf
    rw [kf] at full
    have l := full h a' hh hp.right
    refine (doorAlone_pass P hf hp (R.link hf hh hp.right l) F (doorWalks_nodes_succ S)).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have b := (R.lim hf hw hh hp.right l).2
    have m := doorAlone_cut_ge (G := G) (p := p) (q := q) (i := f) (w := w) (o := o) (H := 9 / 5 * o) (m := o) (by linarith) (by linarith) fun u v hu hv l => (R.lim hf hw hu hv l).1
    have Q := P (f + 1) hf
    have g0 : 0 ≤ g (f + 1) := by have := Q.posW; unfold threeW at this; linarith
    have L0 := Q.posL
    have e : threeGain o (2 * fullCutsBand * o) (L (f + 1)) (g (f + 1)) + o / 5000 - g (f + 1) ≤ o := by
      unfold threeGain
      rcases max_choice (g (f + 1) - (2 * fullCutsBand * o - 2 * o)) ((4 * o - 2 * fullCutsBand * o + g (f + 1) - 2 * L (f + 1)) / 3) with e | e <;> rw [e] <;> linarith
    show _ ≤ doorAloneBack G p q A L g Y o (f + 1) w + o
    rw [doorAlone_back_succ (i := f)]
    beta_reduce at b
    linarith

omit [DecidableEq V] X P hB in
/-- What the way home costs with one walk through every part. -/
theorem doorBoth_straight_succ (c : ℝ) : ∑ j ∈ Finset.range (i + 1 + 1), (2 * Y j w - A j / 5000 - g j) + ∑ j ∈ Finset.range (i + 1), (2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + c) =
    (∑ j ∈ Finset.range (i + 1), (2 * Y j w - A j / 5000 - g j) + ∑ j ∈ Finset.range i, (2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + c)) + (2 * missCut G p q (9 / 5 * o) (fun _ => o) i w + c) + (2 * Y (i + 1) w - A (i + 1) / 5000 - g (i + 1)) := by
  rw [Finset.sum_range_succ _ (i + 1), Finset.sum_range_succ (fun j => 2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + c) i]; ring

/-- **The same with one walk through every part**: from one port of every part, and behind a full cut from both. -/
theorem doorBoth_home_straight (T : ∀ i < N, ThreeOpen (k i)) : ∀ i ≤ N, (∃ h, (h = p i ∨ h = q i) ∧ GrowthPlan G B (GrowthOk G B lo hi) h (p 0) (growthNodes i S) fun w =>
      ∑ j ∈ Finset.range (i + 1), (2 * Y j w - A j / 5000 - g j) + ∑ j ∈ Finset.range i, (2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + (2 * fullCutsBand * o - 2 * o))) ∧
    ((∃ f < i, k f = .full) → ∀ a, (a = p i ∨ a = q i) → GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes i S) fun w =>
      ∑ j ∈ Finset.range (i + 1), (2 * Y j w - A j / 5000 - g j) + ∑ j ∈ Finset.range i, (2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + (2 * fullCutsBand * o - 2 * o))) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := doorAlone_core X P hB
  intro i
  induction i with
  | zero =>
    refine fun _ => ⟨⟨q 0, Or.inr rfl, (doorWalks_run_walk (P 0 (Nat.zero_le _))).2.mono (fun _ h => h) (fun v hv => by simpa [growthNodes] using hv) fun w _ => by simp⟩, fun ⟨f, hf, _⟩ => absurd hf (Nat.not_lt_zero f)⟩
  | succ i ih =>
    intro hN
    obtain ⟨⟨h, hh, F⟩, F'⟩ := ih (by omega)
    have pass : ∀ {x a a'}, (x = p i ∨ x = q i) → GrowthPair p q (i + 1) a a' → G.Adj x a' → (GrowthPlan G B (GrowthOk G B lo hi) x (p 0) (growthNodes i S) fun w =>
        ∑ j ∈ Finset.range (i + 1), (2 * Y j w - A j / 5000 - g j) + ∑ j ∈ Finset.range i, (2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + (2 * fullCutsBand * o - 2 * o))) →
        GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes (i + 1) S) fun w =>
          ∑ j ∈ Finset.range (i + 1 + 1), (2 * Y j w - A j / 5000 - g j) + ∑ j ∈ Finset.range (i + 1), (2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + (2 * fullCutsBand * o - 2 * o)) := fun {x a a'} hx hp l F => by
      refine (doorAlone_pass P hN hp (R.link hN hx hp.right l) F (doorWalks_nodes_succ S)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      have b := (R.lim hN hw hx hp.right l).2
      have m := doorAlone_cut_ge (G := G) (p := p) (q := q) (i := i) (w := w) (o := o) (H := 9 / 5 * o) (m := o) (by linarith) (by linarith) fun u v hu hv l => (R.lim hN hw hu hv l).1
      rw [doorBoth_straight_succ]
      beta_reduce at b
      linarith
    refine ⟨?_, fun ⟨f, hf, kf⟩ a ha => ?_⟩
    · obtain ⟨y, hy, l⟩ := R.start i hN h hh
      obtain ⟨y', hp⟩ := oneSided_other hy
      exact ⟨y', hp.right, pass hh (miss_swap hp) l F⟩
    · obtain ⟨a', hp⟩ := oneSided_other ha
      rcases Nat.lt_succ_iff_lt_or_eq.1 hf with c | rfl
      · obtain ⟨x, hx, l⟩ := (closed_open_ends (X.cut i hN) (T _ hN)).2 a' hp.right
        exact pass hx hp l (F' ⟨f, c, kf⟩ x hx)
      · have full := X.cut f hN
        rw [kf] at full
        exact pass hh hp (full h a' hh hp.right) F

/-- **Home from both ports of the last part, in two ways**, if there is a full cut: with all gains and one constant `o`, or with one walk through every part. -/
theorem doorBoth_home (T : ∀ i < N, ThreeOpen (k i)) (hf : f < N) (kf : k f = .full) (ha : a = p N ∨ a = q N) :
    (GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes N S) fun w => 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (N + 1), A j) / 5000 - ∑ j ∈ Finset.range (N + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) + o) ∧
      GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes N S) fun w => 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (N + 1), A j) / 5000 - ∑ j ∈ Finset.range (N + 1), g j + N * (2 * fullCutsBand * o - 2 * o) := by
  have o0 := X.pos
  constructor
  · obtain ⟨d, hd⟩ : ∃ d, N = f + 1 + d := ⟨N - (f + 1), by omega⟩
    have := doorBoth_home_gain X P hB T hf kf d hd.ge a (hd ▸ ha)
    rw [← hd] at this
    refine this.mono (fun _ h => h) subset_rfl fun w _ => ?_
    have n0 : (0 : ℝ) ≤ (N + 1 : ℕ) * (o / 50000000000) := by positivity
    simp only [doorAloneBack, missLow, rowLengthsGain, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  · refine ((doorBoth_home_straight X P hB T N le_rfl).2 ⟨f, hf, kf⟩ a ha).mono (fun _ h => h) subset_rfl fun w _ => ?_
    simp only [missLow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith

end Walk

/-! ## Round trips through a run with two ports at both ends -/

section Trips

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g : ℕ → ℝ} {Z W K : ℕ → (Sym2 V → ℝ) → ℝ} {o t H θ : ℝ} {k : ℕ → MissKind} {i j : ℕ} {a a' e x y : V} {w : Sym2 V → ℝ}

/-- Read from the other end, a cut is a pair if it is one. -/
theorem doorBoth_rev_pair {κ : MissKind} (h : κ ≠ .pair) : κ.rev ≠ .pair := by cases κ <;> first | exact h | exact fun e => by cases e

omit [DecidableEq V] in
/-- The last cut that is no pair. -/
theorem doorBoth_last (h : ∃ f < N, k f ≠ .pair) : ∃ j < N, k j ≠ .pair ∧ ∀ i, j < i → i < N → k i = .pair := by
  classical
  obtain ⟨f, hf, kf⟩ := h
  have hs : ((Finset.range N).filter fun i => k i ≠ .pair).Nonempty := ⟨f, Finset.mem_filter.2 ⟨Finset.mem_range.2 hf, kf⟩⟩
  obtain ⟨j, h1, h2⟩ := Finset.exists_max_image _ id hs
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
  refine ⟨j, Finset.mem_range.1 h3, h4, fun i hi hi' => by_contra fun hn => ?_⟩
  have := h2 i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi', hn⟩)
  simp only [id] at this
  omega

/-- **At the last cut `j` that is no pair the way home may begin at either port**, for any payments.  Behind it the way of the robot is forced; `K j` pays any two of its links.  This is the inner step of `DoorRunsRow.reach` and of `doorWalks_reach`, without a node in front of the run. -/
theorem doorBoth_turn (way : DoorRunsWay G B lo hi N S p q W) (cut : ∀ i < N, MissCut G p q i (k i)) (hj : j < N) (kj : ThreeOpen (k j)) (hjk : k j ≠ .pair) (after : ∀ i, j < i → i < N → k i = .pair)
    (pays : ∀ i, j < i → i < N → DoorRunsPays G B lo hi p q (K i) θ i)
    (big : ∀ w, GrowthOk G B lo hi w → ∀ u u' v v', (u = p j ∨ u = q j) → (u' = p j ∨ u' = q j) → (v = p (j + 1) ∨ v = q (j + 1)) → (v' = p (j + 1) ∨ v' = q (j + 1)) → G.Adj u v → G.Adj u' v' → w s(u, v) + w s(u', v') ≤ K j w) :
    ∀ {a a'}, GrowthPair p q j a a' → DoorRunsHome G B lo hi N S W K e j a a ∧ DoorRunsHome G B lo hi N S W K e j a a' := by
  let Same : ℕ → Prop := fun i => ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K e i a a
  let Other : ℕ → Prop := fun i => ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K e i a a'
  have tail : ∀ d i, i + d = N → j < i → Same i ∨ Other i := by
    intro d
    induction d with
    | zero =>
      intro i hd _
      obtain rfl : i = N := by omega
      refine Or.inr fun {a a'} h Kn hK U T P => ?_
      exact (((way.walk i le_rfl h).mono hK subset_rfl fun _ _ => le_rfl).seq (U := U ∪ S i) (U₂ := U) (C := fun w => T w + W i w) (fun _ => P.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith)
        fun v hv => (Finset.mem_union.1 hv).symm).mono (fun _ h => h) (by simp) fun w _ => by simp [doorRunsRest]
    | succ d ih =>
      intro i hd hi'
      have hN : i < N := by omega
      rcases ih (i + 1) (by omega) (by omega) with F | F
      · exact Or.inr fun h => way.other hN (pays i hi' hN) F h
      · refine Or.inl fun {a a'} h => ?_
        have c := cut i hN
        rw [after i hi' hN] at c
        obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, h6⟩ := c
        have step : ∀ {a a' b b'}, GrowthPair p q i a a' → GrowthPair p q (i + 1) b b' → G.Adj a b → G.Adj a' b' → ¬ G.Adj a b' → ¬ G.Adj a' b → DoorRunsHome G B lo hi N S W K e i a a := fun {a a' b b'} h h' h3 h4 h5 h6 =>
          way.first hN h h'.right h'.left h.left h4 h3 (fun w hw => by
            have := (pays i hi' hN w hw h b b' h'.left h'.right h3 h4 (fun v hv hav => by rcases miss_port h' hv with rfl | rfl; exacts [le_rfl, absurd hav h5]) fun v hv hav => by
              rcases miss_port h' hv with rfl | rfl; exacts [absurd hav h6, le_rfl]).1
            linarith) (F (miss_swap h'))
        rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [step h h2 h3 h4 h5 h6, step h (miss_swap h2) h4 h3 h6 h5]
  obtain ⟨u, u', b, b', h1, h2, h3, h4, h5⟩ : ∃ u u' b b', GrowthPair p q j u u' ∧ GrowthPair p q (j + 1) b b' ∧ G.Adj u b ∧ G.Adj u b' ∧ G.Adj u' b := by
    have c := cut j hj
    rcases kj with h | h | h
    · rw [h] at c
      exact ⟨_, _, _, _, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, c _ _ (Or.inl rfl) (Or.inl rfl), c _ _ (Or.inl rfl) (Or.inr rfl), c _ _ (Or.inr rfl) (Or.inl rfl)⟩
    · exact absurd h hjk
    · rw [h] at c
      obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, -⟩ := c
      exact ⟨u, u', b, b', h1, h2, h3, h4, h5⟩
  intro a a' h
  rcases tail (N - (j + 1)) (j + 1) (by omega) (by omega) with F | F
  · constructor
    · have l : G.Adj a b ∧ G.Adj a' b := by rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨h3, h5⟩; exact ⟨h5, h3⟩]
      exact way.first hj h h2.left h2.left h.left l.2 l.1 (fun w hw => big w hw _ _ _ _ h.right h.left h2.left h2.left l.2 l.1) (F h2)
    · have l : G.Adj a' b := by rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h5; exact h3]
      exact way.first hj h h2.left h2.left h.right l l (fun w hw => big w hw _ _ _ _ h.right h.right h2.left h2.left l l) (F h2)
  · constructor
    · rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact way.first hj h h2.left h2.right h.left h5 h4 (fun w hw => big w hw _ _ _ _ h.right h.left h2.left h2.right h5 h4) (F h2)
      · exact way.first hj h h2.right h2.left h.left h4 h5 (fun w hw => big w hw _ _ _ _ h.right h.left h2.right h2.left h4 h5) (F (miss_swap h2))
    · rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact way.final hj h h2.left h2.right h3 h4 (fun w hw => big w hw _ _ _ _ h.left h.left h2.left h2.right h3 h4) (F h2)
      · exact way.first hj h h2.left h2.right h.right h3 h4 (fun w hw => big w hw _ _ _ _ h.right h.right h2.left h2.right h3 h4) (F h2)

/-- **A round trip from one port of the first part**, against the least links: `4 o` more than between two nodes.  One cut that is no pair is enough. -/
theorem doorBoth_reach (R : ThreeRowCore G B lo hi N S p q A L g Z (fun _ => o) (fun _ => t) k H) (last : ∀ {a a'}, GrowthPair p q N a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S N) fun w => 2 * Z N w - A N / 5000 - g N)
    (up : t ≤ 201 / 100 * o) (T : ∀ i < N, ThreeOpen (k i)) (full : ∃ f < N, k f ≠ .pair) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 4 * o + fullCutsRest G N p q A g Z o t k H 0 w := by
  obtain ⟨j, hj, hjk, after⟩ := doorBoth_last full
  have o0 : 0 < o := R.pos j hj
  have both := fun {a a'} => doorBoth_turn (e := p 0) (a := a) (a' := a') (θ := (t + o) / 2) (K := fun i w => doorWalksCut G p q o t k H i w + if i = j then 2 * o else 0) (doorWalks_way (C := 0) R last le_rfl) R.cut hj (T j hj) hjk after (fun i hi hN => by
      have := doorWalks_pays R up hN (by rw [after i hi hN]; rfl)
      have e : (fun w => doorWalksCut G p q o t k H i w + if i = j then 2 * o else 0) = doorWalksCut G p q o t k H i := by funext w; simp only [ite_eq_right hi.ne', add_zero]
      rwa [e]) fun w hw u u' v v' hu hu' hv hv' h1 h2 => by
    have a1 := (R.lim hj hw hu hv h1).2
    have a2 := (R.lim hj hw hu' hv' h2).2
    have m := (miss_spec (ω := fun _ => o) (R.pos j hj) (R.cap j hj) (fun hx hy hxy => (R.lim hj hw hx hy hxy).1) (Or.inl ⟨rfl, rfl⟩ : GrowthPair p q j _ _) (b := p (j + 1)) (b' := q (j + 1)) (Or.inl ⟨rfl, rfl⟩)).1
    have b : fullCutsBonus (k j) ≤ 1 / 20 := by cases k j <;> norm_num [fullCutsBonus]
    have b := mul_le_mul_of_nonneg_right b o0.le
    simp only [doorWalksCut, ite_true]
    beta_reduce at a1 a2 m ⊢
    linarith
  have rest : ∀ w, doorRunsRest N (doorWalksPart N A g Z 0) (fun i w => doorWalksCut G p q o t k H i w + if i = j then 2 * o else 0) j w = 2 * o + fullCutsRest G N p q A g Z o t k H j w := fun w => by
    have e1 : doorRunsRest N (doorWalksPart N A g Z 0) (fun i w => doorWalksCut G p q o t k H i w + if i = j then 2 * o else 0) (j + 1) w = doorRunsRest N (doorWalksPart N A g Z 0) (doorWalksCut G p q o t k H) (j + 1) w := by
      unfold doorRunsRest
      refine congrArg (· + _) (Finset.sum_congr rfl fun i hi' => ?_)
      have := (Finset.mem_Ico.1 hi').1
      simp only [ite_eq_right (by omega : ¬ i = j), add_zero]
    have e2 := doorWalks_rest (G := G) (p := p) (q := q) (A := A) (g := g) (Z := Z) (o := o) (t := t) (k := k) (H := H) (C := 0) (w := w) (i := j) (N := N)
    rw [doorRuns_rest_succ hj] at e2 ⊢
    rw [e1]
    simp only [ite_true] at e2 ⊢
    linarith
  have F : DoorWalksOne G B lo hi N S p q A g Z o t k H (p 0) (2 * o) j := fun a a' h c hc Kn hK U T P => by
    rcases hc with rfl | rfl
    · exact ((both h).1 Kn hK U T P).mono (fun _ h => h) subset_rfl fun w _ => by rw [rest]; linarith
    · exact ((both h).2 Kn hK U T P).mono (fun _ h => h) subset_rfl fun w _ => by rw [rest]; linarith
  have down : ∀ d i, i + d = j → DoorWalksOne G B lo hi N S p q A g Z o t k H (p 0) (4 * o) i ∧ DoorWalksTwo G B lo hi N S p q A g Z o t k H (p 0) (2 * o) i := by
    intro d
    induction d with
    | zero => intro i hd; obtain rfl : i = j := by omega
              exact ⟨F.mono (by linarith), F.two⟩
    | succ d ih => exact fun i hd => doorWalks_step R last up (by linarith) (by linarith) (by omega) (T i (by omega)) (ih (i + 1) (by omega))
  exact doorWalks_start (R.mem 0 (Nat.zero_le _) _ (Or.inl rfl)) (down j 0 (by omega)).1 fun w => le_rfl

/-- **The same with the payments of `EstimatesDoorRuns`**, which have a ratio against closed tours: every cut costs `K i`, and `K j` pays any two links of cut `j`. -/
theorem doorBoth_circle (R : DoorRunsRow G B lo hi N S p q W K θ) (cut : ∀ i < N, MissCut G p q i (k i)) (hj : j < N) (kj : ThreeOpen (k j)) (hjk : k j ≠ .pair) (after : ∀ i, j < i → i < N → k i = .pair)
    (big : ∀ w, GrowthOk G B lo hi w → ∀ u u' v v', (u = p j ∨ u = q j) → (u' = p j ∨ u' = q j) → (v = p (j + 1) ∨ v = q (j + 1)) → (v' = p (j + 1) ∨ v' = q (j + 1)) → G.Adj u v → G.Adj u' v' → w s(u, v) + w s(u', v') ≤ K j w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => ∑ j ∈ Finset.range (N + 1), W j w + ∑ j ∈ Finset.range N, K j w := by
  have both := fun {a a'} => doorBoth_turn (e := p 0) (a := a) (a' := a') R.way cut hj kj hjk after (fun i _ hN => R.pay i hN) big
  have down : ∀ d i, i + d = j → ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K (p 0) i a a ∧ DoorRunsHome G B lo hi N S W K (p 0) i a a' := by
    intro d
    induction d with
    | zero => intro i hd; obtain rfl : i = j := by omega
              exact both
    | succ d ih =>
      intro i hd
      have F := fun {a a'} => ih (i + 1) (by omega) (a := a) (a' := a')
      exact fun {a a'} h => ⟨R.same (by omega) F h, R.other (by omega) (fun h => (F h).1) h⟩
  have st : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) ∅ fun _ => 0 := growth_stay (R.mem 0 (Nat.zero_le _) _ (Or.inl rfl)) (by simp) fun _ _ => le_rfl
  refine ((down j 0 (by omega) (Or.inl ⟨rfl, rfl⟩)).1 _ (fun _ h => h) ∅ _ st).mono (fun _ h => h) (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w _ => ?_
  simp only [doorRunsRest, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib]
  linarith

end Trips

/-! ## Payments against closed tours -/

section Tour

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {Xn Cn Dn : ℕ → (Sym2 V → ℝ) → ℝ} {W K : ℕ → ℝ} {w : Sym2 V → ℝ} {μ : Sym2 V → ℕ}

/-- **Payments against a closed tour of a run from a door to a node**, for any payments `K i` at the cuts: this is the second half of `doorRuns_loop`, which has it for `doorRunsCut`.
A walk through a part may cost `ρ` more than two closed tours there, for any `ρ` up to `oneSidedMixRatio o`. -/
theorem doorBoth_tour_any (X : DoorRunsLayout G lo hi N S p q o k) (Q : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (Xn i) (Cn i) (Dn i)) (hw : GrowthOk G (growthNodes N S) lo hi w)
    {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ oneSidedMixRatio * o)
    (hW : ∀ i ≤ N, W i ≤ oneSidedMixRatio * Xn i w ∧ W i ≤ oneSidedMixRatio * Cn i w ∧ W i ≤ oneSidedMixRatio * Dn i w + ρ) (K1 : ∀ i < N, K i ≤ oneSidedMixRatio * (2 * missCut G p q (9 / 5 * o) (fun _ => o) i w))
    (K2 : ∀ i < N, K i ≤ oneSidedMixRatio * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - ρ)
    (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (E : Even (closedDeg (growthNodes N S) μ (p 0))) (J : ClosedJoin (growthNodes N S) (p 0) (p N) μ) :
    ∑ i ∈ Finset.range (N + 1), W i + ∑ i ∈ Finset.range N, K i ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w := by
  have o0 := X.pos
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(Q i hi).memp, (Q i hi).memq⟩
  have F' := X.frame hm
  have m0 : p 0 ∈ growthNodes N S := growth_sub (Nat.zero_le N) S (hm 0 (Nat.zero_le _)).1
  have hm' := doorAlone_ports hm
  have C := closed_row F' (hi := doorRunsUp o hi) (X := doorRunsNum Xn) (C := doorRunsNum Cn) (D := doorRunsNum Dn) fun i hi' => by
    cases i with
    | zero => exact closed_node _
    | succ i => exact doorRuns_part (Q i (by omega))
  have hw' : GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) (doorRunsParts S)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := by rw [doorRuns_nodes]; exact doorRuns_ok hw
  obtain ⟨u1, u2⟩ := doorRuns_use (n := 2) m0 two_ne_zero U (fun _ => iff_of_true even_two E) fun _ => even_two
  have low := C.round _ hw' (doorRunsUse (p 0) 2 μ) (by rw [doorRuns_nodes]; exact u1) (by rw [doorRuns_nodes]; exact (doorRuns_deg_none m0).symm ▸ even_two) (by rw [doorRuns_nodes]; exact u2 J)
  rw [doorRuns_nodes, doorRuns_cost m0] at low
  have eq1 : ∀ i, oneSidedMixPort (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) o (i + 1) (doorRunsUp o w) (doorRunsPort p (i + 1)) = oneSidedMixPort G p q o i w (p i) := fun i => by
    simp only [oneSidedMixPort, doorRunsPort, doorRuns_missWeight]
  have eq2 : ∀ i, oneSidedMixPort (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) o (i + 1) (doorRunsUp o w) (doorRunsPort q (i + 1)) = oneSidedMixPort G p q o i w (q i) := fun i => by
    simp only [oneSidedMixPort, doorRunsPort, doorRuns_missWeight]
  have eq3 : ∀ i, missCut (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) (fun _ => o) (i + 1) (doorRunsUp o w) = missCut G p q (9 / 5 * o) (fun _ => o) i w := fun i => by
    simp only [missCut, firstCut, growthCut, mixedCap, doorRunsPort, doorRuns_missWeight]
  have main := oneSidedMix_against_any (ρ := ρ) (X := doorRunsNum Xn) (C := doorRunsNum Cn) (D := doorRunsNum Dn)
    (W := fun i => doorRunsNum (fun i _ => W i) i (doorRunsUp o w)) (K := fun i => if i = 0 then oneSidedMixRatio * (2 * o) else K (i - 1)) F' hm' hw' β1 ρ0 ρ1 (fun i hi' => ?_) (fun i hi' => ?_) fun i hi' i0 => ?_
  · have e2 : (∑ j ∈ Finset.range (N + 1), if j = 0 then oneSidedMixRatio * (2 * o) else K (j - 1)) = ∑ j ∈ Finset.range N, K j + oneSidedMixRatio * (2 * o) := by
      rw [Finset.sum_range_succ']; simp
    rw [Finset.sum_range_succ', e2] at main
    simp only [doorRunsNum] at main
    have := mul_le_mul_of_nonneg_left low (by linarith : 0 ≤ oneSidedMixRatio)
    push_cast at this
    unfold closedRound at *
    linarith
  · cases i with
    | zero => simp only [doorRunsNum]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    | succ i => simp only [doorRunsNum, doorRuns_down]; exact hW i (by omega)
  · cases i with
    | zero =>
      have := closed_miss_ge F' hm' hw' (Nat.succ_pos N)
      simp only [ite_true]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    | succ i => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; rw [eq3]; exact K1 i (by omega)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [eq1, eq2]; exact K2 i (by omega)

/-- The case `ρ = 9/8 o` of `doorBoth_tour_any`. -/
theorem doorBoth_tour (X : DoorRunsLayout G lo hi N S p q o k) (Q : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (Xn i) (Cn i) (Dn i)) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (hW : ∀ i ≤ N, W i ≤ oneSidedMixRatio * Xn i w ∧ W i ≤ oneSidedMixRatio * Cn i w ∧ W i ≤ oneSidedMixRatio * Dn i w + 9 / 8 * o) (K1 : ∀ i < N, K i ≤ oneSidedMixRatio * (2 * missCut G p q (9 / 5 * o) (fun _ => o) i w))
    (K2 : ∀ i < N, K i ≤ oneSidedMixRatio * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - 9 / 8 * o)
    (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (E : Even (closedDeg (growthNodes N S) μ (p 0))) (J : ClosedJoin (growthNodes N S) (p 0) (p N) μ) :
    ∑ i ∈ Finset.range (N + 1), W i + ∑ i ∈ Finset.range N, K i ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w :=
  have := mul_le_mul_of_nonneg_right oneSidedMix_ratio.1 X.pos.le
  doorBoth_tour_any X Q hw (by linarith [X.pos]) (by linarith [X.pos]) hW K1 K2 U E J

/-- **The same from the node to the door**: the payments `K i` belong to the cuts of the reversed row, and nothing but `K1` is asked at its first cut.  Compare the second half of `doorRuns_pool`. -/
theorem doorBoth_tour_rev_any (X : DoorRunsLayout G lo hi N S p q o k) (N0 : 0 < N) (Q : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (Xn i) (Cn i) (Dn i)) (hw : GrowthOk G (growthNodes N S) lo hi w)
    {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ oneSidedMixRatio * o)
    (hW : ∀ i ≤ N, W i ≤ oneSidedMixRatio * Xn i w ∧ W i ≤ oneSidedMixRatio * Cn i w ∧ W i ≤ oneSidedMixRatio * Dn i w + ρ) (K1 : ∀ i < N, K i ≤ oneSidedMixRatio * (2 * missCut G (fun j => q (N - j)) (fun j => p (N - j)) (9 / 5 * o) (fun _ => o) i w))
    (K2 : ∀ i < N, i ≠ 0 → K i ≤ oneSidedMixRatio * (oneSidedMixPort G (fun j => q (N - j)) (fun j => p (N - j)) o i w (q (N - i)) + oneSidedMixPort G (fun j => q (N - j)) (fun j => p (N - j)) o i w (p (N - i))) - ρ)
    (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (E : Even (closedDeg (growthNodes N S) μ (p 0))) (J : ClosedJoin (growthNodes N S) (p 0) (p N) μ) :
    ∑ i ∈ Finset.range (N + 1), W i + ∑ i ∈ Finset.range N, K i ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w := by
  have o0 := X.pos
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(Q i hi).memp, (Q i hi).memq⟩
  have F' := doorRuns_frame_rev (X.frame hm)
  have m0 : p 0 ∈ growthNodes N S := growth_sub (Nat.zero_le N) S (hm 0 (Nat.zero_le _)).1
  have mN : p N ∈ growthNodes N S := growth_sub le_rfl S (hm N le_rfl).1
  have hm' : ∀ i ≤ N + 1, doorRunsPort q (N + 1 - i) ∈ doorRunsParts S (N + 1 - i) ∧ doorRunsPort p (N + 1 - i) ∈ doorRunsParts S (N + 1 - i) := fun i _ => (doorAlone_ports hm _ (Nat.sub_le _ _)).symm
  have flip : ∀ {T : Finset V} {a b : V} {X' C' D' : (Sym2 V → ℝ) → ℝ}, ClosedPart G lo hi T a b X' C' D' → ClosedPart G lo hi T b a X' C' D' := fun {T a b X' C' D'} P => by
    have ev : ∀ {μ}, ClosedUse G T b a μ → (Even (closedDeg T μ a) ↔ Even (closedDeg T μ b)) := fun U => oneSidedNest_ports (oneSidedNest_use_swap U) P.memp P.memq
    exact ⟨P.memq, P.memp, fun w hw μ U h => P.walk w hw μ (oneSidedNest_use_swap U) (by rw [← Nat.not_even_iff_odd] at h ⊢; exact fun e => h ((ev U).1 e)),
      fun w hw μ U h J => P.round w hw μ (oneSidedNest_use_swap U) ((ev U).2 h) (oneSidedNest_join_swap J P.memq), fun w hw μ U h => P.split w hw μ (oneSidedNest_use_swap U) ((ev U).2 h)⟩
  have parts : ∀ i ≤ N + 1, ClosedPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsParts S i) (doorRunsPort q i) (doorRunsPort p i) (doorRunsNum Xn i) (doorRunsNum Cn i) (doorRunsNum Dn i) := fun i hi' => by
    cases i with
    | zero => exact closed_node _
    | succ i => exact doorRuns_part (flip (Q i (by omega)))
  have C := closed_row F' (hi := doorRunsUp o hi) (X := fun i => doorRunsNum Xn (N + 1 - i)) (C := fun i => doorRunsNum Cn (N + 1 - i)) (D := fun i => doorRunsNum Dn (N + 1 - i)) fun i _ => parts _ (Nat.sub_le _ _)
  have nr' := firstLinks_nodes_rev (N + 1) (doorRunsParts S)
  have hw1 : GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) (doorRunsParts S)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := by rw [doorRuns_nodes]; exact doorRuns_ok hw
  have hw' : GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) fun j => doorRunsParts S (N + 1 - j)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := by rw [nr']; exact hw1
  obtain ⟨u1, u2⟩ := doorRuns_use (n := 2) m0 two_ne_zero U (fun _ => iff_of_true even_two E) fun _ => even_two
  have t0 : none ∈ insert none ((growthNodes N S).map Function.Embedding.some) := Finset.mem_insert_self _ _
  have tN : some (p N) ∈ insert none ((growthNodes N S).map Function.Embedding.some) := Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ mN)
  have s0 : doorRunsPort q (N + 1 - 0) = some (p N) := congrArg some X.last.symm
  have s1 : doorRunsPort q (N + 1 - (N + 1)) = none := by rw [Nat.sub_self]; rfl
  have low := C.round _ hw' (doorRunsUse (p 0) 2 μ) (by rw [nr', doorRuns_nodes, s0, s1]; exact oneSidedNest_use_swap u1)
    (by rw [nr', doorRuns_nodes, s0]; exact (oneSidedNest_ports u1 t0 tN).1 ((doorRuns_deg_none m0).symm ▸ even_two)) (by rw [nr', doorRuns_nodes, s0, s1]; exact oneSidedNest_join_swap (u2 J) t0)
  rw [nr', doorRuns_nodes, doorRuns_cost m0] at low
  have sh : ∀ {i}, i ≤ N → N + 1 - i = N - i + 1 := fun h => by omega
  have pp : ∀ {i}, i ≤ N → doorRunsPort q (N + 1 - i) = some (q (N - i)) := fun h => by rw [sh h]; rfl
  have pq : ∀ {i}, i ≤ N → doorRunsPort p (N + 1 - i) = some (p (N - i)) := fun h => by rw [sh h]; rfl
  have eq1 : ∀ i < N, ∀ x, oneSidedMixPort (doorRunsGraph G (p 0)) (fun j => doorRunsPort q (N + 1 - j)) (fun j => doorRunsPort p (N + 1 - j)) o i (doorRunsUp o w) (some x) = oneSidedMixPort G (fun j => q (N - j)) (fun j => p (N - j)) o i w x := fun i hi x => by
    simp only [oneSidedMixPort]; rw [pp (by omega : i + 1 ≤ N), pq (by omega : i + 1 ≤ N), doorRuns_missWeight, doorRuns_missWeight]
  have eq3 : ∀ i < N, missCut (doorRunsGraph G (p 0)) (fun j => doorRunsPort q (N + 1 - j)) (fun j => doorRunsPort p (N + 1 - j)) (9 / 5 * o) (fun _ => o) i (doorRunsUp o w) = missCut G (fun j => q (N - j)) (fun j => p (N - j)) (9 / 5 * o) (fun _ => o) i w := fun i hi => by
    simp only [missCut, firstCut, growthCut, mixedCap]
    rw [pp (by omega : i + 1 ≤ N), pq (by omega : i + 1 ≤ N), pp hi.le, pq hi.le]
    simp only [doorRuns_missWeight]
  have main := oneSidedMix_against_any (ρ := ρ) (X := fun i => doorRunsNum Xn (N + 1 - i)) (C := fun i => doorRunsNum Cn (N + 1 - i)) (D := fun i => doorRunsNum Dn (N + 1 - i))
    (W := fun i => doorRunsNum (fun i _ => W i) (N + 1 - i) (doorRunsUp o w)) (K := fun i => if i = N then oneSidedMixRatio * (2 * o) else K i) F' hm' hw' β1 ρ0 ρ1 (fun i hi' => ?_) (fun i hi' => ?_) fun i hi' i0 => ?_
  · have e1 : ∑ i ∈ Finset.range (N + 1 + 1), doorRunsNum (fun i _ => W i) (N + 1 - i) (doorRunsUp o w) = ∑ i ∈ Finset.range (N + 1), W i := by
      rw [Finset.sum_range_succ, Nat.sub_self, ← Finset.sum_range_reflect W (N + 1)]
      simp only [doorRunsNum, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [sh (by have := Finset.mem_range.1 hi; omega)]
      rfl
    have e2 : (∑ i ∈ Finset.range (N + 1), if i = N then oneSidedMixRatio * (2 * o) else K i) = ∑ i ∈ Finset.range N, K i + oneSidedMixRatio * (2 * o) := by
      rw [Finset.sum_range_succ, ite_eq_left rfl, Finset.sum_congr rfl fun i hi => ite_eq_right (by have := Finset.mem_range.1 hi; omega)]
    rw [e1, e2] at main
    have := mul_le_mul_of_nonneg_left low (by linarith : 0 ≤ oneSidedMixRatio)
    push_cast at this
    unfold closedRound at *
    linarith
  · rcases Nat.lt_or_ge N i with c | c
    · obtain rfl : i = N + 1 := by omega
      rw [Nat.sub_self]
      simp only [doorRunsNum]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rw [sh c]
      simp only [doorRunsNum, doorRuns_down]
      exact hW _ (Nat.sub_le _ _)
  · by_cases c : i = N
    · have := closed_miss_ge F' hm' hw' hi'
      simp only [c, ite_true] at this ⊢
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · have hN : i < N := by omega
      simp only [ite_eq_right c]
      rw [eq3 i hN]; exact K1 i hN
  · by_cases c : i = N
    · subst c
      have a1 : ∀ x : Option V, missWeight (doorRunsGraph G (p 0)) (4 * o) (doorRunsUp o w) s(x, none) = if x = some (p 0) then o else 4 * o := fun x => by
        split_ifs with h
        · subst h; rw [missWeight_adj (doorRuns_adj_none'.2 rfl), doorRuns_up_none']
        · refine missWeight_not fun h' => ?_
          cases x with
          | none => exact (doorRunsGraph G (p 0)).loopless.irrefl _ h'
          | some x => exact h (congrArg some (doorRuns_adj_none'.1 h'))
      have a3 : some (q 0) ≠ some (p 0) := fun h => X.door (Option.some_injective _ h).symm
      simp only [ite_true, oneSidedMixPort]
      rw [pp le_rfl, pq le_rfl]
      simp only [Nat.sub_self, doorRunsPort, a1, ite_true, ite_eq_right a3, min_self]
      have := mul_le_mul_of_nonneg_right β1 o0.le
      linarith
    · have hN : i < N := by omega
      simp only [ite_eq_right c]
      rw [pp hN.le, pq hN.le, eq1 i hN, eq1 i hN]
      exact K2 i hN i0

/-- The case `ρ = 9/8 o` of `doorBoth_tour_rev_any`. -/
theorem doorBoth_tour_rev (X : DoorRunsLayout G lo hi N S p q o k) (N0 : 0 < N) (Q : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (Xn i) (Cn i) (Dn i)) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (hW : ∀ i ≤ N, W i ≤ oneSidedMixRatio * Xn i w ∧ W i ≤ oneSidedMixRatio * Cn i w ∧ W i ≤ oneSidedMixRatio * Dn i w + 9 / 8 * o) (K1 : ∀ i < N, K i ≤ oneSidedMixRatio * (2 * missCut G (fun j => q (N - j)) (fun j => p (N - j)) (9 / 5 * o) (fun _ => o) i w))
    (K2 : ∀ i < N, i ≠ 0 → K i ≤ oneSidedMixRatio * (oneSidedMixPort G (fun j => q (N - j)) (fun j => p (N - j)) o i w (q (N - i)) + oneSidedMixPort G (fun j => q (N - j)) (fun j => p (N - j)) o i w (p (N - i))) - 9 / 8 * o)
    (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (E : Even (closedDeg (growthNodes N S) μ (p 0))) (J : ClosedJoin (growthNodes N S) (p 0) (p N) μ) :
    ∑ i ∈ Finset.range (N + 1), W i + ∑ i ∈ Finset.range N, K i ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w :=
  have := mul_le_mul_of_nonneg_right oneSidedMix_ratio.1 X.pos.le
  doorBoth_tour_rev_any X N0 Q hw (by linarith [X.pos]) (by linarith [X.pos]) hW K1 K2 U E J

end Tour

/-! ## A run and a single link behind it, with a second link that is not there -/

section Second

variable {V : Type} {G : SimpleGraph V} {a c x y : V}

/-- The graph `G` with one more link between `a` and `c`. -/
def doorBothGraph (G : SimpleGraph V) (a c : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ s(x, y) = s(a, c))
  symm := ⟨fun x y h => h.imp (fun h => h.symm) fun h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.elim (G.loopless.irrefl x) fun h => h.1 rfl⟩

/-- The weights `w`, with the weight `t` on the pair `a`, `c`. -/
noncomputable def doorBothWeight (a c : V) (t : ℝ) (w : Sym2 V → ℝ) : Sym2 V → ℝ := by
  classical exact fun e => if e = s(a, c) then t else w e

/-- The weight of the new link. -/
theorem doorBoth_weight_new {t : ℝ} {w : Sym2 V → ℝ} : doorBothWeight a c t w s(a, c) = t := ite_eq_left rfl
/-- The other weights stay. -/
theorem doorBoth_weight_old {t : ℝ} {w : Sym2 V → ℝ} {e : Sym2 V} (h : e ≠ s(a, c)) : doorBothWeight a c t w e = w e := ite_eq_right h

/-- A link of the larger graph is the new one or an old one. -/
theorem doorBoth_adj {t : ℝ} {w : Sym2 V → ℝ} (n : ¬ G.Adj a c) (h : (doorBothGraph G a c).Adj x y) : (s(x, y) = s(a, c) ∧ doorBothWeight a c t w s(x, y) = t) ∨ (G.Adj x y ∧ doorBothWeight a c t w s(x, y) = w s(x, y)) := by
  rcases h with h | ⟨-, h⟩
  · refine Or.inr ⟨h, doorBoth_weight_old fun e => n ?_⟩
    rwa [← SimpleGraph.mem_edgeSet, ← e, SimpleGraph.mem_edgeSet]
  · exact Or.inl ⟨h, by rw [h]; exact doorBoth_weight_new⟩

/-- The other links stay. -/
theorem doorBoth_old (h : s(x, y) ≠ s(a, c)) : (doorBothGraph G a c).Adj x y ↔ G.Adj x y := ⟨fun u => u.resolve_right fun v => h v.2, Or.inl⟩

/-- Away from the new link nothing changes. -/
theorem doorBoth_missWeight {t m : ℝ} {w : Sym2 V → ℝ} (h : s(x, y) ≠ s(a, c)) : missWeight (doorBothGraph G a c) m (doorBothWeight a c t w) s(x, y) = missWeight G m w s(x, y) := by
  by_cases l : G.Adj x y
  · rw [missWeight_adj l, missWeight_adj ((doorBoth_old h).2 l), doorBoth_weight_old h]
  · rw [missWeight_not l, missWeight_not (mt (doorBoth_old h).1 l)]

/-- A cut whose links are the same in two graphs. -/
theorem doorBoth_cut {G' : SimpleGraph V} {p q : ℕ → V} {i : ℕ} {κ : MissKind} (h : MissCut G p q i κ) (e : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → (G'.Adj x y ↔ G.Adj x y)) : MissCut G' p q i κ := by
  cases κ with
  | full => exact fun x y hx hy => (e x y hx hy).2 (h x y hx hy)
  | pair =>
    obtain ⟨a, a', b, b', h1, h2, h3⟩ := h
    exact ⟨a, a', b, b', h1, h2, by rw [e _ _ h1.left h2.left, e _ _ h1.right h2.right, e _ _ h1.left h2.right, e _ _ h1.right h2.left]; exact h3⟩
  | into =>
    obtain ⟨b, b', h1, h2⟩ := h
    exact ⟨b, b', h1, fun x hx => by rw [e _ _ hx h1.left, e _ _ hx h1.right]; exact h2 x hx⟩
  | out =>
    obtain ⟨b, b', h1, h2⟩ := h
    exact ⟨b, b', h1, fun y hy => by rw [e _ _ h1.left hy, e _ _ h1.right hy]; exact h2 y hy⟩
  | one =>
    obtain ⟨a, a', b, b', h1, h2, h3⟩ := h
    exact ⟨a, a', b, b', h1, h2, by rw [e _ _ h1.left h2.left, e _ _ h1.right h2.right, e _ _ h1.left h2.right, e _ _ h1.right h2.left]; exact h3⟩
  | three =>
    obtain ⟨a, a', b, b', h1, h2, h3⟩ := h
    exact ⟨a, a', b, b', h1, h2, by rw [e _ _ h1.left h2.left, e _ _ h1.right h2.right, e _ _ h1.left h2.right, e _ _ h1.right h2.left]; exact h3⟩

variable [DecidableEq V]

omit [DecidableEq V] in
/-- Weights that agree on the links used give the same cost. -/
theorem doorBoth_cost {T : Finset V} {μ : Sym2 V → ℕ} {w w' : Sym2 V → ℝ} (h : ∀ x ∈ T, ∀ y ∈ T, μ s(x, y) ≠ 0 → w s(x, y) = w' s(x, y)) : closedCost T μ w = closedCost T μ w' := by
  unfold closedCost
  refine congrArg (· / 2) ?_
  exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
    by_cases e : μ s(x, y) = 0
    · rw [e]; simp
    · rw [h x hx y hy e]

omit [DecidableEq V] in
/-- **A part, for one fixed weight**, in a graph with the same links inside the part. -/
theorem doorBoth_part {G' : SimpleGraph V} {lo hi w w' : Sym2 V → ℝ} {T : Finset V} {a b : V} {X C D : (Sym2 V → ℝ) → ℝ} (P : ClosedPart G lo hi T a b X C D) (hw : GrowthOk G T lo hi w) (e : ∀ x ∈ T, ∀ y ∈ T, (G'.Adj x y ↔ G.Adj x y) ∧ w' s(x, y) = w s(x, y)) :
    ClosedPart G' w' w' T a b (fun _ => X w) (fun _ => C w) fun _ => D w := by
  have use : ∀ {μ}, ClosedUse G' T a b μ → ClosedUse G T a b μ := fun U => ⟨fun x hx y hy h => (e x hx y hy).1.1 (U.link x hx y hy h), U.even, U.cov⟩
  have cost : ∀ {v μ}, GrowthOk G' T w' w' v → ClosedUse G' T a b μ → closedCost T μ v = closedCost T μ w := fun {v μ} hv U => doorBoth_cost fun x hx y hy h => by
    have := hv x y ⟨U.link x hx y hy h, hx, hy⟩
    rw [← (e x hx y hy).2]; exact le_antisymm this.2 this.1
  exact ⟨P.memp, P.memq, fun v hv μ U h => by rw [cost hv U]; exact P.walk w hw μ (use U) h, fun v hv μ U h J => by rw [cost hv U]; exact P.round w hw μ (use U) h J, fun v hv μ U h => by rw [cost hv U]; exact P.split w hw μ (use U) h⟩

end Second

section Link

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {w : Sym2 V → ℝ}

/-- **A run with a door at both ends, and a single link behind it**: the parts `0, …, M` have two ports, the cuts between them are open.  Part `M + 1` is one node, and `q M` has the only link into it.  The run is entered at `p 0`. -/
structure DoorBothLink (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (M : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o : ℝ) (k : ℕ → MissKind) : Prop extends DoorRunsCuts G lo hi M S p q o k where
  opened : ∀ i < M, ThreeOpen (k i)
  two : ∀ i ≤ M, p i ≠ q i
  mem : ∀ i ≤ M, p i ∈ S i ∧ q i ∈ S i
  node : S (M + 1) = {p (M + 1)}
  last : p (M + 1) = q (M + 1)
  away : ∀ i ≤ M, p (M + 1) ∉ S i
  link : G.Adj (q M) (p (M + 1))
  lone : ∀ i ≤ M, ∀ x ∈ S i, G.Adj x (p (M + 1)) → i = M ∧ x = q M
  least : o ≤ lo s(q M, p (M + 1))
  most : hi s(q M, p (M + 1)) ≤ 2 * fullCutsBand * o

variable (X : DoorBothLink G lo hi M S p q o k)

include X

omit [DecidableEq V] in
/-- There is no old link where the second link goes. -/
theorem DoorBothLink.none : ¬ G.Adj (p M) (p (M + 1)) := fun h => X.two M le_rfl (X.lone M le_rfl _ (X.mem M le_rfl).1 h).2

omit [DecidableEq V] in
/-- The new link does not lie inside the parts `0, …, M` or between two of them. -/
theorem DoorBothLink.ne {i j : ℕ} {x y : V} (hi' : i ≤ M) (hj : j ≤ M) (hx : x ∈ S i) (hy : y ∈ S j) : s(x, y) ≠ s(p M, p (M + 1)) := fun h => by
  have : p (M + 1) ∈ s(x, y) := h ▸ Sym2.mem_mk_right _ _
  rcases Sym2.mem_iff.1 this with e | e
  exacts [X.away i hi' (e ▸ hx), X.away j hj (e ▸ hy)]

/-- The weights of the cuts lie in `[o, t]`. -/
theorem DoorBothLink.bound (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) {i : ℕ} (hi' : i ≤ M) {x y : V} (hx : x = p i ∨ x = q i) (hy : y = p (i + 1) ∨ y = q (i + 1)) (h : G.Adj x y) : o ≤ w s(x, y) ∧ w s(x, y) ≤ 2 * fullCutsBand * o := by
  have mx : x ∈ S i := by rcases hx with rfl | rfl; exacts [(X.mem i hi').1, (X.mem i hi').2]
  rcases hi'.lt_or_eq with c | rfl
  · have my : y ∈ S (i + 1) := by rcases hy with rfl | rfl; exacts [(X.mem _ c).1, (X.mem _ c).2]
    have := hw x y ⟨h, growth_sub (by omega) S mx, growth_sub (by omega) S my⟩
    exact ⟨(X.low i c x y hx hy h).trans this.1, this.2.trans (X.high i c x y hx hy h)⟩
  · obtain rfl : y = p (i + 1) := hy.elim id fun e => e.trans X.last.symm
    obtain ⟨-, rfl⟩ := X.lone i le_rfl x mx h
    have := hw _ _ ⟨h, growth_sub (by omega) S mx, growth_sub le_rfl S (by rw [X.node]; exact Finset.mem_singleton_self _)⟩
    exact ⟨X.least.trans this.1, this.2.trans X.most⟩

/-- **With the second link the run is a run from a door to a node**, for each weight `w`. -/
theorem DoorBothLink.layout (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) : DoorRunsLayout (doorBothGraph G (p M) (p (M + 1))) (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) (M + 1) S p q o
    (fun i => if i < M then k i else .full) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have port : ∀ {i x}, i ≤ M → (x = p i ∨ x = q i) → x ∈ S i := fun hi hx => by
    rcases hx with rfl | rfl
    exacts [(X.mem _ hi).1, (X.mem _ hi).2]
  have lim : ∀ i < M + 1, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → (doorBothGraph G (p M) (p (M + 1))).Adj x y →
      o ≤ doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w s(x, y) ∧ doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w s(x, y) ≤ 2 * fullCutsBand * o := fun i hi x y hx hy h => by
    rcases doorBoth_adj (t := 2 * fullCutsBand * o) (w := w) X.none h with ⟨-, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact ⟨by linarith, le_rfl⟩
    · exact X.bound hw (by omega) hx hy h
  have dis : ∀ i ≤ M, Disjoint (S i) (S (M + 1)) := fun i hi => by rw [X.node]; exact Finset.disjoint_singleton_right.2 (X.away i hi)
  refine ⟨⟨o0, fun i hi => ?_, fun i hi => Or.inl ?_, fun i hi x y hx hy h => (lim i hi x y hx hy h).1, fun i hi x y hx hy h => (lim i hi x y hx hy h).2, fun i hi j hj hij => ?_, fun i j hij hj x hx y hy h => ?_⟩, X.two 0 (Nat.zero_le _), X.last⟩
  · by_cases c : i < M
    · simp only [ite_eq_left c]
      exact doorBoth_cut (X.cut i c) fun x y hx hy => doorBoth_old (X.ne c.le c (port c.le hx) (port c hy))
    · obtain rfl : i = M := by omega
      simp only [ite_eq_right c]
      intro x y hx hy
      obtain rfl : y = p (i + 1) := hy.elim id fun e => e.trans X.last.symm
      rcases hx with rfl | rfl
      · exact Or.inr ⟨fun e => X.away i le_rfl (e ▸ (X.mem i le_rfl).1), rfl⟩
      · exact Or.inl X.link
  · by_cases c : i < M
    · simp only [ite_eq_left c]; exact X.opened i c
    · simp only [ite_eq_right c]; exact Or.inl rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with a | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with b | rfl
    · exact X.apart i (by omega) j (by omega) hij
    · exact dis i (by omega)
    · exact (dis j (by omega)).symm
    · exact absurd rfl hij
  · have hi : i ≤ M := by omega
    rcases doorBoth_adj (t := 2 * fullCutsBand * o) (w := w) X.none h with ⟨e, -⟩ | ⟨h, -⟩
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have e1 : i = M := by_contra fun ne => Finset.disjoint_left.1 (X.apart i hi M le_rfl ne) hx (X.mem M le_rfl).1
        have e2 : j = M + 1 := by_contra fun ne => X.away j (by omega) hy
        subst e1; subst e2
        exact ⟨rfl, Or.inl rfl, Or.inl rfl⟩
      · exact absurd hx (X.away i hi)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with b | rfl
      · exact X.only i j hij (by omega) x hx y hy h
      · rw [X.node] at hy
        obtain rfl := Finset.mem_singleton.1 hy
        obtain ⟨rfl, rfl⟩ := X.lone i hi x hx h
        exact ⟨rfl, Or.inr rfl, Or.inl rfl⟩

end Link

/-! ## Offline -/

section Off

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {w : Sym2 V → ℝ} {i : ℕ} {x : V} {κ : ℕ → ℝ} {Z C D : ℕ → (Sym2 V → ℝ) → ℝ}

/-- **The offline bound**: the least links of the run, and the single link, but at most `9/5 o`. -/
noncomputable def doorBothLow (G : SimpleGraph V) (M : ℕ) (p q : ℕ → V) (o : ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ := missLow G M p q (9 / 5 * o) (fun _ => o) Z w + min (w s(q M, p (M + 1))) (9 / 5 * o)

variable (X : DoorBothLink G lo hi M S p q o k)

include X

omit [DecidableEq V] in
/-- The links of the cuts count the same with the second link. -/
theorem DoorBothLink.weight (hN : i < M) (hx : x = p i ∨ x = q i) {y : V} (hy : y = p (i + 1) ∨ y = q (i + 1)) (t m : ℝ) :
    missWeight (doorBothGraph G (p M) (p (M + 1))) m (doorBothWeight (p M) (p (M + 1)) t w) s(x, y) = missWeight G m w s(x, y) :=
  doorBoth_missWeight (X.ne hN.le hN (by rcases hx with rfl | rfl; exacts [(X.mem i hN.le).1, (X.mem i hN.le).2]) (by rcases hy with rfl | rfl; exacts [(X.mem _ hN).1, (X.mem _ hN).2]))

omit [DecidableEq V] in
/-- The cuts of the run count the same with the second link. -/
theorem DoorBothLink.miss (hN : i < M) (t : ℝ) : missCut (doorBothGraph G (p M) (p (M + 1))) p q (9 / 5 * o) (fun _ => o) i (doorBothWeight (p M) (p (M + 1)) t w) = missCut G p q (9 / 5 * o) (fun _ => o) i w := by
  simp only [missCut, firstCut, growthCut]
  rw [X.weight hN (Or.inl rfl) (Or.inl rfl), X.weight hN (Or.inl rfl) (Or.inr rfl), X.weight hN (Or.inr rfl) (Or.inl rfl), X.weight hN (Or.inr rfl) (Or.inr rfl)]

omit [DecidableEq V] in
/-- The last cut counts the single link, or at least `9/5 o`. -/
theorem DoorBothLink.miss_last : min (w s(q M, p (M + 1))) (9 / 5 * o) ≤ missCut (doorBothGraph G (p M) (p (M + 1))) p q (9 / 5 * o) (fun _ => o) M (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  refine doorAlone_cut_ge (min_le_right _ _) ((min_le_right _ _).trans (by linarith)) fun x y hx hy h => ?_
  obtain rfl : y = p (M + 1) := hy.elim id fun e => e.trans X.last.symm
  rcases doorBoth_adj (t := 2 * fullCutsBand * o) (w := w) X.none h with ⟨-, e⟩ | ⟨h, e⟩ <;> rw [e]
  · exact (min_le_right _ _).trans (by linarith)
  · rw [(X.lone M le_rfl x (by rcases hx with rfl | rfl; exacts [(X.mem M le_rfl).1, (X.mem M le_rfl).2]) h).2]; exact min_le_left _ _

/-- The parts in the graph with the second link, for one fixed weight; the node costs nothing. -/
theorem DoorBothLink.parts (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) {Y : ℕ → (Sym2 V → ℝ) → ℝ} (P : ∀ i ≤ M, ClosedPart G lo hi (S i) (p i) (q i) (Y i) (C i) (D i)) (t : ℝ) (i : ℕ) (hi' : i ≤ M + 1) :
    ClosedPart (doorBothGraph G (p M) (p (M + 1))) (doorBothWeight (p M) (p (M + 1)) t w) (doorBothWeight (p M) (p (M + 1)) t w) (S i) (p i) (q i) (fun _ => if i ≤ M then Y i w else 0) (fun _ => if i ≤ M then C i w else 0) fun _ => if i ≤ M then D i w else 0 := by
  by_cases c : i ≤ M
  · simp only [ite_eq_left c]
    exact doorBoth_part (P i c) (port_row_sub hi' hw) fun x hx y hy => ⟨doorBoth_old (X.ne c c hx hy), doorBoth_weight_old (X.ne c c hx hy)⟩
  · obtain rfl : i = M + 1 := by omega
    simp only [ite_eq_right c]
    rw [X.node, ← X.last]; exact closed_node _

/-- A tour of the run and the node, in the graph with the second link. -/
theorem DoorBothLink.tour {a b : V} {μ : Sym2 V → ℕ} (U : ClosedUse G (growthNodes (M + 1) S) a b μ) (t : ℝ) : ClosedUse (doorBothGraph G (p M) (p (M + 1))) (growthNodes (M + 1) S) a b μ ∧
    closedCost (growthNodes (M + 1) S) μ (doorBothWeight (p M) (p (M + 1)) t w) = closedCost (growthNodes (M + 1) S) μ w :=
  ⟨⟨fun x hx y hy h => Or.inl (U.link x hx y hy h), U.even, U.cov⟩, doorBoth_cost fun x hx y hy h => doorBoth_weight_old fun e => X.none (by rw [← SimpleGraph.mem_edgeSet, ← e, SimpleGraph.mem_edgeSet]; exact U.link x hx y hy h)⟩

omit [DecidableEq V] in
/-- The least links of the run and its link count at most what they count with the second link. -/
theorem doorBoth_low_le (w : Sym2 V → ℝ) : doorBothLow G M p q o Z w ≤ missLow (doorBothGraph G (p M) (p (M + 1))) (M + 1) p q (9 / 5 * o) (fun _ => o) (fun i _ => if i ≤ M then Z i w else 0) (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) := by
    have e1 : ∑ i ∈ Finset.range (M + 1), (if i ≤ M then Z i w else 0) = ∑ i ∈ Finset.range (M + 1), Z i w := Finset.sum_congr rfl fun i hi => ite_eq_left (by have := Finset.mem_range.1 hi; omega)
    have e2 := Finset.sum_congr rfl fun i (hi' : i ∈ Finset.range M) => X.miss (w := w) (Finset.mem_range.1 hi') (2 * fullCutsBand * o)
    have := X.miss_last (w := w)
    unfold doorBothLow missLow
    rw [Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ (fun j => missCut (doorBothGraph G (p M) (p (M + 1))) p q (9 / 5 * o) (fun _ => o) j (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) M, e1, e2]
    simp only [ite_eq_right (by omega : ¬ M + 1 ≤ M)]; linarith

/-- **The offline numbers of the run with its single link**, against `doorBothLow`: those of `doorRuns_off` in the graph with the second link, where an offline tour has more ways. -/
theorem doorBoth_off (M0 : 0 < M) (hκ : ∀ i ≤ M, -o ≤ κ i) (κ0 : κ (M + 1) = 0) (P : ∀ i ≤ M, ClosedPart G lo hi (S i) (p i) (q i) (Z i) (fun w => Z i w + max 0 (κ i)) (fun w => Z i w + κ i)) :
    ClosedPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (doorBothLow G M p q o Z) (fun w => doorBothLow G M p q o Z w + doorRunsJoin (M + 1) o κ) (fun w => doorBothLow G M p q o Z w + max (-o) (doorRunsJoin (M + 1) o κ - 4 * o)) := by
  have o0 := X.pos
  have key := fun {w} (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) => doorRuns_off (Z := fun i _ => if i ≤ M then Z i w else 0) (κ := κ) (X.layout hw) (by omega) (fun i hi' => by
      by_cases c : i ≤ M
      · exact hκ i c
      · obtain rfl : i = M + 1 := by omega
        rw [κ0]; linarith) fun i hi' => by
      have := X.parts hw P (2 * fullCutsBand * o) i hi'
      by_cases c : i ≤ M
      · simp only [ite_eq_left c] at this ⊢; exact this
      · obtain rfl : i = M + 1 := by omega
        simp only [ite_eq_right c] at this ⊢; rw [κ0]; simpa using this
  have low := doorBoth_low_le X (Z := Z)
  have ok : ∀ w', GrowthOk (doorBothGraph G (p M) (p (M + 1))) (growthNodes (M + 1) S) w' w' w' := fun w' a b _ => ⟨le_rfl, le_rfl⟩
  have m0 : p 0 ∈ growthNodes (M + 1) S := growth_sub (Nat.zero_le _) S (X.mem 0 (Nat.zero_le _)).1
  have mN : p (M + 1) ∈ growthNodes (M + 1) S := growth_sub le_rfl S (by rw [X.node]; exact Finset.mem_singleton_self _)
  refine ⟨m0, mN, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_⟩ <;> obtain ⟨u1, u2⟩ := X.tour (w := w) U (2 * fullCutsBand * o) <;> rw [← u2]
  · exact (low w).trans ((key hw).walk _ (ok _) μ u1 h)
  · exact (add_le_add_left (low w) _).trans ((key hw).round _ (ok _) μ u1 h J)
  · exact (add_le_add_left (low w) _).trans ((key hw).split _ (ok _) μ u1 h)

end Off

/-! ## Round trips with a ratio against closed tours -/

section Ratio

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N M : ℕ} {S S' : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {w : Sym2 V → ℝ} {i j : ℕ} {W : ℕ → (Sym2 V → ℝ) → ℝ}
  {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ}

/-- What cut `i` costs there and back; `j` is the last cut that is no pair. -/
noncomputable def doorBothPay (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (j i : ℕ) (w : Sym2 V → ℝ) : ℝ := if i = j then 402 / 100 * o else doorRunsCut G p q o i w

omit [DecidableEq V] in
/-- With `6/5 o` less at cut `j` these payments have the two bounds of `doorRuns_against`. -/
theorem doorBoth_pay_le {m x z : ℝ} (o0 : 0 < o) (e : doorRunsCut G p q o i w = doorRunsCost o x z) (hx : o ≤ x ∧ x ≤ 201 / 100 * o) (hz : o ≤ z ∧ z ≤ 201 / 100 * o) (hm : min (min x z) (9 / 5 * o) ≤ m) :
    (doorBothPay G p q o j i w - if i = j then 6 / 5 * o else 0) ≤ oneSidedMixRatio * (2 * m) ∧ (doorBothPay G p q o j i w - if i = j then 6 / 5 * o else 0) ≤ oneSidedMixRatio * (x + z) - 9 / 8 * o := by
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have m0 : o ≤ m := le_trans (le_min (le_min hx.1 hz.1) (by linarith)) hm
  have b1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ x + z)
  have b2 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ 2 * m)
  unfold doorBothPay
  split_ifs
  · constructor <;> linarith
  · rw [e, sub_zero]; exact doorRuns_cost_le o0 β1 hx.1 hz.1 hx.2 hz.2 hm

/-- **The round trip of a run with these payments.**  `S'` may have more nodes than `S`, if the walks visit them. -/
theorem doorBoth_trip (X : DoorRunsCuts G lo hi N S p q o k) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hB : growthNodes N S ⊆ B) (hS : ∀ i ≤ N, S i ⊆ S' i) (hW : ∀ i ≤ N, ∀ {a a'}, GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S' i) (W i))
    (hj : j < N) (kj : ThreeOpen (k j)) (hjk : k j ≠ .pair) (after : ∀ i, j < i → i < N → k i = .pair) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S') fun w => ∑ i ∈ Finset.range (N + 1), W i w + ∑ i ∈ Finset.range N, doorBothPay G p q o j i w := by
  have o0 := X.pos
  have base := X.row (B := B) (W := W) hm hB fun i hi {a a'} h => (hW i hi h).mono (fun _ h => h) (hS i hi) fun _ _ => le_rfl
  have row : DoorRunsRow G B lo hi N S' p q W (doorBothPay G p q o j) (13 / 10 * o) := by
    refine ⟨hW, base.mem, base.link, fun i hi w hw a a' h y y' hy hy' h1 h2 n1 n2 => ?_⟩
    unfold doorBothPay
    by_cases c : i = j
    · simp only [ite_eq_left c]
      have a1 := (X.range hm hB hw hi h.left hy h1).2
      have a2 := (X.range hm hB hw hi h.right hy' h2).2
      exact ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩
    · simp only [ite_eq_right c]
      exact base.pay i hi w hw h y y' hy hy' h1 h2 n1 n2
  exact doorBoth_circle row X.cut hj kj hjk after fun w hw u u' v v' hu hu' hv hv' h1 h2 => by
    have a1 := (X.range hm hB hw hj hu hv h1).2
    have a2 := (X.range hm hB hw hj hu' hv' h2).2
    simp only [doorBothPay, ite_true]; linarith

/-- **Any payments for a run and its single link against every closed tour**, from `p 0` and from the node: `K i` pays cut `i`, `K' i` cut `i` of the run read from the other end, and the single link, which is passed twice, pays `c` more.  `ρ` is what a walk through a part may cost more than two closed tours there. -/
theorem doorBoth_ratio_any (X : DoorBothLink G lo hi M S p q o k) {ρ c : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ oneSidedMixRatio * o) {D : ℕ → (Sym2 V → ℝ) → ℝ} {W K K' : ℕ → ℝ} (P : ∀ i ≤ M, ClosedPart G lo hi (S i) (p i) (q i) (Yh i) (fun w => Yh i w + max 0 (κ i)) (D i))
    (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) (hP : ∀ i ≤ M, W i ≤ oneSidedMixRatio * Yh i w ∧ W i ≤ oneSidedMixRatio * D i w + ρ)
    (h1 : ∀ i < M, K i ≤ oneSidedMixRatio * (2 * missCut G p q (9 / 5 * o) (fun _ => o) i w) ∧ K i ≤ oneSidedMixRatio * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - ρ)
    (h2 : ∀ i < M, K' i ≤ oneSidedMixRatio * (2 * missCut G (fun j => q (M - j)) (fun j => p (M - j)) (9 / 5 * o) (fun _ => o) i w) ∧
      K' i ≤ oneSidedMixRatio * (oneSidedMixPort G (fun j => q (M - j)) (fun j => p (M - j)) o i w (q (M - i)) + oneSidedMixPort G (fun j => q (M - j)) (fun j => p (M - j)) o i w (p (M - i))) - ρ)
    (c1 : 2 * w s(q M, p (M + 1)) + c ≤ oneSidedMixRatio * (2 * min (w s(q M, p (M + 1))) (9 / 5 * o))) (c2 : 2 * w s(q M, p (M + 1)) + c ≤ oneSidedMixRatio * (2 * o + w s(q M, p (M + 1))) - ρ)
    {μ : Sym2 V → ℕ} (U : ClosedUse G (growthNodes (M + 1) S) (p 0) (p (M + 1)) μ) (E : Even (closedDeg (growthNodes (M + 1) S) μ (p 0))) (J : ClosedJoin (growthNodes (M + 1) S) (p 0) (p (M + 1)) μ) :
    ∑ i ∈ Finset.range (M + 1), W i + (2 * w s(q M, p (M + 1)) + c) + ∑ i ∈ Finset.range M, K i ≤ oneSidedMixRatio * closedCost (growthNodes (M + 1) S) μ w ∧
      ∑ i ∈ Finset.range (M + 1), W i + (2 * w s(q M, p (M + 1)) + c) + ∑ i ∈ Finset.range M, K' i ≤ oneSidedMixRatio * closedCost (growthNodes (M + 1) S) μ w := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have X' := X.layout hw
  obtain ⟨u1, u2⟩ := X.tour (w := w) U (2 * fullCutsBand * o)
  have ok : GrowthOk (doorBothGraph G (p M) (p (M + 1))) (growthNodes (M + 1) S) (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) := fun a b _ => ⟨le_rfl, le_rfl⟩
  have Q := X.parts hw P (2 * fullCutsBand * o)
  have hW : ∀ i ≤ M + 1, (if i ≤ M then W i else 0) ≤ oneSidedMixRatio * (if i ≤ M then Yh i w else 0) ∧ (if i ≤ M then W i else 0) ≤ oneSidedMixRatio * (if i ≤ M then Yh i w + max 0 (κ i) else 0) ∧
      (if i ≤ M then W i else 0) ≤ oneSidedMixRatio * (if i ≤ M then D i w else 0) + ρ := fun i hi' => by
    by_cases c : i ≤ M
    · simp only [ite_eq_left c]
      obtain ⟨a, a'⟩ := hP i c
      have b := mul_nonneg (by linarith : 0 ≤ oneSidedMixRatio) (le_max_left 0 (κ i))
      exact ⟨a, by rw [mul_add]; linarith, a'⟩
    · simp only [ite_eq_right c]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have sW : ∑ i ∈ Finset.range (M + 1 + 1), (if i ≤ M then W i else 0) = ∑ i ∈ Finset.range (M + 1), W i := by
    rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (by have := Finset.mem_range.1 hi; omega)
  have sK : ∀ (f : ℕ → ℝ) (c : ℝ), ∑ i ∈ Finset.range (M + 1), (if i = M then c else f i) = ∑ i ∈ Finset.range M, f i + c := fun f c => by
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_range.1 hi).ne]; simp
  have s0 : ∀ (f : ℕ → ℝ) (c : ℝ), ∑ i ∈ Finset.range (M + 1), (if i = 0 then c else f (i - 1)) = ∑ i ∈ Finset.range M, f i + c := fun f c => by
    rw [Finset.sum_range_succ']; simp
  -- the single link
  obtain ⟨x0, x1⟩ := X.bound hw le_rfl (Or.inr rfl) (Or.inl rfl) X.link
  have xm := X.miss_last (w := w)
  set x := w s(q M, p (M + 1)) with hx
  set G' := doorBothGraph G (p M) (p (M + 1)) with hG'
  set w' := doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w with hw'
  have link1 : 2 * x + c ≤ oneSidedMixRatio * (2 * missCut G' p q (9 / 5 * o) (fun _ => o) M w') :=
    c1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have in' : ∀ i ≤ M, S i ⊆ growthNodes (M + 1) S := fun i hi' => growth_sub (by omega) S
  have hB : growthNodes M S ⊆ growthNodes (M + 1) S := fun v hv => by
    obtain ⟨i, hi', h⟩ := closed_nodes.1 hv
    exact in' i hi' h
  constructor
  · have main := doorBoth_tour_any (K := fun i => if i = M then 2 * x + c else K i) X' Q ok ρ0 ρ1 hW (fun i hi' => ?_) (fun i hi' => ?_) u1 E J
    · rw [sW, u2, sK] at main
      linarith
    · by_cases c : i = M
      · subst c; simp only [ite_true]; exact link1
      · have hN : i < M := by omega
        simp only [ite_eq_right c]
        rw [X.miss hN]
        exact (h1 i hN).1
    · by_cases c : i = M
      · subst c
        simp only [ite_true, oneSidedMixPort]
        have e1 : missWeight G' (4 * o) w' s(p i, p (i + 1)) = 2 * fullCutsBand * o := by rw [missWeight_adj (Or.inr ⟨fun e => X.away i le_rfl (e ▸ (X.mem i le_rfl).1), rfl⟩), hw', doorBoth_weight_new]
        have e2 : missWeight G' (4 * o) w' s(q i, p (i + 1)) = x := by
          rw [missWeight_adj (Or.inl X.link), hw', doorBoth_weight_old fun e => X.none (by rw [← SimpleGraph.mem_edgeSet, ← e, SimpleGraph.mem_edgeSet]; exact X.link)]
        rw [← X.last, min_self, min_self, e1, e2]
        have := mul_le_mul_of_nonneg_left (by linarith : 2 * o + x ≤ 2 * fullCutsBand * o + x) (by linarith : 0 ≤ oneSidedMixRatio)
        linarith
      · have hN : i < M := by omega
        simp only [ite_eq_right c]
        have eq : ∀ y, (y = p i ∨ y = q i) → oneSidedMixPort G' p q o i w' y = oneSidedMixPort G p q o i w y := fun y hy => by
          simp only [oneSidedMixPort]; rw [X.weight hN hy (Or.inl rfl), X.weight hN hy (Or.inr rfl)]
        rw [eq _ (Or.inl rfl), eq _ (Or.inr rfl)]
        exact (h1 i hN).2
  · have sh : ∀ i, M + 1 - (i + 1) = M - i := fun i => by omega
    have main := doorBoth_tour_rev_any (K := fun i => if i = 0 then 2 * x + c else K' (i - 1)) X' (Nat.succ_pos M) Q ok ρ0 ρ1 hW (fun i hi' => ?_) (fun i hi' i0 => ?_) u1 E J
    · rw [sW, u2, s0 K'] at main
      linarith
    · rw [doorWalks_cut_rev hi']
      rcases i with _ | i
      · simp only [ite_true]; exact link1
      · have hN : i < M := by omega
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [show M - (i + 1) = M - 1 - i by omega, X.miss (by omega), ← doorWalks_cut_rev hN]
        exact (h2 i hN).1
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0
      have hN : i < M := by omega
      have eq : ∀ y, (y = p (M - i) ∨ y = q (M - i)) → oneSidedMixPort G' (fun j => q (M + 1 - j)) (fun j => p (M + 1 - j)) o (i + 1) w' y = oneSidedMixPort G (fun j => q (M - j)) (fun j => p (M - j)) o i w y := fun y hy => by
        have e1 : M - i = M - (i + 1) + 1 := by omega
        rw [e1] at hy
        simp only [oneSidedMixPort, sh]
        rw [Sym2.eq_swap, Sym2.eq_swap (a := y) (b := p _), X.weight (by omega) (Or.inr rfl) hy, X.weight (by omega) (Or.inl rfl) hy]
      simp only [Nat.succ_eq_add_one, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, sh]
      rw [eq _ (Or.inr rfl), eq _ (Or.inl rfl)]
      exact (h2 i hN).2

/-- **The round trips of a run and its single link against every closed tour**: from `p 0`, and from the node.  The single link is passed twice, and it can pay `6/5 o` for cut `j`. -/
theorem doorBoth_ratio (X : DoorBothLink G lo hi M S p q o k) (P : ∀ i ≤ M, OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) (hj : j < M)
    (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) {μ : Sym2 V → ℕ} (U : ClosedUse G (growthNodes (M + 1) S) (p 0) (p (M + 1)) μ) (E : Even (closedDeg (growthNodes (M + 1) S) μ (p 0))) (J : ClosedJoin (growthNodes (M + 1) S) (p 0) (p (M + 1)) μ) :
    ∑ i ∈ Finset.range (M + 1), F i w + 2 * w s(q M, p (M + 1)) + ∑ i ∈ Finset.range M, doorBothPay G p q o j i w ≤ oneSidedMixRatio * closedCost (growthNodes (M + 1) S) μ w ∧
      ∑ i ∈ Finset.range (M + 1), F i w + 2 * w s(q M, p (M + 1)) + ∑ i ∈ Finset.range M, doorBothPay G (fun j => q (M - j)) (fun j => p (M - j)) o j i w ≤ oneSidedMixRatio * closedCost (growthNodes (M + 1) S) μ w := by
  have o0 := X.pos
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have βo := mul_le_mul_of_nonneg_right β1 o0.le
  have hB : growthNodes M S ⊆ growthNodes (M + 1) S := fun v hv => by
    obtain ⟨i, hi', h⟩ := closed_nodes.1 hv
    exact growth_sub (by omega) S h
  have Z := X.toDoorRunsCuts.rev X.opened
  have hmr : ∀ i ≤ M, q (M - i) ∈ S (M - i) ∧ p (M - i) ∈ S (M - i) := fun i _ => (X.mem _ (Nat.sub_le _ _)).symm
  have hBr : growthNodes M (fun j => S (M - j)) ⊆ growthNodes (M + 1) S := by rw [firstLinks_nodes_rev]; exact hB
  have sj : ∑ i ∈ Finset.range M, (if i = j then 6 / 5 * o else 0) = 6 / 5 * o := by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hj)]
  obtain ⟨x0, x1⟩ := X.bound hw le_rfl (Or.inr rfl) (Or.inl rfl) X.link
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have key := doorBoth_ratio_any X (ρ := 9 / 8 * o) (c := 6 / 5 * o) (Yh := Yh) (κ := κ) (D := fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) (W := fun i => F i w) (K := fun i => doorBothPay G p q o j i w - if i = j then 6 / 5 * o else 0)
    (K' := fun i => doorBothPay G (fun j => q (M - j)) (fun j => p (M - j)) o j i w - if i = j then 6 / 5 * o else 0) (by linarith) (by linarith) (fun i hi' => by
      have Q := P i hi'
      exact ⟨Q.low.memp, Q.low.memq, Q.low.walk, Q.low.round, fun w hw μ U E => by
        rw [div_le_iff₀' (by linarith)]
        linarith [Q.split w hw μ U E]⟩) hw (fun i hi' => ⟨(P i hi').walk w (port_row_sub (by omega) hw), by rw [mul_div_cancel₀ _ (by linarith : oneSidedMixRatio ≠ 0)]; linarith⟩)
    (fun i hN => doorBoth_pay_le o0 rfl (X.toDoorRunsCuts.port X.mem hB hw hN (Or.inl rfl)).1 (X.toDoorRunsCuts.port X.mem hB hw hN (Or.inr rfl)).1 (doorRuns_miss o0))
    (fun i hN => doorBoth_pay_le o0 rfl (Z.port hmr hBr hw hN (Or.inl rfl)).1 (Z.port hmr hBr hw hN (Or.inr rfl)).1 (doorRuns_miss o0)) (by
      have m0 : o ≤ min (w s(q M, p (M + 1))) (9 / 5 * o) := le_min x0 (by linarith)
      have := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ 2 * min (w s(q M, p (M + 1))) (9 / 5 * o))
      rcases min_choice (w s(q M, p (M + 1))) (9 / 5 * o) with h | h <;> rw [h] at this ⊢ <;> linarith) (by
      have := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ 2 * o + w s(q M, p (M + 1)))
      linarith) U E J
  simp only [Finset.sum_sub_distrib, sj] at key
  constructor <;> linarith [key.1, key.2]

end Ratio

/-! ## The plans of a run with its single link -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {w : Sym2 V → ℝ} {i j : ℕ} {a a' : V} {A L g : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {C f : (Sym2 V → ℝ) → ℝ}

omit [DecidableEq V] in
/-- The least links of the run read from the other end. -/
theorem doorBoth_low_rev : missLow G M (fun j => q (M - j)) (fun j => p (M - j)) (9 / 5 * o) (fun _ => o) (fun j => Y (M - j)) w = missLow G M p q (9 / 5 * o) (fun _ => o) Y w := by
  unfold missLow
  have e1 : ∑ j ∈ Finset.range (M + 1), Y (M - j) w = ∑ j ∈ Finset.range (M + 1), Y j w := by simpa using Finset.sum_range_reflect (fun j => Y j w) (M + 1)
  rw [e1, ← Finset.sum_range_reflect (fun j => missCut G p q (9 / 5 * o) (fun _ => o) j w) M]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => doorWalks_cut_rev (Finset.mem_range.1 hj))

variable (X : DoorBothLink G lo hi M S p q o k)

include X

/-- The nodes are those of the run, and the node behind it. -/
theorem DoorBothLink.nodes : ∀ v ∈ growthNodes (M + 1) S, v ∈ ({p (M + 1), q M} : Finset V) ∨ v ∈ growthNodes M S := fun v hv =>
  (doorWalks_nodes_succ S v hv).imp_left fun h => by rw [X.node] at h; exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 h))

/-- The parts, with the node in the last one. -/
theorem DoorBothLink.joined : growthNodes M (fun i => if i = M then insert (p (M + 1)) (S i) else S i) = growthNodes (M + 1) S := by
  ext v
  rw [closed_nodes, closed_nodes]
  constructor
  · rintro ⟨i, hi', h⟩
    by_cases c : i = M
    · rw [ite_eq_left c] at h
      rcases Finset.mem_insert.1 h with rfl | h
      exacts [⟨M + 1, le_rfl, by rw [X.node]; exact Finset.mem_singleton_self _⟩, ⟨i, by omega, h⟩]
    · rw [ite_eq_right c] at h; exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi', h⟩
    by_cases c : i ≤ M
    · refine ⟨i, c, ?_⟩
      split_ifs
      exacts [Finset.mem_insert_of_mem h, h]
    · obtain rfl : i = M + 1 := by omega
      rw [X.node] at h
      exact ⟨M, le_rfl, by rw [ite_eq_left rfl]; exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 h))⟩

variable (hB : growthNodes (M + 1) S ⊆ B)

include hB

/-- The single link as a branch. -/
theorem DoorBothLink.branch : BranchLink G B (q M) (p (M + 1)) :=
  ⟨X.link, hB (growth_sub (by omega) S (X.mem M le_rfl).2), hB (growth_sub le_rfl S (by rw [X.node]; exact Finset.mem_singleton_self _))⟩

/-- The single link costs at least `o` less than it counts twice, and there and back at most `2/5 o` more. -/
theorem DoorBothLink.pays (hw : GrowthOk G B lo hi w) : w s(q M, p (M + 1)) + o ≤ 2 * min (w s(q M, p (M + 1))) (9 / 5 * o) ∧ 2 * w s(q M, p (M + 1)) ≤ 2 * min (w s(q M, p (M + 1))) (9 / 5 * o) + (4 * fullCutsBand * o - 18 / 5 * o) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  obtain ⟨x0, x1⟩ := X.bound (oneSidedNest_ok hB hw) le_rfl (Or.inr rfl) (Or.inl rfl) X.link
  rcases min_choice (w s(q M, p (M + 1))) (9 / 5 * o) with e | e <;> rw [e] <;> constructor <;> linarith

/-- Through the last part, with a detour to the node. -/
theorem DoorBothLink.detour (h : GrowthPair p q M a a') (P : GrowthPlan G B (GrowthOk G B lo hi) a a' (S M) C) : GrowthPlan G B (GrowthOk G B lo hi) a a' (insert (p (M + 1)) (S M)) fun w => C w + 2 * w s(q M, p (M + 1)) := by
  have b := X.branch hB
  have D : GrowthPlan G B (GrowthOk G B lo hi) (q M) (q M) {p (M + 1), q M} fun w => 2 * w s(q M, p (M + 1)) :=
    oneSidedNest_then (oneSidedNest_cross b) (oneSidedNest_cross ⟨b.1.symm, b.2.2, b.2.1⟩) (fun v hv => Or.inr hv) fun w _ => by rw [Sym2.eq_swap (a := p (M + 1))]; linarith
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact oneSidedNest_then P D (fun v hv => (Finset.mem_insert.1 hv).symm.imp_right fun e => by rw [e]; exact Finset.mem_insert_self _ _) fun w _ => by linarith
  · exact oneSidedNest_then D P (fun v hv => (Finset.mem_insert.1 hv).imp_left fun e => by rw [e]; exact Finset.mem_insert_self _ _) fun w _ => by linarith

/-- From the node: over the link, through the run and back, and over the link. -/
theorem DoorBothLink.outside (P : GrowthPlan G B (GrowthOk G B lo hi) (q M) (q M) (growthNodes M S) C) : GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p (M + 1)) (growthNodes (M + 1) S) fun w => C w + 2 * w s(q M, p (M + 1)) := by
  have b := X.branch hB
  refine oneSidedNest_then (oneSidedNest_cross ⟨b.1.symm, b.2.2, b.2.1⟩) (oneSidedNest_then (U := growthNodes M S) (C := fun w => C w + w s(q M, p (M + 1))) P (oneSidedNest_cross b) (fun v hv => Or.inl hv) fun w _ => le_rfl) X.nodes fun w _ => ?_
  rw [Sym2.eq_swap (a := p (M + 1))]; linarith

variable (P : ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i))

include P

omit [DecidableEq V] X hB in
/-- The numbers of the run read from the other end. -/
theorem doorBoth_back : ∀ i ≤ M, MixedRun G B lo hi (S (M - i)) (q (M - i)) (p (M - i)) (A (M - i)) (threeW (g (M - i))) (L (M - i)) (Y (M - i)) := fun i _ => by
  have Q := P (M - i) (Nat.sub_le _ _)
  exact ⟨Q.memq, Q.memp, Q.posA, Q.posW, Q.posL, Q.back, Q.thru, Q.pool, Q.loop⟩

/-- **The walks through the run and over the single link, in both directions**: the link pays the constant `o`.  Either every part gains as much as it can, or the robot walks once through every part and keeps `o`. -/
theorem doorBoth_walks (full : ∃ f < M, k f = .full) (hf : (∀ w, 2 * doorBothLow G M p q o Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) ≤ f w) ∨
      ∀ w, 2 * doorBothLow G M p q o Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), g j + M * (2 * fullCutsBand * o - 2 * o) - o ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p (M + 1)) (growthNodes (M + 1) S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p 0) (growthNodes (M + 1) S) f := by
  have b := X.branch hB
  have sub : ∀ i ≤ M, S i ⊆ B := fun i hi' => (growth_sub (by omega) S).trans hB
  obtain ⟨n, hn, kn⟩ := full
  have rf : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (M + 1), f (M - j) = ∑ j ∈ Finset.range (M + 1), f j := fun f => by simpa using Finset.sum_range_reflect f (M + 1)
  have home := doorBoth_home X.toDoorRunsCuts P sub X.opened hn kn (Or.inr rfl)
  have out := doorBoth_home (a := p 0) (X.toDoorRunsCuts.rev X.opened) (doorBoth_back P) (fun i _ => sub _ (Nat.sub_le _ _)) (fun i hi' => threeOpen_rev (X.opened _ (by omega))) (f := M - 1 - n) (by omega) (by rw [show M - 1 - (M - 1 - n) = n by omega, kn]; rfl) (Or.inr (by rw [Nat.sub_self]))
  rw [firstLinks_nodes_rev] at out
  simp only [doorBoth_low_rev, Nat.sub_zero] at out
  rw [rf A, rf g, rf fun j => rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j)] at out
  constructor
  · rcases hf with hf | hf
    · refine oneSidedNest_then out.1 (oneSidedNest_cross b) (fun v hv => (X.nodes v hv).symm.imp_right fun h => by rwa [Finset.pair_comm]) fun w hw => le_trans ?_ (hf w)
      have := (X.pays hB hw).1
      unfold doorBothLow; linarith
    · refine oneSidedNest_then out.2 (oneSidedNest_cross b) (fun v hv => (X.nodes v hv).symm.imp_right fun h => by rwa [Finset.pair_comm]) fun w hw => le_trans ?_ (hf w)
      have := (X.pays hB hw).1
      unfold doorBothLow; linarith
  · rcases hf with hf | hf
    · refine oneSidedNest_then (oneSidedNest_cross ⟨b.1.symm, b.2.2, b.2.1⟩) home.1 X.nodes fun w hw => le_trans ?_ (hf w)
      have := (X.pays hB hw).1
      rw [Sym2.eq_swap (a := p (M + 1))]
      unfold doorBothLow; linarith
    · refine oneSidedNest_then (oneSidedNest_cross ⟨b.1.symm, b.2.2, b.2.1⟩) home.2 X.nodes fun w hw => le_trans ?_ (hf w)
      have := (X.pays hB hw).1
      rw [Sym2.eq_swap (a := p (M + 1))]
      unfold doorBothLow; linarith

/-- **The round trips from both ends**, against the least links: about `(M + 4 + 2/5) o` more, less the bonus of the full cuts. -/
theorem doorBoth_trips (full : ∃ f < M, k f ≠ .pair) (hf : ∀ w, 2 * doorBothLow G M p q o Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), g j + (M * (2 * fullCutsBand * o - o) - (∑ j ∈ Finset.range M, fullCutsBonus (k j)) * o) + 4 * o + (4 * fullCutsBand * o - 18 / 5 * o) ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes (M + 1) S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p (M + 1)) (growthNodes (M + 1) S) f := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have sub : ∀ i ≤ M, S i ⊆ B := fun i hi' => (growth_sub (by omega) S).trans hB
  have rf : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (M + 1), f (M - j) = ∑ j ∈ Finset.range (M + 1), f j := fun f => by simpa using Finset.sum_range_reflect f (M + 1)
  constructor
  · have R := doorAlone_core X.toDoorRunsCuts P sub
    have R' : ThreeRowCore G B lo hi M (fun i => if i = M then insert (p (M + 1)) (S i) else S i) p q A L g (fun i w => Y i w + if i = M then w s(q M, p (M + 1)) else 0) (fun _ => o) (fun _ => 2 * fullCutsBand * o) k (9 / 5 * o) :=
      ⟨fun i hi' => by simpa only [ite_eq_right hi'.ne, add_zero] using R.run i hi', R.mem, R.pos, R.up, R.cut, R.start, R.range, R.cap⟩
    have T := doorBoth_reach R' (fun {a a'} h => by
      simp only [ite_true]
      exact (X.detour hB h (doorWalks_last_walk (P M le_rfl) h)).mono (fun _ h => h) subset_rfl fun w _ => by linarith) t1 X.opened full
    rw [X.joined] at T
    refine T.mono (fun _ h => h) subset_rfl fun w hw => le_trans ?_ (hf w)
    have := (X.pays hB hw).2
    have e : missLow G M p q (9 / 5 * o) (fun _ => o) (fun i w => Y i w + if i = M then w s(q M, p (M + 1)) else 0) w = missLow G M p q (9 / 5 * o) (fun _ => o) Y w + w s(q M, p (M + 1)) := by
      unfold missLow; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_self M))]; ring
    rw [doorAlone_rest_sum, e]
    unfold doorBothLow; linarith
  · have R := doorAlone_core (X.toDoorRunsCuts.rev X.opened) (doorBoth_back P) fun i _ => sub _ (Nat.sub_le _ _)
    obtain ⟨n, hn, kn⟩ := full
    have T := doorBoth_reach R (fun {a a'} h => doorWalks_last_walk (p := fun j => q (M - j)) (q := fun j => p (M - j)) (S := fun j => S (M - j)) (A := fun j => A (M - j)) (g := fun j => g (M - j)) (L := fun j => L (M - j)) (Y := fun j => Y (M - j)) (doorBoth_back P M le_rfl) h) t1
      (fun i hi' => threeOpen_rev (X.opened _ (by omega))) ⟨M - 1 - n, by omega, by rw [show M - 1 - (M - 1 - n) = n by omega]; exact doorBoth_rev_pair kn⟩
    rw [firstLinks_nodes_rev] at T
    refine (X.outside hB T).mono (fun _ h => h) subset_rfl fun w hw => le_trans ?_ (hf w)
    have := (X.pays hB hw).2
    have bf : ∑ j ∈ Finset.range M, fullCutsBonus (k (M - 1 - j)).rev = ∑ j ∈ Finset.range M, fullCutsBonus (k j) := by
      rw [← Finset.sum_range_reflect (fun j => fullCutsBonus (k j)) M]
      exact Finset.sum_congr rfl fun j _ => fullCuts_bonus_rev _
    rw [doorAlone_rest_sum, doorBoth_low_rev, rf A, rf g, bf]
    unfold doorBothLow; linarith

end Plans

/-! ## The run with its single link as a block -/

section Numbers

variable {o L g κ : ℝ}

/-- What a part gains, and more if a round trip through it is shorter than a cut. -/
theorem doorBoth_gain (h0 : 0 < o) (h : OneSidedMixInv o L g κ) : (2 / 100000 - 26 / 100000000000) * o + 1 / 1000000 * max 0 (o - L) ≤ rowLengthsGain o (2 * fullCutsBand * o) L g + 2 / 100000 * g := by
  obtain ⟨a, b, -, -⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  rcases max_choice 0 (o - L) with e | e <;> have m := le_max_right 0 (o - L) <;> rw [e] at m ⊢
  · linarith
  · by_cases c : L ≤ (1 - 2 / 100000) * o <;> linarith

/-- What a walk through a part gains. -/
theorem doorBoth_walk_gain (h : OneSidedMixInv o L g κ) : 2 / 100000 * o - 2 / 100000 * max 0 (o - L) + 15 / 1000000 * max 0 (-κ) ≤ g := by
  obtain ⟨a, b, c, -⟩ := h
  have m := le_max_right 0 (o - L)
  rcases max_choice 0 (-κ) with e | e <;> rw [e] <;> linarith

/-- One for a full cut, zero for all others. -/
def doorBothOne : MissKind → ℕ
  | .full => 1
  | _ => 0

/-- The bonus of a cut is `1/20` for a full cut. -/
theorem doorBoth_one_bonus (k : MissKind) : fullCutsBonus k = doorBothOne k / 20 ∧ doorBothOne k ≤ 1 := by cases k <;> norm_num [fullCutsBonus, doorBothOne]

end Numbers

section Block

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ}

/-- What a block needs for its round trips: plans from both ends that have the ratio `oneSidedMixRatio` against every closed tour. -/
def DoorBothRound (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (T : Finset V) (a b : V) : Prop :=
  ∃ R R' : (Sym2 V → ℝ) → ℝ, (∀ B, T ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) a a T R ∧ GrowthPlan G B (GrowthOk G B lo hi) b b T R') ∧
    ∀ w, GrowthOk G T lo hi w → ∀ μ, ClosedUse G T a b μ → Even (closedDeg T μ a) → ClosedJoin T a b μ → R w ≤ oneSidedMixRatio * closedCost T μ w ∧ R' w ≤ oneSidedMixRatio * closedCost T μ w

/-- **The round trips of a run with a cut that is no pair**, with a ratio against closed tours. -/
theorem doorBoth_round (X : DoorBothLink G lo hi M S p q o k) (full : ∃ f < M, k f ≠ .pair) (P : ∀ i ≤ M, OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) : DoorBothRound G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) := by
  have sub : ∀ i ≤ M, S i ⊆ growthNodes (M + 1) S := fun i hi => growth_sub (by omega) S
  -- the round trips with a ratio
  obtain ⟨j, hj, hjk, after⟩ := doorBoth_last full
  obtain ⟨j', hj', hjk', after'⟩ : ∃ j < M, (k (M - 1 - j)).rev ≠ .pair ∧ ∀ i, j < i → i < M → (k (M - 1 - i)).rev = .pair := doorBoth_last (k := fun j => (k (M - 1 - j)).rev) (by
    obtain ⟨n, hn, kn⟩ := full
    exact ⟨M - 1 - n, by omega, by rw [show M - 1 - (M - 1 - n) = n by omega]; exact doorBoth_rev_pair kn⟩)
  have hBM : growthNodes M S ⊆ growthNodes (M + 1) S := fun v hv => by
    obtain ⟨i, hi', h⟩ := closed_nodes.1 hv
    exact sub i hi' h
  have FW : ∀ {B}, growthNodes (M + 1) S ⊆ B → ∀ i ≤ M, ∀ {a a'}, GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) (F i) := fun hB i hi a a' h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(P i hi).thru _ ((sub i hi).trans hB), (P i hi).back _ ((sub i hi).trans hB)]
  have loop : ∀ B, growthNodes (M + 1) S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes (M + 1) S) fun w => ∑ i ∈ Finset.range (M + 1), F i w + 2 * w s(q M, p (M + 1)) + ∑ i ∈ Finset.range M, doorBothPay G p q o j i w := fun B hB => by
    have T := doorBoth_trip (S' := fun i => if i = M then insert (p (M + 1)) (S i) else S i) (W := fun i w => F i w + if i = M then 2 * w s(q M, p (M + 1)) else 0) X.toDoorRunsCuts X.mem (hBM.trans hB) (fun i _ => by
      split_ifs; exacts [Finset.subset_insert _ _, subset_rfl]) (fun i hi {a a'} h => by
        by_cases c : i = M
        · subst c; simp only [ite_true]; exact X.detour hB h (FW hB i hi h)
        · simp only [ite_eq_right c, add_zero]; exact FW hB i hi h) hj (X.opened j hj) hjk after
    rw [X.joined] at T
    refine T.mono (fun _ h => h) subset_rfl fun w _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_self M))]
  have pool : ∀ B, growthNodes (M + 1) S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p (M + 1)) (growthNodes (M + 1) S) fun w => ∑ i ∈ Finset.range (M + 1), F i w + 2 * w s(q M, p (M + 1)) + ∑ i ∈ Finset.range M, doorBothPay G (fun j => q (M - j)) (fun j => p (M - j)) o j' i w := fun B hB => by
    have T := doorBoth_trip (S' := fun i => S (M - i)) (W := fun i => F (M - i)) (X.toDoorRunsCuts.rev X.opened) (fun i _ => (X.mem _ (Nat.sub_le _ _)).symm) (by rw [firstLinks_nodes_rev]; exact hBM.trans hB) (fun i _ => subset_rfl)
      (fun i _ {a a'} h => FW hB _ (Nat.sub_le _ _) h.symm) hj' (threeOpen_rev (X.opened _ (by omega))) hjk' after'
    rw [firstLinks_nodes_rev] at T
    refine (X.outside hB T).mono (fun _ h => h) subset_rfl fun w _ => ?_
    have : ∑ i ∈ Finset.range (M + 1), F (M - i) w = ∑ i ∈ Finset.range (M + 1), F i w := by simpa using Finset.sum_range_reflect (fun i => F i w) (M + 1)
    rw [this]; linarith
  exact ⟨_, _, fun B hB => ⟨loop B hB, pool B hB⟩, fun w hw μ U E J => ⟨(doorBoth_ratio X P hj hw U E J).1, (doorBoth_ratio X P hj' hw U E J).2⟩⟩

/-- **The block of a run and its single link, from its plans**: for any offline bound `Φ` in place of `doorBothLow` (and `Φh` for the second numbers of the parts), with the gaps `κc` and `κ'`.  `a` is a reserve that covers what the bound counts beside the parts, at most `b`. -/
theorem doorBoth_make_of (o0 : 0 < o) (W : ∀ i ≤ M, OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i))
    {Φ Φh : (Sym2 V → ℝ) → ℝ} {g' C κc κ' a b : ℝ} (b0 : 0 ≤ b) (hab : b ≤ 4000000 * a) (cmp : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → Φ w ≤ Φh w + (∑ i ∈ Finset.range (M + 1), Y i w - ∑ i ∈ Finset.range (M + 1), Yh i w) ∧
      ∑ i ∈ Finset.range (M + 1), Yh i w ≤ Φh w + b ∧ Φh w ≤ ∑ i ∈ Finset.range (M + 1), Yh i w + b)
    (off : ClosedPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) Φ (fun w => Φ w + κc) (fun w => Φ w + κ')) (ofh : ClosedPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) Φh (fun w => Φh w + κc) (fun w => Φh w + κ'))
    (walks : ∀ B, growthNodes (M + 1) S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p (M + 1)) (growthNodes (M + 1) S) (fun w => 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 - g') ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p 0) (growthNodes (M + 1) S) (fun w => 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 - g'))
    (trips : ∀ B, growthNodes (M + 1) S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes (M + 1) S) (fun w => 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 + C) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p (M + 1)) (growthNodes (M + 1) S) (fun w => 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 + C))
    (round : DoorBothRound G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)))
    (C0 : 0 ≤ C) (n2 : 2 / 100000 * C ≤ g') (n3 : 3 / 100000 * (C - κc / 2) + 6 / 100000 * o ≤ g') (k0 : 0 ≤ κc) (k1 : κ' ≤ κc) (k2 : κc - 4 * o ≤ κ') (k3 : -o ≤ κ') :
    OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := by
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have g0 : 0 ≤ g' := by linarith
  have le : ∀ {i}, i ∈ Finset.range (M + 1) → i ≤ M := fun hi => by have := Finset.mem_range.1 hi; omega
  have posA : 0 ≤ ∑ i ∈ Finset.range (M + 1), A i := Finset.sum_nonneg fun i hi => ((W i (le hi)).run _ subset_rfl).posA
  have posAh : 0 ≤ ∑ i ∈ Finset.range (M + 1), Ah i := Finset.sum_nonneg fun i hi => (W i (le hi)).posAh
  have ok' : ∀ {w}, GrowthOk G (growthNodes (M + 1) S) lo hi w → ∀ i ∈ Finset.range (M + 1), GrowthOk G (S i) lo hi w := fun hw i hi => port_row_sub (by have := le hi; omega) hw
  have two : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → Φ w ≤ 30000000 * (∑ i ∈ Finset.range (M + 1), A i + a) := fun w hw => by
    have := Finset.sum_le_sum fun i hi => (W i (le hi)).two w (ok' hw i hi)
    rw [← Finset.mul_sum] at this
    obtain ⟨c1, c2, c3⟩ := cmp w hw
    linarith
  have cap : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → Φh w ≤ 30000000 * (∑ i ∈ Finset.range (M + 1), Ah i + a) := fun w hw => by
    have := Finset.sum_le_sum fun i hi => (W i (le hi)).cap w (ok' hw i hi)
    rw [← Finset.mul_sum] at this
    linarith [(cmp w hw).2.2]
  have gap : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 ≤ 2 * Φh w - (∑ i ∈ Finset.range (M + 1), Ah i + a) / 5000 := fun w hw => by
    have a := Finset.sum_le_sum fun i hi => (W i (le hi)).gap w (ok' hw i hi)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at a
    linarith [(cmp w hw).1]
  have one : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 ≤ oneSidedMixRatio * Φh w := fun w hw => by
    have a := Finset.sum_le_sum fun i hi => (W i (le hi)).one w (ok' hw i hi)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at a
    obtain ⟨c1, c2, c3⟩ := cmp w hw
    rw [eβ] at *; linarith
  obtain ⟨Rl, Rp, r1, r2⟩ := round
  refine ⟨∑ i ∈ Finset.range (M + 1), A i + a, ∑ i ∈ Finset.range (M + 1), Ah i + a, C, g', κc, κ', Φ, Φh,
    fun w => 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 - g', Rl, Rp, ⟨C0, n2, n3, k0, k1, k2, by linarith⟩,
    fun B hB => ⟨off.memp, off.memq, by linarith, by unfold threeW; linarith, C0, (walks B hB).1.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru], (walks B hB).2.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru], (trips B hB).1, (trips B hB).2⟩,
    off, two, ofh, by linarith, cap, gap, one, fun B hB => (walks B hB).1, fun B hB => (walks B hB).2, fun w hw => by linarith [one w hw], fun w hw μ U E => ?_, fun B hB => (r1 B hB).1, fun B hB => (r1 B hB).2, fun w hw μ U E J => (r2 w hw μ U E J).1, fun w hw μ U E J => (r2 w hw μ U E J).2⟩
  have a := one w hw
  have b := mul_le_mul_of_nonneg_left (ofh.split w hw μ U E) (by linarith [oneSidedMix_ratio.1] : 0 ≤ oneSidedMixRatio)
  have c := mul_le_mul_of_nonneg_left k3 (by linarith [oneSidedMix_ratio.1] : 0 ≤ oneSidedMixRatio)
  rw [mul_add] at b
  rw [eβ] at a b c ⊢; linarith

/-- A cut of the run counts at least `0`. -/
theorem doorBoth_miss_nonneg {w : Sym2 V → ℝ} (X : DoorBothLink G lo hi M S p q o k) (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) {j : ℕ} (hj : j < M) : 0 ≤ missCut G p q (9 / 5 * o) (fun _ => o) j w :=
  X.pos.le.trans (doorAlone_cut_ge (by linarith [X.pos]) (by linarith [X.pos]) fun _ _ hx hy h => (X.bound hw hj.le hx hy h).1)

/-- The bound counts at most `9/5 o` for each cut and for the link. -/
theorem doorBoth_low_sum {w : Sym2 V → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} (X : DoorBothLink G lo hi M S p q o k) (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) :
    ∑ i ∈ Finset.range (M + 1), Z i w ≤ doorBothLow G M p q o Z w ∧ doorBothLow G M p q o Z w ≤ ∑ i ∈ Finset.range (M + 1), Z i w + 9 / 5 * (M * o + o) := by
  have o0 := X.pos
  have := (Finset.sum_le_card_nsmul (Finset.range M) (fun j => missCut G p q (9 / 5 * o) (fun _ => o) j w) (9 / 5 * o) fun j _ => (min_le_right _ _).trans (min_le_left _ _))
  rw [Finset.card_range, nsmul_eq_mul] at this
  have a : 0 ≤ ∑ j ∈ Finset.range M, missCut G p q (9 / 5 * o) (fun _ => o) j w := Finset.sum_nonneg fun j hj => doorBoth_miss_nonneg X hw (Finset.mem_range.1 hj)
  have b := (X.bound hw le_rfl (Or.inr rfl) (Or.inl rfl) X.link).1
  have c : 0 ≤ min (w s(q M, p (M + 1))) (9 / 5 * o) := le_min (by linarith) (by linarith)
  have d := min_le_right (w s(q M, p (M + 1))) (9 / 5 * o)
  unfold doorBothLow missLow
  constructor <;> linarith

/-- **The same with the least-link bound `doorBothLow`**, for any plans. -/
theorem doorBoth_make_low (X : DoorBothLink G lo hi M S p q o k) (M0 : 0 < M) (W : ∀ i ≤ M, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) (κ0 : κ (M + 1) = 0)
    {g' C : ℝ} (walks : ∀ B, growthNodes (M + 1) S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p (M + 1)) (growthNodes (M + 1) S) (fun w => 2 * doorBothLow G M p q o Y w - (∑ i ∈ Finset.range (M + 1), A i + 5 / 10000000 * (M * o + o)) / 5000 - g') ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p 0) (growthNodes (M + 1) S) (fun w => 2 * doorBothLow G M p q o Y w - (∑ i ∈ Finset.range (M + 1), A i + 5 / 10000000 * (M * o + o)) / 5000 - g'))
    (trips : ∀ B, growthNodes (M + 1) S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes (M + 1) S) (fun w => 2 * doorBothLow G M p q o Y w - (∑ i ∈ Finset.range (M + 1), A i + 5 / 10000000 * (M * o + o)) / 5000 + C) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p (M + 1)) (growthNodes (M + 1) S) (fun w => 2 * doorBothLow G M p q o Y w - (∑ i ∈ Finset.range (M + 1), A i + 5 / 10000000 * (M * o + o)) / 5000 + C))
    (round : DoorBothRound G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1))) (C0 : 0 ≤ C)
    (n2 : 2 / 100000 * C ≤ g') (n3 : 3 / 100000 * (C - ((M + 1) * o - ∑ j ∈ Finset.range (M + 1), max 0 (-κ j)) / 2) + 6 / 100000 * o ≤ g') :
    OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := by
  have o0 := X.pos
  have M0' : (0 : ℝ) ≤ M * o := by positivity
  have off := doorBoth_off X M0 (Z := Y) (κ := κ) (fun i hi => (W i hi).1.2.2.2) κ0 fun i hi => (W i hi).2.off
  have ofh := doorBoth_off X M0 (Z := Yh) (κ := κ) (fun i hi => (W i hi).1.2.2.2) κ0 fun i hi => (W i hi).2.low
  have jn : doorRunsJoin (M + 1) o κ = (M + 1) * o - ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) := by unfold doorRunsJoin; rw [Finset.sum_range_succ, κ0]; push_cast; simp
  have J0 : 0 ≤ doorRunsJoin (M + 1) o κ := doorRuns_join_nonneg (fun i hi' => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi') with c | rfl
    exacts [(W i (by omega)).1.2.2.2, by rw [κ0]; linarith]) o0.le κ0.ge
  rw [← jn] at n3
  set J := doorRunsJoin (M + 1) o κ with hJ
  have m1 := le_max_left (-o) (J - 4 * o)
  exact doorBoth_make_of o0 (fun i hi => (W i hi).2) (b := 9 / 5 * (M * o + o)) (by linarith) (by linarith) (fun w hw => by
    obtain ⟨c1, c2⟩ := doorBoth_low_sum X hw (Z := Yh)
    refine ⟨?_, by linarith, c2⟩
    unfold doorBothLow missLow; linarith) off ofh walks trips round C0 n2 n3 J0 (max_le (by linarith) (by linarith)) (le_max_right _ _) m1

/-- **The block from its numbers**: `g'` is what a walk gains, `C` what a round trip costs more. -/
theorem doorBoth_make (X : DoorBothLink G lo hi M S p q o k) (W : ∀ i ≤ M, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) (full : ∃ f < M, k f = .full) (κ0 : κ (M + 1) = 0)
    {g' C : ℝ} (hg : g' ≤ ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) - (M + 1) * o / 10000000000 ∨ g' ≤ ∑ j ∈ Finset.range (M + 1), g j - M * (2 * fullCutsBand * o - 2 * o) + o - (M + 1) * o / 10000000000)
    (hC : M * (2 * fullCutsBand * o - o) - (∑ j ∈ Finset.range M, fullCutsBonus (k j)) * o + 4 * o + (4 * fullCutsBand * o - 18 / 5 * o) - ∑ j ∈ Finset.range (M + 1), g j + (M + 1) * o / 10000000000 ≤ C) (C0 : 0 ≤ C)
    (n2 : 2 / 100000 * C ≤ g') (n3 : 3 / 100000 * (C - ((M + 1) * o - ∑ j ∈ Finset.range (M + 1), max 0 (-κ j)) / 2) + 6 / 100000 * o ≤ g') :
    OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := by
  have M0 : 0 < M := by obtain ⟨f, hf, -⟩ := full; omega
  have np : ∃ f < M, k f ≠ .pair := by obtain ⟨f, hf, e⟩ := full; exact ⟨f, hf, by rw [e]; exact fun h => by cases h⟩
  have run : ∀ {B}, growthNodes (M + 1) S ⊆ B → ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i) := fun hB i hi => (W i hi).2.run _ ((growth_sub (by omega) S).trans hB)
  exact doorBoth_make_low X M0 W κ0 (fun B hB => doorBoth_walks X hB (run hB) full (hg.imp (fun h w => by linarith) fun h w => by linarith)) (fun B hB => doorBoth_trips X hB (run hB) np fun w => by linarith)
    (doorBoth_round X np fun i hi => (W i hi).2) C0 n2 n3

omit [DecidableEq V] in
/-- The numbers of all parts of a run; the node behind it has `κ = 0`. -/
theorem doorBoth_choose (P : ∀ i ≤ M, OneSidedMixGood G lo hi (S i) (p i) (q i) o) : ∃ (A Ah L g κ : ℕ → ℝ) (Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ),
    (∀ i ≤ M, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) ∧ κ (M + 1) = 0 := by
  have all : ∀ i, ∃ A Ah L g κ Y Yh F R R', (i ≤ M → OneSidedMixInv o L g κ ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) A Ah L g (max 0 κ) κ Y Yh F R R') ∧ (M < i → κ = 0) := fun i => by
    rcases Nat.lt_or_ge M i with h | h
    · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h' => absurd h' (by omega), fun _ => rfl⟩
    · obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := P i h
      exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I, Q⟩, fun e => absurd e (by omega)⟩
  choose A Ah L g κ Y Yh F R R' W' using all
  have W := fun i hi => (W' i).1 hi
  have κ0 := (W' (M + 1)).2 (Nat.lt_succ_self M)
  exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', W, κ0⟩

/-- **A run with a door at both ends and a single link behind it is a block of a row**, for parts of any depth, if at least one cut of the run is full, and at least one in 1000 of the cuts beyond the first million. -/
theorem doorBoth_block (X : DoorBothLink G lo hi M S p q o k) (full : ∃ f < M, k f = .full) (P : ∀ i ≤ M, OneSidedMixGood G lo hi (S i) (p i) (q i) o) (size : M ≤ 1000000 + 1000 * ∑ j ∈ Finset.range M, doorBothOne (k j)) :
    OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := by
  have o0 := X.pos
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', W, κ0⟩ := doorBoth_choose P
  have inv := fun j (hj : j ∈ Finset.range (M + 1)) => (W j (by have := Finset.mem_range.1 hj; omega)).1
  set Γ : ℝ := ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) with hΓ
  set D : ℝ := ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) with hD
  set Q : ℝ := ∑ j ∈ Finset.range (M + 1), g j with hQ
  set Λ : ℝ := ∑ j ∈ Finset.range (M + 1), max 0 (o - L j) with hΛ
  have D0 : 0 ≤ D := Finset.sum_nonneg fun j _ => le_max_left _ _
  have Λ0 : 0 ≤ Λ := Finset.sum_nonneg fun j _ => le_max_left _ _
  have c1 : ∀ c : ℝ, ∑ _j ∈ Finset.range (M + 1), c * o = c * (M * o + o) := fun c => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have s1 : (2 / 100000 - 26 / 100000000000) * (M * o + o) + 1 / 1000000 * Λ ≤ Γ + 2 / 100000 * Q := by
    have := Finset.sum_le_sum fun j hj => doorBoth_gain o0 (inv j hj)
    simpa only [Finset.sum_add_distrib, c1, ← Finset.mul_sum] using this
  have s2 : 17 / 1000000 * (M * o + o) + 15 / 1000000 * D ≤ Γ := by
    have := Finset.sum_le_sum fun j hj => (inv j hj).gain_gap o0
    simpa only [Finset.sum_add_distrib, c1, ← Finset.mul_sum] using this
  have s3 : 2 / 100000 * (M * o + o) - 2 / 100000 * Λ + 15 / 1000000 * D ≤ Q := by
    have := Finset.sum_le_sum fun j hj => doorBoth_walk_gain (inv j hj)
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, c1, ← Finset.mul_sum] using this
  have s4 : Λ ≤ 1 * (M * o + o) := by
    rw [← c1]; exact Finset.sum_le_sum fun j hj => max_le (by linarith) (by linarith [(inv j hj).1])
  obtain ⟨n, hn⟩ : ∃ n, n = ∑ j ∈ Finset.range M, doorBothOne (k j) := ⟨_, rfl⟩
  have nM : n ≤ M := by
    have := Finset.sum_le_card_nsmul (Finset.range M) (fun j => doorBothOne (k j)) 1 fun j _ => (doorBoth_one_bonus _).2
    rw [Finset.card_range, smul_eq_mul, mul_one] at this; omega
  have bonus : (∑ j ∈ Finset.range M, fullCutsBonus (k j)) * o = n * o / 20 := by
    rw [hn, Finset.sum_congr rfl fun j _ => (doorBoth_one_bonus (k j)).1, ← Finset.sum_div]; push_cast; ring
  rw [← hn] at size
  have M1 : o ≤ M * o := by
    obtain ⟨f, hf, -⟩ := full
    exact le_mul_of_one_le_left o0.le (by exact_mod_cast (by omega : 1 ≤ M))
  have n0 : (0 : ℝ) ≤ n * o := by positivity
  have size' : (M : ℝ) * o ≤ 1000000 * o + 1000 * (n * o) := by
    have : (M : ℝ) ≤ 1000000 + 1000 * n := by exact_mod_cast size
    have := mul_le_mul_of_nonneg_right this o0.le
    linarith
  have nM' : (n : ℝ) * o ≤ M * o := mul_le_mul_of_nonneg_right (by exact_mod_cast nM) o0.le
  have b1 : M * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (M * o) := by unfold fullCutsBand; ring
  have b2 : 4 * fullCutsBand * o - 18 / 5 * o = (2 / 5 + 1 / 2500000000) * o := by unfold fullCutsBand; ring
  have b3 : M * (2 * fullCutsBand * o - 2 * o) = 1 / 5000000000 * (M * o) := by unfold fullCutsBand; ring
  have make := fun {g'} hg => doorBoth_make X W full κ0 (g' := g') hg (le_max_right 0 _) (le_max_left _ _)
  rw [bonus, b1, b2, b3] at make
  by_cases c : Λ ≤ 40000 * o ∧ n * o ≤ 10000 * o
  · obtain ⟨c, c'⟩ := c
    refine make (Or.inr le_rfl) ?_ ?_ <;> rcases max_choice 0 ((1 + 1 / 5000000000) * (M * o) - n * o / 20 + 4 * o + (2 / 5 + 1 / 2500000000) * o - Q + (M + 1) * o / 10000000000) with e | e <;> rw [e] <;> linarith
  · have c : 40000 * o < Λ ∧ n * o ≤ 10000 * o ∨ 10000 * o < n * o := by
      rcases le_or_gt (n * o) (10000 * o) with h | h
      · exact Or.inl ⟨not_le.1 fun h' => c ⟨h', h⟩, h⟩
      · exact Or.inr h
    refine make (Or.inl le_rfl) ?_ ?_ <;> rcases max_choice 0 ((1 + 1 / 5000000000) * (M * o) - n * o / 20 + 4 * o + (2 / 5 + 1 / 2500000000) * o - Q + (M + 1) * o / 10000000000) with e | e <;> rw [e] <;> rcases c with ⟨c, c'⟩ | c <;> linarith

end Block

/-- **A condition `C` on the length of a two-door run and the number of its full cuts is enough** if every such run with a single link behind it is a block with the reserve of a single link. -/
def DoorBothFits (C : ℕ → ℕ → Prop) : Prop := ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind}, DoorBothLink G lo hi M S p q o k → 0 < M →
  (∀ i ≤ M, OneSidedMixGood G lo hi (S i) (p i) (q i) o) → C M (∑ j ∈ Finset.range M, doorBothOne (k j)) → OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o)

/-- The condition of this file: a full cut, and one full cut in 1000 beyond the first million. -/
theorem doorBoth_fits : DoorBothFits fun M f => 0 < f ∧ M ≤ 1000000 + 1000 * f := fun X _ P h => by
  obtain ⟨f, hf, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.1.ne'
  rename_i k _
  exact doorBoth_block X ⟨f, Finset.mem_range.1 hf, by cases u : k f <;> rw [u] at e <;> first | rfl | exact absurd rfl e⟩ P h.2

/-! ## The block inside a row -/

section Window

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o : ℝ} {S : ℕ → Finset V} {p q p' q' : ℕ → V} {k : ℕ → MissKind} {i : ℕ} {κ : MissKind}

omit [DecidableEq V] in
/-- The kind of a cut does not depend on the order in which the ports are named. -/
theorem doorBoth_cut_ports (h : MissCut G p q i κ) (e1 : (p' i = p i ∧ q' i = q i) ∨ (p' i = q i ∧ q' i = p i)) (e2 : (p' (i + 1) = p (i + 1) ∧ q' (i + 1) = q (i + 1)) ∨ (p' (i + 1) = q (i + 1) ∧ q' (i + 1) = p (i + 1))) : MissCut G p' q' i κ := by
  have a : ∀ x x', GrowthPair p q i x x' ↔ GrowthPair p' q' i x x' := fun x x' => by
    unfold GrowthPair; rcases e1 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exact or_comm
  have b : ∀ x x', GrowthPair p q (i + 1) x x' ↔ GrowthPair p' q' (i + 1) x x' := fun x x' => by
    unfold GrowthPair; rcases e2 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exact or_comm
  have a' : ∀ x, (x = p i ∨ x = q i) ↔ (x = p' i ∨ x = q' i) := fun x => by
    rcases e1 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exact or_comm
  have b' : ∀ x, (x = p (i + 1) ∨ x = q (i + 1)) ↔ (x = p' (i + 1) ∨ x = q' (i + 1)) := fun x => by
    rcases e2 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exact or_comm
  cases κ <;> simpa only [MissCut, a, b, a', b'] using h

/-- **The ports of a two-door run, named along the run**: it is entered at `p' 0 = b`, and left at `q' D = d` over the single link to the node `h`. -/
theorem doorBoth_link_make {D : ℕ} {b d h : V} (D1 : 0 < D) (hb : b = p 0 ∨ b = q 0) (hd : d = p D ∨ d = q D) (o0 : 0 < o) (hm : ∀ n ≤ D, p n ∈ S n ∧ q n ∈ S n) (two : ∀ n ≤ D, p n ≠ q n) (cut : ∀ n < D, MissCut G p q n (k n)) (op : ∀ n < D, ThreeOpen (k n))
    (bnd : ∀ n < D, ∀ x y, (x = p n ∨ x = q n) → (y = p (n + 1) ∨ y = q (n + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o)
    (apart : ∀ a b, a < b → b ≤ D → Disjoint (S a) (S b)) (only : ∀ a b, a < b → b ≤ D → ∀ x ∈ S a, ∀ y ∈ S b, G.Adj x y → b = a + 1 ∧ (x = p a ∨ x = q a) ∧ (y = p b ∨ y = q b)) (hh : ∀ n ≤ D, h ∉ S n)
    (h1 : G.Adj d h) (h2 : ∀ n ≤ D, ∀ x ∈ S n, G.Adj x h → n = D ∧ x = d) (h3 : o ≤ lo s(d, h) ∧ hi s(d, h) ≤ 2 * fullCutsBand * o)
    {E : Finset V} (hE : ∀ v, v ∈ E ↔ (∃ n ≤ D, v ∈ S n) ∨ v = h) : ∃ (Q : ℕ → Finset V) (p' q' : ℕ → V), DoorBothLink G lo hi D Q p' q' o k ∧ (∀ n ≤ D, Q n = S n ∧ ((p' n = p n ∧ q' n = q n) ∨ (p' n = q n ∧ q' n = p n))) ∧ p' 0 = b ∧ p' (D + 1) = h ∧ growthNodes (D + 1) Q = E := by
  obtain ⟨b', hbb⟩ := oneSided_other hb
  obtain ⟨d', hdd⟩ := oneSided_other hd
  obtain ⟨p', q', pq, p0, qD, pn, qn⟩ : ∃ p' q' : ℕ → V, (∀ n ≤ D, (p' n = p n ∧ q' n = q n) ∨ (p' n = q n ∧ q' n = p n)) ∧ p' 0 = b ∧ q' D = d ∧ p' (D + 1) = h ∧ q' (D + 1) = h := by
    refine ⟨fun n => if n = 0 then b else if n = D then d' else if n = D + 1 then h else p n, fun n => if n = 0 then b' else if n = D then d else if n = D + 1 then h else q n, fun n hn => ?_, by simp, by simp [D1.ne'], by simp, by simp⟩
    by_cases c0 : n = 0
    · subst c0; simpa [GrowthPair] using hbb
    · by_cases c1 : n = D
      · subst c1; simp only [ite_eq_right c0, ite_true]
        exact hdd.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩
      · have c2 : ¬ n = D + 1 := by omega
        exact Or.inl ⟨((ite_eq_right c0).trans (ite_eq_right c1)).trans (ite_eq_right c2), ((ite_eq_right c0).trans (ite_eq_right c1)).trans (ite_eq_right c2)⟩
  obtain ⟨Q, Q1, Q2⟩ : ∃ Q : ℕ → Finset V, (∀ n, n ≤ D → Q n = S n) ∧ Q (D + 1) = {h} := ⟨fun n => if n ≤ D then S n else {h}, fun _ hn => ite_eq_left hn, ite_eq_right (by omega)⟩
  have port : ∀ {n x}, n ≤ D → (x = p' n ∨ x = q' n) → (x = p n ∨ x = q n) := fun {n x} hn hx => by
    rcases pq n hn with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at hx
    exacts [hx, hx.symm]
  have port' : ∀ {n x}, n ≤ D → (x = p n ∨ x = q n) → (x = p' n ∨ x = q' n) := fun {n x} hn hx => by
    rcases pq n hn with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exacts [hx, hx.symm]
  have mem : ∀ n ≤ D, p' n ∈ S n ∧ q' n ∈ S n := fun n hn => by
    rcases pq n hn with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exacts [hm n hn, (hm n hn).symm]
  have X : DoorBothLink G lo hi D Q p' q' o k := by
    refine ⟨⟨o0, fun n hn => doorBoth_cut_ports (cut n hn) (pq n hn.le) (pq _ hn), fun n hn => Or.inl (op n hn), fun n hn x y hx hy hxy => (bnd n hn x y (port hn.le hx) (port hn hy) hxy).1, fun n hn x y hx hy hxy => (bnd n hn x y (port hn.le hx) (port hn hy) hxy).2,
      fun a ha b hb hab => ?_, fun a b hab hb x hx y hy hxy => ?_⟩, op, fun n hn => ?_, fun n hn => by rw [Q1 n hn]; exact mem n hn, by rw [Q2, pn], by rw [pn, qn], fun n hn => by rw [Q1 n hn, pn]; exact hh n hn, by rw [qD, pn]; exact h1,
      fun n hn x hx hxh => by rw [Q1 n hn] at hx; rw [pn] at hxh; rw [qD]; exact h2 n hn x hx hxh, by rw [qD, pn]; exact h3.1, by rw [qD, pn]; exact h3.2⟩
    · rw [Q1 a ha, Q1 b hb]
      rcases Nat.lt_or_gt_of_ne hab with u | u
      exacts [apart a b u hb, (apart b a u ha).symm]
    · rw [Q1 a (by omega)] at hx
      rw [Q1 b hb] at hy
      exact (only a b hab hb x hx y hy hxy).imp id (And.imp (port' (by omega)) (port' hb))
    · rcases pq n hn with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
      exacts [two n hn, (two n hn).symm]
  refine ⟨Q, p', q', X, fun n hn => ⟨Q1 n hn, pq n hn⟩, p0, pn, ?_⟩
  ext v
  rw [hE, closed_nodes]
  constructor
  · rintro ⟨n, hn, hv⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hn) with u | rfl
    · rw [Q1 n (by omega)] at hv; exact Or.inl ⟨n, by omega, hv⟩
    · rw [Q2] at hv; exact Or.inr (Finset.mem_singleton.1 hv)
  · rintro (⟨n, hn, hv⟩ | rfl)
    · exact ⟨n, by omega, by rwa [Q1 n hn]⟩
    · exact ⟨D + 1, le_rfl, by rw [Q2]; exact Finset.mem_singleton_self v⟩

/-- **A run with a door at both ends, inside a row, with a single link behind it**: from any port `b` of its first part to the node `h`, whose only link into the run ends at the port `d` of the last part. -/
theorem doorBoth_link_run {C : ℕ → ℕ → Prop} (fits : DoorBothFits C) {D : ℕ} {b d h : V} (D1 : 0 < D) (hb : b = p 0 ∨ b = q 0) (hd : d = p D ∨ d = q D) (o0 : 0 < o) (P : ∀ n ≤ D, OneSidedMixGood G lo hi (S n) (p n) (q n) o) (two : ∀ n ≤ D, p n ≠ q n) (cut : ∀ n < D, MissCut G p q n (k n)) (op : ∀ n < D, ThreeOpen (k n))
    (size : C D (∑ n ∈ Finset.range D, doorBothOne (k n)))
    (bnd : ∀ n < D, ∀ x y, (x = p n ∨ x = q n) → (y = p (n + 1) ∨ y = q (n + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o)
    (apart : ∀ a b, a < b → b ≤ D → Disjoint (S a) (S b)) (only : ∀ a b, a < b → b ≤ D → ∀ x ∈ S a, ∀ y ∈ S b, G.Adj x y → b = a + 1 ∧ (x = p a ∨ x = q a) ∧ (y = p b ∨ y = q b)) (hh : ∀ n ≤ D, h ∉ S n)
    (h1 : G.Adj d h) (h2 : ∀ n ≤ D, ∀ x ∈ S n, G.Adj x h → n = D ∧ x = d) (h3 : o ≤ lo s(d, h) ∧ hi s(d, h) ≤ 2 * fullCutsBand * o)
    {E : Finset V} (hE : ∀ v, v ∈ E ↔ (∃ n ≤ D, v ∈ S n) ∨ v = h) : OneSidedMixBlock G lo hi o E b h (6 / 100000 * o) := by
  obtain ⟨Q, p', q', X, e, p0, pn, eE⟩ := doorBoth_link_make D1 hb hd o0 (fun n hn => (P n hn).mem) two cut op bnd apart only hh h1 h2 h3 hE
  have key := fits X D1 (fun n hn => by
    obtain ⟨e1, ⟨e2, e3⟩ | ⟨e2, e3⟩⟩ := e n hn <;> rw [e1, e2, e3]
    exacts [P n hn, (P n hn).flip]) size
  rwa [p0, pn, eE] at key

end Window

/-! ## Rows with runs that have a door at both ends -/

/-- **A run with a door at both ends**, behind cut `i` and before cut `j`, with two parts or more: no link or a single link into one port in front of it, all links out of one port behind it, and open cuts between. -/
def DoorBothRun (k : ℕ → MissKind) (i j : ℕ) : Prop := (k i = .one ∨ k i = .into) ∧ (k j = .one ∨ k j = .out) ∧ i + 1 < j ∧ ∀ l, i < l → l < j → ThreeOpen (k l)

/-- How many of the cuts between `i` and `j` are full. -/
def doorBothCount (k : ℕ → MissKind) (i j : ℕ) : ℕ := ∑ n ∈ Finset.range (j - (i + 1)), doorBothOne (k (i + 1 + n))

/-- The order of the cuts of a row for any condition `C` on two-door runs: `C D f` is asked of a run with `D` cuts, `f` of them full.  `DoorBothOrder` is the case of this file, and the field `link` is explained there. -/
structure DoorBothOrderOf (C : ℕ → ℕ → Prop) (M : ℕ) (k : ℕ → MissKind) : Prop where
  rich : ∀ i j, j ≤ M → DoorBothRun k i j → C (j - (i + 1)) (doorBothCount k i j)
  link : ∃ c : ℕ → Bool, ∀ i j, j ≤ M → DoorBothRun k i j → if c i = true then k i = .one ∨ i = 0 else (k j = .one ∨ j = M) ∧ ∀ j', j' ≤ M → DoorBothRun k j j' → c j = false

/-- **The order of the cuts** `0, …, M` of a row.  Runs with a door at both ends are allowed (`EstimatesDoorAlone` allows none):

* `full`: such a run has a full cut, and among its cuts beyond the first million at least one of 1000 is full;
* `link`: such a run has a single link beside it, which no other such run uses.  `c i` tells whether the run behind cut `i` takes the link in front of it (cut `i`, a cut `one`, or any cut behind the first node) or the link behind it (cut `j`, a cut `one`, or any cut before the last node). -/
structure DoorBothOrder (M : ℕ) (k : ℕ → MissKind) : Prop where
  full : ∀ i j, j ≤ M → DoorBothRun k i j → 0 < doorBothCount k i j ∧ j - (i + 1) ≤ 1000000 + 1000 * doorBothCount k i j
  link : ∃ c : ℕ → Bool, ∀ i j, j ≤ M → DoorBothRun k i j → if c i = true then k i = .one ∨ i = 0 else (k j = .one ∨ j = M) ∧ ∀ j', j' ≤ M → DoorBothRun k j j' → c j = false

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o H' : ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind}

omit [DecidableEq V] in
/-- A cut with one link, or with all links out of one port into a node. -/
theorem doorBoth_single {i : ℕ} {κ : MissKind} (h : MissCut G p q i κ) (hκ : κ = .one ∨ (κ = .out ∧ p (i + 1) = q (i + 1))) :
    ∃ d h, (d = p i ∨ d = q i) ∧ (h = p (i + 1) ∨ h = q (i + 1)) ∧ G.Adj d h ∧ ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → x = d ∧ y = h := by
  rcases hκ with rfl | ⟨rfl, e⟩
  · obtain ⟨d, d', b, b', h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨d, b, h1.left, h2.left, h3, fun x y hx hy hxy => ?_⟩
    rcases miss_port h1 hx with rfl | rfl <;> rcases miss_port h2 hy with rfl | rfl
    exacts [⟨rfl, rfl⟩, absurd hxy h4, absurd hxy h5, absurd hxy h6]
  · obtain ⟨d, d', h1, h2⟩ := h
    refine ⟨d, p (i + 1), h1.left, Or.inl rfl, (h2 _ (Or.inl rfl)).1, fun x y hx hy hxy => ⟨?_, hy.elim id fun h => h.trans e.symm⟩⟩
    rcases miss_port h1 hx with rfl | rfl
    exacts [rfl, absurd hxy (h2 y hy).2]

/-- **A row in which every run with a door at both ends satisfies a condition that is enough (`DoorBothFits`), and has a single link of its own, is a part**, for any number of parts.  The proof goes from the last part to the first, as `doorAlone_good`; `c i` tells whether the run behind cut `i` takes the link in front of it or the one behind it. -/
theorem doorBoth_good_of {C : ℕ → ℕ → Prop} (fits : DoorBothFits C) (X : DoorPairsLayout (DoorBothOrderOf C) G lo hi N S p q H o k H') (hspan : OneSidedMixSpan G lo hi) (P₀ : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) (H i)) : OneSidedMixGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have cap : 9 / 5 * o ≤ H' := F.cap 0 F.some
  have hH : ∀ i ≤ N, H i ≤ o := fun i hi => by
    rcases Nat.lt_or_ge i N with h | h
    · exact (F.heavy i h).1
    · have := F.some
      have := (F.heavy (N - 1) (by omega)).2
      rwa [show N - 1 + 1 = i by omega] at this
  have P : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) o := fun i hi => (P₀ i hi).mono (hH i hi)
  have P' : ∀ i ≤ N, ∀ {a a'}, GrowthPair p q i a a' → OneSidedMixGood G lo hi (S i) a a' o := fun i hi a a' h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [P i hi, (P i hi).flip]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Finset V, ∀ i v, v ∈ T i ↔ ∃ j, i ≤ j ∧ j ≤ N ∧ v ∈ S j := ⟨fun i => (Finset.Icc i N).biUnion S, fun i v => by simp [and_assoc]⟩
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ S i := fun hi hx => by
    rcases hx with rfl | rfl
    exacts [(P _ hi).mem.1, (P _ hi).mem.2]
  have split : ∀ i < N, T i = S i ∪ T (i + 1) := fun i hi => by
    ext v
    rw [Finset.mem_union, hT, hT]
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h
      exacts [Or.inl h3, Or.inr ⟨j, h, h2, h3⟩]
    · rintro (h | ⟨j, h1, h2, h3⟩)
      exacts [⟨i, le_rfl, hi.le, h⟩, ⟨j, by omega, h2, h3⟩]
  have last : T N = S N := by
    ext v; rw [hT]
    exact ⟨fun ⟨j, h1, h2, h3⟩ => by obtain rfl : j = N := by omega
                                     exact h3, fun h => ⟨N, le_rfl, le_rfl, h⟩⟩
  have disj : ∀ {i v}, i < N → v ∈ S i → v ∉ T (i + 1) := fun {i v} hi hv hn => by
    obtain ⟨j, h1, h2, h3⟩ := (hT _ _).1 hn
    exact Finset.disjoint_left.1 (F.apart i hi.le j h2 (by omega)) hv h3
  have edge : ∀ {i x y}, x ∈ S i → y ∈ T (i + 1) → G.Adj x y → (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) := fun {i x y} hx hy hxy => by
    obtain ⟨j, h1, h2, h3⟩ := (hT _ _).1 hy
    obtain ⟨rfl, h4, h5⟩ := F.only i j (by omega) h2 x hx y h3 hxy
    exact ⟨h4, h5⟩
  have bnd : ∀ {i x y}, i < N → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o := fun hi hx hy h => ⟨F.low _ hi _ _ hx hy h, X.high _ hi _ _ hx hy h⟩
  -- a run of open cuts that begins at part `i`: it ends before a node, or at a door
  let Q : ℕ → Prop := fun i => ∃ D h, i + D < N ∧ (∀ n < D, ThreeOpen (k (i + n))) ∧ OneSidedMixHub G p q (i + D) h ∧ (i + D + 1 < N → k (i + D) = .into)
  let J : ℕ → Prop := fun i => ∃ D, 0 < D ∧ i + D < N ∧ (∀ n < D, ThreeOpen (k (i + n))) ∧ (k (i + D) = .out ∨ k (i + D) = .one)
  -- from a port of part `i` to the end, and from a node before part `i` to the end
  obtain ⟨c₀, order⟩ := X.order.link
  let A : ℕ → Prop := fun i => (J i → (k (i - 1) = .one ∨ k (i - 1) = .into) ∧ c₀ (i - 1) = false) → ∀ b, (b = p i ∨ b = q i) → OneSidedMixBlock G lo hi o (T i) b (p N) 0
  let B : ℕ → Prop := fun i => ∀ c, c ∉ T i → (∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
    OneSidedMixBlock G lo hi o ({c} ∪ T i) c (p N) (6 / 100000 * o)
  have stop : ∀ d i, i + 1 + d = N → (ThreeOpen (k i) ∨ k i = .into) → Q i ∨ J i := by
    intro d
    induction d with
    | zero =>
      intro i hd hk
      have e : p (i + 1) = q (i + 1) := by rw [show i + 1 = N by omega]; exact F.last
      obtain ⟨h, hh⟩ := oneSidedMix_hub (F.cut i (by omega)) (hk.symm.imp id fun h => ⟨h, e⟩)
      exact Or.inl ⟨0, h, by omega, fun n hn => absurd hn (Nat.not_lt_zero n), hh, fun u => by omega⟩
    | succ d ih =>
      intro i hd hk
      have more : ∀ {D}, ThreeOpen (k i) → (∀ n < D, ThreeOpen (k (i + 1 + n))) → ∀ n < D + 1, ThreeOpen (k (i + n)) := fun {D} h0 h n hn => by
        rcases n with _ | n
        · exact h0
        · rw [show i + (n + 1) = i + 1 + n by omega]; exact h n (by omega)
      rcases hk with hk | hk
      · have r : (ThreeOpen (k (i + 1)) ∨ k (i + 1) = .into) ∨ (k (i + 1) = .out ∨ k (i + 1) = .one) := by unfold ThreeOpen; cases k (i + 1) <;> simp
        rcases r with r | r
        · rcases ih (i + 1) (by omega) r with ⟨D, h, a1, a2, a3, a4⟩ | ⟨D, a0, a1, a2, a3⟩
          · rw [show i + 1 + D = i + (D + 1) by omega] at a1 a3 a4
            exact Or.inl ⟨D + 1, h, a1, more hk a2, a3, a4⟩
          · rw [show i + 1 + D = i + (D + 1) by omega] at a1 a3
            exact Or.inr ⟨D + 1, by omega, a1, more hk a2, a3⟩
        · exact Or.inr ⟨1, one_pos, by omega, fun n hn => by obtain rfl : n = 0 := by omega
                                                             exact hk, r⟩
      · obtain ⟨h, hh⟩ := oneSidedMix_hub (F.cut i (by omega)) (Or.inl hk)
        exact Or.inl ⟨0, h, by omega, fun n hn => absurd hn (Nat.not_lt_zero n), hh, fun _ => hk⟩
  -- the run behind cut `i`, if it ends at a door
  have both : ∀ {i D}, (k i = .one ∨ k i = .into) → 0 < D → (∀ n < D, ThreeOpen (k (i + 1 + n))) → (k (i + 1 + D) = .out ∨ k (i + 1 + D) = .one) → DoorBothRun k i (i + 1 + D) := fun {i D} hk a0 a2 a3 =>
    ⟨hk, a3.symm, by omega, fun l l1 l2 => by
      have := a2 (l - (i + 1)) (by omega)
      rwa [show i + 1 + (l - (i + 1)) = l by omega] at this⟩
  have rich : ∀ {i D}, i + 1 + D < N → DoorBothRun k i (i + 1 + D) → C D (∑ n ∈ Finset.range D, doorBothOne (k (i + 1 + n))) := fun {i D} a1 hR => by
    have h := X.order.rich i _ (by omega) hR
    unfold doorBothCount at h
    rwa [Nat.add_sub_cancel_left] at h
  have up : ∀ {i j v}, i ≤ j → v ∈ T j → v ∈ T i := fun hij hv => by
    obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv
    exact (hT _ _).2 ⟨l, by omega, b2, b3⟩
  have away : ∀ {i j v}, i < j → i ≤ N → v ∈ S i → v ∉ T j := fun hij hi hv hv' => by
    obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv'
    exact Finset.disjoint_left.1 (F.apart _ hi l b2 (by omega)) hv b3
  -- a piece `E` with the parts `i, …, i + D`, and then on from its node `z`
  have glue : ∀ {i D : ℕ} {z a : V} {r₁ r₂ : ℝ} {C E : Finset V}, i + D < N → (∀ c ∈ C, c ∉ T i ∧ ∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → (∀ v, v ∈ E ↔ v ∈ C ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = z) → (z ∈ S (i + D) ∨ z ∈ T (i + D + 1)) →
      (∀ x y, (x = p (i + D) ∨ x = q (i + D)) → (y = p (i + D + 1) ∨ y = q (i + D + 1)) → G.Adj x y → x = z ∨ y = z) → OneSidedMixBlock G lo hi o E a z r₁ → OneSidedMixBlock G lo hi o (insert z (T (i + D + 1))) z (p N) r₂ →
      OneSidedMixBlock G lo hi o (C ∪ T i) a (p N) (r₁ + r₂) := by
    intro i D z a r₁ r₂ C E a1 hC hE hz onl hR hA
    have zT : z ∈ T i := hz.elim (fun u => (hT _ _).2 ⟨_, by omega, by omega, u⟩) (up (by omega))
    have := hR.series hA (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
    · rwa [show E ∪ insert z (T (i + D + 1)) = C ∪ T i by
        ext v
        rw [Finset.mem_union, hE, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ((u | ⟨n, hn, u⟩ | rfl) | rfl | u)
          exacts [Or.inl u, Or.inr ((hT _ _).2 ⟨i + n, by omega, by omega, u⟩), Or.inr zT, Or.inr zT, Or.inr (up (by omega) u)]
        · rintro (u | u)
          · exact Or.inl (Or.inl u)
          · obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 u
            by_cases hl : l ≤ i + D
            · exact Or.inl (Or.inr (Or.inl ⟨l - i, by omega, by rwa [show i + (l - i) = l by omega]⟩))
            · exact Or.inr (Or.inr ((hT _ _).2 ⟨l, by omega, b2, b3⟩))] at this
    · rcases Finset.mem_insert.1 hvT with u | hvT
      · exact u
      · rcases (hE v).1 hv with u | ⟨n, hn, u⟩ | u
        exacts [absurd (up (by omega) hvT) (hC v u).1, absurd hvT (away (by omega) (by omega) u), u]
    · rcases Finset.mem_insert.1 hy with u | hy
      · exact Or.inr u
      · rcases (hE x).1 hx with u | ⟨n, hn, u⟩ | u
        · exact absurd hy (away (by omega) (by omega) (port (by omega) ((hC x u).2 y (up (by omega) hy) hxy)))
        · obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hy
          obtain ⟨e, e1, e2⟩ := F.only (i + n) l (by omega) b2 x u y b3 hxy
          obtain rfl : n = D := by omega
          obtain rfl : l = i + n + 1 := by omega
          exact onl x y e1 e2 hxy
        · exact Or.inl u
  have piece : ∀ (C : Finset V) i D z, ∃ E : Finset V, ∀ v, v ∈ E ↔ v ∈ C ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = z := fun C i D z =>
    ⟨C ∪ ((Finset.range (D + 1)).biUnion (fun n => S (i + n)) ∪ {z}), fun v => by
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
      simp only [Finset.mem_range, Nat.lt_succ_iff]⟩
  -- from a node with links to the next part to the end
  let Ct : ℕ → Prop := fun i => ∀ c, (c = p i ∨ c = q i) → (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) → ((∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y) ∨ k i = .one ∨ (k i = .into ∧ i = 0)) →
      OneSidedMixBlock G lo hi o (insert c (T (i + 1))) c (p N) (6 / 100000 * o)
  -- the same from the door of a cut
  have exit : ∀ i < N, Ct i → (k i = .out ∨ k i = .one) → ∃ c c', GrowthPair p q i c c' ∧ (∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → x = c) ∧ OneSidedMixBlock G lo hi o (insert c (T (i + 1))) c (p N) (6 / 100000 * o) := by
    intro i hi hC hk
    obtain ⟨c, c', hcc, hy, no, out⟩ := oneSidedMix_door (F.cut i hi) hk
    exact ⟨c, c', hcc, fun x y hx hy hxy => (miss_port hcc hx).resolve_right fun e => no y hy (e ▸ hxy), hC c hcc.left hy (hk.imp (fun e => out e) fun e => Or.inl e)⟩
  -- a run that ends before a node, from a node `c` with links to both ports or to one
  have ahead : ∀ {i D c h}, 0 < i → i + D < N → (∀ n < D, ThreeOpen (k (i + n))) → OneSidedMixHub G p q (i + D) h → c ∉ T i → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
      ((∀ y, (y = p i ∨ y = q i) → G.Adj c y) ∨ ∃ d d', GrowthPair p q i d d' ∧ G.Adj c d ∧ ¬ G.Adj c d') → (∀ y, (y = p i ∨ y = q i) → G.Adj c y → o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) →
      ∀ E : Finset V, (∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = h) → OneSidedMixBlock G lo hi o E c h (6 / 100000 * o) := by
    intro i D c h i0 a1 a2 a3 h0 h2 c1 lim E hE
    have hhS : h ∈ S (i + D + 1) := port a1 a3.1
    have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hhS⟩
    refine doorAny_run (S := fun n => S (i + n)) (p := fun n => p (i + n)) (q := fun n => q (i + n)) (k := fun n => k (i + n)) o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
      (fun n hn => oneSidedMix_cut_congr (F.cut (i + n) (by omega)) rfl rfl rfl rfl) a2 (fun n hn x y hx hy hxy => bnd (i := i + n) (by omega) hx hy hxy) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
      (fun a b hab hb x hx y hy hxy => ?_) (fun e => h0 (by rw [e]; exact up (by omega) hhT)) (fun u => ?_) (fun n hn u => h0 ((hT _ _).2 ⟨i + n, by omega, by omega, u⟩)) (fun n hn u => away (by omega) (by omega) u hhT) c1 (fun n hn y hy hcy => ?_)
      a3.2.1 (fun n hn x hx hxh => ?_) hE
    · obtain ⟨e, e1, e2⟩ := F.only _ _ (by omega) (by omega) x hx y hy hxy
      exact ⟨by omega, e1, e2⟩
    · exact away (by omega) (by omega) (port (by omega) (h2 h (up (by omega) hhT) u)) hhT
    · have hy' := h2 y ((hT _ _).2 ⟨i + n, by omega, by omega, hy⟩) hcy
      refine ⟨?_, hy', lim y hy' hcy⟩
      by_contra hne
      exact Finset.disjoint_left.1 (F.apart i (by omega) (i + n) (by omega) (by omega)) (port (by omega) hy') hy
    · obtain ⟨e, e1, e2⟩ := F.only (i + n) (i + D + 1) (by omega) a1 x hx h hhS hxh
      obtain rfl : n = D := by omega
      exact ⟨rfl, e1, bnd a1 e1 e2 hxh⟩
  -- a run that ends before a node, from any port `b` of its first part
  have alone : ∀ {i D b h}, 0 < i → i + D < N → (∀ n < D, ThreeOpen (k (i + n))) → OneSidedMixHub G p q (i + D) h → (b = p i ∨ b = q i) →
      ∀ E : Finset V, (∀ v, v ∈ E ↔ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = h) → OneSidedMixBlock G lo hi o E b h 0 := by
    intro i D b h i0 a1 a2 a3 hb E hE
    have hhS : h ∈ S (i + D + 1) := port a1 a3.1
    have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hhS⟩
    refine doorAlone_door_run (S := fun n => S (i + n)) (p := fun n => p (i + n)) (q := fun n => q (i + n)) (k := fun n => k (i + n)) hb o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
      (fun n hn => oneSidedMix_cut_congr (F.cut (i + n) (by omega)) rfl rfl rfl rfl) a2 (fun n hn x y hx hy hxy => bnd (i := i + n) (by omega) hx hy hxy) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
      (fun a b hab hb x hx y hy hxy => ?_) (fun n hn u => away (by omega) (by omega) u hhT) a3.2.1 (fun n hn x hx hxh => ?_) hE
    · obtain ⟨e, e1, e2⟩ := F.only _ _ (by omega) (by omega) x hx y hy hxy
      exact ⟨by omega, e1, e2⟩
    · obtain ⟨e, e1, e2⟩ := F.only (i + n) (i + D + 1) (by omega) a1 x hx h hhS hxh
      obtain rfl : n = D := by omega
      exact ⟨rfl, e1, bnd a1 e1 e2 hxh⟩
  -- a run from a node `c` that ends at a door: the same, read from any port `d` of its last part
  have astern : ∀ {i D c d}, 0 < i → i + D < N → (∀ n < D, ThreeOpen (k (i + n))) → (d = p (i + D) ∨ d = q (i + D)) → c ∉ T i →
      (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → (∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) →
      ∀ E : Finset V, (∀ v, v ∈ E ↔ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = c) → OneSidedMixBlock G lo hi o E c d 0 := by
    intro i D c d i0 a1 a2 hd h0 h2 lim E hE
    have eq0 : i + (D - D) = i := by omega
    refine (doorAlone_door_run (D := D) (S := fun n => S (i + (D - n))) (p := fun n => p (i + (D - n))) (q := fun n => q (i + (D - n))) (k := fun n => (k (i + (D - 1 - n))).rev) hd o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
      (fun n hn => ?_) (fun n hn => threeOpen_rev (a2 _ (by omega))) (fun n hn x y hx hy hxy => ?_) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
      (fun a b hab hb x hx y hy hxy => ?_) (fun n hn u => h0 ((hT _ _).2 ⟨i + (D - n), by omega, by omega, u⟩)) (fun x hx => ?_) (fun n hn x hx hxc => ?_) (h := c) (E := E) fun v => ?_).flip
    · have e : i + (D - n) = i + (D - 1 - n) + 1 := by omega
      have e' : i + (D - (n + 1)) = i + (D - 1 - n) := by omega
      exact doorAny_cut_rev (F.cut (i + (D - 1 - n)) (by omega)) (congrArg p e) (congrArg q e) (congrArg p e') (congrArg q e')
    · have e : i + (D - n) = i + (D - 1 - n) + 1 := by omega
      have e' : i + (D - (n + 1)) = i + (D - 1 - n) := by omega
      simp only [e, e'] at hx hy
      rw [Sym2.eq_swap]; exact bnd (by omega) hy hx hxy.symm
    · obtain ⟨e, e1, e2⟩ := F.only (i + (D - b)) (i + (D - a)) (by omega) (by omega) y hy x hx hxy.symm
      exact ⟨by omega, e2, e1⟩
    · simp only [eq0] at hx
      exact (lim x hx).1.symm
    · have hx' := h2 x ((hT _ _).2 ⟨i + (D - n), by omega, by omega, hx⟩) hxc.symm
      have e : n = D := by
        by_contra hne
        exact Finset.disjoint_left.1 (F.apart i (by omega) (i + (D - n)) (by omega) (by omega)) (port (by omega) hx') hx
      simp only [eq0]
      rw [Sym2.eq_swap]
      exact ⟨e, hx', (lim x hx').2⟩
    · rw [hE]
      exact or_congr_left ⟨fun ⟨n, hn, u⟩ => ⟨D - n, by omega, by rwa [show D - (D - n) = n by omega]⟩, fun ⟨n, hn, u⟩ => ⟨D - n, by omega, u⟩⟩
  -- a run from a door to a door `d`, and the single link from `d` to the node `h`
  have behind : ∀ {i D b d h}, 0 < D → i + D < N → 0 < i → (∀ n < D, ThreeOpen (k (i + n))) → C D (∑ n ∈ Finset.range D, doorBothOne (k (i + n))) → (b = p i ∨ b = q i) → (d = p (i + D) ∨ d = q (i + D)) → (h = p (i + D + 1) ∨ h = q (i + D + 1)) → G.Adj d h →
      (∀ x y, (x = p (i + D) ∨ x = q (i + D)) → (y = p (i + D + 1) ∨ y = q (i + D + 1)) → G.Adj x y → x = d ∧ y = h) → ∀ E : Finset V, (∀ v, v ∈ E ↔ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = h) → OneSidedMixBlock G lo hi o E b h (6 / 100000 * o) := by
    intro i D b d h a0 a1 i0 a2 si hb hd hh hdh onl E hE
    have hhS : h ∈ S (i + D + 1) := port a1 hh
    have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hhS⟩
    refine doorBoth_link_run fits (S := fun n => S (i + n)) (p := fun n => p (i + n)) (q := fun n => q (i + n)) (k := fun n => k (i + n)) a0 hb hd o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
      (fun n hn => oneSidedMix_cut_congr (F.cut (i + n) (by omega)) rfl rfl rfl rfl) a2 si (fun n hn x y hx hy hxy => bnd (i := i + n) (by omega) hx hy hxy) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
      (fun a b hab hb x hx y hy hxy => ?_) (fun n hn u => away (by omega) (by omega) u hhT) hdh (fun n hn x hx hxh => ?_) (bnd a1 hd hh hdh) hE
    · obtain ⟨e, e1, e2⟩ := F.only _ _ (by omega) (by omega) x hx y hy hxy
      exact ⟨by omega, e1, e2⟩
    · obtain ⟨e, e1, e2⟩ := F.only (i + n) (i + D + 1) (by omega) a1 x hx h hhS hxh
      obtain rfl : n = D := by omega
      exact ⟨rfl, (onl x h e1 e2 hxh).1⟩
  -- the same from the other end: the single link from the node `c` to `h`, and a run to a door `d`
  have front : ∀ {i D c d h}, 0 < D → i + D < N → 0 < i → (∀ n < D, ThreeOpen (k (i + n))) → C D (∑ n ∈ Finset.range D, doorBothOne (k (i + n))) → (d = p (i + D) ∨ d = q (i + D)) → (h = p i ∨ h = q i) → c ∉ T i → G.Adj c h → (∀ y ∈ T i, G.Adj c y → y = h) →
      (o ≤ lo s(c, h) ∧ hi s(c, h) ≤ 2 * fullCutsBand * o) → ∀ E : Finset V, (∀ v, v ∈ E ↔ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = c) → OneSidedMixBlock G lo hi o E c d (6 / 100000 * o) := by
    intro i D c d h a0 a1 i0 a2 si hd hh h0 hch h2 lim E hE
    have eq0 : i + (D - D) = i := by omega
    refine (doorBoth_link_run fits (D := D) (S := fun n => S (i + (D - n))) (p := fun n => p (i + (D - n))) (q := fun n => q (i + (D - n))) (k := fun n => (k (i + (D - 1 - n))).rev) (d := h) a0 hd (by simp only [eq0]; exact hh) o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
      (fun n hn => ?_) (fun n hn => threeOpen_rev (a2 _ (by omega))) ?_ (fun n hn x y hx hy hxy => ?_) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
      (fun a b hab hb x hx y hy hxy => ?_) (fun n hn u => h0 ((hT _ _).2 ⟨i + (D - n), by omega, by omega, u⟩)) hch.symm (fun n hn x hx hxc => ?_) (by rw [Sym2.eq_swap]; exact lim) (h := c) (E := E) fun v => ?_).flip
    · have e : i + (D - n) = i + (D - 1 - n) + 1 := by omega
      have e' : i + (D - (n + 1)) = i + (D - 1 - n) := by omega
      exact doorAny_cut_rev (F.cut (i + (D - 1 - n)) (by omega)) (congrArg p e) (congrArg q e) (congrArg p e') (congrArg q e')
    · have : ∑ n ∈ Finset.range D, doorBothOne (k (i + (D - 1 - n))).rev = ∑ n ∈ Finset.range D, doorBothOne (k (i + n)) := by
        rw [← Finset.sum_range_reflect (fun n => doorBothOne (k (i + n))) D]
        exact Finset.sum_congr rfl fun n _ => by cases k (i + (D - 1 - n)) <;> rfl
      rw [this]; exact si
    · have e : i + (D - n) = i + (D - 1 - n) + 1 := by omega
      have e' : i + (D - (n + 1)) = i + (D - 1 - n) := by omega
      simp only [e, e'] at hx hy
      rw [Sym2.eq_swap]; exact bnd (by omega) hy hx hxy.symm
    · obtain ⟨e, e1, e2⟩ := F.only (i + (D - b)) (i + (D - a)) (by omega) (by omega) y hy x hx hxy.symm
      exact ⟨by omega, e2, e1⟩
    · have hx' := h2 x ((hT _ _).2 ⟨i + (D - n), by omega, by omega, hx⟩) hxc.symm
      refine ⟨?_, hx'⟩
      by_contra hne
      exact Finset.disjoint_left.1 (F.apart i (by omega) (i + (D - n)) (by omega) (by omega)) (port (by omega) (hx' ▸ hh)) hx
    · rw [hE]
      exact or_congr_left ⟨fun ⟨n, hn, u⟩ => ⟨D - n, by omega, by rwa [show D - (D - n) = n by omega]⟩, fun ⟨n, hn, u⟩ => ⟨D - n, by omega, u⟩⟩
  have cont : ∀ i < N, (∀ l, i < l → l ≤ N → A l ∧ B l ∧ (l < N → Ct l)) → Ct i := by
    intro i hi H c hc ⟨h, hh, hch⟩ nx
    obtain ⟨hA, hB, -⟩ := H (i + 1) (by omega) hi
    have cS := port hi.le hc
    have cT := disj hi cS
    by_cases all : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y
    · exact hB c cT (fun y hy => ⟨all y hy, bnd hi hc hy (all y hy)⟩) fun y hy hcy => (edge cS hy hcy).2
    have nx := nx.resolve_left all
    have hk : k i = .one ∨ k i = .into := nx.imp id And.left
    obtain ⟨h', hhh⟩ := oneSided_other hh
    have no : ¬ G.Adj c h' := fun u => all fun z hz => by
      rcases miss_port hhh hz with rfl | rfl <;> assumption
    have single : ∀ y ∈ T (i + 1), G.Adj c y → y = h := fun y hy hcy => (miss_port hhh (edge cS hy hcy).2).resolve_right fun e => no (e ▸ hcy)
    by_cases hJ : J (i + 1) ∧ c₀ i = true
    swap
    · refine ((hA (fun u => ⟨by simpa using hk, ?_⟩) h hh).hang cT hch single o0 (bnd hi hc hh hch).1 (bnd hi hc hh hch).2).mono (by linarith)
      rw [Nat.add_sub_cancel]
      exact Bool.eq_false_iff.2 fun v => hJ ⟨u, v⟩
    -- the link in front of a run that ends at a door
    obtain ⟨⟨D, a0, a1, a2, a3⟩, -⟩ := hJ
    have si := rich a1 (both hk a0 a2 a3)
    obtain ⟨d, d', hdd, out, K⟩ := exit (i + 1 + D) a1 ((H (i + 1 + D) (by omega) a1.le).2.2 a1) a3
    have dS := port a1.le hdd.left
    obtain ⟨E, hE⟩ := piece {c} (i + 1) D d
    have := glue (C := {c}) a1 (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact ⟨cT, fun y hy hcy => (edge cS hy hcy).2⟩) hE (Or.inl dS) (fun x y hx hy hxy => Or.inl (out x y hx hy hxy))
      (front a0 a1 (Nat.succ_pos i) a2 si hdd.left hh cT hch single (bnd hi hc hh hch) E fun v => by
        rw [hE, Finset.mem_singleton]
        exact ⟨fun u => by
          rcases u with u | u | rfl
          exacts [Or.inr u, Or.inl u, Or.inl ⟨D, le_rfl, dS⟩], fun u => u.elim (fun u => Or.inr (Or.inl u)) Or.inl⟩) K
    rw [← Finset.insert_eq] at this
    exact this.mono (by linarith)
  have main : ∀ d i, N ≤ i + d → i ≤ N → 0 < i → A i ∧ B i ∧ (i < N → Ct i) := by
    intro d
    induction d with
    | zero =>
      intro i hd hle _
      obtain rfl : i = N := by omega
      have e := F.last
      have one : ∀ {b}, (b = p i ∨ b = q i) → b = p i := fun h => h.elim id fun h => h.trans e.symm
      have PN : OneSidedMixBlock G lo hi o (T i) (p i) (p i) 0 := by
        have := (P i le_rfl).block le_rfl o0.le
        rw [← e] at this
        rwa [last]
      exact ⟨fun _ b hb => one hb ▸ PN, fun c hc h1 h2 => (PN.hang hc (h1 _ (Or.inl rfl)).1 (fun y hy h => one (h2 y hy h)) o0 (h1 _ (Or.inl rfl)).2.1 (h1 _ (Or.inl rfl)).2.2).mono (by linarith), fun u => absurd u (Nat.lt_irrefl _)⟩
    | succ d ih =>
      intro i hd hle i0
      rcases Nat.lt_or_ge i N with hiN | hiN
      swap
      · exact ih i (by omega) hle i0
      have H : ∀ l, i < l → l ≤ N → A l ∧ B l ∧ (l < N → Ct l) := fun l h1 h2 => ih l (by omega) h2 (by omega)
      have C := cont i hiN H
      rw [← and_assoc]
      refine ⟨?_, fun _ => C⟩
      have none' : ∀ c ∈ (∅ : Finset V), c ∉ T i ∧ ∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i := fun c hc => absurd hc (Finset.notMem_empty c)
      have single : ∀ {c}, c ∉ T i → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → ∀ c' ∈ ({c} : Finset V), c' ∉ T i ∧ ∀ y ∈ T i, G.Adj c' y → y = p i ∨ y = q i := fun h0 h2 c' hc' => by
        rw [Finset.mem_singleton.1 hc']; exact ⟨h0, h2⟩
      -- on from the node behind a run
      have onward : ∀ {D h}, i + D < N → OneSidedMixHub G p q (i + D) h → (i + D + 1 < N → k (i + D) = .into) → h ∈ T (i + D + 1) ∧ OneSidedMixBlock G lo hi o (insert h (T (i + D + 1))) h (p N) 0 := fun {D h} a1 a3 a4 => by
        have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, port a1 a3.1⟩
        rw [Finset.insert_eq_self.2 hhT]
        refine ⟨hhT, (ih (i + D + 1) (by omega) a1 (by omega)).1 (fun u => ?_) h a3.1⟩
        obtain ⟨D', b0, b1, b2, b3⟩ := u
        have v := a4 (by omega)
        have hR := both (Or.inr v) b0 b2 b3
        refine ⟨Or.inr v, Bool.eq_false_iff.2 fun e => ?_⟩
        have := order _ _ (by omega) hR
        rw [Nat.add_sub_cancel] at e
        rw [e, ite_eq_left rfl, v] at this
        rcases this with u | u
        · cases u
        · omega
      have kinds : (k i = .out ∨ k i = .one) ∨ (ThreeOpen (k i) ∨ k i = .into) := by
        unfold ThreeOpen; cases k i <;> simp
      rcases kinds with hk | hk
      · -- the part has a door
        obtain ⟨c, c', hcc, out, K⟩ := exit i hiN C hk
        have cS := port hiN.le hcc.left
        refine ⟨fun _ b hb => ?_, fun c₀ h0 h1 h2 => ?_⟩
        · have R : OneSidedMixBlock G lo hi o (S i) b c 0 := by
            rcases miss_port hcc hb with rfl | rfl
            exacts [((P' i hiN.le hcc).block le_rfl o0.le).close hspan o0, (P' i hiN.le (miss_swap hcc)).block le_rfl o0.le]
          have := glue (D := 0) (C := ∅) hiN none' (fun v => ?_) (Or.inl cS) (fun x y hx hy hxy => Or.inl (out x y hx hy hxy)) R K
          · rw [Finset.empty_union] at this
            exact this.mono (by linarith)
          · exact ⟨fun u => Or.inr (Or.inl ⟨0, le_rfl, u⟩), fun u => by
              rcases u with u | ⟨n, hn, u⟩ | rfl
              · exact absurd u (Finset.notMem_empty v)
              · obtain rfl : n = 0 := by omega
                exact u
              · exact cS⟩
        · have ne : c ≠ c' := by
            rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [X.two i i0 hiN, (X.two i i0 hiN).symm]
          have hsub : S i ⊆ T i := by rw [split i hiN]; exact Finset.subset_union_left
          have R := (P' i hiN.le hcc).fan (c := c₀) le_rfl (fun h => h0 (hsub h)) ne (h1 _ hcc.left).1 (h1 _ hcc.right).1 (fun y hy h => miss_port hcc (h2 y (hsub hy) h)) o0 fun y hy => (h1 y (by
            rcases hy with rfl | rfl
            exacts [hcc.left, hcc.right])).2
          refine (glue (D := 0) (C := {c₀}) hiN (single h0 h2) (fun v => ?_) (Or.inl cS) (fun x y hx hy hxy => Or.inl (out x y hx hy hxy)) R K).mono (by linarith)
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact or_congr_right ⟨fun u => Or.inl ⟨0, le_rfl, u⟩, fun u => by
            rcases u with ⟨n, hn, u⟩ | rfl
            · obtain rfl : n = 0 := by omega
              exact u
            · exact cS⟩
      · refine ⟨fun hn b hb => ?_, fun c h0 h1 h2 => ?_⟩
        · -- a run from the port `b` to a node
          rcases stop (N - (i + 1)) i (by omega) hk with ⟨D, h, a1, a2, a3, a4⟩ | hJ
          swap
          · -- a run to a door, and the single link behind it
            obtain ⟨kc, kf⟩ := hn hJ
            obtain ⟨D, a0, a1, a2, a3⟩ := hJ
            obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            rw [Nat.add_sub_cancel] at kc kf
            have hR := both kc a0 a2 a3
            have si := rich a1 hR
            have od := order _ _ (by omega) hR
            rw [kf, ite_eq_right (by decide)] at od
            obtain ⟨d, h, hd, hh, hdh, onl⟩ : ∃ d h, (d = p (j + 1 + D) ∨ d = q (j + 1 + D)) ∧ (h = p (j + 1 + D + 1) ∨ h = q (j + 1 + D + 1)) ∧ G.Adj d h ∧ ∀ x y, (x = p (j + 1 + D) ∨ x = q (j + 1 + D)) → (y = p (j + 1 + D + 1) ∨ y = q (j + 1 + D + 1)) → G.Adj x y → x = d ∧ y = h := by
              refine doorBoth_single (F.cut _ a1) (a3.symm.imp id fun e => ⟨e, ?_⟩)
              rcases od.1 with u | u
              · rw [e] at u; cases u
              · rw [show j + 1 + D + 1 = N by omega]; exact F.last
            have hhT : h ∈ T (j + 1 + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, port a1 hh⟩
            have K := (H (j + 1 + D + 1) (by omega) a1).1 (fun u => by
              obtain ⟨D', b0, b1, b2, b3⟩ := u
              have ko : k (j + 1 + D) = .one := od.1.resolve_right fun e => by omega
              rw [Nat.add_sub_cancel]
              exact ⟨Or.inl ko, od.2 _ (by omega) (both (Or.inl ko) b0 b2 b3)⟩) h hh
            rw [← Finset.insert_eq_self.2 hhT] at K
            obtain ⟨E, hE⟩ := piece ∅ (j + 1) D h
            have := glue a1 none' hE (Or.inr hhT) (fun x y hx hy hxy => Or.inr (onl x y hx hy hxy).2) (behind a0 a1 i0 a2 si hb hd hh hdh onl E fun v => (hE v).trans (or_iff_right (Finset.notMem_empty v))) K
            rw [Finset.empty_union] at this
            exact this.mono (by linarith)
          obtain ⟨hhT, K⟩ := onward a1 a3 a4
          obtain ⟨E, hE⟩ := piece ∅ i D h
          have := glue a1 none' hE (Or.inr hhT) (fun x y hx hy hxy => Or.inr (a3.2.2 x y hx hy hxy)) (alone i0 a1 a2 a3 hb E fun v => (hE v).trans (or_iff_right (Finset.notMem_empty v))) K
          rwa [Finset.empty_union, add_zero] at this
        · rcases stop (N - (i + 1)) i (by omega) hk with ⟨D, h, a1, a2, a3, a4⟩ | ⟨D, a0, a1, a2, a3⟩
          · -- a run between two nodes
            obtain ⟨hhT, K⟩ := onward a1 a3 a4
            obtain ⟨E, hE⟩ := piece {c} i D h
            have := glue a1 (single h0 h2) hE (Or.inr hhT) (fun x y hx hy hxy => Or.inr (a3.2.2 x y hx hy hxy))
              (ahead i0 a1 a2 a3 h0 h2 (Or.inl fun y hy => (h1 y hy).1) (fun y hy _ => (h1 y hy).2) E fun v => by rw [hE, Finset.mem_singleton]) K
            rwa [add_zero] at this
          · -- a run from the node `c` to a door
            obtain ⟨d, d', hdd, out, K⟩ := exit (i + D) a1 ((H (i + D) (by omega) a1.le).2.2 a1) a3
            have dS := port a1.le hdd.left
            obtain ⟨E, hE⟩ := piece {c} i D d
            refine (glue a1 (single h0 h2) hE (Or.inl dS) (fun x y hx hy hxy => Or.inl (out x y hx hy hxy)) (astern i0 a1 a2 hdd.left h0 h2 h1 E fun v => ?_) K).mono (by linarith)
            rw [hE, Finset.mem_singleton]
            exact ⟨fun u => by
              rcases u with u | u | rfl
              exacts [Or.inr u, Or.inl u, Or.inl ⟨D, le_rfl, dS⟩], fun u => u.elim (fun u => Or.inr (Or.inl u)) Or.inl⟩
  -- the first part has one port only
  have N0 := F.some
  obtain ⟨x, y, hx, hy, hxy⟩ := oneSidedNest_some (F.cut 0 N0)
  have e0 := F.first
  have one : ∀ {x}, (x = p 0 ∨ x = q 0) → x = p 0 := fun h => h.elim id fun h => h.trans e0.symm
  have kinds : (ThreeOpen (k 0) ∨ k 0 = .out) ∨ (k 0 = .one ∨ k 0 = .into) := by
    unfold ThreeOpen; cases k 0 <;> simp
  have K := cont 0 N0 (fun l h1 h2 => main N l (by omega) h2 h1) (p 0) (Or.inl rfl) ⟨y, hy, one hx ▸ hxy⟩ (kinds.imp (fun h => oneSidedMix_first (F.cut 0 N0) e0 h) fun h => h.imp id fun h => ⟨h, rfl⟩)
  have P0 := (P 0 N0.le).block le_rfl o0.le
  rw [← e0] at P0
  have R := P0.series K (fun v hv hvT => (Finset.mem_insert.1 hvT).resolve_right (disj N0 hv)) fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hy with h | h
    exacts [Or.inr h, Or.inl (one (edge hx h hxy).1)]
  rw [show S 0 ∪ insert (p 0) (T (0 + 1)) = growthNodes N S by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, hT, growthNodes, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro (h | rfl | ⟨j, -, h2, h3⟩)
      exacts [⟨0, by omega, h⟩, ⟨0, by omega, P0.mem.1⟩, ⟨j, by omega, h3⟩]
    · rintro ⟨j, h1, h2⟩
      rcases Nat.eq_zero_or_pos j with rfl | h
      exacts [Or.inl h2, Or.inr (Or.inr ⟨j, by omega, by omega, h2⟩)]] at R
  exact (R.mono (by linarith)).good cap

/-- **A row in which every run with a door at both ends has a full cut and a single link of its own is a part**, for any number of parts. -/
theorem doorBoth_good (X : DoorPairsLayout DoorBothOrder G lo hi N S p q H o k H') (hspan : OneSidedMixSpan G lo hi) (P₀ : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) (H i)) : OneSidedMixGood G lo hi (growthNodes N S) (p 0) (p N) H' :=
  doorBoth_good_of (C := fun M f => 0 < f ∧ M ≤ 1000000 + 1000 * f) doorBoth_fits ⟨X.frame, X.high, X.two, ⟨X.order.full, X.order.link⟩⟩ hspan P₀

end Row

/-- **Any condition that is enough for a two-door run is enough for all layers above a row.** -/
theorem doorBoth_sound_of {C : ℕ → ℕ → Prop} (fits : DoorBothFits C) : DoorPairsSound (DoorBothOrderOf C) :=
  ⟨doorBoth_good_of fits, fun _ => ⟨fun _ _ _ h => (by rcases h.1 with h | h <;> cases h), fun _ => true, fun _ _ _ h => (by rcases h.1 with h | h <;> cases h)⟩⟩

/-- **The condition `DoorBothOrder` is enough for all layers above a row.** -/
theorem doorBoth_sound : DoorPairsSound DoorBothOrder :=
  ⟨doorBoth_good, fun _ => ⟨fun _ _ _ h => (by rcases h.1 with h | h <;> cases h), fun _ => true, fun _ _ _ h => (by rcases h.1 with h | h <;> cases h)⟩⟩

/-- `DoorAloneOrder` allows no run with a door at both ends. -/
theorem doorBoth_not_alone {M i j : ℕ} {k : ℕ → MissKind} (h : DoorBothRun k i j) (hj : j ≤ M) : ¬ DoorAloneOrder M k := fun a => by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := a.once i j (by omega) hj h1 h2 h4
  omega

/-- The condition of `EstimatesDoorAlone` implies the one of this file. -/
theorem doorBoth_order {M : ℕ} {k : ℕ → MissKind} (h : DoorAloneOrder M k) : DoorBothOrder M k :=
  ⟨fun _ _ hj r => (doorBoth_not_alone r hj h).elim, fun _ => true, fun _ _ hj r => (doorBoth_not_alone r hj h).elim⟩

/-! ## Trees and levels -/

/-- **Trees of rows, at growth at least `9/5`**, with runs that have a door at both ends as in `DoorBothOrder`: the box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorBoth_tree {o : ℝ} {X : GrowthBox} (h : DoorPairsTree DoorBothOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := doorPairs_tree_of doorBoth_sound h

/-- **Every tree of `EstimatesDoorAlone` is a tree of this file.** -/
theorem doorBoth_tree_alone {o : ℝ} {X : GrowthBox} (h : DoorPairsTree DoorAloneOrder o X) : DoorPairsTree DoorBothOrder o X := h.mono fun _ _ => doorBoth_order

/-- **Levels, any depth, rows of any lengths, any growth `≥ 9/5`.**  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` for all true weights. -/
theorem doorBoth_levels {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : DoorPairsLevels DoorBothOrder o n X) : FullCutsSolved n X := doorPairs_levels_of doorBoth_sound h0 h1 h

/-- **No family of these instances, or of those of `EstimatesOneSidedNest`, proves row E2 at `ϑ = 2`.** -/
theorem doorBoth_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (DoorPairsNested DoorBothOrder I.known ∨ OneSidedNestAll I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 :=
  doorPairs_no_family_of doorBoth_sound h

/-! ## The new rows -/

/-- **Rows without `out` cuts, or without `into` cuts**: then every run with a door at both ends has a single link behind it (in front of it).  If each of these runs has a full cut, and one full cut in 1000 beyond the first million, the row is a pattern of this file. -/
theorem doorBoth_pattern {M : ℕ} {κ : ℕ → MissKind} (h0 : κ 0 = .full) (hM : κ M = .full) (side : (∀ i ≤ M, κ i ≠ .out) ∨ ∀ i ≤ M, κ i ≠ .into)
    (rich : ∀ i j, j ≤ M → DoorBothRun κ i j → 0 < doorBothCount κ i j ∧ j - (i + 1) ≤ 1000000 + 1000 * doorBothCount κ i j) : DoorPairsPattern DoorBothOrder M κ := by
  refine ⟨fun i hi => ?_, rich, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact Or.inl h0
    · rcases Nat.lt_or_ge i M with u | u
      · exact Or.inr (Or.inr (Or.inr ⟨i0, u⟩))
      · obtain rfl : i = M := by omega
        exact Or.inl hM
  · rcases side with s | s
    · refine ⟨fun _ => false, fun i j hj r => ?_⟩
      rw [ite_eq_right Bool.false_ne_true]
      exact ⟨Or.inl (r.2.1.resolve_right (s j hj)), fun _ _ _ => rfl⟩
    · refine ⟨fun _ => true, fun i j hj r => ?_⟩
      rw [ite_eq_left rfl]
      exact Or.inl (r.1.resolve_right (s i (by have := r.2.2.1; omega)))

/-- In a run whose cuts are all full, all cuts count. -/
theorem doorBoth_count_full {κ : ℕ → MissKind} {i j : ℕ} (h : ∀ l, i < l → l < j → κ l = .full) : doorBothCount κ i j = j - (i + 1) := by
  have e : ∀ n ∈ Finset.range (j - (i + 1)), doorBothOne (κ (i + 1 + n)) = 1 := fun n hn => by
    have := Finset.mem_range.1 hn
    rw [h _ (by omega) (by omega)]; rfl
  rw [doorBothCount, Finset.sum_congr rfl e]
  simp

/-- **Rows of full cuts, single links and inner `into` cuts, in any order and at every length**: a pattern of this file.  With a run between two single links, or from an `into` cut to a single link, it is no pattern of `EstimatesDoorAlone`. -/
theorem doorBoth_into {M : ℕ} {κ : ℕ → MissKind} (h0 : κ 0 = .full) (hM : κ M = .full) (hk : ∀ i ≤ M, κ i = .full ∨ κ i = .one ∨ κ i = .into) :
    DoorPairsPattern DoorBothOrder M κ ∧ ∀ i j, j ≤ M → DoorBothRun κ i j → ¬ DoorPairsPattern DoorAloneOrder M κ := by
  refine ⟨doorBoth_pattern h0 hM (Or.inl fun i hi e => ?_) fun i j hj r => ?_, fun i j hj r b => doorBoth_not_alone r hj b.order⟩
  · rcases hk i hi with h | h | h <;> rw [h] at e <;> cases e
  · have u := r.2.2.1
    rw [doorBoth_count_full fun l h1 h2 => ?_]
    · omega
    · rcases hk l (by omega) with h | h | h
      · exact h
      all_goals rcases r.2.2.2 l h1 h2 with e | e | e <;> rw [h] at e <;> cases e

/-- **The mirror image**: rows of full cuts, single links and inner `out` cuts, in any order and at every length. -/
theorem doorBoth_outward {M : ℕ} {κ : ℕ → MissKind} (h0 : κ 0 = .full) (hM : κ M = .full) (hk : ∀ i ≤ M, κ i = .full ∨ κ i = .one ∨ κ i = .out) :
    DoorPairsPattern DoorBothOrder M κ ∧ ∀ i j, j ≤ M → DoorBothRun κ i j → ¬ DoorPairsPattern DoorAloneOrder M κ := by
  refine ⟨doorBoth_pattern h0 hM (Or.inr fun i hi e => ?_) fun i j hj r => ?_, fun i j hj r b => doorBoth_not_alone r hj b.order⟩
  · rcases hk i hi with h | h | h <;> rw [h] at e <;> cases e
  · have u := r.2.2.1
    rw [doorBoth_count_full fun l h1 h2 => ?_]
    · omega
    · rcases hk l (by omega) with h | h | h
      · exact h
      all_goals rcases r.2.2.2 l h1 h2 with e | e | e <;> rw [h] at e <;> cases e

/-- The cuts of a row in which every `m + 2`nd inner cut is a single link, and all others are full. -/
def doorBothRepeat (m M i : ℕ) : MissKind := if i % (m + 2) = 0 ∧ i ≠ 0 ∧ i ≠ M then .one else .full

/-- **Item (a) at every length, any number of times in a row**: `n + 1` runs, each with `m + 1` full cuts and a single link at both ends. -/
theorem doorBoth_repeat (m n : ℕ) : DoorPairsPattern DoorBothOrder ((n + 3) * (m + 2)) (doorBothRepeat m ((n + 3) * (m + 2))) ∧
    (∀ r < n + 1, DoorBothRun (doorBothRepeat m ((n + 3) * (m + 2))) ((r + 1) * (m + 2)) ((r + 2) * (m + 2))) ∧ ¬ DoorPairsPattern DoorAloneOrder ((n + 3) * (m + 2)) (doorBothRepeat m ((n + 3) * (m + 2))) := by
  have run : ∀ r < n + 1, DoorBothRun (doorBothRepeat m ((n + 3) * (m + 2))) ((r + 1) * (m + 2)) ((r + 2) * (m + 2)) := fun r hr => by
    have one : ∀ s, 0 < s → s < n + 3 → doorBothRepeat m ((n + 3) * (m + 2)) (s * (m + 2)) = .one := fun s h1 h2 =>
      ite_eq_left ⟨Nat.mul_mod_left _ _, (Nat.mul_pos h1 (by omega)).ne', (Nat.mul_lt_mul_of_pos_right h2 (by omega)).ne⟩
    refine ⟨Or.inl (one _ (by omega) (by omega)), Or.inl (one _ (by omega) (by omega)), by rw [Nat.succ_mul (r + 1)]; omega, fun l h1 h2 => Or.inl (ite_eq_right fun h => ?_)⟩
    obtain ⟨s, rfl⟩ := Nat.dvd_of_mod_eq_zero h.1
    rw [Nat.mul_comm (m + 2)] at h1 h2
    have := Nat.lt_of_mul_lt_mul_right h1
    have := Nat.lt_of_mul_lt_mul_right h2
    omega
  have key := doorBoth_into (M := (n + 3) * (m + 2)) (κ := doorBothRepeat m ((n + 3) * (m + 2))) (ite_eq_right fun h => h.2.1 rfl) (ite_eq_right fun h => h.2.2 rfl) fun i _ => by
    by_cases h : i % (m + 2) = 0 ∧ i ≠ 0 ∧ i ≠ (n + 3) * (m + 2)
    exacts [Or.inr (Or.inl (ite_eq_left h)), Or.inl (ite_eq_right h)]
  exact ⟨key.1, run, key.2 _ _ (Nat.mul_le_mul_right _ (by omega)) (run 0 (by omega))⟩

/-- **The new rows occur at every depth, for all lengths of the runs**: for every `n`, and every pattern `κ` of this file (`doorBoth_pattern`, `doorBoth_into`, `doorBoth_outward`, `doorBoth_repeat`) in a row of `M` rows of `M` boxes, there is a box of level `n + 2` in which every one of these rows, and the row of the rows, has the cuts `κ`.
It is an instance with `ϑ = 2`, and it is solved. -/
theorem doorBoth_exists {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) {κ : ℕ → MissKind} (h : DoorPairsPattern DoorBothOrder M κ) :
    ∃ Y : Fin M → Fin M → GrowthBox, (∀ j i, DoorPairsLevels DoorBothOrder o n (Y j i)) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ) ∧
      ∀ i ≤ M, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ).G (firstDoor _ false) (firstDoor _ true) i (κ i) :=
  doorPairs_exists_of doorBoth_sound h0 h1 n hM (fun _ => M) (fun _ => hM) (fun _ => κ) (fun _ => h) h

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorBoth
