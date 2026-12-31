module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorLadderCuts

@[expose] public section

/-!
# Online exploration, variant `estimates`: long ladders of single links with inner cuts of any kind, as parts at growth `9/5`, at `ϑ = 2`

Hub task #7720 (continues #7707, `EstimatesDoorLadderCuts`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.

`EstimatesDoorLadderCuts` finds a price for long ladders of single links whose inner cuts are pairs, `into`, `out` or single.  It leaves open the ladders with an inner cut that is full or has three links.
**Here they are done: a ladder of single links has a price whatever the kinds of its cuts are**, any number of full cuts and of cuts with three links among them, in any order.

`o` is the lower end of the cuts of a row, `M` the number of its boxes, `N = M + 1` that of its cuts, `β = 1 + 10^-10`.  A *ladder* is a row whose boxes are single links; the link of part `i` is its *rung*.
`full`: all four links.  `three`: one link is missing.  `pair`: two links without a common port.  `into`: both ports of the part before it are linked to the same port behind it.  `out`: the same from the other end.  `one`: a single link.

## Results

1. **Every ladder has a price** (`doorLadderFull_part`): `N ≥ 3` cuts of any kinds, links of the cuts in `[o, 2 o + g]` with `200 N g ≤ o`, rungs `≤ 139/125 o`.  The robot goes out and back for twice the price; no walk from end to end and no closed tour costs less than the price; two closed tours save at most `9/5 o`.
2. **At growth `9/5` this holds for every ladder with `M ≥ 2` links in a tree** (`doorLadderFull_tree_links`): for every length if the factors of the cuts are `1` (intervals `[o, 2 o]`, so `g = 0`), and up to `M = 10^7` with any factors in `[1, β]`.
3. **Rows over such ladders have a price again**, at any depth and length (`DoorLadderFullTree.box`, `doorLadderFull_tree_row`), if the savings fit as in `EstimatesDoorClosed` and neighbours save at most `2 o` together.  All trees of `EstimatesDoorLadderCuts` are included.
4. **Runs at the root over such trees** (`doorLadderFull_tree`): ratio at most `2 - 1/(1.5 · 10^11)`.
5. **They occur** (`doorLadderFull_exists`): ladders of any length `m ≥ 2`, any number of levels below the root, whose inner cuts are any word of full cuts, cuts with three links, pairs and `into` cuts, or the same with `out` for `into`.  So all inner cuts may be full, or all may have three links.
6. **No family of the instances of 4. proves row E2 at `ϑ = 2`** (`doorLadderFull_no_family`).

## Why it works

*Offline, from end to end.*  At a full cut, or one with three links, a walk may pass three links in a row and leave out the rungs on both sides (a *zigzag*).  So "all rungs and the least links" is no lower bound.  The true one is less by a gain at every cut (`doorLadderFullGain`): both rungs and the least link, less the least three links in a row (`doorLadderFullZig`).  The gain is at most `28/125 o`, and it is not `0` only if three links are near `o` and both rungs too.
*Closed tours* pay for each cut either the least links at both ports, or the least link twice and the rung.  Two closed tours may leave out one cut or fall apart at one part.  This saves at most twice the least link of that cut (`closed`); the older file counts `4 o + 2 g`.
*The robot* always visits the other port of a part before it goes on, unless all links of the cut are at the port where it is; at the last cut it goes on at once if its link is at most the rung and `o`.  So it knows all links of the cut when it decides, and it needs no rooms as in the older file.
If three links in a row are so light that a zigzag could pay, it goes out and home over the node in the middle of them.  This costs the rung and two links, and that is at most twice the zigzag less twice the next rung.  Otherwise it goes out and home over the least link, or, if both least links are at most about the rung, out over one and home over the other.
*The savings.*  At every cut the robot pays at most `778/125 o + 2 g`, that is two rungs and two links, and also at most two closed tours less a saving: `2 o` at the first cut, `13/20 o` at each of the last two, `-2 g` at the others.  Offline can leave out only one cut, and there the first bound counts.  So `(6.224 - 2 - 0.65)/2 < 9/5`, and a cut in the middle need not save anything (`settle`).

All statements below are proved.  Before the proof was written the strategy was compared with the exact optima (walk, closed tour, two closed tours) by a small program on 297337 random ladders with `3` to `5` cuts of all kinds, with `g = 0`; no bound failed.  This was a computation; no proof uses it.

## Status

"Sound" is `DoorPairsSound Ord`.  "Frame" is `MissFrame` with one lower end `o`.  "Row" is `DoorLadderFullRow G B N p q`, "run" is `ClosedRun` with parts `S i = {p i, q i}`.  "Weights" is `DoorLadderFullLim G N p q o g w`: links of the cuts in `[o, 2 o + g]`, rungs in `[0, 139/125 o]`.  "Small" is `0 < o`, `0 ≤ g ≤ o/8`.  "Near" is `e i + e (i + 1) ≤ 2 o` for all `i < N`.
"Behind" is the strategy `DoorLadderFullGo` at both ports of part `i + 1` for all weights seen.  Names without a prefix are in the namespace `DoorLadderFullRow`.

| Source | Lean | Status |
|---|---|---|
| (none) numbers | `doorLadderFull_cost_mono`, `doorLadderFull_save_le`, `doorLadderFull_four` | PROVED (hypotheses: `s ≤ s'`; `0 < o`, `0 ≤ g`, `0 < i`; none) |
| (none) three links in a row | `doorLadderFull_zig_le`, `doorLadderFull_zig_eq`, `doorLadderFull_port_le`, `doorLadderFull_zig_ge` | PROVED (hypotheses: the names of the ports; for the last also bounds `P`, `Q` for the links at the ports) |
| (none) one cut more | `doorLadderFull_cost`, `doorLadderFull_cost_plain` | PROVED (hypotheses: `i < N`, the ports, bounds `P`, `Q` for the links at the ports, the rung `r`, and linear inequalities for what is paid; for the second `r` and the next rung `≤ P + Q`) |
| (none) ports, links and rungs of a row; a round trip and a trip to the other port from the strategy | `inner`, `port`, `own`, `cross`, `size`, `round`, `across` | PROVED (hypotheses: row, the ports, `i ≤ N` or `i < N`; for `size` also `0 < o` and weights; for the last two the strategy at part `i` for all weights seen; for the last `0 < o`, `0 ≤ g`) |
| (none) one step of the strategy | `step`, `step_over`, `step_here`, `step_there`, `step_last`, `step_both` | PROVED (hypotheses: row, `i < N`, behind; for the first two the walks with their costs; for the others small and where the links of the cut are: at the port of the robot only, at the other port only, at both ports of the last cut, at both ports of an earlier cut) |
| (none) **the strategy and the round trip through the whole ladder** | `strategy`, `trip` | PROVED (hypotheses: row, small) |
| (none) what is paid in a part and at the first cut; least links; the gain | `doorLadderFull_inside`, `pay_first`, `least`, `gain` | PROVED (hypotheses: run, two different ports; run, row, `N ≥ 1`; for the last two row, `0 < o`, weights, `i < N`) |
| (none) **the zigzag; the bound for walks from end to end** | `zigzag`, `walk` | PROVED (hypotheses: row, run; for the first the numbers of passages `1`, `3`, `1` and two rungs left out; for the second `0 < o`, weights, `N ≥ 1`, every cut passed an odd number of times) |
| (none) **the bound for closed tours** | `closed` | PROVED (hypotheses: row, run, `0 < o`, weights, `N ≥ 1`, every cut passed an even number of times) |
| (none) the savings in all; the robot against tours with one loss | `doorLadderFull_saves`, `settle` | PROVED (hypotheses: `0 < o`, `N ≥ 3`, `200 N g ≤ o`; for the second also row, `0 ≤ g`, weights, losses `0` or `1` with sum at most `1`) |
| (none) ladders as rows | `doorLadderFull_row` | PROVED (hypotheses: frame, parts `{p i, q i}`, a rung in each inner part, all nodes in `B`) |
| (none) **the price of a ladder, cuts of any kind** | `doorLadderFull_half`, `doorLadderFull_part` | PROVED (hypotheses: frame, `N ≥ 3`, parts `{p i, q i}`, each inner part a link with `0 ≤ lo ≤ hi ≤ 2 lo` and `hi ≤ 139/125 o`, `0 ≤ g`, `200 N g ≤ o`, upper ends of the cuts `≤ 2 o + g`) |
| (none) **trees have prices** | `DoorLadderFullTree.pairs`, `DoorLadderFullTree.box` | PROVED (hypotheses: `DoorLadderFullTree Ord o E`) |
| (none) **ladders at growth `9/5` are trees** | `doorLadderFull_tree_links` | PROVED (hypotheses: `0 < o₁ ≤ o`, boxes `DoorPairsTree Ord o₁` with no node beside the two ports, factors in `[1, β]`, `M ≥ 2`, and factors `1` or `M ≤ 10^7`, `DoorPairsPattern Ord`, `9/5 o ≤ o'`) |
| (none) **rows over trees are trees** | `doorLadderFull_tree_row` | PROVED (hypotheses: `M ≥ 1`, `o > 0`, boxes `DoorLadderFullTree Ord o (E j)`, `E j ≤ 10/9 β o`, and `E j ≤ o` for all but at most `7` boxes, near, factors in `[1, β]`, `DoorPairsPattern Ord`, `9/5 o ≤ o'`) |
| (none) **instances with `ϑ = 2`, ratio `≤ 2 - 1/(1.5 · 10^11)`** | `doorLadderFull_root_plan`, `doorLadderFull_tree` | PROVED (hypotheses: sound, `o > 0`, boxes `DoorLadderFullTree Ord o (E j)`, factors in `[1, β]`, `DoorShortPattern`; for the first a copy with the same links and intervals) |
| (none) **such ladders at every depth** | `doorLadderFull_exists` | PROVED (hypotheses: `9/5 ≤ o 0`, `9/5 o n ≤ o (n + 1)`, `m ≥ 2`, end cuts of the ladder full, no inner cut `out` or single, or none `into` or single; `1 ≤ m' n` and patterns `DoorPairsPattern DoorNoFullOrder` for the rows above; `2 ≤ M`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorLadderFull_no_family` | PROVED (hypotheses: sound; every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Order of the cuts inside trees.**  The price (`doorLadderFull_part`) allows every order.  The trees also need `DoorPairsPattern Ord` with a sound `Ord`, as in the older files.  For `DoorNoFullOrder` this excludes some words with both `into` and `out`, or with single cuts, for example a short run of pairs from an `into` cut to an `out` cut behind it.  `doorLadderFull_exists` has only words without `out`, or without `into`, and no single inner cuts.
* **Ladders with factors other than `1` and more than `10^7` links.**  Up to `10^8` links `EstimatesDoorLadderCuts` has those with inner cuts that are pairs, `into`, `out` or single, and `EstimatesDoorLadder` those with pairs only and full end cuts.
* **Rows whose parts are not single links**: this file gives no new price for them.  Long rows that mix `8` single links or more with other boxes, if the savings do not fit; and rows in which a box that saves more than `o` stands beside a box with which it saves more than `2 o`, unless the whole row is a tree of `EstimatesDoorClosed`.
* Growth below `9/5`; rungs above `139/125 o`; links with intervals that do not lie in `[o, 2 β o]` with one `o` for all cuts of a row, or with a ratio of the ends other than `2`; `ϑ ≠ 2`.
* Runs with a door at both ends inside a further level (#7693, #7714); inner `into` and `out` cuts at the root; a root whose first or last cut is not one link; single links shared in a way that `DoorShortPattern` does not have.
* The numbers `13/20`, `139/125`, `778/125`, `200` and the bound `9/5 o` for the savings are not claimed to be best.
* A family of instances that forces the ratio `2`, and row E2 itself.
-/


namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorLadderFull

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
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorGrowth
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorClosed
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorLadder
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorLadderCuts

/-! ## A ladder with cuts of any kind, and its bounds -/

section Ladder

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {N : ℕ} {p q : ℕ → V} {o g : ℝ} {w : Sym2 V → ℝ} {i : ℕ} {c d : V}

/-- **A ladder for the robot**: one node at each end, a link in every inner part, and at least one link in every cut.  Nothing else is asked of the cuts. -/
structure DoorLadderFullRow (G : SimpleGraph V) (B : Finset V) (N : ℕ) (p q : ℕ → V) : Prop where
  first : p 0 = q 0
  last : p N = q N
  rung : ∀ i, 0 < i → i < N → G.Adj (p i) (q i)
  mem : ∀ i ≤ N, p i ∈ B ∧ q i ∈ B
  some : ∀ i < N, ∃ x y, (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y

/-- **The weights**: the links of the cuts weigh between `o` and `2 o + g`, the links of the parts at most `139/125 o`. -/
def DoorLadderFullLim (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (o g : ℝ) (w : Sym2 V → ℝ) : Prop :=
  DoorLadderCutsLim G N p q o g w ∧ ∀ i, 0 < i → i < N → w s(p i, q i) ≤ 139 / 125 * o

/-- Three passages of a cut in a row, `a x`, `x b`, `b y`: a missing link counts `10 o`. -/
noncomputable def doorLadderFullPath (G : SimpleGraph V) (o : ℝ) (a b x y : V) (w : Sym2 V → ℝ) : ℝ := missWeight G (10 * o) w s(a, x) + missWeight G (10 * o) w s(b, x) + missWeight G (10 * o) w s(b, y)

/-- **The least zigzag** over cut `i`: the least weight of three links in a row. -/
noncomputable def doorLadderFullZig (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  min (min (doorLadderFullPath G o (p i) (q i) (p (i + 1)) (q (i + 1)) w) (doorLadderFullPath G o (p i) (q i) (q (i + 1)) (p (i + 1)) w))
    (min (doorLadderFullPath G o (q i) (p i) (p (i + 1)) (q (i + 1)) w) (doorLadderFullPath G o (q i) (p i) (q (i + 1)) (p (i + 1)) w))

/-- **What a walk can gain at cut `i` by a zigzag**: it leaves out the links of the parts on both sides and pays three links instead of the least one. -/
noncomputable def doorLadderFullGain (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  max 0 (doorLadderCutsRung p q i w + doorLadderCutsRung p q (i + 1) w + doorLadderCutsLeast G p q o i w - doorLadderFullZig G p q o i w)

/-- What the robot saves at cut `i` against two closed tours: `2 o` at the first cut, `13/20 o` at the last two. -/
noncomputable def doorLadderFullSave (N : ℕ) (o g : ℝ) (i : ℕ) : ℝ := if i = 0 then 2 * o else if i + 2 < N then -(2 * g) else 13 / 20 * o

/-- **The most the robot pays at cut `i`** and the part before it. -/
noncomputable def doorLadderFullTop (o g : ℝ) (i : ℕ) : ℝ := if i = 0 then 4 * o + 2 * g else 778 / 125 * o + 2 * g

/-- What the robot may pay more against the walk if its way home has to end at the other port of part `i`. -/
noncomputable def doorLadderFullMore (N : ℕ) (o g : ℝ) (i : ℕ) : ℝ := if i + 1 = N then o / 2 + g else o + g

/-- **The least walk from part `i` to the end**: all links of the parts and the least link of every cut, less the gains by zigzags. -/
noncomputable def doorLadderFullLow (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := ∑ j ∈ Finset.Ico i N, (doorLadderCutsRung p q j w + doorLadderCutsLeast G p q o j w - doorLadderFullGain G p q o j w)

/-- Two closed tours from part `i` on, less the savings; at every cut at most `doorLadderFullTop`. -/
noncomputable def doorLadderFullRound (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (o g : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := ∑ j ∈ Finset.Ico i N, min (2 * doorLadderCutsTour G p q o j w - doorLadderFullSave N o g j) (doorLadderFullTop o g j)

/-- **What the robot may pay from part `i` on, out and home.** -/
noncomputable def doorLadderFullCost (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (o g : ℝ) (i : ℕ) (s : ℝ) (w : Sym2 V → ℝ) : ℝ := min (2 * doorLadderFullLow G N p q o i w + s) (doorLadderFullRound G N p q o g i w)

omit [DecidableEq V] in
theorem doorLadderFull_cost_mono {s s' : ℝ} (h : s ≤ s') : doorLadderFullCost G N p q o g i s w ≤ doorLadderFullCost G N p q o g i s' w := min_le_min_right _ (by linarith)

theorem doorLadderFull_save_le (o0 : 0 < o) (g0 : 0 ≤ g) (i0 : 0 < i) : doorLadderFullSave N o g i ≤ 13 / 20 * o := by
  unfold doorLadderFullSave
  rw [ite_eq_right i0.ne']
  split_ifs <;> linarith

theorem doorLadderFull_four (a b c d : ℝ) : min (min a b) (min c d) = a ∨ min (min a b) (min c d) = b ∨ min (min a b) (min c d) = c ∨ min (min a b) (min c d) = d := by
  rcases min_choice (min a b) (min c d) with e | e <;> rw [e]
  · rcases min_choice a b with e | e <;> simp [e]
  · rcases min_choice c d with e | e <;> simp [e]

omit [DecidableEq V] in
theorem doorLadderFull_zig_le {x y : V} (h : GrowthPair p q i c d) (h' : GrowthPair p q (i + 1) x y) : doorLadderFullZig G p q o i w ≤ doorLadderFullPath G o c d x y w := by
  unfold doorLadderFullZig
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)]

omit [DecidableEq V] in
theorem doorLadderFull_zig_eq : ∃ a b x y, GrowthPair p q i a b ∧ GrowthPair p q (i + 1) x y ∧ doorLadderFullZig G p q o i w = doorLadderFullPath G o a b x y w := by
  rcases doorLadderFull_four (doorLadderFullPath G o (p i) (q i) (p (i + 1)) (q (i + 1)) w) (doorLadderFullPath G o (p i) (q i) (q (i + 1)) (p (i + 1)) w) (doorLadderFullPath G o (q i) (p i) (p (i + 1)) (q (i + 1)) w) (doorLadderFullPath G o (q i) (p i) (q (i + 1)) (p (i + 1)) w) with e | e | e | e
  exacts [⟨_, _, _, _, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, e⟩, ⟨_, _, _, _, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, e⟩, ⟨_, _, _, _, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, e⟩, ⟨_, _, _, _, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, e⟩]

omit [DecidableEq V] in
theorem doorLadderFull_port_le {x y : V} (hy : y = p (i + 1) ∨ y = q (i + 1)) : doorLadderCutsPort G p q o i x w ≤ missWeight G (10 * o) w s(x, y) := by
  rcases hy with rfl | rfl
  exacts [min_le_left _ _, min_le_right _ _]

omit [DecidableEq V] in
/-- A zigzag starts twice at one port and once at the other. -/
theorem doorLadderFull_zig_ge (h : GrowthPair p q i c d) {P Q : ℝ} (hP : P ≤ doorLadderCutsPort G p q o i c w) (hQ : Q ≤ doorLadderCutsPort G p q o i d w) : P + 2 * Q ≤ doorLadderFullZig G p q o i w ∨ 2 * P + Q ≤ doorLadderFullZig G p q o i w := by
  obtain ⟨a, b, x, y, h1, h2, e⟩ := doorLadderFull_zig_eq (G := G) (p := p) (q := q) (o := o) (i := i) (w := w)
  have l1 := doorLadderFull_port_le (G := G) (o := o) (w := w) (x := a) h2.left
  have l2 := doorLadderFull_port_le (G := G) (o := o) (w := w) (x := b) h2.left
  have l3 := doorLadderFull_port_le (G := G) (o := o) (w := w) (x := b) h2.right
  rw [e]
  unfold doorLadderFullPath
  rcases miss_pair_eq h1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; linarith
  · right; linarith

omit [DecidableEq V] in
/-- **One cut more**: `x` is what the robot pays for part `i` and cut `i`, `P` and `Q` are at most the least links at its ports. -/
theorem doorLadderFull_cost (hi : i < N) (h : GrowthPair p q i c d) {P Q r x s s' : ℝ} (hP : P ≤ doorLadderCutsPort G p q o i c w) (hQ : Q ≤ doorLadderCutsPort G p q o i d w) (hr : doorLadderCutsRung p q i w = r)
    (a1 : x + s ≤ 2 * (r + P) + s') (a2 : x + s ≤ 2 * (r + Q) + s') (z : x + s + 2 * doorLadderCutsRung p q (i + 1) w ≤ 2 * doorLadderFullZig G p q o i w + s')
    (t1 : x + doorLadderFullSave N o g i ≤ 2 * (P + Q)) (t2 : x + doorLadderFullSave N o g i ≤ 4 * P + 2 * r) (t3 : x + doorLadderFullSave N o g i ≤ 4 * Q + 2 * r) (top : x ≤ doorLadderFullTop o g i) :
    x + doorLadderFullCost G N p q o g (i + 1) s w ≤ doorLadderFullCost G N p q o g i s' w := by
  have e1 : doorLadderFullLow G N p q o i w = doorLadderCutsRung p q i w + doorLadderCutsLeast G p q o i w - doorLadderFullGain G p q o i w + doorLadderFullLow G N p q o (i + 1) w := Finset.sum_eq_sum_Ico_succ_bot hi _
  have e2 : doorLadderFullRound G N p q o g i w = min (2 * doorLadderCutsTour G p q o i w - doorLadderFullSave N o g i) (doorLadderFullTop o g i) + doorLadderFullRound G N p q o g (i + 1) w := Finset.sum_eq_sum_Ico_succ_bot hi _
  have l : P ≤ doorLadderCutsLeast G p q o i w ∨ Q ≤ doorLadderCutsLeast G p q o i w := by
    unfold doorLadderCutsLeast
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases min_choice (doorLadderCutsPort G p q o i (p i) w) (doorLadderCutsPort G p q o i (q i) w) with e | e <;> rw [e]
      exacts [Or.inl hP, Or.inr hQ]
    · rcases min_choice (doorLadderCutsPort G p q o i (p i) w) (doorLadderCutsPort G p q o i (q i) w) with e | e <;> rw [e]
      exacts [Or.inr hQ, Or.inl hP]
  have T : (x + doorLadderFullSave N o g i) / 2 ≤ doorLadderCutsTour G p q o i w := by
    refine le_min ?_ ?_
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    · rcases l with l | l <;> linarith
  have T' : x ≤ min (2 * doorLadderCutsTour G p q o i w - doorLadderFullSave N o g i) (doorLadderFullTop o g i) := le_min (by linarith) top
  have m1 := min_le_left (2 * doorLadderFullLow G N p q o (i + 1) w + s) (doorLadderFullRound G N p q o g (i + 1) w)
  have m2 := min_le_right (2 * doorLadderFullLow G N p q o (i + 1) w + s) (doorLadderFullRound G N p q o g (i + 1) w)
  have low : x + s ≤ 2 * (doorLadderCutsRung p q i w + doorLadderCutsLeast G p q o i w - doorLadderFullGain G p q o i w) + s' := by
    unfold doorLadderFullGain
    rcases max_choice 0 (doorLadderCutsRung p q i w + doorLadderCutsRung p q (i + 1) w + doorLadderCutsLeast G p q o i w - doorLadderFullZig G p q o i w) with e | e <;> rw [e]
    · rcases l with l | l <;> linarith
    · linarith
  unfold doorLadderFullCost
  exact le_min (by linarith) (by linarith)

omit [DecidableEq V] in
/-- The same if the links of the parts are too light for a zigzag. -/
theorem doorLadderFull_cost_plain (hi : i < N) (h : GrowthPair p q i c d) {P Q r x s s' : ℝ} (hP : P ≤ doorLadderCutsPort G p q o i c w) (hQ : Q ≤ doorLadderCutsPort G p q o i d w) (hr : doorLadderCutsRung p q i w = r)
    (big : r + doorLadderCutsRung p q (i + 1) w ≤ P + Q) (a1 : x + s ≤ 2 * (r + P) + s') (a2 : x + s ≤ 2 * (r + Q) + s')
    (t1 : x + doorLadderFullSave N o g i ≤ 2 * (P + Q)) (t2 : x + doorLadderFullSave N o g i ≤ 4 * P + 2 * r) (t3 : x + doorLadderFullSave N o g i ≤ 4 * Q + 2 * r) (top : x ≤ doorLadderFullTop o g i) :
    x + doorLadderFullCost G N p q o g (i + 1) s w ≤ doorLadderFullCost G N p q o g i s' w := by
  refine doorLadderFull_cost hi h hP hQ hr a1 a2 ?_ t1 t2 t3 top
  rcases doorLadderFull_zig_ge h hP hQ with z | z <;> linarith

/-- **The robot at the port `c` of part `i`, with the other port `d`.**  It has seen the weights `ν` at `c`.  Either it goes on at once, and its way home ends at `d` (so the link of the part is not yet paid); or it visits `d` first.
In the second case it can be told there where the way home shall end: at `c`, or at `d`, and then it may cost `doorLadderFullMore` more against the walk. -/
def DoorLadderFullGo (G : SimpleGraph V) (B : Finset V) (N : ℕ) (p q : ℕ → V) (o g : ℝ) (i : ℕ) (c d : V) (ν : Sym2 V → ℝ) : Prop :=
  DoorLadderCutsWay G B (fun w => DoorLadderFullLim G N p q o g w ∧ DoorLadderCutsSame {c} ν w) c (p N) d ∅ (doorLadderCutsRest N p q i) (fun w => doorLadderFullCost G N p q o g i 0 w - doorLadderCutsRung p q i w) ∨
  c ≠ d ∧ ∀ ν' : Sym2 V → ℝ, (∀ e, c ∈ e → ν' e = ν e) →
    DoorLadderCutsWay G B (fun w => DoorLadderFullLim G N p q o g w ∧ DoorLadderCutsSame {c, d} ν' w) d (p N) c {c} (doorLadderCutsRest N p q i) (fun w => doorLadderFullCost G N p q o g i 0 w - doorLadderCutsRung p q i w) ∧
    DoorLadderCutsWay G B (fun w => DoorLadderFullLim G N p q o g w ∧ DoorLadderCutsSame {c, d} ν' w) d (p N) d {c} (doorLadderCutsRest N p q i) (fun w => doorLadderFullCost G N p q o g i (doorLadderFullMore N o g i) w - doorLadderCutsRung p q i w)

namespace DoorLadderFullRow

variable (R : DoorLadderFullRow G B N p q)

include R

omit [DecidableEq V] in
theorem inner (h : GrowthPair p q i c d) (hc : c ≠ d) (hi : i ≤ N) : 0 < i ∧ i < N := by
  have := doorLadderCuts_rung_ne h hc
  refine ⟨Nat.pos_of_ne_zero fun e => this (by rw [e]; exact R.first), lt_of_le_of_ne hi fun e => this (by rw [e]; exact R.last)⟩

omit [DecidableEq V] in
theorem port (hi : i ≤ N) {x : V} (h : x = p i ∨ x = q i) : x ∈ B := by
  rcases h with rfl | rfl
  exacts [(R.mem i hi).1, (R.mem i hi).2]

omit [DecidableEq V] in
theorem own (h : GrowthPair p q i c d) (hc : c ≠ d) (hi : i ≤ N) : BranchLink G B c d := by
  obtain ⟨i0, i1⟩ := R.inner h hc hi
  have := R.rung i i0 i1
  refine ⟨?_, R.port hi h.left, R.port hi h.right⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [this, this.symm]

omit [DecidableEq V] in
theorem cross (hi : i < N) {x y : V} (hx : x = p i ∨ x = q i) (hy : y = p (i + 1) ∨ y = q (i + 1)) (h : G.Adj x y) : BranchLink G B x y := ⟨h, R.port hi.le hx, R.port hi hy⟩

omit [DecidableEq V] in
theorem size (o0 : 0 < o) (hw : DoorLadderFullLim G N p q o g w) (hi : i ≤ N) : 0 ≤ doorLadderCutsRung p q i w ∧ doorLadderCutsRung p q i w ≤ 139 / 125 * o := by
  unfold doorLadderCutsRung
  split_ifs with h
  · exact ⟨le_rfl, by positivity⟩
  · obtain ⟨i0, i1⟩ := R.inner (c := p i) (d := q i) (Or.inl ⟨rfl, rfl⟩) h hi
    exact ⟨(hw.1.2 i i0 i1).1, hw.2 i i0 i1⟩

/-- **From both cases a round trip from `c`.** -/
theorem round (h : GrowthPair p q i c d) (hi : i ≤ N) (H : ∀ ν, DoorLadderFullGo G B N p q o g i c d ν) :
    DoorLadderCutsWay G B (DoorLadderFullLim G N p q o g) c (p N) c ∅ (doorLadderCutsRest N p q i) (doorLadderFullCost G N p q o g i 0) := by
  classical
  have hc := R.port hi h.left
  refine doorLadderCuts_go (b := c) (l := [c]) ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rwa [List.mem_singleton.1 hv]⟩ fun ν => ?_
  rcases H ν with H | ⟨hcd, H⟩
  · have H' : DoorLadderCutsWay G B (fun w => DoorLadderFullLim G N p q o g w ∧ DoorLadderCutsSame [c].toFinset ν w) c (p N) d (∅ ∪ [c].toFinset) (doorLadderCutsRest N p q i) (fun w => doorLadderFullCost G N p q o g i 0 w - doorLadderCutsRung p q i w) :=
      H.mono (fun w hw => ⟨hw.1, by simpa using hw.2⟩) (Finset.empty_subset _) (fun v hv => Or.inl hv) fun _ _ => le_rfl
    refine doorLadderCuts_then (U' := ∅) H' (fun ν' => ?_) fun v hv => Or.inl hv
    by_cases e : c = d
    · subst e
      refine growth_stay hc (by simp) fun w hw => ?_
      rw [doorLadderCuts_rung_eq h]; simp [walkWeight]
    · refine doorLadderCuts_walk (doorLadderCuts_two (R.own h e hi).symm) (by simp) fun w hw => ?_
      rw [doorLadderCuts_rung h e, Sym2.eq_swap]; simp [walkWeight]
  · refine doorLadderCuts_go (doorLadderCuts_two (R.own h hcd hi)) fun ν' => ?_
    refine (H (fun e => if c ∈ e then ν e else ν' e) fun e he => ite_eq_left he).1.mono (fun w hw => ⟨hw.1.1, fun e he => ?_⟩) (by simp) (fun v hv => Or.inl hv) fun w hw => ?_
    · beta_reduce
      split_ifs with ce
      · exact hw.1.2 e ⟨c, by simp, ce⟩
      · obtain ⟨v, hv, he⟩ := he
        exact hw.2 e ⟨v, by simpa using hv, he⟩
    · rw [doorLadderCuts_rung h hcd]; simp [walkWeight]

/-- **From both cases a trip from `c` that ends at the other port.** -/
theorem across (o0 : 0 < o) (g0 : 0 ≤ g) (h : GrowthPair p q i c d) (hi : i ≤ N) (H : ∀ ν, DoorLadderFullGo G B N p q o g i c d ν) :
    DoorLadderCutsWay G B (DoorLadderFullLim G N p q o g) c (p N) d ∅ (doorLadderCutsRest N p q i) (doorLadderFullCost G N p q o g i (doorLadderFullMore N o g i)) := by
  classical
  have hc := R.port hi h.left
  have m0 : 0 ≤ doorLadderFullMore N o g i := by unfold doorLadderFullMore; split_ifs <;> positivity
  refine doorLadderCuts_go (b := c) (l := [c]) ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rwa [List.mem_singleton.1 hv]⟩ fun ν => ?_
  rcases H ν with H | ⟨hcd, H⟩
  · refine H.mono (fun w hw => ⟨hw.1, by simpa using hw.2⟩) (Finset.empty_subset _) (fun v hv => Or.inl hv) fun w hw => ?_
    have := (R.size o0 hw.1 hi).1
    have := doorLadderFull_cost_mono (G := G) (N := N) (p := p) (q := q) (o := o) (g := g) (i := i) (w := w) m0
    simp only [walkWeight]; linarith
  · refine doorLadderCuts_go (doorLadderCuts_two (R.own h hcd hi)) fun ν' => ?_
    refine (H (fun e => if c ∈ e then ν e else ν' e) fun e he => ite_eq_left he).2.mono (fun w hw => ⟨hw.1.1, fun e he => ?_⟩) (by simp) (fun v hv => Or.inl hv) fun w hw => ?_
    · beta_reduce
      split_ifs with ce
      · exact hw.1.2 e ⟨c, by simp, ce⟩
      · obtain ⟨v, hv, he⟩ := he
        exact hw.2 e ⟨v, by simpa using hv, he⟩
    · rw [doorLadderCuts_rung h hcd]; simp [walkWeight]

/-- **Along `l` to the next part, a round trip from there, and home**. -/
theorem step (hi : i < N) (h : GrowthPair p q i c d) (H : ∀ c d, GrowthPair p q (i + 1) c d → ∀ ν, DoorLadderFullGo G B N p q o g (i + 1) c d ν) {K : (Sym2 V → ℝ) → Prop} {a b z : V} {L : Finset V} {l : List V} {s : ℝ}
    (hK : ∀ w, K w → DoorLadderFullLim G N p q o g w) (hb : b = p (i + 1) ∨ b = q (i + 1)) (hl : LooksWay G B a b l)
    (hh : ∀ ν, ∃ l', LooksWay G B b z l' ∧ (c ∈ L ∨ c ∈ l ∨ c ∈ l') ∧ (d ∈ L ∨ d ∈ l ∨ d ∈ l') ∧ ∀ w, K w → DoorLadderCutsSame (L ∪ l.toFinset) ν w →
      walkWeight w l + walkWeight w l' + doorLadderCutsRung p q i w + doorLadderFullCost G N p q o g (i + 1) 0 w ≤ doorLadderFullCost G N p q o g i s w) :
    DoorLadderCutsWay G B K a (p N) z L (doorLadderCutsRest N p q i) (fun w => doorLadderFullCost G N p q o g i s w - doorLadderCutsRung p q i w) := by
  obtain ⟨b', hb'⟩ : ∃ b', GrowthPair p q (i + 1) b b' := by
    rcases hb with rfl | rfl
    exacts [⟨_, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, Or.inr ⟨rfl, rfl⟩⟩]
  refine doorLadderCuts_loop (R.round hb' hi (H b b' hb')) hK hl fun ν => ?_
  obtain ⟨l', h1, h2, h3, h4⟩ := hh ν
  refine ⟨l', h1, fun v hv => ?_, fun w hw hν => by linarith [h4 w hw hν]⟩
  rcases doorLadderCuts_rest hi h hv with c | rfl | rfl
  exacts [Or.inl c, Or.inr h2, Or.inr h3]

/-- **From `a` over one link to the next part, a trip from there to its other port, and home over one link**. -/
theorem step_over (o0 : 0 < o) (g0 : 0 ≤ g) (hi : i < N) (h : GrowthPair p q i c d) (H : ∀ c d, GrowthPair p q (i + 1) c d → ∀ ν, DoorLadderFullGo G B N p q o g (i + 1) c d ν) {K : (Sym2 V → ℝ) → Prop} {b b' : V} {s : ℝ}
    (hK : ∀ w, K w → DoorLadderFullLim G N p q o g w) (hb : GrowthPair p q (i + 1) b b') (l : BranchLink G B d b) (l' : BranchLink G B c b')
    (hh : ∀ w, K w → w s(d, b) + w s(c, b') + doorLadderCutsRung p q i w + doorLadderFullCost G N p q o g (i + 1) (doorLadderFullMore N o g (i + 1)) w ≤ doorLadderFullCost G N p q o g i s w) :
    DoorLadderCutsWay G B K d (p N) c {c} (doorLadderCutsRest N p q i) (fun w => doorLadderFullCost G N p q o g i s w - doorLadderCutsRung p q i w) := by
  refine doorLadderCuts_go (doorLadderCuts_two l) fun ν => ?_
  refine doorLadderCuts_then (U' := ∅) ((R.across o0 g0 hb hi (H b b' hb)).mono (fun w hw => hK w hw.1) (Finset.empty_subset _) (fun v hv => Or.inl hv) fun _ _ => le_rfl) (fun ν' => ?_) fun v hv => ?_
  · refine doorLadderCuts_walk (doorLadderCuts_two l'.symm) (by simp) fun w hw => ?_
    have := hh w hw.1.1
    simp only [walkWeight, Sym2.eq_swap (a := b') (b := c)]
    linarith
  · rcases doorLadderCuts_rest hi h hv with e | rfl | rfl
    exacts [Or.inl e, Or.inr (Or.inr (by simp)), Or.inr (Or.inr (by simp))]

/-- **(a) All links of the cut start where the robot is.** -/
theorem step_here (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 8) (hi : i < N) (h : GrowthPair p q i c d) (H : ∀ c d, GrowthPair p q (i + 1) c d → ∀ ν, DoorLadderFullGo G B N p q o g (i + 1) c d ν)
    (h1 : ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) (h2 : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj d y → d = c) (ν : Sym2 V → ℝ) : DoorLadderFullGo G B N p q o g i c d ν := by
  obtain ⟨u, hu, hcu, best⟩ := doorLadderCuts_best ν h1
  have L1 := R.cross hi h.left hu hcu
  have s1 : s(u, c) = s(c, u) := Sym2.eq_swap
  have hP : ∀ w, DoorLadderFullLim G N p q o g w → DoorLadderCutsSame {c} ν w → w s(c, u) ≤ doorLadderCutsPort G p q o i c w := fun w hw hν =>
    doorLadderCuts_le_port (by linarith [(hw.1.1 i hi _ _ h.left hu hcu).2]) fun y hy a => by
      rw [hν _ ⟨c, by simp, by simp⟩, hν s(c, y) ⟨c, by simp, by simp⟩]; exact best y hy a
  refine Or.inl (R.step hi h H (fun w hw => hw.1) hu (doorLadderCuts_two L1) fun _ => ?_)
  by_cases e : c = d
  · subst e
    have i0 : i = 0 := by
      by_contra e
      have := R.rung i (Nat.pos_of_ne_zero e) hi
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact this.ne (by rw [← h1, ← h2])
    refine ⟨[u, c], doorLadderCuts_two L1.symm, by simp, by simp, fun w hw _ => ?_⟩
    have b := hw.1.1.1 i hi _ _ h.left hu hcu
    have sv : doorLadderFullSave N o g i = 2 * o := ite_eq_left i0
    have tp : doorLadderFullTop o g i = 4 * o + 2 * g := ite_eq_left i0
    have P := hP w hw.1 hw.2
    have r0 := doorLadderCuts_rung_eq h (w := w)
    have r1 := R.size o0 hw.1 hi
    refine doorLadderFull_cost_plain hi h P P r0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [walkWeight, r0, s1, sv, tp]) <;> linarith
  · obtain ⟨i0, -⟩ := R.inner h e hi.le
    have L2 := R.own h e hi.le
    refine ⟨[u, c, d], doorLadderCuts_three L1.symm L2, by simp, by simp, fun w hw _ => ?_⟩
    have b := hw.1.1.1 i hi _ _ h.left hu hcu
    have sv := doorLadderFull_save_le (N := N) o0 g0 i0
    have tp : doorLadderFullTop o g i = 778 / 125 * o + 2 * g := ite_eq_right i0.ne'
    have r0 := doorLadderCuts_rung h e w
    have rb := R.size o0 hw.1 hi.le
    have r1 := R.size o0 hw.1 hi
    rw [r0] at rb
    refine doorLadderFull_cost_plain hi h (hP w hw.1 hw.2) (doorLadderCuts_le_port le_rfl fun y hy a => absurd (h2 y hy a).symm e) r0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [walkWeight, r0, s1, tp]) <;> linarith

/-- **(b) All links of the cut start at the other port.** -/
theorem step_there (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 8) (hi : i < N) (h : GrowthPair p q i c d) (H : ∀ c d, GrowthPair p q (i + 1) c d → ∀ ν, DoorLadderFullGo G B N p q o g (i + 1) c d ν)
    (e : c ≠ d) (h1 : ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj d y) (h2 : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c y) (ν : Sym2 V → ℝ) : DoorLadderFullGo G B N p q o g i c d ν := by
  refine Or.inr ⟨e, fun ν' _ => ?_⟩
  obtain ⟨u, hu, hcu, best⟩ := doorLadderCuts_best ν' h1
  have L1 := R.cross hi h.right hu hcu
  have L2 := R.own h e hi.le
  have s1 : s(u, d) = s(d, u) := Sym2.eq_swap
  have s2 : s(d, c) = s(c, d) := Sym2.eq_swap
  obtain ⟨i0, -⟩ := R.inner h e hi.le
  have sv := doorLadderFull_save_le (N := N) o0 g0 i0
  have tp : doorLadderFullTop o g i = 778 / 125 * o + 2 * g := ite_eq_right i0.ne'
  have m0 : 0 ≤ doorLadderFullMore N o g i := by unfold doorLadderFullMore; split_ifs <;> positivity
  have hP : ∀ w, DoorLadderFullLim G N p q o g w → DoorLadderCutsSame {c, d} ν' w → w s(d, u) ≤ doorLadderCutsPort G p q o i d w := fun w hw hν =>
    doorLadderCuts_le_port (by linarith [(hw.1.1 i hi _ _ h.right hu hcu).2]) fun y hy a => by
      rw [hν _ ⟨d, by simp, by simp⟩, hν s(d, y) ⟨d, by simp, by simp⟩]; exact best y hy a
  constructor
  · refine R.step hi h H (fun w hw => hw.1) hu (doorLadderCuts_two L1) fun _ => ⟨[u, d, c], doorLadderCuts_three L1.symm L2.symm, by simp, by simp, fun w hw _ => ?_⟩
    have b := hw.1.1.1 i hi _ _ h.right hu hcu
    have r0 := doorLadderCuts_rung h e w
    have rb := R.size o0 hw.1 hi.le
    have r1 := R.size o0 hw.1 hi
    rw [r0] at rb
    refine doorLadderFull_cost_plain hi h (doorLadderCuts_le_port le_rfl fun y hy a => absurd a (h2 y hy)) (hP w hw.1 hw.2) r0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [walkWeight, r0, s1, s2, tp]) <;> linarith
  · refine R.step hi h H (fun w hw => hw.1) hu (doorLadderCuts_two L1) fun _ => ⟨[u, d], doorLadderCuts_two L1.symm, by simp, by simp, fun w hw _ => ?_⟩
    have b := hw.1.1.1 i hi _ _ h.right hu hcu
    have r0 := doorLadderCuts_rung h e w
    have rb := R.size o0 hw.1 hi.le
    have r1 := R.size o0 hw.1 hi
    rw [r0] at rb
    refine doorLadderFull_cost_plain hi h (doorLadderCuts_le_port le_rfl fun y hy a => absurd a (h2 y hy)) (hP w hw.1 hw.2) r0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [walkWeight, r0, s1, tp]) <;> linarith

/-- **(c) The last cut**, with a link at each port: all links of the cut end at one node. -/
theorem step_last (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 8) (hi : i < N) (last : i + 1 = N) (h : GrowthPair p q i c d) (H : ∀ c d, GrowthPair p q (i + 1) c d → ∀ ν, DoorLadderFullGo G B N p q o g (i + 1) c d ν)
    (hcd : c ≠ d) {e : V} (he : e = p (i + 1) ∨ e = q (i + 1)) (hc : G.Adj c e) (hd : G.Adj d e) (only : ∀ x y, (x = c ∨ x = d) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → y = e) (ν : Sym2 V → ℝ) : DoorLadderFullGo G B N p q o g i c d ν := by
  have L1 := R.cross hi h.left he hc
  have L2 := R.cross hi h.right he hd
  have L3 := R.own h hcd hi.le
  have s1 : s(e, c) = s(c, e) := Sym2.eq_swap
  have s2 : s(e, d) = s(d, e) := Sym2.eq_swap
  have s3 : s(d, c) = s(c, d) := Sym2.eq_swap
  obtain ⟨i0, -⟩ := R.inner h hcd hi.le
  have mo : doorLadderFullMore N o g i = o / 2 + g := ite_eq_left last
  have sv := doorLadderFull_save_le (N := N) o0 g0 i0
  have tp : doorLadderFullTop o g i = 778 / 125 * o + 2 * g := ite_eq_right i0.ne'
  -- all inequalities at once
  have num : ∀ {w : Sym2 V → ℝ} {x s' : ℝ}, DoorLadderFullLim G N p q o g w → (o ≤ w s(c, e) → w s(c, e) ≤ 2 * o + g → o ≤ w s(d, e) → w s(d, e) ≤ 2 * o + g → 0 ≤ w s(c, d) → w s(c, d) ≤ 139 / 125 * o →
      x ≤ 2 * (w s(c, d) + w s(c, e)) + s' ∧ x ≤ 2 * (w s(c, d) + w s(d, e)) + s' ∧ x + 13 / 20 * o ≤ 2 * (w s(c, e) + w s(d, e)) ∧ x + 13 / 20 * o ≤ 4 * w s(c, e) + 2 * w s(c, d) ∧ x + 13 / 20 * o ≤ 4 * w s(d, e) + 2 * w s(c, d) ∧ x ≤ 778 / 125 * o + 2 * g) →
      x + doorLadderFullCost G N p q o g (i + 1) 0 w ≤ doorLadderFullCost G N p q o g i s' w := fun {w x s'} hw hx => by
    have b1 := hw.1.1 i hi _ _ h.left he hc
    have b2 := hw.1.1 i hi _ _ h.right he hd
    have r0 := doorLadderCuts_rung h hcd w
    have rb := R.size o0 hw hi.le
    rw [r0] at rb
    have r1 : doorLadderCutsRung p q (i + 1) w = 0 := ite_eq_left (by rw [last]; exact R.last)
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx b1.1 b1.2 b2.1 b2.2 rb.1 rb.2
    refine doorLadderFull_cost_plain hi h (P := w s(c, e)) (Q := w s(d, e)) (doorLadderCuts_le_port (by linarith) fun y hy a => ?_) (doorLadderCuts_le_port (by linarith) fun y hy a => ?_) r0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [only c y (Or.inl rfl) hy a]
    · rw [only d y (Or.inr rfl) hy a]
    all_goals linarith
  by_cases c1 : ν s(c, e) ≤ o + ν s(c, d)
  · refine Or.inl (R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_two L1) fun ν₂ => ?_)
    by_cases c2 : ν₂ s(d, e) ≤ ν₂ s(c, e) + ν₂ s(c, d)
    · refine ⟨[e, d], doorLadderCuts_two L2.symm, by simp, by simp, fun w hw hν => ?_⟩
      rw [← hw.2 s(c, e) ⟨c, by simp, by simp⟩, ← hw.2 s(c, d) ⟨c, by simp, by simp⟩] at c1
      rw [← hν s(d, e) ⟨e, by simp, by simp⟩, ← hν s(c, e) ⟨c, by simp, by simp⟩, ← hν s(c, d) ⟨c, by simp, by simp⟩] at c2
      refine num hw.1 fun _ _ _ _ _ _ => ?_
      simp only [walkWeight, doorLadderCuts_rung h hcd w, s2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨[e, c, d], doorLadderCuts_three L1.symm L3, by simp, by simp, fun w hw hν => ?_⟩
      rw [← hw.2 s(c, e) ⟨c, by simp, by simp⟩, ← hw.2 s(c, d) ⟨c, by simp, by simp⟩] at c1
      rw [← hν s(d, e) ⟨e, by simp, by simp⟩, ← hν s(c, e) ⟨c, by simp, by simp⟩, ← hν s(c, d) ⟨c, by simp, by simp⟩] at c2
      refine num hw.1 fun _ _ _ _ _ _ => ?_
      simp only [walkWeight, doorLadderCuts_rung h hcd w, s1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine Or.inr ⟨hcd, fun ν' hν' => ?_⟩
    rw [← hν' s(c, e) (by simp), ← hν' s(c, d) (by simp)] at c1
    have eqs : ∀ {w : Sym2 V → ℝ}, DoorLadderCutsSame {c, d} ν' w → ν' s(c, e) = w s(c, e) ∧ ν' s(c, d) = w s(c, d) ∧ ν' s(d, e) = w s(d, e) := fun hw => ⟨(hw _ ⟨c, by simp, by simp⟩).symm, (hw _ ⟨c, by simp, by simp⟩).symm, (hw _ ⟨d, by simp, by simp⟩).symm⟩
    by_cases c2 : ν' s(d, e) ≤ ν' s(c, e)
    · constructor
      · refine R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_two L2) fun _ => ?_
        by_cases c3 : ν' s(c, e) ≤ ν' s(d, e) + ν' s(c, d)
        · refine ⟨[e, c], doorLadderCuts_two L1.symm, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
          obtain ⟨e1, e2, e3⟩ := eqs hw.2
          rw [e1, e2] at c1; rw [e1, e3] at c2; rw [e1, e2, e3] at c3
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s1]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        · refine ⟨[e, d, c], doorLadderCuts_three L2.symm L3.symm, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
          obtain ⟨e1, e2, e3⟩ := eqs hw.2
          rw [e1, e2] at c1; rw [e1, e3] at c2; rw [e1, e2, e3] at c3
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s2, s3]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · refine R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_two L2) fun _ => ⟨[e, d], doorLadderCuts_two L2.symm, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
        obtain ⟨e1, e2, e3⟩ := eqs hw.2
        rw [e1, e2] at c1; rw [e1, e3] at c2
        simp only [walkWeight, doorLadderCuts_rung h hcd w, s2, mo]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · constructor
      · refine R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_three L3.symm L1) fun _ => ⟨[e, c], doorLadderCuts_two L1.symm, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
        obtain ⟨e1, e2, e3⟩ := eqs hw.2
        rw [e1, e2] at c1; rw [e1, e3] at c2
        simp only [walkWeight, doorLadderCuts_rung h hcd w, s1, s3]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · by_cases c3 : 2 * ν' s(d, e) - 2 * ν' s(c, e) - ν' s(c, d) ≤ o / 2
        · refine R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_two L2) fun _ => ⟨[e, d], doorLadderCuts_two L2.symm, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
          obtain ⟨e1, e2, e3⟩ := eqs hw.2
          rw [e1, e2] at c1; rw [e1, e3] at c2; rw [e1, e2, e3] at c3
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s2, mo]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        · refine R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_three L3.symm L1) fun _ => ⟨[e, c, d], doorLadderCuts_three L1.symm L3, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
          obtain ⟨e1, e2, e3⟩ := eqs hw.2
          rw [e1, e2] at c1; rw [e1, e3] at c2; rw [e1, e2, e3] at c3
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s1, s3, mo]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **(d) A cut before the last one with a link at each port**: full, with three links, a pair, or `into`.  The robot visits the other port first and then knows all links of the cut.  If a zigzag could pay, it goes out and home over the middle node of the zigzag. -/
theorem step_both (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 8) (hi : i < N) (hi' : i + 1 < N) (h : GrowthPair p q i c d) (H : ∀ c d, GrowthPair p q (i + 1) c d → ∀ ν, DoorLadderFullGo G B N p q o g (i + 1) c d ν)
    (hcd : c ≠ d) (h1 : ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) (h2 : ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj d y) (ν : Sym2 V → ℝ) : DoorLadderFullGo G B N p q o g i c d ν := by
  refine Or.inr ⟨hcd, fun ν' _ => ?_⟩
  obtain ⟨e₁, he₁, a₁, b₁⟩ := doorLadderCuts_best ν' h1
  obtain ⟨e₂, he₂, a₂, b₂⟩ := doorLadderCuts_best ν' h2
  have L1 := R.cross hi h.left he₁ a₁
  have L2 := R.cross hi h.right he₂ a₂
  have L3 := R.own h hcd hi.le
  have s1 : ∀ x, s(x, c) = s(c, x) := fun _ => Sym2.eq_swap
  have s2 : ∀ x, x ≠ c → s(x, d) = s(d, x) := fun _ _ => Sym2.eq_swap
  have n₁ : e₁ ≠ c := fun e => G.loopless.irrefl c (e ▸ a₁)
  obtain ⟨i0, -⟩ := R.inner h hcd hi.le
  obtain ⟨S, hS⟩ : ∃ S, S = doorLadderFullSave N o g i := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = doorLadderFullMore N o g (i + 1) := ⟨_, rfl⟩
  have sv : S ≤ 13 / 20 * o := hS ▸ doorLadderFull_save_le (N := N) o0 g0 i0
  have se : 2 * E + S ≤ 2 * o := by
    rw [hS, hE]
    unfold doorLadderFullSave doorLadderFullMore
    rw [ite_eq_right i0.ne']
    split_ifs <;> first | omega | linarith
  have mo : doorLadderFullMore N o g i = o + g := ite_eq_right (by omega)
  have tp : doorLadderFullTop o g i = 778 / 125 * o + 2 * g := ite_eq_right i0.ne'
  have qc : ∀ {w : Sym2 V → ℝ}, DoorLadderCutsSame {c, d} ν' w → ∀ y, ν' s(c, y) = w s(c, y) := fun hw y => (hw _ ⟨c, by simp, by simp⟩).symm
  have qd : ∀ {w : Sym2 V → ℝ}, DoorLadderCutsSame {c, d} ν' w → ∀ y, ν' s(d, y) = w s(d, y) := fun hw y => (hw _ ⟨d, by simp, by simp⟩).symm
  have hP : ∀ {w}, DoorLadderFullLim G N p q o g w → DoorLadderCutsSame {c, d} ν' w → w s(c, e₁) ≤ doorLadderCutsPort G p q o i c w := fun {w} hw hν =>
    doorLadderCuts_le_port (by linarith [(hw.1.1 i hi _ _ h.left he₁ a₁).2]) fun y hy a => by rw [← qc hν, ← qc hν]; exact b₁ y hy a
  have hQ : ∀ {w}, DoorLadderFullLim G N p q o g w → DoorLadderCutsSame {c, d} ν' w → w s(d, e₂) ≤ doorLadderCutsPort G p q o i d w := fun {w} hw hν =>
    doorLadderCuts_le_port (by linarith [(hw.1.1 i hi _ _ h.right he₂ a₂).2]) fun y hy a => by rw [← qd hν, ← qd hν]; exact b₂ y hy a
  -- all inequalities at once
  have num : ∀ {w : Sym2 V → ℝ} {x s s' : ℝ}, DoorLadderFullLim G N p q o g w → DoorLadderCutsSame {c, d} ν' w →
      (o ≤ w s(c, e₁) → w s(c, e₁) ≤ 2 * o + g → o ≤ w s(d, e₂) → w s(d, e₂) ≤ 2 * o + g → 0 ≤ w s(c, d) → w s(c, d) ≤ 139 / 125 * o → 0 ≤ doorLadderCutsRung p q (i + 1) w → doorLadderCutsRung p q (i + 1) w ≤ 139 / 125 * o →
        (w s(c, e₁) + 2 * w s(d, e₂) ≤ doorLadderFullZig G p q o i w ∨ 2 * w s(c, e₁) + w s(d, e₂) ≤ doorLadderFullZig G p q o i w) →
        x + s + 2 * doorLadderCutsRung p q (i + 1) w ≤ 2 * doorLadderFullZig G p q o i w + s' ∧ x + s ≤ 2 * (w s(c, d) + w s(c, e₁)) + s' ∧ x + s ≤ 2 * (w s(c, d) + w s(d, e₂)) + s' ∧
        x + S ≤ 2 * (w s(c, e₁) + w s(d, e₂)) ∧ x + S ≤ 4 * w s(c, e₁) + 2 * w s(c, d) ∧ x + S ≤ 4 * w s(d, e₂) + 2 * w s(c, d) ∧ x ≤ 778 / 125 * o + 2 * g) →
      x + doorLadderFullCost G N p q o g (i + 1) s w ≤ doorLadderFullCost G N p q o g i s' w := fun {w x s s'} hw hν hx => by
    have k1 := hw.1.1 i hi _ _ h.left he₁ a₁
    have k2 := hw.1.1 i hi _ _ h.right he₂ a₂
    have r0 := doorLadderCuts_rung h hcd w
    have rb := R.size o0 hw hi.le
    have r1 := R.size o0 hw hi
    rw [r0] at rb
    obtain ⟨z, x1, x2, x3, x4, x5, x6⟩ := hx k1.1 k1.2 k2.1 k2.2 rb.1 rb.2 r1.1 r1.2 (doorLadderFull_zig_ge h (hP hw hν) (hQ hw hν))
    exact doorLadderFull_cost hi h (hP hw hν) (hQ hw hν) r0 x1 x2 z (hS ▸ x3) (hS ▸ x4) (hS ▸ x5) (tp ▸ x6)
  constructor
  · by_cases I : ∃ x y t, GrowthPair p q (i + 1) x y ∧ G.Adj c x ∧ G.Adj d x ∧ (t = c ∨ t = d) ∧ G.Adj t y ∧ ν' s(c, x) + ν' s(d, x) + ν' s(t, y) ≤ ν' s(c, d) + 139 / 125 * o + min (ν' s(c, e₁)) (ν' s(d, e₂))
    · -- a zigzag could pay
      obtain ⟨x, y, t, hx, acx, adx, ht, aty, le⟩ := I
      have M1 := R.cross hi h.left hx.left acx
      have M2 := R.cross hi h.right hx.left adx
      refine R.step hi h H (fun w hw => hw.1) hx.left (doorLadderCuts_two M2) fun _ => ⟨[x, c], doorLadderCuts_two M1.symm, by simp, by simp, fun w hw _ => num hw.1 hw.2 fun _ _ _ _ _ _ _ _ z => ?_⟩
      have m1 := min_le_left (ν' s(c, e₁)) (ν' s(d, e₂))
      have m2 := min_le_right (ν' s(c, e₁)) (ν' s(d, e₂))
      have g1 : min (ν' s(c, e₁)) (ν' s(d, e₂)) ≤ ν' s(t, y) := by
        rcases ht with rfl | rfl
        exacts [m1.trans (b₁ y hx.right aty), m2.trans (b₂ y hx.right aty)]
      have g2 : o ≤ ν' s(t, y) := by
        rcases ht with rfl | rfl
        · rw [qc hw.2]; exact (hw.1.1.1 i hi _ _ h.left hx.right aty).1
        · rw [qd hw.2]; exact (hw.1.1.1 i hi _ _ h.right hx.right aty).1
      rw [qc hw.2 e₁] at m1
      rw [qd hw.2 e₂] at m2
      rw [qc hw.2 x, qd hw.2 x, qc hw.2 d] at le
      simp only [walkWeight, doorLadderCuts_rung h hcd w, s1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases z with z | z <;> linarith
      all_goals linarith
    · -- no zigzag pays
      have zig : ∀ {w}, DoorLadderFullLim G N p q o g w → DoorLadderCutsSame {c, d} ν' w → doorLadderCutsRung p q (i + 1) w ≤ 139 / 125 * o → w s(c, d) ≤ 139 / 125 * o →
          w s(c, d) + doorLadderCutsRung p q (i + 1) w + w s(c, e₁) ≤ doorLadderFullZig G p q o i w ∨ w s(c, d) + doorLadderCutsRung p q (i + 1) w + w s(d, e₂) ≤ doorLadderFullZig G p q o i w := fun {w} hw hν r1 r2 => by
        obtain ⟨a, b, x, y, hab, hxy, e⟩ := doorLadderFull_zig_eq (G := G) (p := p) (q := q) (o := o) (i := i) (w := w)
        have k1 := hw.1.1 i hi _ _ h.left he₁ a₁
        have low : ∀ u v, (u = p i ∨ u = q i) → (v = p (i + 1) ∨ v = q (i + 1)) → o ≤ missWeight G (10 * o) w s(u, v) ∧ (¬ G.Adj u v → missWeight G (10 * o) w s(u, v) = 10 * o) := fun u v hu hv => by
          refine ⟨?_, fun a => missWeight_not a⟩
          by_cases a : G.Adj u v
          · rw [missWeight_adj a]; exact (hw.1.1 i hi u v hu hv a).1
          · rw [missWeight_not a]; linarith
        obtain ⟨l1, m1⟩ := low a x hab.left hxy.left
        obtain ⟨l2, m2⟩ := low b x hab.right hxy.left
        obtain ⟨l3, m3⟩ := low b y hab.right hxy.right
        rw [e]
        unfold doorLadderFullPath
        by_cases c1 : G.Adj a x
        swap
        · rw [m1 c1]; left; linarith
        by_cases c2 : G.Adj b x
        swap
        · rw [m2 c2]; left; linarith
        by_cases c3 : G.Adj b y
        swap
        · rw [m3 c3]; left; linarith
        rw [missWeight_adj c1, missWeight_adj c2, missWeight_adj c3]
        by_contra n
        obtain ⟨n1, n2⟩ := not_or.1 n
        refine I ⟨x, y, b, hxy, ?_⟩
        have mm : w s(a, x) + w s(b, x) + w s(b, y) - w s(c, d) - doorLadderCutsRung p q (i + 1) w ≤ min (w s(c, e₁)) (w s(d, e₂)) := le_min (by linarith) (by linarith)
        rw [qc hν x, qd hν x, qc hν d, qc hν e₁, qd hν e₂]
        rcases miss_pair_eq hab h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨c1, c2, Or.inr rfl, c3, by rw [qd hν y]; linarith⟩
        · exact ⟨c2, c1, Or.inl rfl, c3, by rw [qc hν y]; linarith⟩
      -- the zigzag needs no thought any more
      have num' : ∀ {w : Sym2 V → ℝ} {x s : ℝ}, DoorLadderFullLim G N p q o g w → DoorLadderCutsSame {c, d} ν' w →
          (o ≤ w s(c, e₁) → w s(c, e₁) ≤ 2 * o + g → o ≤ w s(d, e₂) → w s(d, e₂) ≤ 2 * o + g → 0 ≤ w s(c, d) → w s(c, d) ≤ 139 / 125 * o →
            x + s ≤ 2 * (w s(c, d) + w s(c, e₁)) ∧ x + s ≤ 2 * (w s(c, d) + w s(d, e₂)) ∧
            x + S ≤ 2 * (w s(c, e₁) + w s(d, e₂)) ∧ x + S ≤ 4 * w s(c, e₁) + 2 * w s(c, d) ∧ x + S ≤ 4 * w s(d, e₂) + 2 * w s(c, d) ∧ x ≤ 778 / 125 * o + 2 * g) →
          x + doorLadderFullCost G N p q o g (i + 1) s w ≤ doorLadderFullCost G N p q o g i 0 w := fun {w x s} hw hν hx => num hw hν fun f1 f2 f3 f4 f5 f6 f7 f8 _ => by
        obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx f1 f2 f3 f4 f5 f6
        refine ⟨?_, by linarith, by linarith, x3, x4, x5, x6⟩
        rcases zig hw hν f8 f6 with z | z <;> linarith
      by_cases far : ν' s(c, d) + S / 2 ≤ max (ν' s(c, e₁)) (ν' s(d, e₂))
      · -- out and home over the better link
        by_cases c1 : ν' s(d, e₂) ≤ ν' s(c, e₁)
        · refine R.step hi h H (fun w hw => hw.1) he₂ (doorLadderCuts_two L2) fun _ => ⟨[e₂, d, c], doorLadderCuts_three L2.symm L3.symm, by simp, by simp, fun w hw _ => num' hw.1 hw.2 fun _ _ _ _ _ _ => ?_⟩
          rw [max_eq_left c1, qc hw.2, qc hw.2] at far
          rw [qc hw.2, qd hw.2] at c1
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s1, Sym2.eq_swap (a := e₂) (b := d)]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        · have c1 := (not_le.1 c1).le
          refine R.step hi h H (fun w hw => hw.1) he₁ (doorLadderCuts_three L3.symm L1) fun _ => ⟨[e₁, c], doorLadderCuts_two L1.symm, by simp, by simp, fun w hw _ => num' hw.1 hw.2 fun _ _ _ _ _ _ => ?_⟩
          rw [max_eq_right c1, qc hw.2, qd hw.2] at far
          rw [qc hw.2, qd hw.2] at c1
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s1]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · -- out over one port and home over the other
        have far := not_le.1 far
        have f1 := (le_max_left _ _).trans_lt far
        have f2 := (le_max_right _ _).trans_lt far
        by_cases ee : e₁ = e₂
        · subst ee
          refine R.step hi h H (fun w hw => hw.1) he₂ (doorLadderCuts_two L2) fun _ => ⟨[e₁, c], doorLadderCuts_two L1.symm, by simp, by simp, fun w hw _ => num' hw.1 hw.2 fun _ _ _ _ _ _ => ?_⟩
          have f1 := f1; have f2 := f2
          rw [qc hw.2, qc hw.2] at f1
          rw [qc hw.2, qd hw.2] at f2
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s1]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        · have he : GrowthPair p q (i + 1) e₂ e₁ := by
            rcases he₁ with r₁ | r₁ <;> rcases he₂ with r₂ | r₂
            exacts [absurd (r₁.trans r₂.symm) ee, Or.inr ⟨r₂, r₁⟩, Or.inl ⟨r₂, r₁⟩, absurd (r₁.trans r₂.symm) ee]
          refine R.step_over o0 g0 hi h H (fun w hw => hw.1) he L2 L1 fun w hw => num' hw.1 hw.2 fun _ _ _ _ _ _ => ?_
          rw [qc hw.2, qc hw.2] at f1
          rw [qc hw.2, qd hw.2] at f2
          rw [doorLadderCuts_rung h hcd w, ← hE]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · -- the way home ends at `d`
    rw [mo]
    by_cases c1 : ν' s(d, e₂) ≤ ν' s(c, e₁) + ν' s(c, d)
    · refine R.step hi h H (fun w hw => hw.1) he₂ (doorLadderCuts_two L2) fun _ => ⟨[e₂, d], doorLadderCuts_two L2.symm, by simp, by simp, fun w hw _ => num hw.1 hw.2 fun _ _ _ _ _ _ _ _ z => ?_⟩
      rw [qc hw.2, qd hw.2, qc hw.2] at c1
      simp only [walkWeight, doorLadderCuts_rung h hcd w, Sym2.eq_swap (a := e₂) (b := d)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases z with z | z <;> linarith
      all_goals linarith
    · refine R.step hi h H (fun w hw => hw.1) he₁ (doorLadderCuts_three L3.symm L1) fun _ => ⟨[e₁, c, d], doorLadderCuts_three L1.symm L3, by simp, by simp, fun w hw _ => num hw.1 hw.2 fun _ _ _ _ _ _ _ _ z => ?_⟩
      rw [qc hw.2, qd hw.2, qc hw.2] at c1
      have c1 := (not_le.1 c1).le
      simp only [walkWeight, doorLadderCuts_rung h hcd w, s1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases z with z | z <;> linarith
      all_goals linarith

/-- **The strategy**, from the end of the ladder to its start. -/
theorem strategy (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 8) : ∀ D i, i + D = N → ∀ c d, GrowthPair p q i c d → ∀ ν, DoorLadderFullGo G B N p q o g i c d ν
  | 0, i, hi, c, d, h, ν => by
    obtain rfl : i = N := hi
    have e1 : c = p i := by rcases h with ⟨h, -⟩ | ⟨h, -⟩; exacts [h, h.trans R.last.symm]
    have e2 : d = p i := by rcases h with ⟨-, h⟩ | ⟨-, h⟩; exacts [h.trans R.last.symm, h]
    subst e1 e2
    refine Or.inl (doorLadderCuts_end (R.mem i le_rfl).1 (fun v hv => ?_) fun w _ => ?_)
    · simpa [doorLadderCutsRest, ← R.last] using hv
    · rw [doorLadderCuts_rung_eq h]
      simp [doorLadderFullCost, doorLadderFullLow, doorLadderFullRound]
  | D + 1, i, hi, c, d, h, ν => by
    have H := strategy o0 g0 go D (i + 1) (by omega)
    have lt : i < N := by omega
    by_cases h2 : ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj d y
    swap
    · refine R.step_here o0 g0 go lt h H ?_ (fun y hy a => absurd ⟨y, hy, a⟩ h2) ν
      obtain ⟨x, y, hx, hy, a⟩ := R.some i lt
      rcases miss_port h hx with rfl | rfl
      exacts [⟨y, hy, a⟩, absurd ⟨y, hy, a⟩ h2]
    by_cases e : c = d
    · subst e; exact R.step_here o0 g0 go lt h H h2 (fun _ _ _ => rfl) ν
    by_cases h1 : ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y
    swap
    · exact R.step_there o0 g0 go lt h H e h2 (fun y hy a => h1 ⟨y, hy, a⟩) ν
    by_cases l : i + 1 < N
    · exact R.step_both o0 g0 go lt l h H e h1 h2 ν
    · have l : i + 1 = N := by omega
      have one : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → y = p (i + 1) := fun y hy => hy.elim id fun e => by rw [e, l]; exact R.last.symm
      obtain ⟨y, hy, a⟩ := h1
      obtain ⟨y', hy', a'⟩ := h2
      rw [one y hy] at a
      rw [one y' hy'] at a'
      exact R.step_last o0 g0 go lt l h H e (Or.inl rfl) a a' (fun _ y _ hy _ => one y hy) ν

/-- **A round trip over the whole ladder.** -/
theorem trip (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 8) : DoorLadderCutsWay G B (DoorLadderFullLim G N p q o g) (p 0) (p N) (p 0) ∅ (doorLadderCutsRest N p q 0) (doorLadderFullCost G N p q o g 0 0) :=
  R.round (d := q 0) (Or.inl ⟨rfl, rfl⟩) (Nat.zero_le _) (R.strategy o0 g0 go N 0 (Nat.zero_add _) _ _ (Or.inl ⟨rfl, rfl⟩))

end DoorLadderFullRow

/-! ## What a tour costs -/

section Offline

variable {S : ℕ → Finset V} {H ω : ℕ → ℝ} {H' : ℝ} {k : ℕ → MissKind} {lo : Sym2 V → ℝ} {μ : Sym2 V → ℕ} {n : ℕ} {x y : V}

/-- What a tour pays inside a part that is one link. -/
theorem doorLadderFull_inside (C : ClosedRun G lo N S p q H ω k H' μ) (hS : ∀ i ≤ N, S i = {p i, q i}) (hi : i < N) (h : GrowthPair p q i x y) (hxy : x ≠ y) : closedCost (S i) μ w = μ s(x, y) * doorLadderCutsRung p q i w := by
  have hx := DoorLadderCutsRow.in_part C hi.le h
  have hy : y ∈ S i := DoorLadderCutsRow.in_part C hi.le (h.symm.imp And.symm And.symm)
  unfold closedCost
  rw [doorLadderCuts_sum (hS i hi.le) h hxy, doorLadderCuts_sum (hS i hi.le) h hxy, doorLadderCuts_sum (hS i hi.le) h hxy, DoorLadderCutsRow.self C hi.le hx, DoorLadderCutsRow.self C hi.le hy, Sym2.eq_swap (a := y) (b := x), doorLadderCuts_rung h hxy]
  push_cast; ring

namespace DoorLadderFullRow

variable (R : DoorLadderFullRow G B N p q) (C : ClosedRun G lo N S p q H ω k H' μ) (hS : ∀ i ≤ N, S i = {p i, q i})

include R C hS in
/-- The first part is one node. -/
theorem pay_first (hN : 0 < N) (w : Sym2 V → ℝ) : closedBetween μ (S 0) (S 1) * doorLadderCutsPort G p q o 0 (p 0) w ≤ closedCost (S 0) μ w + closedOver S μ w 0 := by
  have e : S 0 = {p 0} := by rw [hS 0 (Nat.zero_le _), ← R.first]; simp
  have z := DoorLadderCutsRow.self C (Nat.zero_le _) (C.mem 0 (Nat.zero_le _)).1
  have h1 : closedCost (S 0) μ w = 0 := by simp [closedCost, e, z]
  have h2 : closedOver S μ w 0 = ∑ u ∈ S (0 + 1), (μ s(p 0, u) : ℝ) * w s(p 0, u) := by unfold closedOver; rw [e, Finset.sum_singleton]
  have h3 : closedBetween μ (S 0) (S 1) = ∑ u ∈ S (0 + 1), μ s(p 0, u) := by unfold closedBetween; rw [e, Finset.sum_singleton]
  rw [h1, h2, h3]
  simp only [zero_add]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u hu
  by_cases c : μ s(p 0, u) = 0
  · simp [c]
  · obtain ⟨-, a, -, b⟩ := C.link Nat.zero_lt_one hN (C.mem 0 (Nat.zero_le _)).1 hu c
    exact mul_le_mul_of_nonneg_left (doorLadderCuts_port_le b a) (Nat.cast_nonneg _)

omit [DecidableEq V] in
include R in
/-- The least links of a cut. -/
theorem least (o0 : 0 < o) (hw : DoorLadderFullLim G N p q o g w) (hi : i < N) : (∀ v, v = p i ∨ v = q i → o ≤ doorLadderCutsPort G p q o i v w ∧ doorLadderCutsLeast G p q o i w ≤ doorLadderCutsPort G p q o i v w) ∧ o ≤ doorLadderCutsLeast G p q o i w ∧ doorLadderCutsLeast G p q o i w ≤ 2 * o + g := by
  have a : ∀ v, v = p i ∨ v = q i → o ≤ doorLadderCutsPort G p q o i v w ∧ doorLadderCutsLeast G p q o i w ≤ doorLadderCutsPort G p q o i v w := fun v hv =>
    ⟨doorLadderCuts_le_port (by linarith) fun y hy a => (hw.1.1 i hi v y hv hy a).1, by rcases hv with rfl | rfl; exacts [min_le_left _ _, min_le_right _ _]⟩
  obtain ⟨v, y, hv, hy, h⟩ := R.some i hi
  exact ⟨a, le_min (a _ (Or.inl rfl)).1 (a _ (Or.inr rfl)).1, (a v hv).2.trans ((doorLadderCuts_port_le hy h).trans (hw.1.1 i hi v y hv hy h).2)⟩

include R in
omit [DecidableEq V] in
/-- A zigzag gains at most `28/125 o`. -/
theorem gain (o0 : 0 < o) (hw : DoorLadderFullLim G N p q o g w) (hi : i < N) : 0 ≤ doorLadderFullGain G p q o i w ∧ doorLadderFullGain G p q o i w ≤ 28 / 125 * o := by
  obtain ⟨l1, l2, -⟩ := R.least o0 hw hi
  have r1 := (R.size o0 hw hi.le).2
  have r2 := (R.size o0 hw (i := i + 1) hi).2
  obtain ⟨p1, p2⟩ := l1 _ (Or.inl rfl)
  obtain ⟨q1, q2⟩ := l1 _ (Or.inr rfl)
  refine ⟨le_max_left _ _, max_le (by positivity) ?_⟩
  rcases doorLadderFull_zig_ge (Or.inl ⟨rfl, rfl⟩) p2 q2 with z | z <;> linarith

include R C hS in
/-- **The zigzag**: if a walk leaves out the links of two parts next to each other, passes the cuts before them and behind them only once and the cut between them three times, then it pays there at least the least zigzag. -/
theorem zigzag (hn : n + 1 + 1 < N) (a : μ s(p (n + 1), q (n + 1)) = 0) (b : μ s(p (n + 1 + 1), q (n + 1 + 1)) = 0) (t0 : closedBetween μ (S n) (S (n + 1)) = 1) (t1 : closedBetween μ (S (n + 1)) (S (n + 1 + 1)) = 3) (t2 : closedBetween μ (S (n + 1 + 1)) (S (n + 1 + 1 + 1)) = 1) : doorLadderFullZig G p q o (n + 1) w ≤ closedOver S μ w (n + 1) := by
  have hn' : n + 1 < N := by omega
  have ne1 : p (n + 1) ≠ q (n + 1) := (R.rung _ (Nat.succ_pos _) hn').ne
  have ne2 : p (n + 1 + 1) ≠ q (n + 1 + 1) := (R.rung _ (Nat.succ_pos _) hn).ne
  obtain ⟨x, y, h, x1, y1⟩ : ∃ x y, GrowthPair p q (n + 1) x y ∧ closedInn S μ n x = 1 ∧ closedInn S μ n y = 0 := by
    have := doorLadderCuts_inn (μ := μ) (S := S) (hS _ hn'.le) (Or.inl ⟨rfl, rfl⟩) ne1
    rcases Nat.eq_zero_or_pos (closedInn S μ n (q (n + 1))) with z | z
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by omega, z⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩
  obtain ⟨x', y', h', x1', y1'⟩ : ∃ x y, GrowthPair p q (n + 1 + 1) x y ∧ closedOut S μ (n + 1 + 1) x = 1 ∧ closedOut S μ (n + 1 + 1) y = 0 := by
    have := doorLadderCuts_out (μ := μ) (S := S) (hS _ hn.le) (Or.inl ⟨rfl, rfl⟩) ne2
    rcases Nat.eq_zero_or_pos (closedOut S μ (n + 1 + 1) (q (n + 1 + 1))) with z | z
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by omega, z⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩
  have xy : x ≠ y := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [ne1, ne1.symm]
  have xy' : x' ≠ y' := by rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [ne2, ne2.symm]
  have r : μ s(x, y) = 0 := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [a, by rw [Sym2.eq_swap]; exact a]
  have r' : μ s(x', y') = 0 := by rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [b, by rw [Sym2.eq_swap]; exact b]
  have g1 := h.symm.imp And.symm And.symm
  have g2 := h'.symm.imp And.symm And.symm
  have A1 := DoorLadderCutsRow.node C hS hn' h xy
  have A2 := DoorLadderCutsRow.node C hS hn' g1 xy.symm
  have B1 := DoorLadderCutsRow.node C hS hn h' xy'
  have B2 := DoorLadderCutsRow.node C hS hn g2 xy'.symm
  rw [Sym2.eq_swap] at A2 B2
  have s1 := doorLadderCuts_out (μ := μ) (S := S) (hS _ hn'.le) h xy
  have s2 := doorLadderCuts_inn (μ := μ) (S := S) (hS _ hn.le) h' xy'
  rw [r, x1, Nat.even_iff] at A1; rw [r, y1, Nat.even_iff] at A2; rw [r', x1', Nat.even_iff] at B1; rw [r', y1', Nat.even_iff] at B2
  have ox : closedOut S μ (n + 1) x = 1 := by omega
  have oy : closedOut S μ (n + 1) y = 2 := by omega
  have ix : closedInn S μ (n + 1) x' = 1 := by omega
  have iy : closedInn S μ (n + 1) y' = 2 := by omega
  have mx := DoorLadderCutsRow.in_part C hn'.le h
  have my := DoorLadderCutsRow.in_part C hn'.le g1
  have mx' := DoorLadderCutsRow.in_part C hn.le h'
  have my' := DoorLadderCutsRow.in_part C hn.le g2
  have o1 : closedOut S μ (n + 1) x = μ s(x, x') + μ s(x, y') := doorLadderCuts_sum (hS _ hn.le) h' xy' _
  have o2 : closedOut S μ (n + 1) y = μ s(y, x') + μ s(y, y') := doorLadderCuts_sum (hS _ hn.le) h' xy' _
  have i1 : closedInn S μ (n + 1) x' = μ s(x, x') + μ s(y, x') := doorLadderCuts_sum (hS _ hn'.le) h xy _
  by_cases c0 : μ s(x, x') = 0
  · -- three links in a row
    have m1 : μ s(x, y') = 1 := by omega
    have m2 : μ s(y, x') = 1 := by omega
    have m3 : μ s(y, y') = 1 := by omega
    have e : closedOver S μ w (n + 1) = w s(x, y') + (w s(y, x') + w s(y, y')) := by
      have t : closedOver S μ w (n + 1) = ∑ u ∈ S (n + 1 + 1), (μ s(x, u) : ℝ) * w s(x, u) + ∑ u ∈ S (n + 1 + 1), (μ s(y, u) : ℝ) * w s(y, u) := doorLadderCuts_sum (hS _ hn'.le) h xy _
      rw [t, doorLadderCuts_sum (hS _ hn.le) h' xy', doorLadderCuts_sum (hS _ hn.le) h' xy', c0, m1, m2, m3]
      push_cast; ring
    have b1 := (C.link (Nat.lt_succ_self _) hn.le mx my' (by omega)).2.1
    have b2 := (C.link (Nat.lt_succ_self _) hn.le my mx' (by omega)).2.1
    have b3 := (C.link (Nat.lt_succ_self _) hn.le my my' (by omega)).2.1
    have z := doorLadderFull_zig_le (G := G) (o := o) (w := w) h g2
    unfold doorLadderFullPath at z
    rw [missWeight_adj b1, missWeight_adj b2, missWeight_adj b3] at z
    linarith
  · -- the passage would fall apart
    exfalso
    have z1 : μ s(x, y') = 0 := by omega
    have z2 : μ s(y, x') = 0 := by omega
    have none : ClosedOff μ (growthNodes N S) {y, y'} := fun u hu v hv hn' => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hn'
      obtain ⟨m, hm, hv⟩ := closed_nodes.1 hv
      rcases hu with rfl | rfl
      · by_cases m1 : m = n + 1
        · subst m1
          rcases miss_port h (by have := hv; rw [hS _ hm] at this; simpa using this) with rfl | rfl
          · rw [Sym2.eq_swap]; exact r
          · exact absurd rfl hn'.1
        by_cases m2 : m = n + 1 + 1
        · subst m2
          rcases miss_port h' (by have := hv; rw [hS _ hm] at this; simpa using this) with rfl | rfl
          · exact z2
          · exact absurd rfl hn'.2
        by_cases m3 : m = n
        · subst m3; rw [Sym2.eq_swap]; exact Finset.sum_eq_zero_iff.1 y1 v hv
        · exact C.far (by omega) hm my hv (by omega) (by omega) (by omega)
      · by_cases m1 : m = n + 1
        · subst m1
          rcases miss_port h (by have := hv; rw [hS _ hm] at this; simpa using this) with rfl | rfl
          · rw [Sym2.eq_swap]; exact z1
          · exact absurd rfl hn'.1
        by_cases m2 : m = n + 1 + 1
        · subst m2
          rcases miss_port h' (by have := hv; rw [hS _ hm] at this; simpa using this) with rfl | rfl
          · rw [Sym2.eq_swap]; exact r'
          · exact absurd rfl hn'.2
        by_cases m3 : m = n + 1 + 1 + 1
        · subst m3; exact Finset.sum_eq_zero_iff.1 y1' v hv
        · exact C.far hn.le hm my' hv (by omega) (by omega) (by omega)
    have sub : ({y, y'} : Finset V) ⊆ growthNodes N S := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [growth_sub hn'.le S my, growth_sub hn.le S my']
    have := C.use.cov {y, y'} sub ⟨y, by simp⟩ none
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with (e | e) | (e | e)
    · have := C.uniq (Nat.zero_le _) hn'.le (C.mem 0 (Nat.zero_le _)).1 (e ▸ my); omega
    · have := C.uniq (Nat.zero_le _) hn.le (C.mem 0 (Nat.zero_le _)).1 (e ▸ my'); omega
    · have := C.uniq le_rfl hn'.le (C.mem N le_rfl).1 (e ▸ my); omega
    · have := C.uniq le_rfl hn.le (C.mem N le_rfl).1 (e ▸ my'); omega

include R C hS in
/-- **A walk from end to end costs at least all links of the parts and the least link of every cut, less the gains by zigzags.**  If it leaves out the link of a part, it passes a cut next to it three times. -/
theorem walk (o0 : 0 < o) (hw : DoorLadderFullLim G N p q o g w) (hN : 0 < N) (odd : ∀ i < N, Odd (closedBetween μ (S i) (S (i + 1)))) : doorLadderFullLow G N p q o 0 w ≤ closedCost (growthNodes N S) μ w := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ i, T i = closedBetween μ (S i) (S (i + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ n, D n = ∑ a ∈ Finset.range n, (closedCost (S a) μ w + closedOver S μ w a - (doorLadderCutsRung p q a w + doorLadderCutsLeast G p q o a w - doorLadderFullGain G p q o a w)) := ⟨_, fun _ => rfl⟩
  have D1 : ∀ n, D (n + 1) = D n + (closedCost (S n) μ w + closedOver S μ w n - (doorLadderCutsRung p q n w + doorLadderCutsLeast G p q o n w - doorLadderFullGain G p q o n w)) := fun n => by rw [hD, hD, Finset.sum_range_succ]
  have key : ∀ n, n + 1 ≤ N → 0 ≤ D (n + 1) ∧ (3 ≤ T n → 22 / 25 * o ≤ D (n + 1) ∧ ((∃ m, n = m + 1 ∧ μ s(p n, q n) = 0 ∧ T m = 1 ∧ T n = 3 ∧ closedOver S μ w n - doorLadderCutsRung p q n w - doorLadderCutsLeast G p q o n w + doorLadderFullGain G p q o n w ≤ D (n + 1)) ∨ 28 / 25 * o ≤ D (n + 1))) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 := R.pay_first (o := o) C hS hN w
      obtain ⟨l1, l2, -⟩ := R.least o0 hw hN
      have l3 : doorLadderCutsLeast G p q o 0 w = doorLadderCutsPort G p q o 0 (p 0) w := by unfold doorLadderCutsLeast; rw [← R.first, min_self]
      have r0 : doorLadderCutsRung p q 0 w = 0 := ite_eq_left R.first
      have t : 1 ≤ T 0 := by rw [hT]; exact (odd 0 hN).pos
      have t' : (1 : ℝ) ≤ T 0 := by exact_mod_cast t
      rw [← hT] at h1
      have e : D (0 + 1) = closedCost (S 0) μ w + closedOver S μ w 0 - (0 + doorLadderCutsPort G p q o 0 (p 0) w - doorLadderFullGain G p q o 0 w) := by rw [D1, r0, l3, hD]; simp
      rw [l3] at l2
      rw [e]
      have g1 := (R.gain o0 hw hN).1
      have h2 := mul_le_mul_of_nonneg_right t' (o0.le.trans l2)
      refine ⟨by linarith, fun t3 => ?_⟩
      have t3 : (3 : ℝ) ≤ T 0 := by exact_mod_cast t3
      have h3 := mul_le_mul_of_nonneg_right t3 (o0.le.trans l2)
      exact ⟨by linarith, Or.inr (by linarith)⟩
    | succ n ih =>
      intro hn
      obtain ⟨i0, i1⟩ := ih (by omega)
      have hn : n + 1 < N := hn
      have ne := (R.rung (n + 1) (Nat.succ_pos _) hn).ne
      have h1 := DoorLadderCutsRow.pay (o := o) C hS hn (Or.inl ⟨rfl, rfl⟩) ne w
      obtain ⟨l1, l2, -⟩ := R.least o0 hw hn
      have lp := (l1 _ (Or.inl rfl)).2
      have lq := (l1 _ (Or.inr rfl)).2
      obtain ⟨r0, r1⟩ := R.size o0 hw hn.le
      have tn := doorLadderCuts_out (μ := μ) (S := S) (hS _ hn.le) (Or.inl ⟨rfl, rfl⟩) ne
      have tm := doorLadderCuts_inn (μ := μ) (S := S) (hS _ hn.le) (Or.inl ⟨rfl, rfl⟩) ne
      have o1 := odd n (by omega)
      have o2 := odd (n + 1) hn
      have A1 := DoorLadderCutsRow.node C hS hn (Or.inl ⟨rfl, rfl⟩) ne
      have A2 := DoorLadderCutsRow.node C hS hn (Or.inr ⟨rfl, rfl⟩) ne.symm
      rw [Sym2.eq_swap] at A2
      rw [← hT] at tn tm o1 o2
      have t1 : 1 ≤ T (n + 1) := o2.pos
      have t1' : (1 : ℝ) ≤ T (n + 1) := by exact_mod_cast t1
      have tn' : (T (n + 1) : ℝ) = closedOut S μ (n + 1) (p (n + 1)) + closedOut S μ (n + 1) (q (n + 1)) := by exact_mod_cast tn
      have a1 : (0 : ℝ) ≤ closedOut S μ (n + 1) (p (n + 1)) := Nat.cast_nonneg _
      have a2 : (0 : ℝ) ≤ closedOut S μ (n + 1) (q (n + 1)) := Nat.cast_nonneg _
      have g1 := (R.gain o0 hw hn).1
      -- the gain at this part and this cut
      have gain : (μ s(p (n + 1), q (n + 1)) : ℝ) * doorLadderCutsRung p q (n + 1) w - doorLadderCutsRung p q (n + 1) w + (T (n + 1) - 1) * o ≤ closedCost (S (n + 1)) μ w + closedOver S μ w (n + 1) - (doorLadderCutsRung p q (n + 1) w + doorLadderCutsLeast G p q o (n + 1) w) := by
        have b1 := mul_le_mul_of_nonneg_left lp a1
        have b2 := mul_le_mul_of_nonneg_left lq a2
        have b3 := mul_le_mul_of_nonneg_left l2 (sub_nonneg.2 t1')
        have b4 : (T (n + 1) : ℝ) * doorLadderCutsLeast G p q o (n + 1) w = closedOut S μ (n + 1) (p (n + 1)) * doorLadderCutsLeast G p q o (n + 1) w + closedOut S μ (n + 1) (q (n + 1)) * doorLadderCutsLeast G p q o (n + 1) w := by rw [tn']; ring
        linarith
      rw [D1 (n + 1)]
      by_cases c : μ s(p (n + 1), q (n + 1)) = 0
      · rw [c, Nat.cast_zero, zero_mul] at gain
        rw [c, Nat.even_iff] at A1 A2
        rw [Nat.odd_iff] at o1 o2
        have big : 3 ≤ T n ∨ 3 ≤ T (n + 1) := by omega
        by_cases c1 : T (n + 1) = 1
        · refine ⟨?_, fun h => by omega⟩
          rw [c1] at gain
          obtain ⟨-, ⟨m, rfl, m1, m2, m3, m4⟩ | i2⟩ := i1 (by omega)
          · have z := R.zigzag (o := o) (w := w) C hS hn m1 c (by rw [← hT]; exact m2) (by rw [← hT]; exact m3) (by rw [← hT]; exact c1)
            have g2 : doorLadderCutsRung p q (m + 1) w + doorLadderCutsRung p q (m + 1 + 1) w + doorLadderCutsLeast G p q o (m + 1) w - doorLadderFullZig G p q o (m + 1) w ≤ doorLadderFullGain G p q o (m + 1) w := le_max_right _ _
            push_cast at gain; linarith
          · push_cast at gain; linarith
        · have t3 : (3 : ℝ) ≤ T (n + 1) := by exact_mod_cast (by omega : 3 ≤ T (n + 1))
          have t3' := mul_le_mul_of_nonneg_right t3 o0.le
          refine ⟨by linarith, fun _ => ⟨by linarith, ?_⟩⟩
          by_cases c2 : T n = 1
          · by_cases c3 : T (n + 1) = 3
            · refine Or.inl ⟨n, rfl, c, c2, c3, ?_⟩
              have ins := doorLadderFull_inside (w := w) C hS hn (Or.inl ⟨rfl, rfl⟩) ne
              rw [c, Nat.cast_zero, zero_mul] at ins
              linarith
            · have t5 : (5 : ℝ) ≤ T (n + 1) := by exact_mod_cast (by omega : 5 ≤ T (n + 1))
              have t5' := mul_le_mul_of_nonneg_right t5 o0.le
              exact Or.inr (by linarith)
          · have := (i1 (by omega)).1
            exact Or.inr (by linarith)
      · have m1 : (1 : ℝ) ≤ μ s(p (n + 1), q (n + 1)) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 c
        have m2 := mul_le_mul_of_nonneg_right m1 r0
        have t1'' := mul_le_mul_of_nonneg_right t1' o0.le
        refine ⟨by linarith, fun h => ?_⟩
        have t3 : (3 : ℝ) ≤ T (n + 1) := by exact_mod_cast h
        have t3' := mul_le_mul_of_nonneg_right t3 o0.le
        exact ⟨by linarith, Or.inr (by linarith)⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have fin := (key m le_rfl).1
  have last : 0 ≤ closedCost (S (m + 1)) μ w := (DoorLadderCutsRow.pay_last C).resolve_right fun h => h.elim (fun h => h R.last) fun h => h (hS _ le_rfl)
  rw [hD, Finset.sum_sub_distrib, Finset.sum_add_distrib] at fin
  rw [C.weight w, Finset.sum_range_succ, doorLadderFullLow, ← Finset.range_eq_Ico]
  linarith

include R C hS in
/-- **A closed tour costs at least the bounds of all cuts**, less twice the least link of a cut for each loss. -/
theorem closed (o0 : 0 < o) (hw : DoorLadderFullLim G N p q o g w) (hN : 0 < N) (even : ∀ i < N, Even (closedBetween μ (S i) (S (i + 1)))) :
    ∑ i ∈ Finset.range N, doorLadderCutsTour G p q o i w - ∑ i ∈ Finset.range N, 2 * doorLadderCutsLeast G p q o i w * (@ite ℝ (DoorLadderCutsLoss S p q μ i) (Classical.dec _) 1 0) ≤ closedCost (growthNodes N S) μ w := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ i, T i = closedBetween μ (S i) (S (i + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, ∀ i, L i = @ite ℝ (DoorLadderCutsLoss S p q μ i) (Classical.dec _) 1 0 := ⟨_, fun _ => rfl⟩
  have L0 : ∀ i, 0 ≤ L i := fun i => by rw [hL]; split_ifs <;> norm_num
  have L1 : ∀ i, DoorLadderCutsLoss S p q μ i → L i = 1 := fun i h => by rw [hL]; exact ite_eq_left h
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ n, D n = ∑ a ∈ Finset.range n, (closedCost (S a) μ w + closedOver S μ w a - doorLadderCutsTour G p q o a w + 2 * doorLadderCutsLeast G p q o a w * L a) := ⟨_, fun _ => rfl⟩
  have D1 : ∀ n, D (n + 1) = D n + (closedCost (S n) μ w + closedOver S μ w n - doorLadderCutsTour G p q o n w + 2 * doorLadderCutsLeast G p q o n w * L n) := fun n => by rw [hD, hD, Finset.sum_range_succ]
  have key : ∀ n, n + 1 ≤ N → 0 ≤ D (n + 1) ∧ (4 ≤ T n → 28 / 25 * o ≤ D (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 := R.pay_first (o := o) C hS hN w
      obtain ⟨l1, l2, l4⟩ := R.least o0 hw hN
      have l3 : doorLadderCutsLeast G p q o 0 w = doorLadderCutsPort G p q o 0 (p 0) w := by unfold doorLadderCutsLeast; rw [← R.first, min_self]
      have t : doorLadderCutsTour G p q o 0 w ≤ 2 * doorLadderCutsPort G p q o 0 (p 0) w := by unfold doorLadderCutsTour; rw [← R.first]; exact (min_le_left _ _).trans (by linarith)
      have ev := even 0 hN
      rw [← hT] at h1 ev
      rw [l3] at l2 l4
      have e : D (0 + 1) = closedCost (S 0) μ w + closedOver S μ w 0 - doorLadderCutsTour G p q o 0 w + 2 * doorLadderCutsLeast G p q o 0 w * L 0 := by rw [D1, hD]; simp
      rw [e]
      have l0 := mul_nonneg (by linarith : 0 ≤ 2 * doorLadderCutsLeast G p q o 0 w) (L0 0)
      by_cases z : T 0 = 0
      · rw [L1 0 (Or.inl (by rw [← hT]; exact z))]
        rw [z] at h1 ⊢
        push_cast at h1
        exact ⟨by linarith, fun h => by omega⟩
      · have t2 : (2 : ℝ) ≤ T 0 := by exact_mod_cast (by obtain ⟨m, hm⟩ := ev; omega : 2 ≤ T 0)
        have h2 := mul_le_mul_of_nonneg_right t2 (o0.le.trans l2)
        refine ⟨by linarith, fun h => ?_⟩
        have t4 : (4 : ℝ) ≤ T 0 := by exact_mod_cast h
        have h4 := mul_le_mul_of_nonneg_right t4 (o0.le.trans l2)
        linarith
    | succ n ih =>
      intro hn
      obtain ⟨i0, i1⟩ := ih (by omega)
      have hn : n + 1 < N := hn
      have ne := (R.rung (n + 1) (Nat.succ_pos _) hn).ne
      obtain ⟨l1, l2, l4⟩ := R.least o0 hw hn
      obtain ⟨r0, r1⟩ := R.size o0 hw hn.le
      have o1 := even n (by omega)
      have o2 := even (n + 1) hn
      rw [← hT] at o1 o2
      have l0 := mul_nonneg (by linarith : 0 ≤ 2 * doorLadderCutsLeast G p q o (n + 1) w) (L0 (n + 1))
      rw [D1 (n + 1)]
      -- the case that only the port `x` is used behind the part, or none
      have one : ∀ x y, GrowthPair p q (n + 1) x y → x ≠ y → closedOut S μ (n + 1) y = 0 → 0 ≤ D (n + 1) + (closedCost (S (n + 1)) μ w + closedOver S μ w (n + 1) - doorLadderCutsTour G p q o (n + 1) w + 2 * doorLadderCutsLeast G p q o (n + 1) w * L (n + 1)) ∧
          (4 ≤ T (n + 1) → 28 / 25 * o ≤ D (n + 1) + (closedCost (S (n + 1)) μ w + closedOver S μ w (n + 1) - doorLadderCutsTour G p q o (n + 1) w + 2 * doorLadderCutsLeast G p q o (n + 1) w * L (n + 1))) := fun x y h hxy z => by
        have g1 := h.symm.imp And.symm And.symm
        have h1 := DoorLadderCutsRow.pay (o := o) C hS hn h hxy w
        obtain ⟨bx, lx⟩ := l1 x h.left
        have tn := doorLadderCuts_out (μ := μ) (S := S) (hS _ hn.le) h hxy
        have tm := doorLadderCuts_inn (μ := μ) (S := S) (hS _ hn.le) h hxy
        have A1 := DoorLadderCutsRow.node C hS hn h hxy
        have A2 := DoorLadderCutsRow.node C hS hn g1 hxy.symm
        rw [Sym2.eq_swap] at A2
        rw [← hT] at tn tm
        have tour : doorLadderCutsTour G p q o (n + 1) w ≤ 2 * doorLadderCutsLeast G p q o (n + 1) w + doorLadderCutsRung p q (n + 1) w := min_le_right _ _
        have tx : closedOut S μ (n + 1) x = T (n + 1) := by omega
        rw [tx, z, Nat.cast_zero, zero_mul, add_zero] at h1
        rw [Nat.even_iff] at A1 A2 o1 o2
        -- the link of the part is paid, or the tour has paid for it before, or the row falls apart here
        have paid : 0 ≤ D (n + 1) + (μ s(x, y) : ℝ) * doorLadderCutsRung p q (n + 1) w - doorLadderCutsRung p q (n + 1) w + (if T (n + 1) = 0 then 0 else 2 * doorLadderCutsLeast G p q o (n + 1) w * L (n + 1)) := by
          by_cases c : μ s(x, y) = 0
          · rw [c] at A1 A2 ⊢
            rw [Nat.cast_zero, zero_mul]
            by_cases c1 : 4 ≤ T n
            · have := i1 c1
              split_ifs <;> linarith
            · have x0 : closedInn S μ n x = 0 := by omega
              have t0 : T (n + 1) ≠ 0 := by omega
              have bad : ClosedBad S p q μ n := by
                refine ⟨ne, ?_, ?_, fun J => ?_⟩
                · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inl x0, Or.inr x0]
                · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inr z, Or.inl z]
                · have c' : μ s(p (n + 1), q (n + 1)) = 0 := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [c, by rw [Sym2.eq_swap]; exact c]
                  refine ne (Finset.mem_singleton.1 (J {p (n + 1)} (Finset.singleton_subset_iff.2 (C.mem _ hn.le).1) (fun a ha b hb hab => ?_) (Finset.mem_singleton_self _))).symm
                  rw [Finset.mem_singleton] at ha hab
                  rw [hS _ hn.le, Finset.mem_insert, Finset.mem_singleton] at hb
                  rw [ha, hb.resolve_left hab]; exact c'
              rw [ite_eq_right t0, L1 _ (Or.inr ⟨n, rfl, bad⟩)]
              linarith
          · have m1 : (1 : ℝ) ≤ μ s(x, y) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 c
            have m2 := mul_le_mul_of_nonneg_right m1 r0
            split_ifs <;> linarith
        by_cases t0 : T (n + 1) = 0
        · rw [ite_eq_left t0] at paid
          rw [L1 (n + 1) (Or.inl (by rw [← hT]; exact t0))]
          rw [t0, Nat.cast_zero, zero_mul, add_zero] at h1
          exact ⟨by linarith, fun h => by omega⟩
        · rw [ite_eq_right t0] at paid
          have t2 : (2 : ℝ) ≤ T (n + 1) := by exact_mod_cast (by omega : 2 ≤ T (n + 1))
          have b1 := mul_le_mul_of_nonneg_left lx (Nat.cast_nonneg (α := ℝ) (T (n + 1)))
          have b3 := mul_le_mul_of_nonneg_left l2 (sub_nonneg.2 t2)
          have b4 := mul_le_mul_of_nonneg_right t2 o0.le
          refine ⟨by linarith, fun h => ?_⟩
          have t4 : (4 : ℝ) ≤ T (n + 1) := by exact_mod_cast h
          have b5 := mul_le_mul_of_nonneg_right t4 o0.le
          linarith
      by_cases z1 : closedOut S μ (n + 1) (q (n + 1)) = 0
      · exact one _ _ (Or.inl ⟨rfl, rfl⟩) ne z1
      by_cases z2 : closedOut S μ (n + 1) (p (n + 1)) = 0
      · exact one _ _ (Or.inr ⟨rfl, rfl⟩) ne.symm z2
      -- both ports are used
      have h1 := DoorLadderCutsRow.pay (o := o) C hS hn (Or.inl ⟨rfl, rfl⟩) ne w
      have tn := doorLadderCuts_out (μ := μ) (S := S) (hS _ hn.le) (Or.inl ⟨rfl, rfl⟩) ne
      rw [← hT] at tn
      have tn' : (T (n + 1) : ℝ) = closedOut S μ (n + 1) (p (n + 1)) + closedOut S μ (n + 1) (q (n + 1)) := by exact_mod_cast tn
      have tour : doorLadderCutsTour G p q o (n + 1) w ≤ doorLadderCutsPort G p q o (n + 1) (p (n + 1)) w + doorLadderCutsPort G p q o (n + 1) (q (n + 1)) w := min_le_left _ _
      have a1 : (1 : ℝ) ≤ closedOut S μ (n + 1) (p (n + 1)) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z2
      have a2 : (1 : ℝ) ≤ closedOut S μ (n + 1) (q (n + 1)) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z1
      have b1 := mul_le_mul_of_nonneg_left (l1 _ (Or.inl rfl)).1 (sub_nonneg.2 a1)
      have b2 := mul_le_mul_of_nonneg_left (l1 _ (Or.inr rfl)).1 (sub_nonneg.2 a2)
      have b3 : (0 : ℝ) ≤ μ s(p (n + 1), q (n + 1)) * doorLadderCutsRung p q (n + 1) w := mul_nonneg (Nat.cast_nonneg _) r0
      have t2 : (2 : ℝ) * o ≤ T (n + 1) * o := mul_le_mul_of_nonneg_right (by linarith) o0.le
      have b4 : (T (n + 1) : ℝ) * o = closedOut S μ (n + 1) (p (n + 1)) * o + closedOut S μ (n + 1) (q (n + 1)) * o := by rw [tn']; ring
      refine ⟨by linarith, fun h => ?_⟩
      have t4 : (4 : ℝ) ≤ T (n + 1) := by exact_mod_cast h
      have b5 := mul_le_mul_of_nonneg_right t4 o0.le
      linarith
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have fin := (key m le_rfl).1
  have last : 0 ≤ closedCost (S (m + 1)) μ w := (DoorLadderCutsRow.pay_last C).resolve_right fun h => h.elim (fun h => h R.last) fun h => h (hS _ le_rfl)
  rw [hD, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at fin
  simp only [hL] at fin
  rw [C.weight w, Finset.sum_range_succ (fun a => closedCost (S a) μ w)]
  linarith

end DoorLadderFullRow

end Offline

/-! ### What the robot saves in all -/

omit [DecidableEq V] in
/-- **The savings of at least three cuts.** -/
theorem doorLadderFull_saves (o0 : 0 < o) (hN : 3 ≤ N) (hg : 200 * N * g ≤ o) : 329 / 100 * o ≤ ∑ i ∈ Finset.range N, doorLadderFullSave N o g i := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
  have s2 : doorLadderFullSave (M + 3) o g (M + 2) = 13 / 20 * o := by
    unfold doorLadderFullSave; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have s1 : doorLadderFullSave (M + 3) o g (M + 1) = 13 / 20 * o := by
    unfold doorLadderFullSave; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have s0 : doorLadderFullSave (M + 3) o g 0 = 2 * o := ite_eq_left rfl
  have rest : ∑ i ∈ Finset.range M, doorLadderFullSave (M + 3) o g (i + 1) = M * -(2 * g) := by
    rw [Finset.sum_congr rfl fun i hi => show doorLadderFullSave (M + 3) o g (i + 1) = -(2 * g) by
      have := Finset.mem_range.1 hi
      unfold doorLadderFullSave; rw [ite_eq_right (by omega), ite_eq_left (by omega)], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ', s2, s1, s0, rest]
  push_cast at hg
  by_cases g0 : 0 ≤ g
  · linarith
  · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (neg_nonneg.2 (not_le.1 g0).le)
    linarith

omit [DecidableEq V] in
/-- **The bound of the robot against tours with a loss.**  At the cut of the loss the robot pays at most `doorLadderFullTop`, and a tour saves there at most twice the least link. -/
theorem DoorLadderFullRow.settle (R : DoorLadderFullRow G B N p q) (o0 : 0 < o) (g0 : 0 ≤ g) (hN : 3 ≤ N) (hg : 200 * N * g ≤ o) (hw : DoorLadderFullLim G N p q o g w) {L : ℕ → ℝ} (hL : ∀ i, L i = 0 ∨ L i = 1) (one : ∑ i ∈ Finset.range N, L i ≤ 1) :
    doorLadderFullRound G N p q o g 0 w ≤ 2 * (∑ i ∈ Finset.range N, doorLadderCutsTour G p q o i w - ∑ i ∈ Finset.range N, 2 * doorLadderCutsLeast G p q o i w * L i) + 18 / 5 * o ∧
    ((∑ i ∈ Finset.range N, L i = 0) → doorLadderFullRound G N p q o g 0 w ≤ 2 * (∑ i ∈ Finset.range N, doorLadderCutsTour G p q o i w - ∑ i ∈ Finset.range N, 2 * doorLadderCutsLeast G p q o i w * L i)) := by
  have saves := doorLadderFull_saves o0 hN hg
  have N3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have g1 := mul_le_mul_of_nonneg_right N3 g0
  have pt : ∀ j ∈ Finset.range N, min (2 * doorLadderCutsTour G p q o j w - doorLadderFullSave N o g j) (doorLadderFullTop o g j) ≤
      2 * doorLadderCutsTour G p q o j w - 2 * (2 * doorLadderCutsLeast G p q o j w * L j) - doorLadderFullSave N o g j + (3437 / 500 * o + 2 * g) * L j := fun j hj => by
    have hj := Finset.mem_range.1 hj
    rcases hL j with e | e <;> rw [e]
    · refine (min_le_left _ _).trans (by linarith)
    · refine (min_le_right _ _).trans ?_
      obtain ⟨l1, -, -⟩ := R.least o0 hw hj
      have t : 2 * doorLadderCutsLeast G p q o j w ≤ doorLadderCutsTour G p q o j w := le_min (by linarith [(l1 _ (Or.inl rfl)).2, (l1 _ (Or.inr rfl)).2]) (by linarith [(R.size o0 hw hj.le).1])
      have u : doorLadderFullTop o g j + doorLadderFullSave N o g j ≤ 3437 / 500 * o + 2 * g := by
        unfold doorLadderFullTop doorLadderFullSave
        split_ifs <;> linarith
      linarith
  have sum := Finset.sum_le_sum pt
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at sum
  have e : doorLadderFullRound G N p q o g 0 w = ∑ j ∈ Finset.range N, min (2 * doorLadderCutsTour G p q o j w - doorLadderFullSave N o g j) (doorLadderFullTop o g j) := by unfold doorLadderFullRound; rw [Finset.range_eq_Ico]
  rw [e]
  refine ⟨?_, fun z => ?_⟩
  · have := mul_le_mul_of_nonneg_left one (by linarith : 0 ≤ 3437 / 500 * o + 2 * g)
    linarith
  · rw [z] at sum; linarith

end Ladder

/-! ## The price of a ladder -/

section Price

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {o g H' : ℝ}

/-- **Every ladder is one for the robot**, whatever the kinds of its cuts are. -/
theorem doorLadderFull_row (F : MissFrame G lo N S p q H (fun _ => o) k H') (nodes : ∀ i ≤ N, S i = {p i, q i}) (rung : ∀ i, 0 < i → i < N → G.Adj (p i) (q i)) {B : Finset V} (hB : growthNodes N S ⊆ B) : DoorLadderFullRow G B N p q :=
  ⟨F.first, F.last, rung, fun i hi' => ⟨hB (growth_sub hi' S (by rw [nodes i hi']; simp)), hB (growth_sub hi' S (by rw [nodes i hi']; simp))⟩, fun i hi' => oneSidedNest_some (F.cut i hi')⟩

/-- **The price in one direction**: half of the costs of the round trip of `DoorLadderFullRow.trip`.  No walk from end to end and no closed tour costs less, and two closed tours save at most `9/5 o`. -/
theorem doorLadderFull_half (F : MissFrame G lo N S p q H (fun _ => o) k H') (N3 : 3 ≤ N) (nodes : ∀ i ≤ N, S i = {p i, q i})
    (rung : ∀ i, 0 < i → i < N → G.Adj (p i) (q i) ∧ 0 ≤ lo s(p i, q i) ∧ lo s(p i, q i) ≤ hi s(p i, q i) ∧ hi s(p i, q i) ≤ 2 * lo s(p i, q i) ∧ hi s(p i, q i) ≤ 139 / 125 * o)
    (g0 : 0 ≤ g) (small : 200 * N * g ≤ o) (high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * o + g) :
    ∃ Y, (∀ B, growthNodes N S ⊆ B → DoorLadderTrip G B lo hi (p 0) (p N) (growthNodes N S) Y) ∧ ClosedPart G lo hi (growthNodes N S) (p 0) (p N) Y Y (fun w => Y w - 9 / 5 * o) ∧
      ∀ w, GrowthOk G (growthNodes N S) lo hi w → (N * (2 * o + g) + ∑ i ∈ Finset.range N, if 0 < i then hi s(p i, q i) else 0) / 3 ≤ Y w ∧ Y w ≤ 3 * ((N * (2 * o + g) + ∑ i ∈ Finset.range N, if 0 < i then hi s(p i, q i) else 0) / 3) := by
  have o0 : 0 < o := F.pos 0 F.some
  have N3' : (3 : ℝ) ≤ N := by exact_mod_cast N3
  have go : g ≤ o / 8 := by nlinarith
  have hN := F.some
  have mem : ∀ i ≤ N, ∀ x, (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun i hi' x hx => growth_sub hi' S (by rw [nodes i hi']; simpa using hx)
  have lim : ∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorLadderFullLim G N p q o g w := fun w hw => by
    have r : ∀ i, 0 < i → i < N → 0 ≤ w s(p i, q i) ∧ w s(p i, q i) ≤ 139 / 125 * o := fun i i0 i1 => by
      obtain ⟨a, r1, -, -, r3⟩ := rung i i0 i1
      obtain ⟨h1, h2⟩ := hw _ _ ⟨a, mem i i1.le _ (Or.inl rfl), mem i i1.le _ (Or.inr rfl)⟩
      exact ⟨r1.trans h1, h2.trans r3⟩
    refine ⟨⟨fun i hi' x y hx hy a => ?_, fun i i0 i1 => ⟨(r i i0 i1).1, by linarith [(r i i0 i1).2]⟩⟩, fun i i0 i1 => (r i i0 i1).2⟩
    obtain ⟨h1, h2⟩ := hw x y ⟨a, mem i hi'.le x hx, mem _ hi' y hy⟩
    exact ⟨(F.low i hi' x y hx hy a).trans h1, h2.trans (high i hi' x y hx hy a)⟩
  have R := doorLadderFull_row F nodes (fun i i0 i1 => (rung i i0 i1).1) (subset_refl (growthNodes N S))
  have both : ∀ w, doorLadderFullCost G N p q o g 0 0 w ≤ 2 * doorLadderFullLow G N p q o 0 w ∧ doorLadderFullCost G N p q o g 0 0 w ≤ doorLadderFullRound G N p q o g 0 w := fun w =>
    ⟨(min_le_left _ _).trans (by linarith), min_le_right _ _⟩
  have run : ∀ {μ}, ClosedUse G (growthNodes N S) (p 0) (p N) μ → ClosedRun G lo N S p q H (fun _ => o) k H' μ := fun U => ⟨F, fun i hi' => by rw [nodes i hi']; simp, U⟩
  refine ⟨fun w => doorLadderFullCost G N p q o g 0 0 w / 2, fun B hB => ?_, ⟨mem 0 (Nat.zero_le _) _ (Or.inl rfl), mem N le_rfl _ (Or.inl rfl), fun w hw μ U ho => ?_, fun w hw μ U he J => ?_, fun w hw μ U he => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨W, w1, w2, w3⟩ := (doorLadderFull_row F nodes (fun i i0 i1 => (rung i i0 i1).1) hB).trip o0 g0 go
    refine ⟨W, w1, w2, fun ν => (w3 ν).mono (fun w hw => ⟨lim w fun a b h => hw.1 a b ⟨h.1, hB h.2.1, hB h.2.2⟩, fun e he => hw.2 e ?_⟩) (fun v hv => ?_) fun w _ => by linarith⟩
    · obtain ⟨v, hv, he⟩ := he
      exact ⟨v, by simpa using hv, he⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
      obtain ⟨i, hi', h⟩ := closed_nodes.1 h1
      exact Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_Icc.2 ⟨Nat.zero_le _, hi'⟩, by rwa [nodes i hi'] at h⟩, by rwa [Finset.empty_union]⟩
  · have := R.walk (run U) nodes o0 (lim w hw) hN fun i hi' => by
      rw [← Nat.not_even_iff_odd, (run U).parity hi', Nat.not_even_iff_odd]; exact ho
    linarith [(both w).1]
  · have h := R.closed (run U) nodes o0 (lim w hw) hN fun i hi' => ((run U).parity hi').2 he
    have z := DoorLadderCutsRow.no_loss (run U) J
    have := (R.settle o0 g0 N3 small (lim w hw) (fun i => by split_ifs <;> simp) (z.le.trans zero_le_one)).2 z
    linarith [(both w).2]
  · have h := R.closed (run U) nodes o0 (lim w hw) hN fun i hi' => ((run U).parity hi').2 he
    have := (R.settle o0 g0 N3 small (lim w hw) (fun i => by split_ifs <;> simp) (DoorLadderCutsRow.loss (run U))).1
    linarith [(both w).2]
  · -- the size of the price
    have hw' := lim w hw
    have part : ∀ i ∈ Finset.range N, (if 0 < i then hi s(p i, q i) else 0) / 2 ≤ doorLadderCutsRung p q i w ∧ doorLadderCutsRung p q i w ≤ (if 0 < i then hi s(p i, q i) else 0) ∧ (if 0 < i then hi s(p i, q i) else 0) ≤ 139 / 125 * o := fun i hi' => by
      have iN := Finset.mem_range.1 hi'
      by_cases i0 : 0 < i
      · obtain ⟨a, r1, -, r2, r3⟩ := rung i i0 iN
        obtain ⟨h1, h2⟩ := hw _ _ ⟨a, mem i iN.le _ (Or.inl rfl), mem i iN.le _ (Or.inr rfl)⟩
        rw [ite_eq_left i0, doorLadderCuts_rung (Or.inl ⟨rfl, rfl⟩) a.ne w]
        exact ⟨by linarith, h2, r3⟩
      · obtain rfl : i = 0 := by omega
        rw [ite_eq_right i0, show doorLadderCutsRung p q 0 w = 0 from ite_eq_left F.first]
        exact ⟨by norm_num, le_rfl, by positivity⟩
    have cut := fun i (hi' : i ∈ Finset.range N) => R.least o0 hw' (Finset.mem_range.1 hi')
    have a1 := Finset.sum_le_sum fun i hi' => (part i hi').1
    have a2 := Finset.sum_le_sum fun i hi' => (part i hi').2.1
    have a3 := Finset.sum_le_card_nsmul _ _ _ fun i hi' => (part i hi').2.2
    have b1 := Finset.card_nsmul_le_sum _ _ _ fun i hi' => (cut i hi').2.1
    have b2 := Finset.sum_le_card_nsmul _ _ _ fun i hi' => (cut i hi').2.2
    have c1 := Finset.sum_le_card_nsmul _ _ _ fun i (hi' : i ∈ Finset.range N) => (R.gain o0 hw' (Finset.mem_range.1 hi')).2
    have c2 := Finset.sum_nonneg fun i (hi' : i ∈ Finset.range N) => (R.gain o0 hw' (Finset.mem_range.1 hi')).1
    have t1 : ∑ i ∈ Finset.range N, (4 * o - doorLadderFullSave N o g i) ≤ ∑ i ∈ Finset.range N, min (2 * doorLadderCutsTour G p q o i w - doorLadderFullSave N o g i) (doorLadderFullTop o g i) := Finset.sum_le_sum fun i hi' => by
      obtain ⟨c1, c2, -⟩ := cut i hi'
      have := (R.size o0 hw' (Finset.mem_range.1 hi').le).1
      have t : 2 * o ≤ doorLadderCutsTour G p q o i w := le_min (by linarith [(c1 _ (Or.inl rfl)).1, (c1 _ (Or.inr rfl)).1]) (by linarith)
      refine le_min (by linarith) ?_
      unfold doorLadderFullSave doorLadderFullTop
      split_ifs <;> linarith
    have s1 : ∑ i ∈ Finset.range N, doorLadderFullSave N o g i ≤ N * (13 / 20 * o) + 27 / 20 * o := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [Finset.sum_range_succ', show doorLadderFullSave (m + 1) o g 0 = 2 * o from ite_eq_left rfl]
      have := Finset.sum_le_card_nsmul (Finset.range m) (fun i => doorLadderFullSave (m + 1) o g (i + 1)) (13 / 20 * o) fun i _ => doorLadderFull_save_le o0 g0 (Nat.succ_pos i)
      rw [Finset.card_range, nsmul_eq_mul] at this
      push_cast; linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at t1
    rw [Finset.card_range, nsmul_eq_mul] at a3 b1 b2 c1
    rw [← Finset.sum_div] at a1
    have low : doorLadderFullLow G N p q o 0 w = ∑ i ∈ Finset.range N, doorLadderCutsRung p q i w + ∑ i ∈ Finset.range N, doorLadderCutsLeast G p q o i w - ∑ i ∈ Finset.range N, doorLadderFullGain G p q o i w := by
      unfold doorLadderFullLow; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.range_eq_Ico]
    have round : doorLadderFullRound G N p q o g 0 w = ∑ i ∈ Finset.range N, min (2 * doorLadderCutsTour G p q o i w - doorLadderFullSave N o g i) (doorLadderFullTop o g i) := by
      unfold doorLadderFullRound; rw [Finset.range_eq_Ico]
    have No := mul_le_mul_of_nonneg_right N3' o0.le
    have Ng := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) g0
    constructor
    · have : 2 * ((N * (2 * o + g) + ∑ i ∈ Finset.range N, if 0 < i then hi s(p i, q i) else 0) / 3) ≤ doorLadderFullCost G N p q o g 0 0 w := by
        unfold doorLadderFullCost
        rw [low, round]
        exact le_min (by linarith) (by linarith)
      linarith
    · have := (both w).1
      rw [low] at this
      linarith

/-- **Every ladder of single links with at least three cuts has a price**, whatever the kinds of its cuts are: full, with three links, pairs, `into`, `out` or single, in any number and order.  It is the larger one of the prices in the two directions. -/
theorem doorLadderFull_part (F : MissFrame G lo N S p q H (fun _ => o) k H') (N3 : 3 ≤ N) (nodes : ∀ i ≤ N, S i = {p i, q i})
    (rung : ∀ i, 0 < i → i < N → G.Adj (p i) (q i) ∧ 0 ≤ lo s(p i, q i) ∧ lo s(p i, q i) ≤ hi s(p i, q i) ∧ hi s(p i, q i) ≤ 2 * lo s(p i, q i) ∧ hi s(p i, q i) ≤ 139 / 125 * o)
    (g0 : 0 ≤ g) (small : 200 * N * g ≤ o) (high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * o + g) :
    ∃ X τ, DoorLadderPart G lo hi (growthNodes N S) (p 0) (p N) (9 / 5 * o) X τ := by
  have o0 : 0 < o := F.pos 0 F.some
  obtain ⟨Y, a1, a2, a3⟩ := doorLadderFull_half F N3 nodes rung g0 small high
  obtain ⟨Z, b1, b2, b3⟩ := doorLadderFull_half (g := g) (hi := hi) (doorRuns_frame_rev F) N3 (fun i _ => by rw [nodes _ (Nat.sub_le _ _), Finset.pair_comm])
    (fun i i0 i1 => by
      obtain ⟨r1, r2, r3, r4, r5⟩ := rung (N - i) (by omega) (by omega)
      rw [Sym2.eq_swap (a := q (N - i))]
      exact ⟨r1.symm, r2, r3, r4, r5⟩) g0 small fun i hi' x y hx hy a => by
        rw [Sym2.eq_swap]
        rw [show N - i = N - 1 - i + 1 by omega] at hx
        rw [show N - (i + 1) = N - 1 - i by omega] at hy
        exact high _ (by omega) y x hy.symm hx.symm a.symm
  have e : ∑ i ∈ Finset.range N, (if 0 < i then hi s(q (N - i), p (N - i)) else 0) = ∑ i ∈ Finset.range N, if 0 < i then hi s(p i, q i) else 0 := by
    rw [← doorGrowth_sum_rev N fun i => hi s(p i, q i)]
    exact Finset.sum_congr rfl fun i _ => by rw [Sym2.eq_swap]
  rw [firstLinks_nodes_rev] at b1 b2 b3
  simp only [Nat.sub_zero, Nat.sub_self, e] at b1 b2 b3
  rw [← F.last, ← F.first] at b1 b2
  refine ⟨fun w => max (Y w) (Z w), _, by positivity, doorGrowth_max a2 (doorGrowth_swap b2), fun B hB => (a1 B hB).mono fun w _ => le_max_left _ _, fun B hB => (b1 B hB).mono fun w _ => le_max_right _ _, ?_, fun w hw => ⟨(a3 w hw).1.trans (le_max_left _ _), max_le (a3 w hw).2 (b3 w hw).2⟩⟩
  have : 0 ≤ ∑ i ∈ Finset.range N, if 0 < i then hi s(p i, q i) else 0 := Finset.sum_nonneg fun i hi' => by
    split_ifs with i0
    · obtain ⟨-, r1, r2, -⟩ := rung i i0 (Finset.mem_range.1 hi')
      exact r1.trans r2
    · exact le_rfl
  positivity

end Price

/-! ## Boxes, trees and the strategy -/

section Boxes

variable {Ord : ℕ → (ℕ → MissKind) → Prop} {M : ℕ} {X : Fin M → GrowthBox} {o o₁ o' E' g : ℝ} {E : Fin M → ℝ}

/-- **Trees with growth at least `9/5` and ladders with any inner cuts.**  `old`: a tree of `EstimatesDoorLadderCuts`.  `ladder`: a ladder of `M ≥ 2` boxes that are single links (`link`); its cuts are of any kind that `DoorPairsPattern Ord` allows, full cuts and cuts with three links among them; the links of its cuts lie in `[o, 2 o + g]` with `200 (M + 1) g ≤ o`.
`row`: a row of any length whose savings fit; neighbours save at most `2 o` together. -/
inductive DoorLadderFullTree (Ord : ℕ → (ℕ → MissKind) → Prop) : ℝ → ℝ → GrowthBox → Prop
  | old {o E : ℝ} {X : GrowthBox} (h : DoorLadderCutsTree Ord o E X) : DoorLadderFullTree Ord o E X
  | flip {o E : ℝ} {X : GrowthBox} (h : DoorLadderFullTree Ord o E X) : DoorLadderFullTree Ord o E (oneSidedFlip X)
  | ladder {M : ℕ} {X : Fin M → GrowthBox} {o₁ o o' g : ℝ} (M2 : 2 ≤ M) (h1 : 0 < o₁) (h0 : 0 < o) (le : o₁ ≤ o) (h : ∀ j, DoorPairsTree Ord o₁ (X j)) (link : ∀ j (v : (X j).V), v = (X j).port false ∨ v = (X j).port true)
      {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) (g0 : 0 ≤ g) (hg : ∀ e, 2 * (c e * o) ≤ 2 * o + g) (small : 200 * (M + 1) * g ≤ o) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ) (ho : 9 / 5 * o ≤ o') : DoorLadderFullTree Ord o' (9 / 5 * o) (missBox X o c κ)
  | row {M : ℕ} {X : Fin M → GrowthBox} {E : Fin M → ℝ} {o₁ o o' E' : ℝ} (M1 : 1 ≤ M) (h1 : 0 < o₁) (h0 : 0 < o) (le : o₁ ≤ o) (h : ∀ j, DoorLadderFullTree Ord o₁ (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind}
      (hκ : DoorPairsPattern Ord M κ) (near : ∀ i < M + 1, doorClosedAt E i + doorClosedAt E (i + 1) ≤ 2 * o) (cap : ∀ j, E j ≤ 6 / 5 * o) (fit : DoorGrowthSaves (M + 1) o (doorClosedAt E) E') (ho : 9 / 5 * o ≤ o') : DoorLadderFullTree Ord o' E' (missBox X o c κ)

theorem DoorLadderFullTree.pairs {X : GrowthBox} {E : ℝ} (h : DoorLadderFullTree Ord o E X) : DoorPairsTree Ord o X := by
  induction h with
  | old h => exact h.pairs
  | flip _ ih => exact .flip ih
  | ladder _ _ h0 le h _ hc _ _ _ hκ ho => exact .row h0 (fun j => doorLadder_pairs_mono (h j) le) hc hκ ho
  | row _ _ h0 le _ hc hκ _ _ _ ho ih => exact .row h0 (fun j => doorLadder_pairs_mono (ih j) le) hc hκ ho

/-- **Every tree has a price**, and so has every copy of it. -/
theorem DoorLadderFullTree.box {X : GrowthBox} {E : ℝ} (h : DoorLadderFullTree Ord o E X) : DoorLadderCutsBox X o E := by
  induction h with
  | old h => exact h.box
  | @flip o E X _ ih =>
    intro V _ G lo hi f hf
    exact (ih G lo hi f hf).flip
  | @ladder M X o₁ o o' g M2 h1 h0 le h link c hc g0 hg small κ hκ ho =>
    intro V _ G lo hi (F : GrowthSum X ↪ V) hF
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).good.2.2) h0 hc hκ ho
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have two : ∀ i ≤ M + 1, S i = {firstDoor X false i, firstDoor X true i} := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0]; simp [firstLinks_door_zero]
      · rw [e1]; simp [firstLinks_door_last]
      · obtain ⟨f, f1, f2, f3, -⟩ := parts j
        let fj := (X j).fin
        rw [f1, f2, f3]
        ext v
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨x, e⟩ => (link j x).imp (fun h => by rw [← e, h]) fun h => by rw [← e, h], fun h => h.elim (fun h => ⟨_, h.symm⟩) fun h => ⟨_, h.symm⟩⟩
    have mem : ∀ i ≤ M + 1, firstDoor X false i ∈ S i ∧ firstDoor X true i ∈ S i := fun i hi => by rw [two i hi]; simp
    have two' : ∀ i ≤ M + 1, (S i).map F = {F (firstDoor X false i), F (firstDoor X true i)} := fun i hi => by rw [two i hi, Finset.map_insert, Finset.map_singleton]
    have Z := K.old.copy F (G' := G) (lo' := lo) (hi' := hi) mem fun x _ y _ => hF x y
    have port : ∀ i (x : V), (x = F (firstDoor X false i) ∨ x = F (firstDoor X true i)) → ∃ x', (x' = firstDoor X false i ∨ x' = firstDoor X true i) ∧ x = F x' := fun i x hx => hx.elim (fun e => ⟨_, Or.inl rfl, e⟩) fun e => ⟨_, Or.inr rfl, e⟩
    have rung : ∀ i, 0 < i → i < M + 1 → G.Adj (F (firstDoor X false i)) (F (firstDoor X true i)) ∧ 0 ≤ lo s(F (firstDoor X false i), F (firstDoor X true i)) ∧ lo s(F (firstDoor X false i), F (firstDoor X true i)) ≤ hi s(F (firstDoor X false i), F (firstDoor X true i)) ∧
        hi s(F (firstDoor X false i), F (firstDoor X true i)) ≤ 2 * lo s(F (firstDoor X false i), F (firstDoor X true i)) ∧ hi s(F (firstDoor X false i), F (firstDoor X true i)) ≤ 139 / 125 * o := fun i i0 i1 => by
      obtain ⟨j, rfl⟩ : ∃ j : Fin M, i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
      obtain ⟨f, -, f2, f3, f4⟩ := parts j
      obtain ⟨a, b⟩ := doorLadderCuts_link (h j) (link j)
      obtain ⟨r1, r2, r3⟩ := (h j).good.2.1 _ _ a
      obtain ⟨c1, c2⟩ := doorLadderCuts_box_parts hF f4 ((X j).port false) ((X j).port true)
      obtain ⟨c3, c4⟩ := c2 a
      rw [f2, f3]
      have b' : 10 / 9 * fullCutsBand * o₁ ≤ 139 / 125 * o := by unfold fullCutsBand; linarith
      refine ⟨c1.2 a, ?_⟩
      rw [show lo s(F (f ((X j).port false)), F (f ((X j).port true))) = _ from c3, show hi s(F (f ((X j).port false)), F (f ((X j).port true))) = _ from c4]
      exact ⟨r1.le, r2, r3, b.trans b'⟩
    have high : ∀ i < M + 1, ∀ x y, (x = F (firstDoor X false i) ∨ x = F (firstDoor X true i)) → (y = F (firstDoor X false (i + 1)) ∨ y = F (firstDoor X true (i + 1))) → G.Adj x y → hi s(x, y) ≤ 2 * o + g := fun i hi' x y hx hy a => by
      obtain ⟨x, hx', rfl⟩ := port i x hx
      obtain ⟨y, hy', rfl⟩ := port (i + 1) y hy
      obtain ⟨h1, h2⟩ := hF x y
      have px : growthPos x = i := by rcases hx' with rfl | rfl <;> exact (firstLinks_door_pos _ hi'.le).1
      have py : growthPos y = i + 1 := by rcases hy' with rfl | rfl <;> exact (firstLinks_door_pos _ hi').1
      exact ((h2 (h1.1 a)).2.trans (mixedGlue_out (fun j => (X j).hi) (fun e => 2 * (c e * o)) (by omega : growthPos x ≠ growthPos y))).trans_le (hg _)
    obtain ⟨Y, τ, P⟩ := doorLadderFull_part (g := g) Z.frame (by omega) two' rung g0 (by push_cast; exact small) high
    have u : (growthNodes (M + 1) fun i => (S i).map F) = (@Finset.univ _ (missBox X o c κ).fin).map F := by
      rw [← nodes]; exact (firstLinks_nodes_map F (M + 1) S).symm
    rw [u, firstLinks_door_zero, firstLinks_door_last] at P
    exact ⟨Y, τ, _, P, le_rfl, Or.inl ho⟩
  | @row M X E o₁ o o' E' M1 h1 h0 le h c hc κ hκ near cap fit ho ih =>
    intro V _ G lo hi (F : GrowthSum X ↪ V) hF
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ ho
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have mem : ∀ i ≤ M + 1, firstDoor X false i ∈ S i ∧ firstDoor X true i ∈ S i := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0]; simp [firstLinks_door_zero]
      · rw [e1]; simp [firstLinks_door_last]
      · obtain ⟨f, f1, f2, f3, -⟩ := parts j
        let fj := (X j).fin
        rw [f1, f2, f3]; simp
    have Z := K.old.copy F (G' := G) (lo' := lo) (hi' := hi) mem fun x _ y _ => hF x y
    have ex : ∀ i, ∃ Y t e', i ≤ M + 1 → DoorLadderPart G lo hi ((S i).map F) (F (firstDoor X false i)) (F (firstDoor X true i)) e' Y t ∧ e' ≤ doorClosedAt E i := fun i => by
      by_cases hi' : i ≤ M + 1
      · obtain ⟨Y, t, e', h1, h2, -⟩ := doorLadderCuts_box_part ih h1 e0 e1 parts hF hi'; exact ⟨Y, t, e', fun _ => ⟨h1, h2⟩⟩
      · exact ⟨fun _ => 0, 0, 0, fun h => absurd h hi'⟩
    choose Y t e' hP using ex
    obtain ⟨W, τ, P⟩ := doorLadder_row Z.frame Z.high (fun i hi' => (hP i hi').1) (fun i hi' => (hP i hi').2) near (fun i _ => by
      unfold doorClosedAt
      split_ifs
      · exact cap _
      · positivity) fit
    have u : (growthNodes (M + 1) fun i => (S i).map F) = (@Finset.univ _ (missBox X o c κ).fin).map F := by
      rw [← nodes]; exact (firstLinks_nodes_map F (M + 1) S).symm
    rw [u, firstLinks_door_zero, firstLinks_door_last] at P
    exact ⟨W, τ, _, P, le_rfl, Or.inl ((fit.long (by omega)).trans ho)⟩

/-- **Every copy of a row at the root has a plan with the ratio `fullCutsRatio`.** -/
theorem doorLadderFull_root_plan (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorLadderFullTree Ord o (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) {m : ℕ} (e : (missBox X o c κ).V ≃ Fin m)
    {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ (missBox X o c κ).G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = (missBox X o c κ).lo s(a, b) ∧ hi s(e a, e b) = (missBox X o c κ).hi s(a, b)) :
    ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e ((missBox X o c κ).port false)) (e ((missBox X o c κ).port true)) fullCutsRatio T := by
  obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ.kinds (le_refl (9 / 5 * o))
  let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
  have hF : DoorLadderCutsCopy (missBox X o c κ) G lo hi e.toEmbedding := fun x y => ⟨h1 x y, fun _ => h2 x y⟩
  have R := fun i (hi' : i ≤ M + 1) => doorLadderCuts_box_part (fun j => (h j).box) h0 e0 e1 parts hF hi'
  have nest : ∀ i ≤ M + 1, DoorPairsNest Ord G lo hi ((S i).map e.toEmbedding) (e (firstDoor X false i)) (e (firstDoor X true i)) o := fun i hi' => doorLadderCuts_box_nest (fun j => (h j).pairs) h0 e0 e1 parts hF hi'
  have mem : ∀ i ≤ M + 1, firstDoor X false i ∈ S i ∧ firstDoor X true i ∈ S i := fun i hi' =>
    ⟨(Finset.mem_map' e.toEmbedding).1 (nest i hi').mem.1, (Finset.mem_map' e.toEmbedding).1 (nest i hi').mem.2⟩
  have Z := K.old.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) mem fun x _ y _ => hF x y
  have hs : OneSidedMixSpan G lo hi := fun a b hab => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨a1, a2, a3⟩ := doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc a b ((h1 a b).1 hab)
    rw [(h2 a b).1, (h2 a b).2]
    exact ⟨a1, a2, by linarith⟩
  have M1 := hκ.some
  have leg := doorShort_row_leg (Q := DoorLadderFit G lo hi o) (fun h => h.flip) (fun h => h.1) (fun Y M0 h => doorLadder_run Y M0 h) hs ⟨Z.frame, Z.high, fun i i0 i1 e' => K.two i i0 i1 (e.injective e'), trivial⟩ (by omega) hκ.first hκ.final
    (fun i i0 i1 => hκ.inner i i0 (by omega)) (by simp only [e0]; exact Finset.map_singleton _ _) (by simp only [e1]; exact Finset.map_singleton _ _) (fun i hi' => (nest i hi').mem) fun i _ i2 => by
      obtain ⟨Z, τ, e, h1, -, h3⟩ := R i i2.le
      exact ⟨(nest i i2.le).good snd hs, Z, τ, e, h1, h3.imp_right fun h => h o le_rfl⟩
  have P := leg.plan
  have u : (growthNodes (M + 1) fun i => (S i).map e.toEmbedding) = Finset.univ := by
    refine (firstLinks_nodes_map (V := (missBox X o c κ).V) e.toEmbedding (M + 1) S).symm.trans ?_
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, iff_true]
    exact ⟨e.symm v, nodes.ge (@Finset.mem_univ _ fR _), e.apply_symm_apply v⟩
  rw [u, firstLinks_door_zero, firstLinks_door_last] at P
  exact P

/-- **Chains of two-door runs of every length `M ≥ 1`, at the root, over these trees.**  As `doorLadderCuts_tree`, but the trees may contain ladders of any length with any cuts inside, full cuts and cuts with three links among them (`DoorLadderFullTree`).
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorLadderFull_tree (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorLadderFullTree Ord o (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) :
    (∃ K : Known, FirstCopy (missBox X o c κ) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (missBox X o c κ) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  refine ⟨doorPairs_known_of (doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc) (fun h => by cases h) (fun e _ _ _ h1 h2 => ?_) (rowLengths_link _ _ _), fun I hI => ?_⟩
  · obtain ⟨T, hT⟩ := doorLadderFull_root_plan snd h0 h hc hκ e h1 h2
    exact ⟨T, hT.tour⟩
  · refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
    obtain ⟨e, h1, h2, h3, h4⟩ := hI
    obtain ⟨T, hT⟩ := doorLadderFull_root_plan snd h0 h hc hκ e h1 h2
    rw [← h3, ← h4] at hT
    have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
      funext a b; simp [BranchLink]
    have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
      ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
    exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **Every ladder of `2` single links or more at growth `9/5` is such a tree**, whatever its inner cuts are, at any length if the factors `c` of the cuts are `1`, and up to `10^7` links with any factors up to `1 + 10^-10`.
The order of the kinds has to be one that `DoorPairsPattern` allows, and the links of the ladder may be as light as they like. -/
theorem doorLadderFull_tree_links (h1 : 0 < o₁) (h0 : 0 < o) (le : o₁ ≤ o) (h : ∀ j, DoorPairsTree Ord o₁ (X j)) (link : ∀ j (v : (X j).V), v = (X j).port false ∨ v = (X j).port true)
    {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) (M2 : 2 ≤ M) (hM : (∀ e, c e = 1) ∨ M ≤ 10 ^ 7) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ) (ho : 9 / 5 * o ≤ o') :
    DoorLadderFullTree Ord o' (9 / 5 * o) (missBox X o c κ) := by
  rcases hM with one | M8
  · exact .ladder (g := 0) M2 h1 h0 le h link hc le_rfl (fun e => by rw [one e]; linarith) (by rw [mul_zero]; exact h0.le) hκ ho
  · have M8 : (M : ℝ) ≤ 10 ^ 7 := by exact_mod_cast M8
    refine .ladder (g := 1 / 5000000000 * o) M2 h1 h0 le h link hc (by positivity) (fun e => ?_) ?_ hκ ho
    · have := mul_le_mul_of_nonneg_right (hc e).2 h0.le
      unfold fullCutsBand at this
      linarith
    · have := mul_le_mul_of_nonneg_right M8 h0.le
      linarith

/-- **A row over such trees is one** if at most `7` boxes save more than `o` and no two neighbours save more than `2 o` together.  If no box saves more than `o` nothing else is asked. -/
theorem doorLadderFull_tree_row (M1 : 1 ≤ M) (h0 : 0 < o) (h : ∀ j, DoorLadderFullTree Ord o (E j) (X j)) (hE : ∀ j, E j ≤ 10 / 9 * fullCutsBand * o) (J : Finset (Fin M)) (hJ : J.card ≤ 7) (hD : ∀ j ∉ J, E j ≤ o) (near : ∀ i < M + 1, doorClosedAt E i + doorClosedAt E (i + 1) ≤ 2 * o)
    {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ) (ho : 9 / 5 * o ≤ o') : DoorLadderFullTree Ord o' (9 / 5 * o) (missBox X o c κ) := by
  have fit := doorClosed_few h0 hE J hJ hD
  rw [show doorGrowthDrop (M + 1) o = 9 / 5 * o from ite_eq_right (by omega)] at fit
  exact .row M1 h0 h0 le_rfl h hc hκ near (fun j => (hE j).trans (mul_le_mul_of_nonneg_right (by unfold fullCutsBand; norm_num) h0.le)) fit ho

/-- **These trees occur**: a ladder of any number `m ≥ 2` of single links `[1, 2]` with cuts `[o, 2 o]`, `o ≥ 9/5`, full cuts at its ends, and inside any word of full cuts, cuts with three links, pairs and `into` cuts, or any word of full cuts, cuts with three links, pairs and `out` cuts.  It stands `n + 1` levels below a root run of `M ≥ 2` parts: the `n` levels between are rows of any lengths `m' i ≥ 1` with any cuts that `DoorPairsPattern` allows, at growth `9/5` or more. -/
theorem doorLadderFull_exists {o : ℕ → ℝ} (g0 : 9 / 5 ≤ o 0) (g1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {m : ℕ} (m2 : 2 ≤ m) {κ₀ : ℕ → MissKind} (k0 : κ₀ 0 = .full) (k1 : κ₀ m = .full)
    (kind : (∀ i, 0 < i → i < m → κ₀ i ≠ .out ∧ κ₀ i ≠ .one) ∨ ∀ i, 0 < i → i < m → κ₀ i ≠ .into ∧ κ₀ i ≠ .one) {m' : ℕ → ℕ} (m1 : ∀ n, 1 ≤ m' n) {κ₁ : ℕ → ℕ → MissKind} (h₁ : ∀ n, DoorPairsPattern DoorNoFullOrder (m' n) (κ₁ n)) (hM : 2 ≤ M) (n : ℕ) :
    ∃ Y : ℕ → GrowthBox, Y 0 = missBox (fun _ : Fin m => oneSidedBase) (o 0) (fun _ => 1) κ₀ ∧ (∀ i, Y (i + 1) = missBox (fun _ : Fin (m' i) => Y i) (o (i + 1)) (fun _ => 1) (κ₁ i)) ∧ (∀ i, DoorLadderFullTree DoorNoFullOrder (o (i + 1)) (9 / 5 * o i) (Y i)) ∧
    ∃ κ : ℕ → MissKind, DoorShortPattern M κ ∧ (∀ i, 0 < i → i < M → κ i = .pair) ∧
    ∃ K : Known, FirstCopy (missBox (fun _ : Fin M => Y n) (o (n + 1)) (fun _ => 1) κ) K ∧ K.vartheta = 2 ∧ ∀ I : Instance, I.known = K → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have snd := doorNoFull_sound
  have pos := rowLengths_pos g0 g1
  obtain ⟨z1, -, -⟩ := doorClosed_tree_few (Ord := DoorNoFullOrder) (M := 0) (X := fun j => j.elim0) (E := fun j => j.elim0) (o' := o 0) one_pos (fun j => j.elim0) (fun j => j.elim0) ∅ (by simp) (fun j => j.elim0) (c := fun _ => 1) (fun _ => rowLengths_one) (κ := fun _ => .full) ⟨fun _ _ => Or.inl rfl, snd.full _⟩ (by rw [mul_one]; exact g0)
  -- without `out` cuts, or without `into` cuts, no run has a door at both ends
  have pat₀ : DoorPairsPattern DoorNoFullOrder m κ₀ := by
    have val : ∀ i ≤ m, κ₀ i = .full ∨ 0 < i ∧ i < m := fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact Or.inl k0
      rcases hi.eq_or_lt with rfl | i1
      exacts [Or.inl k1, Or.inr ⟨i0, i1⟩]
    rcases kind with kind | kind
    · have v : ∀ i ≤ m, κ₀ i ≠ .out ∧ κ₀ i ≠ .one := fun i hi => by
        rcases val i hi with h | ⟨i0, i1⟩
        · rw [h]; exact ⟨nofun, nofun⟩
        · exact kind i i0 i1
      exact doorNoFull_pattern k0 k1 (Or.inl fun i hi => (v i hi).1) fun i j hj r => (r.2.1.elim (v j hj).2 (v j hj).1).elim
    · have v : ∀ i ≤ m, κ₀ i ≠ .into ∧ κ₀ i ≠ .one := fun i hi => by
        rcases val i hi with h | ⟨i0, i1⟩
        · rw [h]; exact ⟨nofun, nofun⟩
        · exact kind i i0 i1
      exact doorNoFull_pattern k0 k1 (Or.inr fun i hi => (v i hi).1) fun i j hj r => (r.1.elim (v i (by have := r.2.2.1; omega)).2 (v i (by have := r.2.2.1; omega)).1).elim
  let Y : ℕ → GrowthBox := fun n => Nat.rec (missBox (fun _ : Fin m => oneSidedBase) (o 0) (fun _ => 1) κ₀) (fun i Z => missBox (fun _ : Fin (m' i) => Z) (o (i + 1)) (fun _ => 1) (κ₁ i)) n
  have tree : ∀ n, DoorLadderFullTree DoorNoFullOrder (o (n + 1)) (9 / 5 * o n) (Y n) := fun n => by
    induction n with
    | zero =>
      refine doorLadderFull_tree_links (X := fun _ : Fin m => oneSidedBase) (pos 0) (pos 0) le_rfl (fun _ => z1.pairs) (fun _ v => ?_) (c := fun _ => 1) (fun _ => rowLengths_one) m2 (Or.inl fun _ => rfl) pat₀ (g1 0)
      rcases v with (b | ⟨j, -⟩)
      · cases b
        exacts [Or.inl rfl, Or.inr rfl]
      · exact j.elim0
    | succ n ih =>
      have op := pos (n + 1)
      have b1 : o (n + 1) ≤ 10 / 9 * fullCutsBand * o (n + 1) := le_mul_of_one_le_left op.le (by unfold fullCutsBand; norm_num)
      have le : ∀ i, doorClosedAt (fun _ : Fin (m' n) => 9 / 5 * o n) i ≤ o (n + 1) := fun i => by
        unfold doorClosedAt
        split_ifs
        exacts [g1 n, op.le]
      exact doorLadderFull_tree_row (X := fun _ : Fin (m' n) => Y n) (m1 _) op (fun _ => ih) (fun _ => (g1 n).trans b1) ∅ (by simp) (fun _ _ => g1 n) (fun i _ => by linarith [le i, le (i + 1)]) (c := fun _ => 1) (fun _ => rowLengths_one) (h₁ n) (g1 (n + 1))
  obtain ⟨κ, a0, a1, a2⟩ : ∃ κ : ℕ → MissKind, κ 0 = .into ∧ κ M = .out ∧ ∀ i, 0 < i → i < M → κ i = .pair :=
    ⟨fun i => if i = 0 then .into else if i = M then .out else .pair, by simp, by simp [show M ≠ 0 by omega], fun i i0 i1 => by simp [show i ≠ 0 by omega, show i ≠ M by omega]⟩
  have pat : DoorShortPattern M κ := ⟨by omega, a0, a1, fun i i0 i1 => Or.inl (Or.inr (Or.inl (a2 i i0 i1)))⟩
  obtain ⟨⟨K, K1, K2⟩, r⟩ := doorLadderFull_tree (X := fun _ : Fin M => Y n) (E := fun _ => 9 / 5 * o n) snd (pos (n + 1)) (fun _ => tree n) (c := fun _ => 1) (fun _ => rowLengths_one) pat
  exact ⟨Y, rfl, fun _ => rfl, tree, κ, pat, a2, K, K1, K2, fun I hI => r I (hI ▸ K1)⟩

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorLadderFull_no_family (snd : DoorPairsSound Ord) {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (M : ℕ) (X : Fin M → GrowthBox) (E : Fin M → ℝ) (o : ℝ) (c : Sym2 (GrowthSum X) → ℝ) (κ : ℕ → MissKind),
    0 < o ∧ (∀ j, DoorLadderFullTree Ord o (E j) (X j)) ∧ (∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) ∧ DoorShortPattern M κ ∧ FirstCopy (missBox X o c κ) I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨M, X, E, o, c, κ, h0, h1, h2, h3, h4⟩, h5⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h5.trans ((doorLadderFull_tree snd h0 h1 h2 h3).2 I h4)

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorLadderFull
