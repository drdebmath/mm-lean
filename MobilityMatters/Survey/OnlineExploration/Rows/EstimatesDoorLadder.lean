module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorClosed

@[expose] public section

/-!
# Online exploration, variant `estimates`: long ladders of single links as parts at growth `9/5`, with the ring as their price, at `ϑ = 2`

Hub task #7703 (continues #7696, `EstimatesDoorClosed`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.

`EstimatesDoorClosed` shows that its price `X` fails for long ladders of single links, and leaves open what replaces it.  **Here a price is found for ladders whose inner cuts are pairs, the kind of ladder that refutes `X`: half the ring.**  So these ladders do not force a ratio near `2`.

`o` is the lower end of the cuts of a row, `M` the number of its boxes, `N = M + 1` that of its cuts, `β = 1 + 10^-10`.  A *ladder* is a row whose boxes are single links.  A *pair* is a cut of two links without a common port.

## Results

1. **The ring is a price** (`doorLadder_ring`): the inner cuts are pairs, the end cuts full, the links of the cuts lie in `[o, t o]` with `t ≤ 2 β`, link `i` of the ladder weighs at least `ℓ i`, with `0 ≤ ℓ i ≤ 5/9 o`, `N ≥ 7`, and `N (t - 1) o ≤ 2 ∑ ℓ i`.
   Then the robot goes out and back for twice the price, and no walk from port to port and no closed tour is below the price; two closed tours are not below it either.
2. **At growth `9/5` this holds for every such ladder of `9` links or more** with factors `1` (intervals `[o, 2 o]`), and of `10` links or more with any factors in `[1, β]` (`doorLadder_tree_links`).  Up to `8` links the price `X` of `EstimatesDoorGrowth` works.  So with pairs inside, factors `1` and growth exactly `9/5` no length is left.
3. **Rows over such ladders have a price again**, at any depth and length (`doorLadder_row`, `DoorLadderNest.part`), if the savings fit as in `EstimatesDoorClosed` and neighbours save at most `2 o` together.
4. **Runs at the root over such trees** (`doorLadder_run`, `doorLadder_tree`): ratio at most `2 - 1/(1.5 · 10^11)`.  Any number of ladders may stand directly inside the root run, beside any other parts of `DoorLadderTree`.
5. **They occur over levels of every depth, with rows of any lengths `m n`, the ladders on the lowest level included** (`doorLadder_exists`); `doorClosed_exists` needs `m 0 ≤ 7`.
6. **No family of the instances of 4. proves row E2 at `ϑ = 2`** (`doorLadder_no_family`).
7. **The price `X` fails from `13` cuts on**, that is `12` links, not only from `16` cuts (`doorLadder_low`): a closed tour costs at least `(2 M - 23)/18` less than the row.

## Why it works

*The robot goes round the ring, whatever it sees*: out along one side, home along the other.  It pays every side link once, and no link of the parts.  It never has to close the ring early, so it does not matter that it does not see the link at the other port.
*Offline, from port to port*, every cut costs at least its least link `m`, and every part is passed.  At a pair the two links together cost at most `2 m + (t - 1) o`.  So the ring costs at most `N (t - 1) o` more than twice the cuts, and this is what the lower ends of the links of the parts pay, twice.
With links `≥ 5/9 o` and `t = 2` this reads `N ≤ 10/9 (N - 1)`, that is `N ≥ 10`.
*Closed tours* pass every cut twice, but for one that two closed tours may leave out.  Since the parts are counted with their lower ends only, at most `5/9 o`, the second passages pay for all parts and for the cut that is left out.  This is why the savings against this price are `0`.
*Rows above.*  On the ring the robot has not seen all nodes when it arrives at the far port.  `DoorLadderTrip` allows this: the way back visits the rest.  Then the robot may still choose the least link of the next cut: it knows the links at both ports when it stands at the far one.
The discount of `DoorGrowthPrice` for two links into one port needs a way out that visits all nodes, so it is not used here (`d = 0`); in its place neighbours may save at most `2 o` together, which is only a condition beside boxes that save more than `o`, that is, beside single links.

All bounds are proved; no computation, search or simulation was used for this file.

## Status

"Sound" is `DoorPairsSound Ord`.  "Fit" is `DoorGrowthSaves N o e E`.  "Near" is `e i + e (i + 1) ≤ 2 o` for all `i < N`.  "Frame" is `MissFrame` with one lower end `o`.  "Least" is `DoorGrowthPrice` with `d = 0`.  "Trips" are `DoorLadderTrip` in both directions.

| Source | Lean | Status |
|---|---|---|
| (none) what a walk has seen; two walks, the second one with all weights that the first one has seen | `doorLadder_seen`, `doorLadder_seen_eq`, `doorLadder_same`, `doorLadder_glue`, `doorLadder_then` | PROVED (hypotheses: a link at a node of the walk; equal weights there; online walks that fit together) |
| (none) trips: larger price, round trip, those of `EstimatesDoorGrowth` | `DoorLadderTrip.mono`, `DoorLadderTrip.round`, `doorLadder_trip_of` | PROVED (hypotheses: a trip; for the first a larger price; for the last a `DoorGrowthTrip`) |
| (none) least links, from both ends | `doorLadder_least`, `doorLadder_least_rev` | PROVED (hypotheses: least) |
| (none) **trips through a row over the least links** | `doorLadder_tail`, `doorLadder_trips` | PROVED (hypotheses: parts in `B` with their ports, one port at the last end and for the second also at the first, least, trips through each part) |
| (none) parts: other end, those of `EstimatesDoorGrowth`, smaller bounds, one link counted with `ℓ` | `DoorLadderPart.flip`, `doorLadder_part_of`, `doorLadder_less`, `doorLadder_rung` | PROVED (hypotheses: the part; for the third smaller numbers; for the last `p ≠ q`, `ℓ ≥ 0`, and `ℓ` at most the lower end if there is a link) |
| (none) **a row of parts with a price has one** | `doorLadder_row` | PROVED (hypotheses: frame, upper ends `≤ 2 β o`, parts `DoorLadderPart` with savings `E i ≤ e i`, near, `e i ≤ 6/5 o`, fit) |
| (none) a walk along a sequence; the ring read from the other end; the ring as a trip; the two sides of a ladder | `doorLadder_line`, `doorLadder_ring_rev`, `doorLadder_ring_trip`, `doorLadder_sides` | PROVED (hypotheses: links along the sequences, common ends, all nodes of `U` on them; for the last `N ≥ 2`, one port at each end, first and last cut full, inner cuts pairs) |
| (none) **the ring is a price for a long ladder** | `doorLadder_ring` | PROVED (hypotheses: frame, `N ≥ 7`, upper ends `≤ t o`, `t ≤ 2 β`, first and last cut full, inner cuts pairs, parts `{a i, b i}` with two ports inside, `0 ≤ ℓ i ≤ 5/9 o`, `ℓ 0 = ℓ N = 0`, `ℓ i` at most the lower end of link `i`, `N (t - 1) o ≤ 2 ∑ ℓ i`) |
| (none) **a two-door run at the root** | `DoorLadderFit.flip`, `doorLadder_run` | PROVED (hypotheses: `DoorBothLink`, `M ≥ 1`, parts `DoorLadderFit`; the proof is that of `doorGrowth_run`) |
| (none) nested rows: they are those of `EstimatesDoorPairs`; **they have a price**; copies | `DoorLadderNest.pairs`, `DoorLadderNest.part`, `DoorLadderNest.copy` | PROVED (hypotheses: `DoorLadderNest Ord`; for the last an embedding that keeps links and intervals) |
| (none) numbers of the boxes; trees as nested rows | `doorLadder_pairs_mono`, `doorLadder_at_sum`, `doorLadder_at_le`, `DoorLadderTree.pairs`, `doorLadder_box_part`, `DoorLadderTree.box` | PROVED (hypotheses: a larger index; none; bounds for all boxes; `DoorLadderTree Ord`; for `doorLadder_box_part` boxes `DoorLadderBox` and the layout from `doorPairs_box_layout`) |
| (none) **long ladders at growth `9/5` are trees** | `doorLadder_tree_links` | PROVED (hypotheses: `0 < o₁ ≤ o`, boxes `DoorPairsTree Ord o₁` with no node beside the two ports, lower ends `≥ 5/9 o`, factors in `[1, β]`, and `M ≥ 9` with factors `1` or `M ≥ 10`, `DoorPairsPattern Ord`, end cuts full, inner cuts pairs, `9/5 o ≤ o'`) |
| (none) **rows over trees are trees** | `doorLadder_tree_row` | PROVED (hypotheses: `M ≥ 1`, `o > 0`, boxes `DoorLadderTree Ord o (E j)`, `E j ≤ 10/9 β o`, and `E j ≤ o` for all but at most `7` boxes, near, factors in `[1, β]`, `DoorPairsPattern Ord`, `9/5 o ≤ o'`) |
| (none) **instances with `ϑ = 2`, ratio `≤ 2 - 1/(1.5 · 10^11)`** | `doorLadder_root_plan`, `doorLadder_tree` | PROVED (hypotheses: sound, `o > 0`, boxes `DoorLadderTree Ord o (E j)`, factors in `[1, β]`, `DoorShortPattern`; for the first a copy with the same links and intervals) |
| (none) **every depth, rows of any lengths** | `doorLadder_exists` | PROVED (hypotheses: `9/5 ≤ o 0`, `9/5 o n ≤ o (n + 1)`, `1 ≤ m n`, patterns `DoorPairsPattern DoorNoFullOrder (m n) (κ₀ n)`, `2 ≤ M`; and `m 0 ≤ 8`, or on the lowest row end cuts full, inner cuts pairs and `(m 0 + 1) o 0 ≤ 2 m 0`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorLadder_no_family` | PROVED (hypotheses: sound; every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) the price of a part against its way back | `doorLadder_out` | PROVED (hypotheses: `DoorGrowthPart`, weights in their intervals and `≥ 0`) |
| (none) **the price `X` is false from `13` cuts on** | `doorLadder_low_row`, `doorLadder_low` | PROVED (hypotheses: those of `doorClosed_ladder_row`; for the second `M ≥ 12`, and prices `DoorGrowthPart` with `9/5 d i ≤ 1` and `DoorGrowthPrice`) |
| (none) ladders with other inner cuts than pairs; long mixed rows that do not fit | none | NOT STATED, see below |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Long ladders (`9` links or more) with an inner cut that is not a pair**, or with an end cut that is not full.  At a full cut or one with three links the two links that the robot uses may cost `2 o` more than twice the least one, and the links of the parts do not pay this; at `into`, `out` and single cuts there are no two disjoint links.
* **Long rows that mix `8` single links or more with other boxes**, if the savings do not fit.  Round a deeper box the ring has to visit its nodes, and no bound for this is proved.
* **Ladders of `9` links at growth `9/5` with factors other than `1`**: `10 (2 β - 1) ≤ 10` fails by about `2 · 10^-9`.
* **Ladders at growth above `9/5` in a gap between the two prices.**  With links of lower end `ℓ` and factors `1` the ring needs `(M + 1) o ≤ 2 M ℓ`, and `X` needs `2 M ℓ ≤ (M + 1) o` and `2 (M - 1) ℓ + 2 β o ≤ (M + 9/5) o`.  For `M = 9` and `o / ℓ` a little above `9/5` neither holds.
* Rows in which a single link that saves more than `o` stands beside a box with which it saves more than `2 o`, unless the whole row is a tree of `EstimatesDoorClosed`.
* Whether the price `X` itself holds for ladders of `9` to `11` links (`10` to `12` cuts): neither proved nor refuted; the ring replaces it there, with the restrictions above.
* Runs with a door at both ends inside a further level (#7693); inner `into` and `out` cuts at the root; a root whose first or last cut is not one link; single links shared in a way that `DoorShortPattern` does not have.
* Links with intervals that do not lie in `[o, 2 β o]` with one `o` for all cuts of a row, or with a ratio of the ends other than `2`; growth below `9/5`; `ϑ ≠ 2`.
* A family of instances that forces the ratio `2`, and row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorLadder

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

/-! ## Walks that know all they have seen -/

section Walks

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {a b c : V}

/-- The weights that a robot has seen on the walk `l`, and `0` elsewhere. -/
noncomputable def doorLadderSeen (l : List V) (w : Sym2 V → ℝ) : Sym2 V → ℝ := by
  classical exact fun e => if ∃ v ∈ l, v ∈ e then w e else 0

theorem doorLadder_seen {l : List V} {w : Sym2 V → ℝ} {e : Sym2 V} (h : ∃ v ∈ l, v ∈ e) : doorLadderSeen l w e = w e := ite_eq_left h

theorem doorLadder_seen_eq {l : List V} {w w' : Sym2 V → ℝ} (h : ∀ e, (∃ v ∈ l, v ∈ e) → w e = w' e) : doorLadderSeen l w = doorLadderSeen l w' := by
  classical
  funext e
  unfold doorLadderSeen
  split_ifs with c
  exacts [h e c, rfl]

/-- An online walk is the same for two weight functions that agree on all it sees. -/
theorem doorLadder_same {W : (Sym2 V → ℝ) → List V} (h1 : ModesOnline W) {w ν : Sym2 V → ℝ} (h : ∀ e, (∃ v ∈ W ν, v ∈ e) → w e = ν e) : W w = W ν := by
  rcases h1 ν w with e | ⟨q, E, q1, -, ⟨x, hx, hE⟩, ne⟩
  · exact e.symm
  · exact absurd (h E ⟨x, q1.subset hx, hE⟩).symm ne

/-- **Two online walks one after the other**: the second one may depend on all weights that the first one has seen. -/
theorem doorLadder_glue {W : (Sym2 V → ℝ) → List V} {T : (Sym2 V → ℝ) → (Sym2 V → ℝ) → List V} (w1 : ModesOnline W) (w2 : ∀ w, LooksWay G B a b (W w)) (t1 : ∀ ν, ModesOnline (T ν)) (t2 : ∀ ν w, LooksWay G B b c (T ν w)) :
    ∃ W', ModesOnline W' ∧ ∀ w, LooksWay G B a c (W' w) ∧ (∀ v, v ∈ W' w ↔ v ∈ W w ∨ v ∈ T (doorLadderSeen (W w) w) w) ∧
      ∀ w', walkWeight w' (W' w) = walkWeight w' (W w) + walkWeight w' (T (doorLadderSeen (W w) w) w) := by
  refine ⟨fun w => (W w).dropLast ++ T (doorLadderSeen (W w) w) w, ?_, fun w => ⟨(w2 w).glue (t2 _ w), looks_glue_mem (w2 w).last (t2 _ w).head, fun w' => looks_glue_weight w' (w2 w).last (t2 _ w).head⟩⟩
  have pre : ∀ w, W w <+: (W w).dropLast ++ T (doorLadderSeen (W w) w) w := fun w => by
    obtain ⟨A, T', h1, -, h3⟩ := looks_glue (w2 w).last (t2 (doorLadderSeen (W w) w) w).head
    rw [h3]; nth_rw 1 [h1]; exact ⟨T', by simp⟩
  intro w w'
  rcases w1 w w' with h | ⟨q, E, h1, h2, h3, h4⟩
  · by_cases hall : ∀ e, (∃ v ∈ W w, v ∈ e) → w e = w' e
    · have hs : doorLadderSeen (W w) w = doorLadderSeen (W w') w' := by rw [← h]; exact doorLadder_seen_eq hall
      rcases t1 (doorLadderSeen (W w) w) w w' with h' | ⟨q, E, h1, h2, ⟨x, hx, hxE⟩, h4⟩
      · left; beta_reduce; rw [← hs, h', h]
      · right
        refine ⟨(W w).dropLast ++ q, E, (List.prefix_append_right_inj _).2 h1, ?_, ⟨x, List.mem_append_right _ hx, hxE⟩, h4⟩
        beta_reduce; rw [← hs, ← h]; exact (List.prefix_append_right_inj _).2 h2
    · push Not at hall
      obtain ⟨E, ⟨v, hv, h2⟩, h3⟩ := hall
      exact Or.inr ⟨W w, E, pre w, (h ▸ List.prefix_rfl : W w <+: W w').trans (pre w'), ⟨v, hv, h2⟩, h3⟩
  · exact Or.inr ⟨q, E, h1.trans (pre w), h2.trans (pre w'), h3, h4⟩

/-- The same with a second walk that does not depend on the first one. -/
theorem doorLadder_then {W T : (Sym2 V → ℝ) → List V} (w1 : ModesOnline W) (w2 : ∀ w, LooksWay G B a b (W w)) (t1 : ModesOnline T) (t2 : ∀ w, LooksWay G B b c (T w)) :
    ∃ W', ModesOnline W' ∧ ∀ w, LooksWay G B a c (W' w) ∧ (∀ v, v ∈ W' w ↔ v ∈ W w ∨ v ∈ T w) ∧ ∀ w', walkWeight w' (W' w) = walkWeight w' (W w) + walkWeight w' (T w) :=
  doorLadder_glue (T := fun _ => T) w1 w2 (fun _ => t1) fun _ => t2

/-! ## Trips whose way back visits the rest -/

variable [DecidableEq V]

/-- **A trip from `a` to `b` whose way back may visit the rest of `U`**, at the price `X` for one way: the robot walks from `a` to `b` online; and then, whatever it has seen, it can come home through all nodes of `U` that it has not visited, for at most `2 X` in all.
In a `DoorGrowthTrip` the way out visits all of `U`; on a ring it cannot. -/
def DoorLadderTrip (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (a b : V) (U : Finset V) (X : (Sym2 V → ℝ) → ℝ) : Prop :=
  ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B a b (W w)) ∧
    ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ e, (∃ v ∈ W ν, v ∈ e) → w e = ν e) b a (U \ (W ν).toFinset) fun w => 2 * X w - walkWeight w (W w)

variable {U : Finset V} {X Y : (Sym2 V → ℝ) → ℝ} {d : ℝ}

theorem DoorLadderTrip.mono (T : DoorLadderTrip G B lo hi a b U X) (h : ∀ w, GrowthOk G B lo hi w → X w ≤ Y w) : DoorLadderTrip G B lo hi a b U Y := by
  obtain ⟨W, w1, w2, w3⟩ := T
  exact ⟨W, w1, w2, fun ν => (w3 ν).mono (fun _ h => h) subset_rfl fun w hw => by linarith [h w hw.1]⟩

/-- Out and back is a round trip. -/
theorem DoorLadderTrip.round (T : DoorLadderTrip G B lo hi a b U X) : GrowthPlan G B (GrowthOk G B lo hi) a a U fun w => 2 * X w := by
  obtain ⟨W, w1, w2, w3⟩ := T
  choose R r1 r2 using w3
  obtain ⟨W', h1, h2⟩ := doorLadder_glue w1 w2 r1 fun ν w => (r2 ν w).1
  refine ⟨W', h1, fun w => ⟨(h2 w).1, fun v hv => ((h2 w).2.1 v).2 ?_, fun hw => ?_⟩⟩
  all_goals
    have sm : W (doorLadderSeen (W w) w) = W w := doorLadder_same w1 fun e he => doorLadder_seen he
    have r := r2 (doorLadderSeen (W w) w) w
    rw [sm] at r
  · by_cases c : v ∈ W w
    · exact Or.inl c
    · exact Or.inr (r.2.1 v (Finset.mem_sdiff.2 ⟨hv, by simpa using c⟩))
  · rw [(h2 w).2.2]
    have := r.2.2 ⟨hw, fun e he => (doorLadder_seen he).symm⟩
    linarith

/-- Every trip of `EstimatesDoorGrowth` is such a trip. -/
theorem doorLadder_trip_of (T : DoorGrowthTrip G B lo hi a b U X d) : DoorLadderTrip G B lo hi a b U X := by
  obtain ⟨E, ⟨W, w1, w2⟩, -, h3⟩ := T
  refine ⟨W, w1, fun w => (w2 w).1, fun ν => (h3 ν).mono (fun w hw => ⟨hw.1, fun e he => hw.2 e ?_⟩) (fun v hv => ?_) fun w hw => ?_⟩
  · obtain ⟨v, hv, he⟩ := he
    exact ⟨v, (w2 ν).2.1 v hv, he⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    exact absurd (List.mem_toFinset.2 ((w2 ν).2.1 v h1)) h2
  · linarith [(w2 w).2.2 hw.1]

end Walks

/-! ## Trips through a row -/

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi w : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {X : ℕ → (Sym2 V → ℝ) → ℝ} {n : ℕ → (Sym2 V → ℝ) → ℝ}

omit [DecidableEq V] in
/-- With `d = 0` the price of a cut is its least link. -/
theorem doorLadder_least (P : DoorGrowthPrice G N p q (fun _ => 0) n) {i : ℕ} (hi' : i < N) (w : Sym2 V → ℝ) : ∃ x u, (x = p i ∨ x = q i) ∧ (u = p (i + 1) ∨ u = q (i + 1)) ∧ G.Adj x u ∧ w s(x, u) ≤ n i w := by
  rcases P.one i hi' w with h | ⟨u, hu, h1, h2, e⟩
  · exact h
  · by_cases c : w s(p i, u) ≤ n i w
    · exact ⟨_, u, Or.inl rfl, hu, h1, c⟩
    · exact ⟨_, u, Or.inr rfl, hu, h2, by push Not at c; linarith⟩

omit [DecidableEq V] in
/-- The least links read from the other end. -/
theorem doorLadder_least_rev (P : DoorGrowthPrice G N p q (fun _ => 0) n) : DoorGrowthPrice G N (fun j => q (N - j)) (fun j => p (N - j)) (fun _ => 0) fun j => n (N - 1 - j) := by
  have link : ∀ i < N, ∀ w x y, (x = q (N - i) ∨ x = p (N - i)) → (y = q (N - (i + 1)) ∨ y = p (N - (i + 1))) → G.Adj x y → n (N - 1 - i) w ≤ w s(x, y) := fun i hi' w x y hx hy hxy => by
    rw [Sym2.eq_swap]
    rw [show N - i = N - 1 - i + 1 by omega] at hx
    rw [show N - (i + 1) = N - 1 - i by omega] at hy
    exact P.link _ (by omega) w y x hy.symm hx.symm hxy.symm
  refine ⟨link, fun i hi' w u hu h1 h2 => ?_, fun i hi' w => Or.inl ?_⟩
  · linarith [link i hi' w _ u (Or.inl rfl) hu h1, link i hi' w _ u (Or.inr rfl) hu h2]
  · obtain ⟨x, u, hx, hu, hxu, e⟩ := doorLadder_least P (show N - 1 - i < N by omega) w
    refine ⟨u, x, ?_, ?_, hxu.symm, by rwa [Sym2.eq_swap]⟩
    · rw [show N - i = N - 1 - i + 1 by omega]; exact hu.symm
    · rw [show N - (i + 1) = N - 1 - i by omega]; exact hx.symm

/-- **A trip through the parts `i, …, N`** from any port of part `i`, over the least links of the cuts.  At the far port of part `i` the robot knows all links of the cut behind it.  If the least one is there, it goes on, and visits the rest of part `i` on its way home;
if it is at the first port, it comes back first, and visits the rest on the way. -/
theorem doorLadder_tail (sub : ∀ i ≤ N, S i ⊆ B) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (P : DoorGrowthPrice G N p q (fun _ => 0) n) (last : p N = q N)
    (T : ∀ i ≤ N, DoorLadderTrip G B lo hi (p i) (q i) (S i) (X i) ∧ DoorLadderTrip G B lo hi (q i) (p i) (S i) (X i)) :
    ∀ D i, i + D = N → ∀ a, (a = p i ∨ a = q i) → DoorLadderTrip G B lo hi a (p N) ((Finset.Icc i N).biUnion S) fun w => ∑ j ∈ Finset.Icc i N, X j w + ∑ j ∈ Finset.Ico i N, n j w := by
  intro D
  induction D with
  | zero =>
    intro i hi' a ha
    obtain rfl : i = N := by omega
    obtain rfl : a = p i := ha.elim id fun h => h.trans last.symm
    have := (T i le_rfl).1
    rw [← last] at this
    simpa using this
  | succ D ih =>
    intro i hi' a ha
    have hN : i < N := by omega
    obtain ⟨a', haa⟩ := oneSided_other ha
    have ha' := haa.right
    have inB : ∀ {x}, (x = p i ∨ x = q i) → x ∈ B := fun hx => sub i hN.le (by rcases hx with rfl | rfl; exacts [(hm i hN.le).1, (hm i hN.le).2])
    have inB' : ∀ {u}, (u = p (i + 1) ∨ u = q (i + 1)) → u ∈ B := fun hx => sub (i + 1) hN (by rcases hx with rfl | rfl; exacts [(hm _ hN).1, (hm _ hN).2])
    obtain ⟨W, w1, w2, w3⟩ : DoorLadderTrip G B lo hi a a' (S i) (X i) := by rcases haa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [(T i hN.le).1, (T i hN.le).2]
    have w3' := w3
    choose R r1 r2 using w3'
    have ex : ∀ u, ∃ Z : (Sym2 V → ℝ) → List V, (u = p (i + 1) ∨ u = q (i + 1)) → ModesOnline Z ∧ (∀ w, LooksWay G B u (p N) (Z w)) ∧
        ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ e, (∃ v ∈ Z ν, v ∈ e) → w e = ν e) (p N) u ((Finset.Icc (i + 1) N).biUnion S \ (Z ν).toFinset)
          fun w => 2 * (∑ j ∈ Finset.Icc (i + 1) N, X j w + ∑ j ∈ Finset.Ico (i + 1) N, n j w) - walkWeight w (Z w) := fun u => by
      by_cases hu : u = p (i + 1) ∨ u = q (i + 1)
      · obtain ⟨Z, h⟩ := ih (i + 1) (by omega) u hu; exact ⟨Z, fun _ => h⟩
      · exact ⟨fun _ => [], fun h => absurd h hu⟩
    choose Z hZ using ex
    choose x u hx hu hxu pay using doorLadder_least P hN
    -- the way behind part `i`: back to `a` if the least link is there, over this link, and on
    have on : ∀ ν, ∃ Q : (Sym2 V → ℝ) → List V, ModesOnline Q ∧ ∀ w, LooksWay G B a' (p N) (Q w) ∧ (∀ v ∈ Z (u ν) w, v ∈ Q w) ∧ (x ν ≠ a' → ∀ v ∈ R ν w, v ∈ Q w) ∧
        walkWeight w (Q w) = (if x ν = a' then 0 else walkWeight w (R ν w)) + (w s(x ν, u ν) + walkWeight w (Z (u ν) w)) := fun ν => by
      have link : LooksWay G B (x ν) (u ν) [x ν, u ν] := ⟨rfl, rfl, by simpa using ⟨hxu ν, inB (hx ν), inB' (hu ν)⟩, fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        exacts [inB (hx ν), inB' (hu ν)]⟩
      obtain ⟨Q, q1, q2⟩ := doorLadder_then (W := fun _ => [x ν, u ν]) (fun _ _ => Or.inl rfl) (fun _ => link) (hZ _ (hu ν)).1 (hZ _ (hu ν)).2.1
      have cost : ∀ w, walkWeight w (Q w) = w s(x ν, u ν) + walkWeight w (Z (u ν) w) := fun w => by rw [(q2 w).2.2]; simp [walkWeight]
      by_cases c : x ν = a'
      · exact ⟨Q, q1, fun w => ⟨c ▸ (q2 w).1, fun v hv => ((q2 w).2.1 v).2 (Or.inr hv), fun h => absurd c h, by rw [ite_eq_left c, cost, zero_add]⟩⟩
      · have c' : x ν = a := (miss_port haa (hx ν)).resolve_right c
        obtain ⟨Q', q1', q2'⟩ := doorLadder_then (r1 ν) (fun w => (r2 ν w).1) q1 fun w => c' ▸ (q2 w).1
        exact ⟨Q', q1', fun w => ⟨(q2' w).1, fun v hv => ((q2' w).2.1 v).2 (Or.inr (((q2 w).2.1 v).2 (Or.inr hv))), fun _ v hv => ((q2' w).2.1 v).2 (Or.inl hv), by rw [ite_eq_right c, (q2' w).2.2, cost]⟩⟩
    choose Q q1 q2 using on
    obtain ⟨W', h1, h2⟩ := doorLadder_glue w1 w2 q1 fun ν w => (q2 ν w).1
    refine ⟨W', h1, fun w => (h2 w).1, fun ν₀ => ?_⟩
    obtain ⟨ν, hν⟩ : ∃ ν, ν = doorLadderSeen (W ν₀) ν₀ := ⟨_, rfl⟩
    have see : ∀ e, (∃ v ∈ W ν₀, v ∈ e) → ν e = ν₀ e := fun e he => by rw [hν]; exact doorLadder_seen he
    have sm : W ν = W ν₀ := doorLadder_same w1 see
    have mem := (h2 ν₀).2.1
    rw [← hν] at mem
    have inW : ∀ {z}, (z = p i ∨ z = q i) → z ∈ W ν₀ := fun hz => by
      rcases miss_port haa hz with rfl | rfl
      · exact List.mem_of_mem_head? (by rw [(w2 ν₀).head]; rfl)
      · exact List.mem_of_getLast? (w2 ν₀).last
    have k1 : ∀ {w : Sym2 V → ℝ}, (∀ e, (∃ v ∈ W' ν₀, v ∈ e) → w e = ν₀ e) → ∀ e, (∃ v ∈ W ν₀, v ∈ e) → w e = ν₀ e := fun h e he => by
      obtain ⟨v, hv, he⟩ := he
      exact h e ⟨v, (mem v).2 (Or.inl hv), he⟩
    have k2 : ∀ {w : Sym2 V → ℝ}, (∀ e, (∃ v ∈ W' ν₀, v ∈ e) → w e = ν₀ e) → ∀ e, (∃ v ∈ Z (u ν) ν₀, v ∈ e) → w e = ν₀ e := fun h e he => by
      obtain ⟨v, hv, he⟩ := he
      exact h e ⟨v, (mem v).2 (Or.inr ((q2 ν ν₀).2.1 v hv)), he⟩
    have Ic : ∀ a, Finset.Icc a N = Finset.Ico a (N + 1) := fun a => by ext; simp
    have s1 : ∀ w, ∑ j ∈ Finset.Icc i N, X j w = X i w + ∑ j ∈ Finset.Icc (i + 1) N, X j w := fun w => by rw [Ic, Ic]; exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have s2 : ∀ w, ∑ j ∈ Finset.Ico i N, n j w = n i w + ∑ j ∈ Finset.Ico (i + 1) N, n j w := fun w => Finset.sum_eq_sum_Ico_succ_bot hN _
    -- the last leg, inside part `i`
    obtain ⟨g, hg⟩ : ∃ g : (Sym2 V → ℝ) → ℝ, g = fun w => if x ν = a' then 2 * X i w - walkWeight w (W w) else 0 := ⟨_, rfl⟩
    have fin : GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ e, (∃ v ∈ W' ν₀, v ∈ e) → w e = ν₀ e) (x ν) a (if x ν = a' then S i \ (W ν₀).toFinset else ∅) g := by
      by_cases c : x ν = a'
      · rw [ite_eq_left c, c, hg]
        exact (w3 ν₀).mono (fun w h => ⟨h.1, k1 h.2⟩) subset_rfl fun w _ => by rw [ite_eq_left c]
      · rw [ite_eq_right c, (miss_port haa (hx ν)).resolve_right c, hg]
        exact growth_stay (inB ha) (by simp) fun w _ => by rw [ite_eq_right c]
    refine oneSidedNest_then (((hZ _ (hu ν)).2.2 ν₀).mono (fun w h => ⟨h.1, k2 h.2⟩) subset_rfl fun _ _ => le_rfl)
      (oneSidedNest_then (oneSidedNest_cross ⟨(hxu ν).symm, inB' (hu ν), inB (hx ν)⟩) fin (U := if x ν = a' then S i \ (W ν₀).toFinset else ∅) (C := fun w => w s(u ν, x ν) + g w) (fun v hv => Or.inr hv) fun _ _ => le_rfl) (fun v hv => ?_) fun w hw => ?_
    · obtain ⟨v1, v2⟩ := Finset.mem_sdiff.1 hv
      have v2 : v ∉ W' ν₀ := fun h => v2 (List.mem_toFinset.2 h)
      rw [mem, not_or] at v2
      rcases growth_cover hN S v1 with h | h
      · by_cases c : x ν = a'
        · rw [ite_eq_left c]
          exact Or.inr (Finset.mem_sdiff.2 ⟨h, fun h' => v2.1 (List.mem_toFinset.1 h')⟩)
        · refine absurd ((q2 ν ν₀).2.2.1 c v ((r2 ν ν₀).2.1 v (Finset.mem_sdiff.2 ⟨h, fun h' => v2.1 ?_⟩))) v2.2
          rw [← sm]; exact List.mem_toFinset.1 h'
      · exact Or.inl (Finset.mem_sdiff.2 ⟨h, fun h' => v2.2 ((q2 ν ν₀).2.1 v (List.mem_toFinset.1 h'))⟩)
    · have a1 := k1 hw.2
      have a2 : W w = W ν₀ := doorLadder_same w1 a1
      have a3 : doorLadderSeen (W w) w = ν := by rw [hν, a2]; exact doorLadder_seen_eq a1
      have a4 := (h2 w).2.2 w
      rw [a3, (q2 ν w).2.2.2] at a4
      have a5 : ∀ {z z'}, (z = p i ∨ z = q i) → ν s(z, z') = w s(z, z') := fun {z z'} hz => (see _ ⟨z, inW hz, Sym2.mem_mk_left _ _⟩).trans (a1 _ ⟨z, inW hz, Sym2.mem_mk_left _ _⟩).symm
      have a6 := pay ν
      rw [a5 (hx ν)] at a6
      have a7 := P.le hN (w := ν) (w' := w) fun z z' hz => a5 hz
      beta_reduce
      rw [a4, s1, s2, hg, Sym2.eq_swap (a := u ν)]
      by_cases c : x ν = a'
      · simp only [ite_eq_left c]; linarith
      · have := (r2 ν w).2.2 ⟨hw.1, fun e he => by rw [sm] at he; exact (a1 e he).trans (see e he).symm⟩
        simp only [ite_eq_right c]; linarith

/-- **The trips through a row, in both directions**, over the least links. -/
theorem doorLadder_trips (sub : ∀ i ≤ N, S i ⊆ B) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (P : DoorGrowthPrice G N p q (fun _ => 0) n) (first : p 0 = q 0) (last : p N = q N)
    (T : ∀ i ≤ N, DoorLadderTrip G B lo hi (p i) (q i) (S i) (X i) ∧ DoorLadderTrip G B lo hi (q i) (p i) (S i) (X i)) :
    DoorLadderTrip G B lo hi (p 0) (p N) (growthNodes N S) (doorShortRow N X n) ∧ DoorLadderTrip G B lo hi (p N) (p 0) (growthNodes N S) (doorShortRow N X n) := by
  have e1 : Finset.Icc 0 N = Finset.range (N + 1) := by ext; simp
  have e2 : Finset.Ico 0 N = Finset.range N := by ext; simp
  constructor
  · have := doorLadder_tail sub hm P last T N 0 (by omega) (p 0) (Or.inl rfl)
    rwa [e1, e2] at this
  · have := doorLadder_tail (S := fun j => S (N - j)) (X := fun j => X (N - j)) (fun i _ => sub _ (Nat.sub_le _ _)) (fun i _ => (hm _ (Nat.sub_le _ _)).symm) (doorLadder_least_rev P) (by simpa using first.symm)
      (fun i _ => (T _ (Nat.sub_le _ _)).symm) N 0 (by omega) (p N) (Or.inr (by simp))
    rw [e1, e2] at this
    have nodes := firstLinks_nodes_rev N S
    unfold growthNodes at nodes ⊢
    rw [nodes] at this
    simp only [Nat.sub_self] at this
    rw [first]
    exact this.mono fun w _ => by
      unfold doorShortRow
      rw [growth_sum_rev N fun j => X j w, Finset.sum_range_reflect (fun j => n j w) N]

end Row

/-! ## Parts with a price -/

section Part

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {h H τ : ℝ} {X Y : (Sym2 V → ℝ) → ℝ}

/-- **A part with a price `X`**, as `DoorGrowthPart`, but the way back may visit nodes as well (`DoorLadderTrip`), and nothing is asked of the way out alone.  Two closed tours save at most `h`. -/
structure DoorLadderPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (h : ℝ) (X : (Sym2 V → ℝ) → ℝ) (τ : ℝ) : Prop where
  pos : 0 ≤ h
  off : ClosedPart G lo hi S p q X X fun w => X w - h
  go : ∀ B, S ⊆ B → DoorLadderTrip G B lo hi p q S X
  back : ∀ B, S ⊆ B → DoorLadderTrip G B lo hi q p S X
  base : 0 ≤ τ
  num : ∀ w, GrowthOk G S lo hi w → τ ≤ X w ∧ X w ≤ 3 * τ

theorem DoorLadderPart.flip (P : DoorLadderPart G lo hi S p q h X τ) : DoorLadderPart G lo hi S q p h X τ := ⟨P.pos, doorGrowth_swap P.off, P.back, P.go, P.base, P.num⟩

/-- Every part of `EstimatesDoorGrowth` is one. -/
theorem doorLadder_part_of {d : ℝ} (P : DoorGrowthPart G lo hi S p q d h X τ) : DoorLadderPart G lo hi S p q h X τ :=
  ⟨P.drop.1, P.off, fun B hB => doorLadder_trip_of (P.go B hB), fun B hB => doorLadder_trip_of (P.back B hB), P.base, P.num⟩

omit [DecidableEq V] in
/-- A smaller offline bound. -/
theorem doorLadder_less [DecidableEq V] {C D : (Sym2 V → ℝ) → ℝ} (P : ClosedPart G lo hi S p q X X D) (h1 : ∀ w, GrowthOk G S lo hi w → Y w ≤ X w) (h2 : ∀ w, GrowthOk G S lo hi w → C w ≤ D w) : ClosedPart G lo hi S p q Y Y C :=
  ⟨P.memp, P.memq, fun w hw μ U o => (h1 w hw).trans (P.walk w hw μ U o), fun w hw μ U e J => (h1 w hw).trans (P.round w hw μ U e J), fun w hw μ U e => (h2 w hw).trans (P.split w hw μ U e)⟩

/-- **A single link offline, counted with a number `ℓ` below its lower end**: two closed tours do not pass it. -/
theorem doorLadder_rung {ℓ : ℝ} (ne : p ≠ q) (l0 : 0 ≤ ℓ) (low : G.Adj p q → ℓ ≤ lo s(p, q)) : ClosedPart G lo hi {p, q} p q (fun _ => ℓ) (fun _ => ℓ) fun _ => ℓ - ℓ := by
  have cost : ∀ w μ, ClosedUse G {p, q} p q μ → closedCost {p, q} μ w = μ s(p, q) * w s(p, q) := fun w μ U => by
    have z : ∀ v ∈ ({p, q} : Finset V), μ s(v, v) = 0 := fun v hv => by_contra fun h => G.loopless.irrefl _ (U.link v hv v hv h)
    unfold closedCost
    rw [Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne, z p (by simp), z q (by simp), Sym2.eq_swap (a := q) (b := p)]
    push_cast; ring
  have one : ∀ w, GrowthOk G {p, q} lo hi w → ∀ μ, ClosedUse G {p, q} p q μ → μ s(p, q) ≠ 0 → ℓ ≤ closedCost {p, q} μ w := fun w hw μ U h => by
    have adj := U.link p (by simp) q (by simp) h
    have h1 := (low adj).trans (hw p q ⟨adj, by simp, by simp⟩).1
    have h2 : (1 : ℝ) ≤ μ s(p, q) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    rw [cost w μ U]
    nlinarith
  have join : ∀ μ, ClosedJoin {p, q} p q μ → μ s(p, q) ≠ 0 := fun μ J h => by
    have := J {p} (by simp) (fun x hx y hy hn => by
      obtain rfl := Finset.mem_singleton.1 hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hn
      rw [hy.resolve_left hn]; exact h) (by simp)
    exact ne (Finset.mem_singleton.1 this).symm
  refine ⟨by simp, by simp, fun w hw μ U o => one w hw μ U (join μ (U.join_of_odd o)), fun w hw μ U _ J => one w hw μ U (join μ J), fun w hw μ U _ => ?_⟩
  by_cases h : μ s(p, q) = 0
  · rw [cost w μ U, h]; simp
  · linarith [one w hw μ U h]

end Part

/-! ## Rows of such parts -/

section Rows

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {T : ℕ → Finset V} {a b : ℕ → V} {E Hs t : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **A row of parts with a price has a price**: the sum of the parts and of the least links.  The savings `e i` of the parts have to fit (`DoorGrowthSaves`), and two parts next to each other save at most `2 o` together. -/
theorem doorLadder_row {e : ℕ → ℝ} {E' : ℝ} (F : MissFrame G lo N T a b Hs (fun _ => o) k H') (high : ∀ i < N, ∀ x y, (x = a i ∨ x = b i) → (y = a (i + 1) ∨ y = b (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, DoorLadderPart G lo hi (T i) (a i) (b i) (E i) (Y i) (t i)) (hs : ∀ i ≤ N, E i ≤ e i) (near : ∀ i < N, e i + e (i + 1) ≤ 2 * o) (cap : ∀ i ≤ N, e i ≤ 6 / 5 * o) (sav : DoorGrowthSaves N o e E') :
    ∃ X τ, DoorLadderPart G lo hi (growthNodes N T) (a 0) (a N) E' X τ := by
  have o0 : 0 < o := F.pos 0 F.some
  have hm : ∀ i ≤ N, a i ∈ T i ∧ b i ∈ T i := fun i hi' => ⟨(P i hi').off.memp, (P i hi').off.memq⟩
  obtain ⟨n, L⟩ := doorGrowth_price (fun i hi' => oneSidedNest_some (F.cut i hi')) fun _ => 0
  have A := doorGrowth_off_of F high (fun i hi' => (P i hi').off) L (fun i hi' => ⟨(P i hi').pos, (hs i hi').trans (cap i hi')⟩) (fun i _ hi' => hs i hi'.le) sav fun i hi' => ⟨le_rfl, o0.le, by linarith [near i hi', hs i hi'.le, hs (i + 1) hi']⟩
  have trips := fun B (hB : growthNodes N T ⊆ B) => doorLadder_trips (B := B) (X := Y) (lo := lo) (hi := hi) (fun i hi' => (growth_sub hi' T).trans hB) hm L F.first F.last
    fun i hi' => ⟨(P i hi').go B ((growth_sub hi' T).trans hB), (P i hi').back B ((growth_sub hi' T).trans hB)⟩
  refine ⟨doorShortRow N Y n, ∑ i ∈ Finset.range (N + 1), t i + N * o, sav.pos, A, fun B hB => (trips B hB).1, fun B hB => (trips B hB).2, add_nonneg (Finset.sum_nonneg fun i hi' => (P i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi'))).base) (by positivity), fun w hw => ?_⟩
  have part := fun i (hi' : i ∈ Finset.range (N + 1)) => (P i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi'))).num w (port_row_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')) hw)
  have cut : ∀ i ∈ Finset.range N, o ≤ n i w ∧ n i w ≤ 3 * o := fun i hi' => by
    have iN := Finset.mem_range.1 hi'
    obtain ⟨x, u, hx, hu, hxu, e'⟩ := doorLadder_least L iN w
    have := hw x u ⟨hxu, growth_sub iN.le T (by rcases hx with rfl | rfl; exacts [(hm _ iN.le).1, (hm _ iN.le).2]), growth_sub iN T (by rcases hu with rfl | rfl; exacts [(hm _ iN).1, (hm _ iN).2])⟩
    have h1 := high i iN x u hx hu hxu
    have h2 := L.link i iN w x u hx hu hxu
    unfold fullCutsBand at h1
    exact ⟨((F.low i iN x u hx hu hxu).trans this.1).trans e', by linarith⟩
  have p1 := Finset.sum_le_sum fun i hi' => (part i hi').1
  have p2 := Finset.sum_le_sum fun i hi' => (part i hi').2
  have c1 := Finset.card_nsmul_le_sum _ _ _ fun i hi' => (cut i hi').1
  have c2 := Finset.sum_le_card_nsmul _ _ _ fun i hi' => (cut i hi').2
  rw [Finset.card_range, nsmul_eq_mul] at c1 c2
  rw [← Finset.mul_sum] at p2
  unfold doorShortRow
  exact ⟨by linarith, by linarith⟩

end Rows

/-! ## The ring as a price -/

section Ring

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {T : ℕ → Finset V} {a b P Q : ℕ → V} {Hs : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

omit [DecidableEq V] in
/-- The walk along a sequence of nodes. -/
theorem doorLadder_line (h0 : P 0 ∈ B) : ∀ n, (∀ i < n, BranchLink G B (P i) (P (i + 1))) → ∃ l, LooksWay G B (P 0) (P n) l ∧ (∀ j ≤ n, P j ∈ l) ∧ ∀ w : Sym2 V → ℝ, walkWeight w l = ∑ i ∈ Finset.range n, w s(P i, P (i + 1))
  | 0, _ => ⟨[P 0], ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rwa [List.mem_singleton.1 hv]⟩, fun j hj => by simp [Nat.le_zero.1 hj], fun w => by simp [walkWeight]⟩
  | n + 1, h => by
    obtain ⟨l, h1, h2, h3⟩ := doorLadder_line h0 n fun i hi' => h i (by omega)
    have hn := h n (Nat.lt_succ_self n)
    refine ⟨l ++ [P (n + 1)], ⟨?_, List.getLast?_concat, List.isChain_append.2 ⟨h1.chain, List.isChain_singleton _, fun x hx y hy => ?_⟩, fun v hv => ?_⟩, fun j hj => ?_, fun w => ?_⟩
    · rw [List.head?_append, h1.head]; rfl
    · rw [h1.last] at hx
      obtain rfl : P n = x := by simpa using hx
      obtain rfl : P (n + 1) = y := by simpa using hy
      exact hn
    · rcases List.mem_append.1 hv with hv | hv
      · exact h1.sub v hv
      · rw [List.mem_singleton.1 hv]; exact hn.2.2
    · rcases hj.lt_or_eq with c | rfl
      · exact List.mem_append_left _ (h2 j (by omega))
      · simp
    · rw [branch_walkWeight_concat w _ _ _ h1.last, h3, Finset.sum_range_succ]

/-- Half of the ring over two sequences of nodes. -/
noncomputable def doorLadderRing (N : ℕ) (P Q : ℕ → V) (w : Sym2 V → ℝ) : ℝ := (∑ i ∈ Finset.range N, (w s(P i, P (i + 1)) + w s(Q i, Q (i + 1)))) / 2

omit [DecidableEq V] in
theorem doorLadder_ring_rev (w : Sym2 V → ℝ) : doorLadderRing N (fun j => P (N - j)) (fun j => Q (N - j)) w = doorLadderRing N P Q w := by
  unfold doorLadderRing
  rw [← Finset.sum_range_reflect (fun i => w s(P i, P (i + 1)) + w s(Q i, Q (i + 1)))]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun i hi' => ?_)
  have := Finset.mem_range.1 hi'
  beta_reduce
  rw [show N - i = N - 1 - i + 1 by omega, show N - (i + 1) = N - 1 - i by omega, Sym2.eq_swap, Sym2.eq_swap (a := Q _)]

/-- **The ring as a trip**: out along `P`, home along `Q`, whatever the weights are.  It never costs more than the ring. -/
theorem doorLadder_ring_trip {U : Finset V} (hP : ∀ i < N, BranchLink G B (P i) (P (i + 1))) (hQ : ∀ i < N, BranchLink G B (Q i) (Q (i + 1))) (e0 : P 0 = Q 0) (eN : P N = Q N) (m0 : P 0 ∈ B) (mN : P N ∈ B) (cov : ∀ v ∈ U, ∃ j ≤ N, v = P j ∨ v = Q j) :
    DoorLadderTrip G B lo hi (P 0) (P N) U (doorLadderRing N P Q) := by
  obtain ⟨l, l1, l2, l3⟩ := doorLadder_line m0 N hP
  obtain ⟨l', h1, h2, h3⟩ := doorLadder_line (P := fun j => Q (N - j)) (by simpa [← eN] using mN) N fun i hi' => by
    have := hQ (N - 1 - i) (by omega)
    rw [show N - 1 - i + 1 = N - i by omega, show N - 1 - i = N - (i + 1) by omega] at this
    exact ⟨this.1.symm, this.2.2, this.2.1⟩
  simp only [Nat.sub_zero, Nat.sub_self, ← e0, ← eN] at h1
  refine ⟨fun _ => l, fun _ _ => Or.inl rfl, fun _ => l1, fun ν => ⟨fun _ => l', fun _ _ => Or.inl rfl, fun w => ⟨h1, fun v hv => ?_, fun _ => ?_⟩⟩⟩
  · obtain ⟨v1, v2⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨j, hj, e⟩ := cov v v1
    rcases e with rfl | rfl
    · exact absurd (List.mem_toFinset.2 (l2 j hj)) v2
    · have := h2 (N - j) (Nat.sub_le _ _)
      simpa only [Nat.sub_sub_self hj] using this
  · have r : ∑ i ∈ Finset.range N, w s(Q (N - i), Q (N - (i + 1))) = ∑ i ∈ Finset.range N, w s(Q i, Q (i + 1)) := by
      rw [← Finset.sum_range_reflect (fun i => w s(Q i, Q (i + 1)))]
      refine Finset.sum_congr rfl fun i hi' => ?_
      have := Finset.mem_range.1 hi'
      rw [show N - i = N - 1 - i + 1 by omega, show N - (i + 1) = N - 1 - i by omega, Sym2.eq_swap]
    beta_reduce
    rw [h3, l3, r]
    unfold doorLadderRing
    rw [Finset.sum_add_distrib]; linarith

omit [DecidableEq V] in
/-- **The two sides of a ladder** whose inner cuts are pairs and whose first and last cut are full: every link of a cut lies on one of them. -/
theorem doorLadder_sides (N2 : 2 ≤ N) (first : a 0 = b 0) (last : a N = b N) (cut : ∀ i < N, MissCut G a b i (k i)) (k0 : k 0 = .full) (k1 : k (N - 1) = .full) (kp : ∀ i, 0 < i → i + 1 < N → k i = .pair) :
    ∃ P Q : ℕ → V, (∀ i ≤ N, GrowthPair a b i (P i) (Q i)) ∧ ∀ i < N, G.Adj (P i) (P (i + 1)) ∧ G.Adj (Q i) (Q (i + 1)) ∧
      ∀ x u, (x = a i ∨ x = b i) → (u = a (i + 1) ∨ u = b (i + 1)) → G.Adj x u → (x = P i ∧ u = P (i + 1)) ∨ (x = Q i ∧ u = Q (i + 1)) := by
  have step : ∀ i (z : V × V), ∃ z' : V × V, i < N → GrowthPair a b i z.1 z.2 → GrowthPair a b (i + 1) z'.1 z'.2 ∧ G.Adj z.1 z'.1 ∧ G.Adj z.2 z'.2 ∧
      ∀ x u, (x = a i ∨ x = b i) → (u = a (i + 1) ∨ u = b (i + 1)) → G.Adj x u → (x = z.1 ∧ u = z'.1) ∨ (x = z.2 ∧ u = z'.2) := fun i ⟨c, c'⟩ => by
    by_cases h : i < N ∧ GrowthPair a b i c c'
    · obtain ⟨iN, hc⟩ := h
      have C := cut i iN
      by_cases i0 : i = 0
      · subst i0
        rw [k0] at C
        have e : c = c' := by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [first, first.symm]
        subst e
        refine ⟨(a 1, b 1), fun _ _ => ⟨Or.inl ⟨rfl, rfl⟩, C _ _ hc.left (Or.inl rfl), C _ _ hc.left (Or.inr rfl), fun x u hx hu _ => ?_⟩⟩
        have hx := (miss_port hc hx).elim id id
        exact hu.imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
      · by_cases i1 : i + 1 = N
        · subst i1
          rw [show i + 1 - 1 = i by omega] at k1
          rw [k1] at C
          refine ⟨(a (i + 1), b (i + 1)), fun _ _ => ⟨Or.inl ⟨rfl, rfl⟩, C _ _ hc.left (Or.inl rfl), C _ _ hc.right (Or.inr rfl), fun x u hx hu _ => ?_⟩⟩
          have hu' : u = a (i + 1) := hu.elim id fun h => h.trans last.symm
          exact (miss_port hc hx).imp (fun h => ⟨h, hu'⟩) fun h => ⟨h, hu'.trans last⟩
        · rw [kp i (by omega) (by omega)] at C
          obtain ⟨d, d', e, e', h1, h2, h3, h4, h5, h6⟩ := C
          rcases miss_pair_eq hc h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨(e, e'), fun _ _ => ⟨h2, h3, h4, fun x u hx hu hxu => ?_⟩⟩
            rcases miss_port h1 hx with rfl | rfl <;> rcases miss_port h2 hu with rfl | rfl
            exacts [Or.inl ⟨rfl, rfl⟩, absurd hxu h5, absurd hxu h6, Or.inr ⟨rfl, rfl⟩]
          · refine ⟨(e', e), fun _ _ => ⟨h2.symm.imp And.symm And.symm, h4, h3, fun x u hx hu hxu => ?_⟩⟩
            rcases miss_port h1 hx with rfl | rfl <;> rcases miss_port h2 hu with rfl | rfl
            exacts [Or.inr ⟨rfl, rfl⟩, absurd hxu h5, absurd hxu h6, Or.inl ⟨rfl, rfl⟩]
    · exact ⟨(c, c'), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using step
  obtain ⟨z, z0, z1⟩ : ∃ z : ℕ → V × V, z 0 = (a 0, b 0) ∧ ∀ i, z (i + 1) = f i (z i) := ⟨fun i => Nat.rec (a 0, b 0) (fun i y => f i y) i, rfl, fun _ => rfl⟩
  have all : ∀ i ≤ N, GrowthPair a b i (z i).1 (z i).2 := fun i => by
    induction i with
    | zero => intro _; rw [z0]; exact Or.inl ⟨rfl, rfl⟩
    | succ i ih => intro hi'; rw [z1]; exact (hf i (z i) hi' (ih (by omega))).1
  exact ⟨fun i => (z i).1, fun i => (z i).2, all, fun i hi' => by
    beta_reduce
    rw [z1]; exact (hf i (z i) hi' (all i hi'.le)).2⟩

/-- **The price of a long ladder is half its ring.**  The parts are single links `{a i, b i}` (nodes at both ends), the inner cuts are pairs, and `ℓ i ≤ 5/9 o` is at most the lower end of link `i`.  The links of the cuts lie in `[o, t o]`.
The robot goes round the ring, whatever it sees.  Offline each cut costs at least its least link and each part at least `ℓ i`; the ring costs at most `(t - 1) o` more than twice the least link of each cut, and the links of the parts pay this if `N (t - 1) o ≤ 2 ∑ ℓ i`.
Against this price two closed tours save nothing. -/
theorem doorLadder_ring {ℓ : ℕ → ℝ} {t : ℝ} (F : MissFrame G lo N T a b Hs (fun _ => o) k H') (N7 : 7 ≤ N) (t2 : t ≤ 2 * fullCutsBand) (high : ∀ i < N, ∀ x y, (x = a i ∨ x = b i) → (y = a (i + 1) ∨ y = b (i + 1)) → G.Adj x y → hi s(x, y) ≤ t * o)
    (k0 : k 0 = .full) (k1 : k (N - 1) = .full) (kp : ∀ i, 0 < i → i + 1 < N → k i = .pair) (nodes : ∀ i ≤ N, T i = {a i, b i}) (two : ∀ i, 0 < i → i < N → a i ≠ b i) (l0 : ℓ 0 = 0) (lN : ℓ N = 0) (hl : ∀ i ≤ N, 0 ≤ ℓ i ∧ ℓ i ≤ 5 / 9 * o)
    (low : ∀ i, 0 < i → i < N → G.Adj (a i) (b i) → ℓ i ≤ lo s(a i, b i)) (long : N * ((t - 1) * o) ≤ 2 * ∑ i ∈ Finset.range (N + 1), ℓ i) :
    ∃ X τ, DoorLadderPart G lo hi (growthNodes N T) (a 0) (a N) 0 X τ := by
  have o0 : 0 < o := F.pos 0 F.some
  have N7' : (7 : ℝ) ≤ N := by exact_mod_cast N7
  have t3 := mul_le_mul_of_nonneg_right t2 o0.le
  obtain ⟨P, Q, pq, sides⟩ := doorLadder_sides (by omega) F.first F.last F.cut k0 k1 kp
  have pP : ∀ i ≤ N, P i = a i ∨ P i = b i := fun i hi' => (pq i hi').left
  have pQ : ∀ i ≤ N, Q i = a i ∨ Q i = b i := fun i hi' => (pq i hi').right
  have inT : ∀ i ≤ N, ∀ x, (x = a i ∨ x = b i) → x ∈ growthNodes N T := fun i hi' x hx => growth_sub hi' T (by rw [nodes i hi']; simpa using hx)
  have P0 : P 0 = a 0 := (pP 0 (Nat.zero_le _)).elim id fun h => h.trans F.first.symm
  have Q0 : Q 0 = a 0 := (pQ 0 (Nat.zero_le _)).elim id fun h => h.trans F.first.symm
  have PN : P N = a N := (pP N le_rfl).elim id fun h => h.trans F.last.symm
  have QN : Q N = a N := (pQ N le_rfl).elim id fun h => h.trans F.last.symm
  obtain ⟨n, L⟩ := doorGrowth_price (fun i hi' => oneSidedNest_some (F.cut i hi')) fun _ => 0
  -- offline
  have part : ∀ i ≤ N, ClosedPart G lo hi (T i) (a i) (b i) (fun _ => ℓ i) (fun _ => ℓ i) fun _ => ℓ i - ℓ i := fun i hi' => by
    rw [nodes i hi']
    by_cases c : 0 < i ∧ i < N
    · exact doorLadder_rung (two i c.1 c.2) (hl i hi').1 (low i c.1 c.2)
    · have : ℓ i = 0 ∧ a i = b i := by
        rcases Nat.eq_zero_or_pos i with rfl | i0
        · exact ⟨l0, F.first⟩
        · obtain rfl : i = N := by omega
          exact ⟨lN, F.last⟩
      rw [this.1, this.2]
      simpa using closed_node (G := G) (lo := lo) (hi := hi) (b i)
  have few : ∀ (c : ℕ → Prop) [DecidablePred c], ∑ i ∈ Finset.range N, (if c i then ℓ i else 0) ≤ N * (5 / 9 * o) := fun c _ => by
    have := Finset.sum_le_card_nsmul (Finset.range N) (fun i => if c i then ℓ i else 0) (5 / 9 * o) fun i hi' => by
      split_ifs
      · exact (hl i (Finset.mem_range.1 hi').le).2
      · positivity
    rwa [Finset.card_range, nsmul_eq_mul] at this
  have No := mul_le_mul_of_nonneg_right N7' o0.le
  have b1 := (doorWalks_band o0).2
  have b2 : 2 * fullCutsBand * o ≤ 201 / 100 * o := mul_le_mul_of_nonneg_right (by unfold fullCutsBand; norm_num) o0.le
  have sav : DoorGrowthSaves N o ℓ 0 := ⟨le_rfl, by unfold fullCutsBand; positivity, fun _ => by positivity, by linarith [few fun i => 0 < i], fun j _ => by linarith [few fun i => 0 < i ∧ i ≠ j ∧ i ≠ j + 1]⟩
  have A := doorGrowth_off_of F (fun i hi' x y hx hy hxy => (high i hi' x y hx hy hxy).trans t3) part L (fun i hi' => ⟨(hl i hi').1, by linarith [(hl i hi').2]⟩) (fun i _ _ => le_rfl) sav fun i hi' => ⟨le_rfl, o0.le, by linarith [(hl i hi'.le).2, (hl (i + 1) hi').2]⟩
  -- the links
  have lim : ∀ w, GrowthOk G (growthNodes N T) lo hi w → ∀ i < N, ∀ x y, (x = a i ∨ x = b i) → (y = a (i + 1) ∨ y = b (i + 1)) → G.Adj x y → o ≤ w s(x, y) ∧ w s(x, y) ≤ t * o := fun w hw i hi' x y hx hy hxy => by
    have := hw x y ⟨hxy, inT i hi'.le x hx, inT _ hi' y hy⟩
    exact ⟨(F.low i hi' x y hx hy hxy).trans this.1, this.2.trans (high i hi' x y hx hy hxy)⟩
  have le : ∀ w, GrowthOk G (growthNodes N T) lo hi w → doorLadderRing N P Q w ≤ doorShortRow N (fun i _ => ℓ i) n w := fun w hw => by
    have := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (show w s(P i, P (i + 1)) + w s(Q i, Q (i + 1)) ≤ 2 * n i w + (t - 1) * o by
      have iN := Finset.mem_range.1 hi'
      obtain ⟨s1, s2, s3⟩ := sides i iN
      obtain ⟨x, u, hx, hu, hxu, e⟩ := doorLadder_least L iN w
      have h1 := lim w hw i iN _ _ (pP i iN.le) (pP _ iN) s1
      have h2 := lim w hw i iN _ _ (pQ i iN.le) (pQ _ iN) s2
      rcases s3 x u hx hu hxu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith)
    rw [Finset.sum_add_distrib (f := fun i => 2 * n i w), ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    unfold doorLadderRing doorShortRow
    linarith
  -- the robot
  have cov : ∀ v ∈ growthNodes N T, ∃ j ≤ N, v = P j ∨ v = Q j := fun v hv => by
    obtain ⟨j, hj, h⟩ := closed_nodes.1 hv
    rw [nodes j hj] at h
    exact ⟨j, hj, miss_port (pq j hj) (by simpa using h)⟩
  have trip : ∀ B, growthNodes N T ⊆ B → DoorLadderTrip G B lo hi (a 0) (a N) (growthNodes N T) (doorLadderRing N P Q) ∧ DoorLadderTrip G B lo hi (a N) (a 0) (growthNodes N T) (doorLadderRing N P Q) := fun B hB => by
    have m : ∀ i ≤ N, ∀ x, (x = a i ∨ x = b i) → x ∈ B := fun i hi' x hx => hB (inT i hi' x hx)
    have hP : ∀ i < N, BranchLink G B (P i) (P (i + 1)) := fun i hi' => ⟨(sides i hi').1, m i hi'.le _ (pP i hi'.le), m _ hi' _ (pP _ hi')⟩
    have hQ : ∀ i < N, BranchLink G B (Q i) (Q (i + 1)) := fun i hi' => ⟨(sides i hi').2.1, m i hi'.le _ (pQ i hi'.le), m _ hi' _ (pQ _ hi')⟩
    have rev : ∀ {R : ℕ → V}, (∀ i < N, BranchLink G B (R i) (R (i + 1))) → ∀ i < N, BranchLink G B (R (N - i)) (R (N - (i + 1))) := fun {R} h i hi' => by
      have := h (N - 1 - i) (by omega)
      rw [show N - 1 - i + 1 = N - i by omega, show N - 1 - i = N - (i + 1) by omega] at this
      exact ⟨this.1.symm, this.2.2, this.2.1⟩
    have m0 : a 0 ∈ B := m 0 (Nat.zero_le _) _ (Or.inl rfl)
    have mN : a N ∈ B := m N le_rfl _ (Or.inl rfl)
    have r1 := doorLadder_ring_trip (lo := lo) (hi := hi) hP hQ (P0.trans Q0.symm) (PN.trans QN.symm) (by rwa [P0]) (by rwa [PN]) cov
    have r2 := doorLadder_ring_trip (lo := lo) (hi := hi) (P := fun j => P (N - j)) (Q := fun j => Q (N - j)) (rev hP) (rev hQ) (by simpa using PN.trans QN.symm) (by simpa using P0.trans Q0.symm) (by simpa [PN] using mN) (by simpa [P0] using m0) fun v hv => by
      obtain ⟨j, hj, h⟩ := cov v hv
      exact ⟨N - j, Nat.sub_le _ _, by simpa only [Nat.sub_sub_self hj] using h⟩
    simp only [Nat.sub_zero, Nat.sub_self, P0, PN] at r1 r2
    exact ⟨r1, r2.mono fun w _ => (doorLadder_ring_rev w).le⟩
  refine ⟨doorLadderRing N P Q, N * o, le_rfl, doorLadder_less A le fun w hw => by linarith [le w hw], fun B hB => (trip B hB).1, fun B hB => (trip B hB).2, by positivity, fun w hw => ?_⟩
  have link := fun i (hi' : i ∈ Finset.range N) => (show 2 * o ≤ w s(P i, P (i + 1)) + w s(Q i, Q (i + 1)) ∧ w s(P i, P (i + 1)) + w s(Q i, Q (i + 1)) ≤ 6 * o by
    have iN := Finset.mem_range.1 hi'
    have h1 := lim w hw i iN _ _ (pP i iN.le) (pP _ iN) (sides i iN).1
    have h2 := lim w hw i iN _ _ (pQ i iN.le) (pQ _ iN) (sides i iN).2.1
    exact ⟨by linarith, by linarith⟩)
  have c1 := Finset.card_nsmul_le_sum _ _ _ fun i hi' => (link i hi').1
  have c2 := Finset.sum_le_card_nsmul _ _ _ fun i hi' => (link i hi').2
  rw [Finset.card_range, nsmul_eq_mul] at c1 c2
  unfold doorLadderRing
  exact ⟨by linarith, by linarith⟩

end Ring

/-! ## A two-door run at the root -/

section Run

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind}

/-- **What a part of a run at the root has to offer**, as `DoorGrowthFit`, with a price as in `DoorLadderPart`. -/
def DoorLadderFit (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (o : ℝ) (S : Finset V) (p q : V) : Prop :=
  OneSidedMixGood G lo hi S p q o ∧ ∃ X τ e, DoorLadderPart G lo hi S p q e X τ ∧ (e ≤ o ∨ DoorNoFullCheap G lo hi S p q o)

theorem DoorLadderFit.flip {S : Finset V} {p q : V} (h : DoorLadderFit G lo hi o S p q) : DoorLadderFit G lo hi o S q p := by
  obtain ⟨h1, X, τ, e, h2, h3⟩ := h
  exact ⟨h1.flip, X, τ, e, h2.flip, h3.imp_right doorGrowth_cheap_flip⟩

/-- **A two-door run with a single link behind it is a leg at every length `M ≥ 1`**, for parts as in `DoorLadderFit`.  The proof is that of `doorGrowth_run`: it uses only the round trips of the parts, their offline bounds and their size, so it does not matter that the way out does not visit all nodes. -/
theorem doorLadder_run (X : DoorBothLink G lo hi M S p q o k) (M0 : 0 < M) (P : ∀ i ≤ M, DoorLadderFit G lo hi o (S i) (p i) (q i)) : DoorShortLeg G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) := by
  have o0 := X.pos
  have ex : ∀ i, ∃ T τ e, i ≤ M → DoorLadderPart G lo hi (S i) (p i) (q i) e T τ ∧ (e ≤ o ∨ DoorNoFullCheap G lo hi (S i) (p i) (q i) o) := fun i => by
    by_cases c : i ≤ M
    · obtain ⟨-, T, τ, e, h⟩ := P i c; exact ⟨T, τ, e, fun _ => h⟩
    · exact ⟨fun _ => 0, 0, 0, fun h => absurd h c⟩
  choose T τ e hT using ex
  obtain ⟨β1, β2, β3⟩ := oneSidedMix_ratio
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have eγ : fullCutsRatio = 2 - 1 / 150000000000 := rfl
  have ok : ∀ {w i}, GrowthOk G (growthNodes (M + 1) S) lo hi w → i ≤ M → GrowthOk G (S i) lo hi w := fun hw hi' => port_row_sub (by omega) hw
  have T0 : ∀ {w i}, GrowthOk G (S i) lo hi w → i ≤ M → 0 ≤ T i w := fun hw hi' => (hT _ hi').1.base.trans ((hT _ hi').1.num _ hw).1
  -- the plans of a part cost at least `T`
  have low : ∀ {i A Ah L g κ E Y Yh F R R'}, i ≤ M → OneSidedMixPiece G lo hi (S i) (p i) (q i) E A Ah L g (max 0 κ) κ Y Yh F R R' → ∀ {w}, GrowthOk G (S i) lo hi w → T i w ≤ oneSidedMixRatio * Yh w := fun {i A Ah L g κ E Y Yh F R R'} hi' W {w} hw => by
    obtain ⟨t, -, t2⟩ := W.thru (S i) subset_rfl
    exact ((closed_walk_le (hT i hi').1.off (X.two i hi') hw ((t2 w).1.tour (t2 w).2.1)).trans ((t2 w).2.2 hw)).trans (W.walk w hw)
  -- a part with its own numbers
  have own : ∀ {i A Ah L g κ E Y Yh F R R'}, i ≤ M → OneSidedMixPiece G lo hi (S i) (p i) (q i) E A Ah L g (max 0 κ) κ Y Yh F R R' → ∀ B, growthNodes (M + 1) S ⊆ B → MixedRun G B lo hi (S i) (p i) (q i) 0 (threeW g) L fun w => oneSidedMixRatio / 2 * Yh w := fun {i A Ah L g κ E Y Yh F R R'} hi' W B hB => by
    have sB : S i ⊆ B := (growth_sub (by omega) S).trans hB
    have m := X.mem i hi'
    have r := W.run B sB
    have w1 := fun w (hw : GrowthOk G B lo hi w) => W.one w fun a b h => hw a b ⟨h.1, sB h.2.1, sB h.2.2⟩
    refine ⟨m.1, m.2, le_rfl, r.posW, r.posL, r.thru.mono (fun _ h => h) subset_rfl fun w hw => ?_, r.back.mono (fun _ h => h) subset_rfl fun w hw => ?_, r.loop.mono (fun _ h => h) subset_rfl fun w hw => ?_, r.pool.mono (fun _ h => h) subset_rfl fun w hw => ?_⟩
    · rw [threeRow_thru, threeRow_thru]; linarith [w1 w hw]
    · rw [threeRow_thru, threeRow_thru]; linarith [w1 w hw]
    · linarith [w1 w hw]
    · linarith [w1 w hw]
  by_cases ch : ∃ j ≤ M, DoorNoFullCheap G lo hi (S j) (p j) (q j) o
  · obtain ⟨j, hj, hc⟩ := ch
    have all : ∀ i, ∃ A Ah L g κ Y Yh F R R', (i ≤ M → OneSidedMixInv o L g κ ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) A Ah L g (max 0 κ) κ Y Yh F R R') ∧ (M < i → κ = 0) ∧ (i = j → L + g ≤ 98 / 100 * o) := fun i => by
      rcases Nat.lt_or_ge M i with h | h
      · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h' => absurd h' (by omega), fun _ => rfl, fun e => absurd e (by omega)⟩
      · by_cases c : i = j
        · subst c
          obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := hc
          exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I.1, Q⟩, fun h' => absurd h' (by omega), fun _ => I.2⟩
        · obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := (P i h).1
          exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I, Q⟩, fun h' => absurd h' (by omega), fun h' => absurd h' c⟩
    choose A Ah L g κ Y Yh F R R' H using all
    have W := fun i hi => (H i).1 hi
    refine doorGrowth_turn X M0 hj (g := g) (L := L) (κ := κ) (Zo := Yh) (fun B hB i hi' => own hi' (W i hi').2 B hB) (fun i hi' => (W i hi').2.low) ((H (M + 1)).2.1 (Nat.lt_succ_self M)) (fun i hi' => (W i hi').1.2.2.2) (by linarith [(H j).2.2 rfl]) (fun i hi' => ?_) fun w hw => ?_
    · obtain ⟨a, b, -, -⟩ := (W i hi').1
      linarith [doorNoFull_gain_gap o0 (W i hi').1, le_max_left 0 (-κ i)]
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi' => ?_
      have hi' : i ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
      have := nonneg_of_mul_nonneg_right ((T0 (ok hw hi') hi').trans (low hi' (W i hi').2 (ok hw hi'))) (by linarith)
      have := mul_le_mul_of_nonneg_right β3 this
      linarith
  have hT : ∀ i ≤ M, DoorLadderPart G lo hi (S i) (p i) (q i) (e i) (T i) (τ i) ∧ e i ≤ o := fun i hi' => ⟨(hT i hi').1, (hT i hi').2.resolve_right fun h => ch ⟨i, hi', h⟩⟩
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', W, κ0⟩ := doorBoth_choose fun i hi' => (P i hi').1
  obtain ⟨j, hj, least⟩ := Finset.exists_min_image (Finset.range (M + 1)) τ ⟨0, by simp⟩
  have hj : j ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  obtain ⟨l, hl, lj⟩ : ∃ l ≤ M, l ≠ j := by
    by_cases c : j = 0
    · exact ⟨1, M0, by omega⟩
    · exact ⟨0, Nat.zero_le _, fun e => c e.symm⟩
  have Y0 : ∀ {w i}, GrowthOk G (S i) lo hi w → i ≤ M → 0 ≤ Yh i w := fun hw hi' => nonneg_of_mul_nonneg_right ((T0 hw hi').trans (low hi' (W _ hi').2 hw)) (by linarith)
  -- the numbers of the robot (`Zr`) and those of the offline bound (`Zo`)
  obtain ⟨Zr, hZr⟩ : ∃ Zr : ℕ → (Sym2 V → ℝ) → ℝ, ∀ i, Zr i = if i = j then fun w => max (oneSidedMixRatio / 2 * Yh j w) (T j w) else fun w => oneSidedMixRatio / 2 * Yh i w := ⟨_, fun _ => rfl⟩
  obtain ⟨Zo, hZo⟩ : ∃ Zo : ℕ → (Sym2 V → ℝ) → ℝ, ∀ i, Zo i = if i = j then fun w => max (Yh j w) (T j w) else Yh i := ⟨_, fun _ => rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ℕ → ℝ, ∀ i, g' i = if i = j then 0 else g i := ⟨_, fun _ => rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : ℕ → ℝ, ∀ i, L' i = if i = j then 0 else L i := ⟨_, fun _ => rfl⟩
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ℕ → ℝ, ∀ i, κ' i = if i = j then -o else κ i := ⟨_, fun _ => rfl⟩
  refine doorGrowth_turn X M0 hj (g := g') (L := L') (κ := κ') (Zr := Zr) (Zo := Zo) (fun B hB i hi' => ?_) (fun i hi' => ?_) (by rw [hκ', ite_eq_right (by omega)]; exact κ0) (fun i hi' => ?_) (by rw [hL', hg', ite_eq_left rfl, ite_eq_left rfl]; linarith) (fun i hi' => ?_) fun w hw => ?_
  · rw [hZr, hg', hL']
    by_cases c : i = j
    · subst c
      simp only [ite_true]
      have sB : S i ⊆ B := (growth_sub (by omega) S).trans hB
      have m := X.mem i hi'
      have w1 := fun w (hw : GrowthOk G B lo hi w) => (W i hi').2.walk w fun a b h => hw a b ⟨h.1, sB h.2.1, sB h.2.2⟩
      refine ⟨m.1, m.2, le_rfl, by simp [threeW], le_rfl, ((W i hi').2.thru B sB).mono (fun _ h => h) subset_rfl fun w hw => ?_, ((W i hi').2.back B sB).mono (fun _ h => h) subset_rfl fun w hw => ?_, ((hT i hi').1.go B sB).round.mono (fun _ h => h) subset_rfl fun w hw => ?_, ((hT i hi').1.back B sB).round.mono (fun _ h => h) subset_rfl fun w hw => ?_⟩
      · rw [threeRow_thru]; linarith [w1 w hw, le_max_left (oneSidedMixRatio / 2 * Yh i w) (T i w)]
      · rw [threeRow_thru]; linarith [w1 w hw, le_max_left (oneSidedMixRatio / 2 * Yh i w) (T i w)]
      · linarith [le_max_right (oneSidedMixRatio / 2 * Yh i w) (T i w)]
      · linarith [le_max_right (oneSidedMixRatio / 2 * Yh i w) (T i w)]
    · simp only [ite_eq_right c]
      exact own hi' (W i hi').2 B hB
  · have a := (W i hi').2.low
    have b := (hT i hi').1.off
    rw [hZo, hκ']
    by_cases c : i = j
    · subst c
      simp only [ite_true]
      refine ⟨a.memp, a.memq, fun w hw μ U h => max_le (a.walk w hw μ U h) (b.walk w hw μ U h), fun w hw μ U h J => ?_, fun w hw μ U h => ?_⟩
      · rw [max_eq_left (by linarith : -o ≤ 0), add_zero]
        exact max_le ((le_add_of_nonneg_right (le_max_left 0 (κ i))).trans (a.round w hw μ U h J)) (b.round w hw μ U h J)
      · have h1 := a.split w hw μ U h
        have h2 := b.split w hw μ U h
        have h3 := (W i hi').1.2.2.2
        have h4 := (hT i hi').2
        rcases max_choice (Yh i w) (T i w) with e | e <;> rw [e] <;> linarith
    · simp only [ite_eq_right c]; exact a
  · rw [hκ']; split_ifs
    exacts [le_rfl, (W i hi').1.2.2.2]
  · rw [hL', hg']
    split_ifs with c
    · linarith [rowLengths_gain_zero o0]
    · have h1 := doorNoFull_gain_gap o0 (W i hi').1
      obtain ⟨a, b, -, -⟩ := (W i hi').1
      linarith [le_max_left 0 (-κ i)]
  · have tj : T j w ≤ 6 * Yh l w := by
      have h1 := ((hT j hj).1.num w (ok hw hj)).2
      have h2 := least l (Finset.mem_range.2 (by omega))
      have h3 := ((hT l hl).1.num w (ok hw hl)).1
      have h4 := low hl (W l hl).2 (ok hw hl)
      have h5 := mul_le_mul_of_nonneg_right β2 (Y0 (ok hw hl) hl)
      linarith
    have tj0 := T0 (ok hw hj) hj
    have s1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range (M + 1)) => (show 2 * Zr i w ≤ fullCutsRatio * Zo i w + ((if i = j then 1 / 150000000000 * T j w else 0) - if i = l then 1 / 150000000000 * T j w else 0) by
      have hi' : i ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
      have y0 := Y0 (ok hw hi') hi'
      rw [hZr, hZo, eγ]
      by_cases c : i = j
      · subst c
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun e => lj e.symm)]
        have m1 := le_max_left (Yh i w) (T i w)
        have m2 := le_max_right (Yh i w) (T i w)
        rw [eβ]
        rcases max_choice ((2 - 1 / 20000000000) / 2 * Yh i w) (T i w) with e | e <;> simp only [e] <;> linarith
      · rw [ite_eq_right c, ite_eq_right c, ite_eq_right c, eβ]
        by_cases c' : i = l
        · subst c'; rw [ite_eq_left rfl]; linarith
        · rw [ite_eq_right c']; linarith)
    have mj : j ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
    have ml : l ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left mj, ite_eq_left ml] at s1
    rw [Finset.mul_sum]
    linarith

end Run

/-! ## Nested rows -/

section Nest

variable {V V' : Type} [DecidableEq V] [DecidableEq V'] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H E : ℝ} {Ord : ℕ → (ℕ → MissKind) → Prop}

/-- **Nested rows with long ladders**, each with what it saves, `E`.  `old`: a row of `EstimatesDoorClosed`.  `ring`: a long ladder of single links, all inner cuts pairs (see `doorLadder_ring`); it saves nothing.  `row`: a row of such parts, of any length, whose savings fit; two parts next to each other save at most `2 o` together. -/
inductive DoorLadderNest (Ord : ℕ → (ℕ → MissKind) → Prop) (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → Prop
  | old {S : Finset V} {p q : V} {H E : ℝ} (h : DoorClosedNest Ord G lo hi S p q H E) : DoorLadderNest Ord G lo hi S p q H E
  | flip {S : Finset V} {p q : V} {H E : ℝ} (h : DoorLadderNest Ord G lo hi S p q H E) : DoorLadderNest Ord G lo hi S q p H E
  | ring {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H ℓ : ℕ → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (N7 : 7 ≤ N) (t2 : t ≤ 2 * fullCutsBand)
      (high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ t * o) (k0 : k 0 = .full) (k1 : k (N - 1) = .full) (kp : ∀ i, 0 < i → i + 1 < N → k i = .pair) (nodes : ∀ i ≤ N, S i = {p i, q i})
      (l0 : ℓ 0 = 0) (lN : ℓ N = 0) (hl : ∀ i ≤ N, 0 ≤ ℓ i ∧ ℓ i ≤ 5 / 9 * o) (low : ∀ i, 0 < i → i < N → G.Adj (p i) (q i) → ℓ i ≤ lo s(p i, q i)) (long : N * ((t - 1) * o) ≤ 2 * ∑ i ∈ Finset.range (N + 1), ℓ i)
      (h : ∀ i, i ≤ N → DoorPairsNest Ord G lo hi (S i) (p i) (q i) (H i)) : DoorLadderNest Ord G lo hi (growthNodes N S) (p 0) (p N) H' 0
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H e : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' E : ℝ} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (N1 : N ≠ 1) (near : ∀ i < N, e i + e (i + 1) ≤ 2 * o) (cap : ∀ i ≤ N, e i ≤ 6 / 5 * o) (fit : DoorGrowthSaves N o e E)
      (h : ∀ i, i ≤ N → DoorLadderNest Ord G lo hi (S i) (p i) (q i) (H i) (e i)) : DoorLadderNest Ord G lo hi (growthNodes N S) (p 0) (p N) H' E

theorem DoorLadderNest.pairs (h : DoorLadderNest Ord G lo hi S p q H E) : DoorPairsNest Ord G lo hi S p q H := by
  induction h with
  | old h => exact h.pairs
  | flip _ ih => exact .flip ih
  | ring X _ _ _ _ _ _ _ _ _ _ _ _ h => exact .row X h
  | row X _ _ _ _ _ ih => exact .row X ih

/-- **Every such row has a price.** -/
theorem DoorLadderNest.part (h : DoorLadderNest Ord G lo hi S p q H E) : ∃ X τ e, DoorLadderPart G lo hi S p q e X τ ∧ e ≤ E ∧ (e ≤ H ∨ ∀ o, H ≤ o → DoorNoFullCheap G lo hi S p q o) := by
  induction h with
  | old h =>
    obtain ⟨X, τ, d, e, h1, -, h3, h4⟩ := h.part
    exact ⟨X, τ, e, doorLadder_part_of h1, h3, h4⟩
  | flip _ ih =>
    obtain ⟨X, τ, e, h1, h3, h4⟩ := ih
    exact ⟨X, τ, e, h1.flip, h3, h4.imp_right fun c o ho => doorGrowth_cheap_flip (c o ho)⟩
  | ring X N7 t2 high k0 k1 kp nodes l0 lN hl low long h =>
    obtain ⟨Z, τ, P⟩ := doorLadder_ring X.frame N7 t2 high k0 k1 kp nodes X.two l0 lN hl low long
    have := X.frame.cap 0 X.frame.some
    have := X.frame.pos 0 X.frame.some
    exact ⟨Z, τ, 0, P, le_rfl, Or.inl (by linarith)⟩
  | @row N S p q H e o k H' E X N1 near cap fit h ih =>
    have ex : ∀ i, ∃ Y t e', i ≤ N → DoorLadderPart G lo hi (S i) (p i) (q i) e' Y t ∧ e' ≤ e i := fun i => by
      by_cases c : i ≤ N
      · obtain ⟨Y, t, e', h1, h2, -⟩ := ih i c; exact ⟨Y, t, e', fun _ => ⟨h1, h2⟩⟩
      · exact ⟨fun _ => 0, 0, 0, fun h => absurd h c⟩
    choose Y t E' hP using ex
    obtain ⟨Z, τ, P⟩ := doorLadder_row X.frame X.high (fun i hi' => (hP i hi').1) (fun i hi' => (hP i hi').2) near cap fit
    exact ⟨Z, τ, _, P, le_rfl, Or.inl ((fit.long N1).trans (X.frame.cap 0 X.frame.some))⟩

/-- A copy of such rows inside another graph. -/
theorem DoorLadderNest.copy (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorLadderNest Ord G lo hi S p q H E) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorLadderNest Ord G' lo' hi' (S.map f) (f p) (f q) H E := by
  induction h with
  | old h => exact fun hf => .old (h.copy f hf)
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @ring N S p q H ℓ o t k H' X N7 t2 high k0 k1 kp nodes l0 lN hl low long h =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    have m : ∀ i ≤ N, ∀ x, (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun i hi' x hx => growth_sub hi' S (by rw [nodes i hi']; simpa using hx)
    have port : ∀ i (x : V'), (x = f (p i) ∨ x = f (q i)) → ∃ x', (x' = p i ∨ x' = q i) ∧ x = f x' := fun i x hx => hx.elim (fun e => ⟨_, Or.inl rfl, e⟩) fun e => ⟨_, Or.inr rfl, e⟩
    rw [firstLinks_nodes_map]
    refine DoorLadderNest.ring (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩ N7 t2 (fun i hi' x y hx hy hxy => ?_) k0 k1 kp (fun i hi' => by rw [nodes i hi']; simp) l0 lN hl (fun i i0 i1 hab => ?_) long
      fun i hi => (h i hi).copy f fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    · obtain ⟨x, hx', rfl⟩ := port i x hx
      obtain ⟨y, hy', rfl⟩ := port (i + 1) y hy
      obtain ⟨h1, h2⟩ := hf x (m i hi'.le x hx') y (m _ hi' y hy')
      rw [(h2 (h1.1 hxy)).2]; exact high i hi' x y hx' hy' (h1.1 hxy)
    · obtain ⟨h1, h2⟩ := hf _ (m i i1.le _ (Or.inl rfl)) _ (m i i1.le _ (Or.inr rfl))
      rw [(h2 (h1.1 hab)).1]; exact low i i0 i1 (h1.1 hab)
  | @row N S p q H e o k H' E X N1 near cap fit h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).pairs.mem) hf
    rw [firstLinks_nodes_map]
    exact DoorLadderNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩ N1 near cap fit
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

/-! ## Boxes, trees and the strategy -/

section Boxes

variable {Ord : ℕ → (ℕ → MissKind) → Prop} {M : ℕ} {X : Fin M → GrowthBox} {o o₁ o' E' : ℝ} {E : Fin M → ℝ}

/-- **Trees with growth at least `9/5` and long ladders.**  `old`: a tree of `EstimatesDoorClosed`.  `ring`: a ladder of `M` boxes that are single links (`link`) with lower ends at least `ℓ j`; its cuts are full at both ends and pairs between, their links lie in `[c o, 2 c o]` with `2 c ≤ t`, and `(M + 1) (t - 1) o ≤ 2 ∑ ℓ j`.
`row`: a row of any length whose savings fit; neighbours save at most `2 o` together. -/
inductive DoorLadderTree (Ord : ℕ → (ℕ → MissKind) → Prop) : ℝ → ℝ → GrowthBox → Prop
  | old {o E : ℝ} {X : GrowthBox} (h : DoorClosedTree Ord o E X) : DoorLadderTree Ord o E X
  | flip {o E : ℝ} {X : GrowthBox} (h : DoorLadderTree Ord o E X) : DoorLadderTree Ord o E (oneSidedFlip X)
  | ring {M : ℕ} {X : Fin M → GrowthBox} {ℓ : Fin M → ℝ} {o₁ o o' t : ℝ} (M6 : 6 ≤ M) (h1 : 0 < o₁) (h0 : 0 < o) (le : o₁ ≤ o) (h : ∀ j, DoorPairsTree Ord o₁ (X j)) (link : ∀ j (v : (X j).V), v = (X j).port false ∨ v = (X j).port true)
      (hl : ∀ j, 0 ≤ ℓ j ∧ ℓ j ≤ 5 / 9 * o) (low : ∀ j, ℓ j ≤ (X j).lo s((X j).port false, (X j).port true)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) (ht : ∀ e, 2 * c e ≤ t) (t2 : t ≤ 2 * fullCutsBand) {κ : ℕ → MissKind}
      (hκ : DoorPairsPattern Ord M κ) (k0 : κ 0 = .full) (k1 : κ M = .full) (kp : ∀ i, 0 < i → i < M → κ i = .pair) (long : (M + 1) * ((t - 1) * o) ≤ 2 * ∑ j, ℓ j) (ho : 9 / 5 * o ≤ o') : DoorLadderTree Ord o' 0 (missBox X o c κ)
  | row {M : ℕ} {X : Fin M → GrowthBox} {E : Fin M → ℝ} {o₁ o o' E' : ℝ} (M1 : 1 ≤ M) (h1 : 0 < o₁) (h0 : 0 < o) (le : o₁ ≤ o) (h : ∀ j, DoorLadderTree Ord o₁ (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind}
      (hκ : DoorPairsPattern Ord M κ) (near : ∀ i < M + 1, doorClosedAt E i + doorClosedAt E (i + 1) ≤ 2 * o) (cap : ∀ j, E j ≤ 6 / 5 * o) (fit : DoorGrowthSaves (M + 1) o (doorClosedAt E) E') (ho : 9 / 5 * o ≤ o') : DoorLadderTree Ord o' E' (missBox X o c κ)

/-- A tree of `EstimatesDoorPairs` beside heavier cuts. -/
theorem doorLadder_pairs_mono {X : GrowthBox} (h : DoorPairsTree Ord o X) : o ≤ o' → DoorPairsTree Ord o' X := by
  induction h with
  | flip _ ih => exact fun h => .flip (ih h)
  | row h0 h hc hκ ho _ => exact fun h' => .row h0 h hc hκ (ho.trans h')

theorem DoorLadderTree.pairs {X : GrowthBox} {E : ℝ} (h : DoorLadderTree Ord o E X) : DoorPairsTree Ord o X := by
  induction h with
  | old h => exact h.pairs
  | flip _ ih => exact .flip ih
  | ring _ _ h0 le h _ _ _ hc _ _ hκ _ _ _ _ ho => exact .row h0 (fun j => doorLadder_pairs_mono (h j) le) hc hκ ho
  | row _ _ h0 le _ hc hκ _ _ _ ho ih => exact .row h0 (fun j => doorLadder_pairs_mono (ih j) le) hc hκ ho

/-- The numbers of the boxes add up along the row. -/
theorem doorLadder_at_sum (E : Fin M → ℝ) : ∑ i ∈ Finset.range (M + 1 + 1), doorClosedAt E i = ∑ j, E j := by
  rw [Finset.sum_range_succ, show doorClosedAt E (M + 1) = 0 by simp [doorClosedAt], add_zero, Finset.sum_range_succ', show doorClosedAt E 0 = 0 by simp [doorClosedAt], add_zero, ← Fin.sum_univ_eq_sum_range (fun i => doorClosedAt E (i + 1)) M]
  exact Finset.sum_congr rfl fun j _ => doorClosed_at E j

/-- A bound for the boxes is one for all parts. -/
theorem doorLadder_at_le {x y : ℝ} (hx : x ≤ 0) (hy : 0 ≤ y) (h : ∀ j, x ≤ E j ∧ E j ≤ y) (i : ℕ) : x ≤ doorClosedAt E i ∧ doorClosedAt E i ≤ y := by
  unfold doorClosedAt
  split_ifs
  exacts [h _, ⟨hx, hy⟩]

/-- The nested rows of such a tree. -/
def DoorLadderBox (Ord : ℕ → (ℕ → MissKind) → Prop) (X : GrowthBox) (o E : ℝ) : Prop :=
  @DoorLadderNest X.V X.dec Ord X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) o E

/-- Part `i` of a row of boxes. -/
theorem doorLadder_box_part (h : ∀ j, DoorLadderBox Ord (X j) o₁ (E j)) (h0 : 0 < o₁) {c : Sym2 (GrowthSum X) → ℝ} {κ : ℕ → MissKind} {S : ℕ → Finset (GrowthSum X)} (e0 : S 0 = {firstDoor X false 0}) (e1 : S (M + 1) = {firstDoor X false (M + 1)})
    (parts : ∀ j : Fin M, ∃ f : (X j).V ↪ GrowthSum X, S (j + 1) = (@Finset.univ _ (X j).fin).map f ∧ firstDoor X false (j + 1) = f ((X j).port false) ∧ firstDoor X true (j + 1) = f ((X j).port true) ∧
      ∀ x y, ((missBox X o c κ).G.Adj (f x) (f y) ↔ (X j).G.Adj x y) ∧ (missBox X o c κ).lo s(f x, f y) = (X j).lo s(x, y) ∧ (missBox X o c κ).hi s(f x, f y) = (X j).hi s(x, y)) {i : ℕ} (hi : i ≤ M + 1) :
    @DoorLadderNest (GrowthSum X) (missBox X o c κ).dec Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) o₁ (doorClosedAt E i) := by
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
  · rw [e0]; exact .old (.node _ h0.le (by simp [doorClosedAt]))
  · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .old (.node _ h0.le (by simp [doorClosedAt]))
  · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
    let fj := (X j).fin
    let dj := (X j).dec
    rw [f1, f2, f3, doorClosed_at]; exact (h j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩

theorem DoorLadderTree.box {X : GrowthBox} {E : ℝ} (h : DoorLadderTree Ord o E X) : DoorLadderBox Ord X o E := by
  induction h with
  | @old o E X h =>
    let _ : DecidableEq X.V := X.dec
    let _ : Fintype X.V := X.fin
    exact DoorLadderNest.old h.box
  | @flip o E X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorLadderNest.flip ih
  | @ring M X ℓ o₁ o o' t M6 h1 h0 le h link hl low c hc ht t2 κ hκ k0 k1 kp long ho =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).good.2.2) h0 hc hκ ho
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have F := K.frame
    have K' : DoorPairsLayout Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (M + 1) S (firstDoor X false) (firstDoor X true) (fun _ => o₁) o κ o' :=
      ⟨⟨F.some, F.first, F.last, F.pos, F.cut, F.low, F.apart, F.only, fun _ _ => ⟨le, le⟩, F.cap⟩, K.high, K.two, K.order⟩
    have at0 := doorLadder_at_le (E := ℓ) le_rfl (by positivity) hl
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
    have := DoorLadderNest.ring (ℓ := doorClosedAt ℓ) (t := t) K' (by omega) t2 (fun i hi' x y hx hy _ => ?_) k0 k1 (fun i i0 i1 => kp i i0 (by omega)) two (by simp [doorClosedAt]) (by simp [doorClosedAt]) (fun i _ => at0 i)
      (fun i i0 i1 _ => ?_) (by rw [doorLadder_at_sum]; push_cast; exact long) fun i hi => ?_
    · rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this
    · have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi'.le).1
      have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi').1
      rw [show (missBox X o c κ).hi s(x, y) = 2 * (c s(x, y) * o) from mixedGlue_out (fun j => (X j).hi) (fun e => 2 * (c e * o)) (by omega)]
      have := mul_le_mul_of_nonneg_right (ht s(x, y)) h0.le
      linarith
    · obtain ⟨j, rfl⟩ : ∃ j : Fin M, i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
      obtain ⟨f, -, f2, f3, f4⟩ := parts j
      rw [f2, f3, doorClosed_at, (f4 _ _).2.1]; exact low j
    · rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0]; exact .node _ h1.le
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .node _ h1.le
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3]; exact (h j).good.1.copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
  | @row M X E o₁ o o' E' M1 h1 h0 le h c hc κ hκ near cap fit ho ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ ho
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have F := K.frame
    have K' : DoorPairsLayout Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (M + 1) S (firstDoor X false) (firstDoor X true) (fun _ => o₁) o κ o' :=
      ⟨⟨F.some, F.first, F.last, F.pos, F.cut, F.low, F.apart, F.only, fun _ _ => ⟨le, le⟩, F.cap⟩, K.high, K.two, K.order⟩
    have := DoorLadderNest.row K' (by omega) near (fun i _ => by
      unfold doorClosedAt
      split_ifs
      · exact cap _
      · positivity) fit fun i hi => doorLadder_box_part ih h1 e0 e1 parts hi
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **Every copy of a row at the root has a plan with the ratio `fullCutsRatio`.** -/
theorem doorLadder_root_plan (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorLadderTree Ord o (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) {m : ℕ} (e : (missBox X o c κ).V ≃ Fin m)
    {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ (missBox X o c κ).G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = (missBox X o c κ).lo s(a, b) ∧ hi s(e a, e b) = (missBox X o c κ).hi s(a, b)) :
    ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e ((missBox X o c κ).port false)) (e ((missBox X o c κ).port true)) fullCutsRatio T := by
  obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ.kinds (le_refl (9 / 5 * o))
  let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
  have R : ∀ i ≤ M + 1, DoorLadderNest Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) o (doorClosedAt E i) := fun i hi => doorLadder_box_part (fun j => (h j).box) h0 e0 e1 parts hi
  have hf : ∀ x y, (G.Adj (e x) (e y) ↔ (missBox X o c κ).G.Adj x y) ∧ ((missBox X o c κ).G.Adj x y → lo s(e x, e y) = (missBox X o c κ).lo s(x, y) ∧ hi s(e x, e y) = (missBox X o c κ).hi s(x, y)) := fun x y => ⟨h1 x y, fun _ => h2 x y⟩
  have Z := K.old.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) (fun i hi => (R i hi).pairs.mem) fun x _ y _ => hf x y
  have R' := fun i (hi' : i ≤ M + 1) => (R i hi').copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => hf x y
  have hs : OneSidedMixSpan G lo hi := fun a b hab => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨a1, a2, a3⟩ := doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc a b ((h1 a b).1 hab)
    rw [(h2 a b).1, (h2 a b).2]
    exact ⟨a1, a2, by linarith⟩
  have M1 := hκ.some
  have leg := doorShort_row_leg (Q := DoorLadderFit G lo hi o) (fun h => h.flip) (fun h => h.1) (fun Y M0 h => doorLadder_run Y M0 h) hs ⟨Z.frame, Z.high, fun i i0 i1 e' => K.two i i0 i1 (e.injective e'), trivial⟩ (by omega) hκ.first hκ.final
    (fun i i0 i1 => hκ.inner i i0 (by omega)) (by simp only [e0]; exact Finset.map_singleton _ _) (by simp only [e1]; exact Finset.map_singleton _ _) (fun i hi' => (R' i hi').pairs.mem) fun i _ i2 => by
      obtain ⟨Z, τ, e, h1, -, h3⟩ := (R' i i2.le).part
      exact ⟨(R' i i2.le).pairs.good snd hs, Z, τ, e, h1, h3.imp_right fun h => h o le_rfl⟩
  have P := leg.plan
  have u : (growthNodes (M + 1) fun i => (S i).map e.toEmbedding) = Finset.univ := by
    refine (firstLinks_nodes_map (V := (missBox X o c κ).V) e.toEmbedding (M + 1) S).symm.trans ?_
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, iff_true]
    exact ⟨e.symm v, nodes.ge (@Finset.mem_univ _ fR _), e.apply_symm_apply v⟩
  rw [u, firstLinks_door_zero, firstLinks_door_last] at P
  exact P

/-- **Chains of two-door runs of every length `M ≥ 1`, at the root, over trees with long ladders.**  As `doorClosed_tree`, but the trees may contain ladders of any length whose inner cuts are pairs, at any depth (`DoorLadderTree`).
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorLadder_tree (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorLadderTree Ord o (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) :
    (∃ K : Known, FirstCopy (missBox X o c κ) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (missBox X o c κ) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  refine ⟨doorPairs_known_of (doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc) (fun h => by cases h) (fun e _ _ _ h1 h2 => ?_) (rowLengths_link _ _ _), fun I hI => ?_⟩
  · obtain ⟨T, hT⟩ := doorLadder_root_plan snd h0 h hc hκ e h1 h2
    exact ⟨T, hT.tour⟩
  · refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
    obtain ⟨e, h1, h2, h3, h4⟩ := hI
    obtain ⟨T, hT⟩ := doorLadder_root_plan snd h0 h hc hκ e h1 h2
    rw [← h3, ← h4] at hT
    have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
      funext a b; simp [BranchLink]
    have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
      ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
    exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **Every ladder of `9` single links or more at growth `9/5` is such a tree**: links with lower end at least `5/9 o`, inner cuts pairs, the factors `c` of the cuts all `1`; or any factors up to `1 + 10^-10` if there are `10` links or more.  Shorter ladders are trees of `EstimatesDoorGrowth` (`doorGrowth_tree_nine`). -/
theorem doorLadder_tree_links (h1 : 0 < o₁) (h0 : 0 < o) (le : o₁ ≤ o) (h : ∀ j, DoorPairsTree Ord o₁ (X j)) (link : ∀ j (v : (X j).V), v = (X j).port false ∨ v = (X j).port true) (low : ∀ j, 5 / 9 * o ≤ (X j).lo s((X j).port false, (X j).port true))
    {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) (hM : (9 ≤ M ∧ ∀ e, c e = 1) ∨ 10 ≤ M) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ) (k0 : κ 0 = .full) (k1 : κ M = .full) (kp : ∀ i, 0 < i → i < M → κ i = .pair) (ho : 9 / 5 * o ≤ o') :
    DoorLadderTree Ord o' 0 (missBox X o c κ) := by
  have b1 : (2 : ℝ) ≤ 2 * fullCutsBand := by unfold fullCutsBand; norm_num
  have sum : ∑ _j : Fin M, 5 / 9 * o = M * (5 / 9 * o) := by simp
  have hl : ∀ _ : Fin M, 0 ≤ 5 / 9 * o ∧ 5 / 9 * o ≤ 5 / 9 * o := fun _ => ⟨by positivity, le_rfl⟩
  rcases hM with ⟨M9, one⟩ | M10
  · refine .ring (ℓ := fun _ => 5 / 9 * o) (t := 2) (by omega) h1 h0 le h link hl low hc (fun e => by rw [one e]; norm_num) b1 hκ k0 k1 kp ?_ ho
    have := mul_le_mul_of_nonneg_right (show (9 : ℝ) ≤ M by exact_mod_cast M9) h0.le
    rw [sum]; linarith
  · refine .ring (ℓ := fun _ => 5 / 9 * o) (t := 2 * fullCutsBand) (by omega) h1 h0 le h link hl low hc (fun e => by linarith [(hc e).2]) le_rfl hκ k0 k1 kp ?_ ho
    have := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ M by exact_mod_cast M10) h0.le
    rw [sum]; unfold fullCutsBand; linarith

/-- **A row over such trees is one** if at most `7` boxes save more than `o` and no two neighbours save more than `2 o` together.  If no box saves more than `o` nothing else is asked. -/
theorem doorLadder_tree_row (M1 : 1 ≤ M) (h0 : 0 < o) (h : ∀ j, DoorLadderTree Ord o (E j) (X j)) (hE : ∀ j, E j ≤ 10 / 9 * fullCutsBand * o) (J : Finset (Fin M)) (hJ : J.card ≤ 7) (hD : ∀ j ∉ J, E j ≤ o) (near : ∀ i < M + 1, doorClosedAt E i + doorClosedAt E (i + 1) ≤ 2 * o)
    {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ) (ho : 9 / 5 * o ≤ o') : DoorLadderTree Ord o' (9 / 5 * o) (missBox X o c κ) := by
  have fit := doorClosed_few h0 hE J hJ hD
  rw [show doorGrowthDrop (M + 1) o = 9 / 5 * o from ite_eq_right (by omega)] at fit
  exact .row M1 h0 h0 le_rfl h hc hκ near (fun j => (hE j).trans (mul_le_mul_of_nonneg_right (by unfold fullCutsBand; norm_num) h0.le)) fit ho

/-- **These rows occur over levels of every depth at growth `9/5`, with rows of any lengths** `m n`, ladders of single links included.  Level `1` is a ladder of `m 0` single links `[1, 2]` with cuts `[o 0, 2 o 0]`: if it has `9` links or more its inner cuts are pairs and `(m 0 + 1) o 0 ≤ 2 m 0`, which holds for `o 0 = 9/5`.
All higher rows may have any cuts that `DoorPairsPattern` allows.  The root has `M ≥ 2` parts and pairs only between them; for `n = 1` the ladders stand directly inside the root run. -/
theorem doorLadder_exists {o : ℕ → ℝ} (g0 : 9 / 5 ≤ o 0) (g1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {m : ℕ → ℕ} (m1 : ∀ n, 1 ≤ m n) {κ₀ : ℕ → ℕ → MissKind} (h₀ : ∀ n, DoorPairsPattern DoorNoFullOrder (m n) (κ₀ n))
    (m8 : m 0 ≤ 8 ∨ (κ₀ 0 0 = .full ∧ κ₀ 0 (m 0) = .full ∧ (∀ i, 0 < i → i < m 0 → κ₀ 0 i = .pair) ∧ (m 0 + 1) * o 0 ≤ 2 * m 0)) (hM : 2 ≤ M) (n : ℕ) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ i, Y (i + 1) = missBox (fun _ : Fin (m i) => Y i) (o i) (fun _ => 1) (κ₀ i)) ∧ (∀ i, DoorPairsLevels DoorNoFullOrder o i (Y i) ∧ ∃ E, DoorLadderTree DoorNoFullOrder (o i) E (Y i)) ∧
    ∃ κ : ℕ → MissKind, DoorShortPattern M κ ∧ (∀ i, 0 < i → i < M → κ i = .pair) ∧
    ∃ K : Known, FirstCopy (missBox (fun _ : Fin M => Y n) (o n) (fun _ => 1) κ) K ∧ K.vartheta = 2 ∧ ∀ I : Instance, I.known = K → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have snd := doorNoFull_sound
  have pos := rowLengths_pos g0 g1
  let Y : ℕ → GrowthBox := fun n => Nat.rec oneSidedBase (fun i Z => missBox (fun _ : Fin (m i) => Z) (o i) (fun _ => 1) (κ₀ i)) n
  have b0 : 9 / 5 ≤ 10 / 9 * fullCutsBand * (9 / 5) := by unfold fullCutsBand; norm_num
  obtain ⟨z1, z2, -⟩ := doorClosed_tree_few (Ord := DoorNoFullOrder) (M := 0) (X := fun j => j.elim0) (E := fun j => j.elim0) (o' := o 0) one_pos (fun j => j.elim0) (fun j => j.elim0) ∅ (by simp) (fun j => j.elim0) (c := fun _ => 1) (fun _ => rowLengths_one) (κ := fun _ => .full) ⟨fun _ _ => Or.inl rfl, snd.full _⟩ (by rw [mul_one]; exact g0)
  have lev : ∀ n, DoorPairsLevels DoorNoFullOrder o n (Y n) := fun n => by
    induction n with
    | zero => exact .zero
    | succ n ih => exact .succ (m1 n) (X := fun _ => Y n) (fun _ => ih) (c := fun _ => 1) (fun _ => rowLengths_one) (h₀ n)
  have ex : ∀ n, ∃ E, DoorLadderTree DoorNoFullOrder (o (n + 1)) E (Y (n + 1)) ∧ E ≤ o (n + 1) := fun n => by
    induction n with
    | zero =>
      rcases m8 with m8 | ⟨k0, k1, kp, long⟩
      · have fit := ((doorGrowth_fits_nine (pos 0) (Nat.succ_pos (m 0)) (by omega)).saves (pos 0) (Nat.succ_pos _) (by have := pos 0; unfold fullCutsBand; positivity)).mono (e' := doorClosedAt fun _ : Fin (m 0) => doorGrowthDrop (0 + 1) 1) fun i i0 i1 => by
          obtain ⟨j, rfl⟩ : ∃ j : Fin (m 0), i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
          rw [doorClosed_at]; exact z2
        exact ⟨_, .old (.row (X := fun _ : Fin (m 0) => Y 0) (pos 0) (pos 0) le_rfl (fun _ => z1) (c := fun _ => 1) (fun _ => rowLengths_one) (h₀ 0) fit (g1 0)), (fit.long (by have := m1 0; omega)).trans (g1 0)⟩
      · have M9 : 9 ≤ m 0 := by
          have h1 : ((m 0 : ℝ) + 1) * (9 / 5) ≤ 2 * m 0 := (mul_le_mul_of_nonneg_left g0 (by positivity)).trans long
          have h2 : (9 : ℝ) ≤ m 0 := by linarith
          exact_mod_cast h2
        have lo1 : oneSidedBase.lo s(oneSidedBase.port false, oneSidedBase.port true) = 1 := (mixedRow_first_cut (M := 0) (fun j => j.elim0) 1 (fun _ => 1) false).2.1.trans (by norm_num)
        refine ⟨0, .ring (X := fun _ : Fin (m 0) => Y 0) (ℓ := fun _ => 1) (t := 2) (by omega) (pos 0) (pos 0) le_rfl (fun _ => z1.pairs) (fun _ v => ?_) (fun _ => ⟨zero_le_one, by linarith⟩) (fun _ => lo1.ge) (c := fun _ => 1) (fun _ => rowLengths_one) (fun _ => by norm_num) (by unfold fullCutsBand; norm_num) (h₀ 0) k0 k1 kp ?_ (g1 0), (pos 1).le⟩
        · rcases v with (b | ⟨j, -⟩)
          · cases b
            exacts [Or.inl rfl, Or.inr rfl]
          · exact j.elim0
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          linarith
    | succ n ih =>
      obtain ⟨E, h1, h2⟩ := ih
      have op := pos (n + 1)
      have b1 : o (n + 1) ≤ 10 / 9 * fullCutsBand * o (n + 1) := le_mul_of_one_le_left op.le (by unfold fullCutsBand; norm_num)
      have le : ∀ i, doorClosedAt (fun _ : Fin (m (n + 1)) => E) i ≤ o (n + 1) := fun i => by
        unfold doorClosedAt
        split_ifs
        exacts [h2, op.le]
      exact ⟨_, doorLadder_tree_row (X := fun _ : Fin (m (n + 1)) => Y (n + 1)) (m1 _) op (fun _ => h1) (fun _ => h2.trans b1) ∅ (by simp) (fun _ _ => h2) (fun i _ => by linarith [le i, le (i + 1)]) (c := fun _ => 1) (fun _ => rowLengths_one) (h₀ (n + 1)) (g1 (n + 1)), g1 (n + 1)⟩
  have ex : ∀ n, ∃ E, DoorLadderTree DoorNoFullOrder (o n) E (Y n) := fun n => by
    cases n with
    | zero => exact ⟨_, .old z1⟩
    | succ n => exact (ex n).imp fun _ h => h.1
  obtain ⟨κ, k0, k1, k2⟩ : ∃ κ : ℕ → MissKind, κ 0 = .into ∧ κ M = .out ∧ ∀ i, 0 < i → i < M → κ i = .pair :=
    ⟨fun i => if i = 0 then .into else if i = M then .out else .pair, by simp, by simp [show M ≠ 0 by omega], fun i i0 i1 => by simp [show i ≠ 0 by omega, show i ≠ M by omega]⟩
  have pat : DoorShortPattern M κ := ⟨by omega, k0, k1, fun i i0 i1 => Or.inl (Or.inr (Or.inl (k2 i i0 i1)))⟩
  obtain ⟨E, hY⟩ := ex n
  obtain ⟨⟨K, K1, K2⟩, r⟩ := doorLadder_tree (X := fun _ : Fin M => Y n) (E := fun _ => E) snd (pos n) (fun _ => hY) (c := fun _ => 1) (fun _ => rowLengths_one) pat
  exact ⟨Y, rfl, fun _ => rfl, fun i => ⟨lev i, ex i⟩, κ, pat, k2, K, K1, K2, fun I hI => r I (hI ▸ K1)⟩

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorLadder_no_family (snd : DoorPairsSound Ord) {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (M : ℕ) (X : Fin M → GrowthBox) (E : Fin M → ℝ) (o : ℝ) (c : Sym2 (GrowthSum X) → ℝ) (κ : ℕ → MissKind),
    0 < o ∧ (∀ j, DoorLadderTree Ord o (E j) (X j)) ∧ (∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) ∧ DoorShortPattern M κ ∧ FirstCopy (missBox X o c κ) I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨M, X, E, o, c, κ, h0, h1, h2, h3, h4⟩, h5⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h5.trans ((doorLadder_tree snd h0 h1 h2 h3).2 I h4)

end Boxes

/-! ## The old price is false from `13` cuts on -/

section Low

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi w : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V}

omit [DecidableEq V] in
/-- What the way back costs at least is paid twice by the price: `d ≤ 2 X`. -/
theorem doorLadder_out {T : Finset V} {a b : V} {d h τ : ℝ} {X : (Sym2 V → ℝ) → ℝ} (P : DoorGrowthPart G lo hi T a b d h X τ) (hw : GrowthOk G T lo hi w) (h0 : ∀ x y, BranchLink G T x y → 0 ≤ w s(x, y)) : d / 2 ≤ X w := by
  obtain ⟨E, ⟨W, -, w2⟩, h2, -⟩ := P.go T subset_rfl
  have pos : ∀ l : List V, l.IsChain (BranchLink G T) → 0 ≤ walkWeight w l := fun l => by
    induction l with
    | nil => exact fun _ => le_rfl
    | cons x l ih =>
      intro hc
      match l, ih, hc with
      | [], _, _ => exact le_rfl
      | y :: l, ih, hc =>
        have hc := List.isChain_cons_cons.1 hc
        have h1 := ih hc.2
        have h2 := h0 x y hc.1
        show 0 ≤ w s(x, y) + walkWeight w (y :: l)
        linarith
  linarith [pos _ (w2 w).1.chain, (w2 w).2.2 hw, h2 w hw]

/-- **In a ladder of single links the ring is below every price of `EstimatesDoorGrowth` from `13` cuts on**: `doorClosed_ladder_row` with a better constant.  At the first cut the price may be `d 0 / 2` less than a link, but then the price of the first part is at least `d 0 / 2`. -/
theorem doorLadder_low_row {H : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ} (F : MissFrame G lo N S p q H (fun _ => 1) k H') (N2 : 2 ≤ N) (pairs : ∀ i, 0 < i → i + 1 < N → k i = .pair) (nodes : ∀ i ≤ N, S i = {p i, q i}) (two : ∀ i, 0 < i → i < N → p i ≠ q i)
    (a1 : ∀ i < N, G.Adj (p i) (p (i + 1))) (a2 : ∀ i < N, G.Adj (q i) (q (i + 1))) (hw : GrowthOk G (growthNodes N S) lo hi w) (w1 : ∀ i < N, w s(p i, p (i + 1)) = 1 ∧ w s(q i, q (i + 1)) = 1) (w2 : ∀ i, 0 < i → i < N → w s(p i, q i) = 10 / 9) :
    ∃ T, ModesTour G (growthNodes N S) (p 0) (p 0) T ∧ ∀ (X n : ℕ → (Sym2 V → ℝ) → ℝ) (d h τ : ℕ → ℝ), (∀ i ≤ N, DoorGrowthPart G lo hi (S i) (p i) (q i) (d i) (h i) (X i) (τ i) ∧ 9 / 5 * d i ≤ 1) → DoorGrowthPrice G N p q d n →
      walkWeight w T + (2 * N - 25) / 18 ≤ doorShortRow N X n w := by
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S ∧ q i ∈ growthNodes N S := fun i hi' => ⟨growth_sub hi' S (by rw [nodes i hi']; simp), growth_sub hi' S (by rw [nodes i hi']; simp)⟩
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := doorClosed_ring (R := BranchLink G (growthNodes N S)) w (fun i hi' => ⟨a1 i hi', (mem i hi'.le).1, (mem _ hi').1⟩) (fun i hi' => ⟨(a2 i hi').symm, (mem _ hi').2, (mem i hi'.le).2⟩) F.last N 0 (Nat.zero_add N)
  refine ⟨T, ⟨t1, by rw [t2, F.first], t3, fun v => ?_⟩, fun X n d h τ P L => ?_⟩
  · rw [t4, closed_nodes]
    exact ⟨fun ⟨j, _, j2, e⟩ => ⟨j, j2, by rw [nodes j j2]; simpa using e⟩, fun ⟨j, j2, e⟩ => ⟨j, Nat.zero_le _, j2, by rw [nodes j j2] at e; simpa using e⟩⟩
  have ring : walkWeight w T = 2 * N := by
    rw [t5, Finset.sum_congr rfl fun i hi' => show w s(p i, p (i + 1)) + w s(q i, q (i + 1)) = 2 by obtain ⟨a, b⟩ := w1 i (Finset.mem_Ico.1 hi').2; rw [a, b]; norm_num]
    simp; ring
  have low : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → 1 ≤ w s(x, y) := fun i hi' x y hx hy hxy =>
    (F.low i hi' x y hx hy hxy).trans (hw x y ⟨hxy, by rcases hx with rfl | rfl; exacts [(mem i hi'.le).1, (mem i hi'.le).2], by rcases hy with rfl | rfl; exacts [(mem _ hi').1, (mem _ hi').2]⟩).1
  have one : ∀ c < N, ∀ z : ℝ, ∑ i ∈ Finset.range N, (if i = c then z else 0) = z := fun c hc z => by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hc)]
  have low0 : ∀ {x y}, BranchLink G {p 0, q 0} x y → False := fun {x y} h => by
    have hx := h.2.1
    have hy := h.2.2
    rw [← F.first] at hx hy
    simp only [Finset.pair_eq_singleton, Finset.mem_singleton] at hx hy
    exact G.loopless.irrefl _ (hx ▸ hy ▸ h.1)
  have d0 := (P 0 (Nat.zero_le _)).1.pos
  -- the parts
  have x1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (show 10 / 9 - (if i = 0 then 10 / 9 - d 0 / 2 else 0) ≤ X i w by
    have iN := Finset.mem_range.1 hi'
    have Q := (P i iN.le).1
    have ok := port_row_sub iN.le hw
    split_ifs with i0
    · subst i0; linarith [doorLadder_out Q ok fun x y h => (low0 (nodes 0 (Nat.zero_le _) ▸ h)).elim]
    · rw [nodes i iN.le] at Q ok
      have r := w2 i (by omega) iN
      have := doorClosed_rung Q (two i (by omega) iN) (by rw [r]; norm_num) ok
      linarith)
  have x2 : 0 ≤ X N w := by
    have Q := (P N le_rfl).1
    linarith [Q.base, (Q.num w (port_row_sub le_rfl hw)).1]
  -- the cuts
  have x3 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (show 1 - (if i = 0 then d 0 / 2 else 0) - (if i = N - 1 then 5 / 18 else 0) ≤ n i w by
    have iN := Finset.mem_range.1 hi'
    rcases L.one i iN w with ⟨x, u, hx, hu, hxu, e⟩ | ⟨u, hu, h1, h2, e⟩
    · have := low i iN x u hx hu hxu
      split_ifs <;> linarith
    · have l1 := low i iN _ u (Or.inl rfl) hu h1
      have l2 := low i iN _ u (Or.inr rfl) hu h2
      have l3 := (P i iN.le).2
      by_cases c : 0 < i ∧ i + 1 < N
      · exfalso
        have cut := F.cut i iN
        rw [pairs i c.1 c.2] at cut
        obtain ⟨a, a', b, b', g1, g2, -, -, n1, n2⟩ := cut
        rcases g1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases g2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu with rfl | rfl <;> contradiction
      · split_ifs with c1 <;> first | omega | linarith | (subst c1; linarith))
  simp only [Finset.sum_sub_distrib, one 0 (by omega), one (N - 1) (by omega), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at x1 x3
  unfold doorShortRow
  rw [Finset.sum_range_succ, ring]
  linarith

/-- **`doorClosed_ladder` from `12` single links on** (`13` cuts), in place of `15`: a closed tour costs at least `(2 M - 23)/18` less than the row, for all prices that `EstimatesDoorGrowth` allows. -/
theorem doorLadder_low {M : ℕ} (hM : 12 ≤ M) :
    DoorPairsTree DoorNoFullOrder (9 / 5) (doorClosedLadder M) ∧
    let _ : DecidableEq (GrowthSum fun _ : Fin M => doorClosedLink) := (doorClosedLadder M).dec
    let G : SimpleGraph (GrowthSum fun _ : Fin M => doorClosedLink) := (doorClosedLadder M).G
    let lo : Sym2 (GrowthSum fun _ : Fin M => doorClosedLink) → ℝ := (doorClosedLadder M).lo
    let hi : Sym2 (GrowthSum fun _ : Fin M => doorClosedLink) → ℝ := (doorClosedLadder M).hi
    let p : ℕ → GrowthSum fun _ : Fin M => doorClosedLink := firstDoor _ false
    let q : ℕ → GrowthSum fun _ : Fin M => doorClosedLink := firstDoor _ true
    ∃ S : ℕ → Finset (GrowthSum fun _ : Fin M => doorClosedLink), DoorPairsLayout DoorNoFullOrder G lo hi (M + 1) S p q (fun _ => 1) 1 (doorClosedKind M) (9 / 5) ∧
      growthNodes (M + 1) S = @Finset.univ _ (doorClosedLadder M).fin ∧
      ∃ w, GrowthOk G (growthNodes (M + 1) S) lo hi w ∧ ∃ T, ModesTour G (growthNodes (M + 1) S) (p 0) (p 0) T ∧
        ∀ (X n : ℕ → (Sym2 (GrowthSum fun _ : Fin M => doorClosedLink) → ℝ) → ℝ) (d h τ : ℕ → ℝ), (∀ i ≤ M + 1, DoorGrowthPart G lo hi (S i) (p i) (q i) (d i) (h i) (X i) (τ i) ∧ 9 / 5 * d i ≤ 1) → DoorGrowthPrice G (M + 1) p q d n →
          walkWeight w T + (2 * M - 23) / 18 ≤ doorShortRow (M + 1) X n w ∧ ∀ D, ¬ ClosedPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (doorShortRow (M + 1) X n) (doorShortRow (M + 1) X n) D := by
  have one := fun _ : Sym2 (GrowthSum fun _ : Fin M => doorClosedLink) => rowLengths_one
  have link : DoorPairsTree DoorNoFullOrder 1 doorClosedLink := .row (by norm_num) (fun j => j.elim0) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, doorNoFull_sound.full _⟩ (by norm_num)
  have kind : ∀ i, 0 < i → i < M → doorClosedKind M i = .pair := fun i i0 i1 => ite_eq_right (by omega)
  have pat : DoorPairsPattern DoorNoFullOrder M (doorClosedKind M) := doorNoFull_pattern (ite_eq_left (Or.inl rfl)) (ite_eq_left (Or.inr rfl)) (Or.inl fun i _ => by unfold doorClosedKind; split_ifs <;> simp)
    fun i j _ h => absurd h.1 (by unfold doorClosedKind; split_ifs <;> simp)
  refine ⟨.row one_pos (fun _ => link) one pat (by norm_num), ?_⟩
  intro dec G lo hi p q
  obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun _ => link.good.2.2) one_pos one pat (le_of_eq (mul_one (9 / 5 : ℝ)))
  have K : DoorPairsLayout DoorNoFullOrder G lo hi (M + 1) S p q (fun _ => 1) 1 (doorClosedKind M) (9 / 5) := K
  have door : ∀ b {i}, i ≤ M + 1 → growthPos (firstDoor (fun _ : Fin M => doorClosedLink) b i) = i := fun b i hi => (firstLinks_door_pos b hi).1
  obtain ⟨l1, -, l3⟩ := mixedRow_first_cut (M := 0) (fun j => j.elim0) (5 / 9) (fun _ => 1) false
  have l0 : doorClosedLink.G.Adj (doorClosedLink.port false) (doorClosedLink.port true) := (missBox_adj (M := 0) (X := fun j => j.elim0) (κ := fun _ => .full) (Nat.zero_le _) false false).2 ⟨false, false, rfl, rfl, rfl⟩
  have l3 : doorClosedLink.hi s(doorClosedLink.port false, doorClosedLink.port true) = 10 / 9 := l3.trans (by norm_num)
  have out : ∀ u v : GrowthSum fun _ : Fin M => doorClosedLink, growthPos u ≠ growthPos v → lo s(u, v) = 1 := fun u v h =>
    (show lo s(u, v) = 1 * 1 from mixedGlue_out (X := fun _ : Fin M => doorClosedLink) (fun _ => doorClosedLink.lo) (fun _ => (1 : ℝ) * 1) h).trans (one_mul 1)
  have inn : ∀ j : Fin M, hi s(Sum.inr ⟨j, doorClosedLink.port false⟩, Sum.inr ⟨j, doorClosedLink.port true⟩) = 10 / 9 := fun j =>
    (show _ = doorClosedLink.hi s(doorClosedLink.port false, doorClosedLink.port true) from mixedGlue_in (X := fun _ : Fin M => doorClosedLink) (fun _ => doorClosedLink.hi) (fun _ => (2 : ℝ) * (1 * 1)) j _ _).trans l3
  have side : ∀ b, ∀ i < M + 1, G.Adj (firstDoor _ b i) (firstDoor _ b (i + 1)) := fun b i hi =>
    (missBox_adj (Nat.lt_succ_iff.1 hi) b b).2 ⟨b, b, by unfold doorClosedKind; split_ifs <;> simp [MissKind.mask], rfl, rfl⟩
  have rung : ∀ i, 0 < i → i < M + 1 → hi s(p i, q i) = 10 / 9 := fun i i0 i1 => by
    obtain ⟨j, rfl⟩ : ∃ j : Fin M, i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    show hi s(firstDoor _ false _, firstDoor _ true _) = _
    rw [firstLinks_door_box, firstLinks_door_box]
    exact inn j
  -- the parts
  have two : ∀ i ≤ M + 1, S i = {p i, q i} := fun i hi => by
    rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
    · rw [e0]; simp [p, q, firstLinks_door_zero]
    · rw [e1]; simp [p, q, firstLinks_door_last]
    · obtain ⟨f, f1, f2, f3, -⟩ := parts j
      let fj : Fintype doorClosedLink.V := doorClosedLink.fin
      simp only [p, q]
      rw [f1, f2, f3]
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(b | ⟨j, -⟩), rfl⟩
        · cases b
          exacts [Or.inl rfl, Or.inr rfl]
        · exact j.elim0
      · rintro (rfl | rfl)
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  obtain ⟨w, hw1, hw2⟩ : ∃ w : Sym2 (GrowthSum fun _ : Fin M => doorClosedLink) → ℝ, (∀ e, (∃ i ≤ M + 1, e = s(p i, q i)) → w e = hi e) ∧ ∀ e, (¬ ∃ i ≤ M + 1, e = s(p i, q i)) → w e = lo e := by
    classical exact ⟨fun e => if ∃ i ≤ M + 1, e = s(p i, q i) then hi e else lo e, fun e h => ite_eq_left h, fun e h => ite_eq_right h⟩
  have ws : ∀ b, ∀ i < M + 1, w s(firstDoor _ b i, firstDoor _ b (i + 1)) = 1 := fun b i hi => by
    have d1 := door b hi.le
    have d2 := door b (i := i + 1) hi
    refine (hw2 _ ?_).trans (out _ _ (by omega))
    rintro ⟨l, hl, e⟩
    have d3 := door false hl
    have d4 := door true hl
    rcases Sym2.eq_iff.1 e with ⟨a, c⟩ | ⟨a, c⟩ <;> rw [a] at d1 <;> rw [c] at d2 <;> simp only [p, q] at d1 d2 <;> omega
  have ok : GrowthOk G (growthNodes (M + 1) S) lo hi w := fun a b hab => by
    have r : lo s(a, b) ≤ hi s(a, b) := (doorPairs_box_range (fun _ => link.good.2.1) one_pos one a b hab.1).2.1
    by_cases c : ∃ i ≤ M + 1, s(a, b) = s(p i, q i)
    · rw [hw1 _ c]; exact ⟨r, le_rfl⟩
    · rw [hw2 _ c]; exact ⟨le_rfl, r⟩
  obtain ⟨T, hT, less⟩ := doorLadder_low_row K.frame (by omega) (fun i i0 i1 => kind i i0 (by omega)) two K.two (side false) (side true) ok (fun i hi => ⟨ws false i hi, ws true i hi⟩)
    fun i i0 i1 => (hw1 _ ⟨i, i1.le, rfl⟩).trans (rung i i0 i1)
  refine ⟨S, K, nodes, w, ok, T, hT, fun X n d h τ P L => ?_⟩
  have key := less X n d h τ P L
  push_cast at key
  refine ⟨by linarith, fun D Q => ?_⟩
  have := closed_round_le Q ok hT
  have : (12 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

end Low

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorLadder
