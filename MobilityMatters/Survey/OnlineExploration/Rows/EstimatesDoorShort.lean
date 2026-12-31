module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorNoFull

@[expose] public section

/-!
# Online exploration, variant `estimates`: two-door runs of every length `M ≥ 1` without a full cut, over trees with growth at least `2 (1 + 10^-10)`, at `ϑ = 2`

Hub task #7682 (continues #7675, `EstimatesDoorNoFull`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**The task is solved only in part**: the growth has to be at least `2 (1 + 10^-10)`, where the task asks for `9/5`, and the short runs stand in the outermost row (the *root*) only.

An *open* cut is full, a pair, or has three links.  A *two-door run* has two parts or more, open cuts between them, a door at both ends, and here a single link of its own behind it.  `o` is the lower end of the cuts of a row, `M` the number of cuts of a run.
`EstimatesDoorNoFull` needs a full cut, or `M ≥ 10^10`, or a part with a cheap round trip.  Open were the other runs: the robot has to make a round trip in one part, and `OneSidedMixInv` does not bound what that costs.

## Results

Let `T w` be the sum, over all rows of a box at all levels, of the least link of each cut (`DoorShortSum`).

1. **Round trips, for all boxes of the trees** (`doorShort_round`): any growth (also `9/5`), any depth, any kinds and orders of cuts.  A round trip from either port costs at most `2 T w`.  So neither the depth nor the length makes a round trip dear against `T`.
2. **No tour is below `T`, for growth at least `2 (1 + 10^-10)`** (`doorShort_off`, `DoorShortNest.part`): a walk from port to port and a closed tour cost at least `T w`; two closed tours that together visit all nodes cost at least `T w - H`, where `H` is what a cut beside the box weighs at least.
   This is the invariant (a) that the task asks for, for these trees: with `T` as the offline number, a round trip has no extra cost.
3. **A two-door run of every length `M ≥ 1`** (`doorShort_run`), all cuts may be pairs, parts of any depth of such trees: a plan with ratio `2 - 1/(1.5 · 10^11)`, in both directions.
4. **Rows at the root** (`DoorShortRow.leg`, `doorShort_tree`): from one single link to the next, with open cuts and single links between them in any order.  So the row is a chain of two-door runs of any lengths, neighbours with one single link between them, and each run has the link behind it.
   Such a row over trees with growth at least `2 (1 + 10^-10)` is an instance with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it.
5. **The rows exist over levels of every depth** (`doorShort_exists`), for example with one pair cut between two boxes of level `n`; with at most `10^10` parts and pairs only they are no patterns of `EstimatesDoorNoFull`.
6. **No family of these instances proves row E2 at `ϑ = 2`** (`doorShort_no_family`).

## Why it works

*Round trips.*  The robot goes round part `i` from one port.  When it first visits the other port, it knows all links of cut `i`.  At the port with the least link it puts in a detour: over this link, round the rest of the row, and back over the same link (`doorShort_detour`, `doorShort_tail`).

*Offline.*  With an odd number of passages, a part can fall into two closed tours only beside a cut that is passed three times.  With an even number all cuts are passed twice, but for at most one.
In both cases the extra passages weigh at least as much as the parts save, because a part saves at most its dearest cut, and this is at most the least link of the row above.  Here the growth `2 (1 + 10^-10)` is used: at growth `9/5` a link of the row below may weigh `10/9 o`, and offline may save up to `1/9 o` in a part.

*A short run.*  The robot turns in the part `j` with the least `T`.  There it pays `2 T j`, and offline pays at least `T j`.  This part has no gain, but another part has gained `4 · 10^-11` of its own weight, and part `j` weighs at most about four times as much.  That pays for the ratio `2 - 1/(1.5 · 10^11)`.

*Why only at the root.*  The payment uses up the small gain that a part keeps for the level above (`A` in `OneSidedMixPiece`).  So the run is a *leg* (`DoorShortLeg`), not a block with a reserve.

All bounds are proved; no computation or search was used for this file.

## Status

"Sound" is `DoorPairsSound Ord`.  "Span" is `OneSidedMixSpan`.  "Least" is `DoorShortLeast G N p q m`: `m i` is the least link of cut `i`.  "Link" is `DoorBothLink`.

| Source | Lean | Status |
|---|---|---|
| (none) a walk cut at the first visit of a node | `doorShort_cut_eq`, `doorShort_to_prefix`, `doorShort_to_before`, `doorShort_from_prefix` | PROVED (hypotheses: the node is on the walk; for the others a common beginning with the node in it, or without it) |
| (none) a round trip with a detour that depends on the weights at both ports | `doorShort_detour` | PROVED (hypotheses: a round trip from `p` that visits `q`; for all weights at `p` and `q` a round trip from one of them with the price that is left) |
| (none) least links, read from both ends | `doorShort_least`, `DoorShortLeast.rev` | PROVED (hypotheses: each cut has a link; least) |
| (none) round trips through a row | `doorShort_tail`, `doorShort_loops` | PROVED (hypotheses: parts in `B` with their ports, least, round trips at `2 T i` from both ports of each part) |
| (none) **round trips `≤ 2 T` in all boxes of the trees, any growth** | `doorShort_round` | PROVED (hypothesis: `DoorPairsNest Ord`, any `Ord`) |
| (none) what cuts and parts cost at least | `doorShort_link`, `doorShort_cut_odd`, `doorShort_cut_even`, `doorShort_pay` | PROVED (hypotheses: `a ≥ 0` is at most all links of the cut and at most what the cut counts; the parity; for the last `h ≥ 0`) |
| (none) **no tour of a row is below its least links** | `doorShort_off` | PROVED (hypotheses: `MissFrame` with one lower end `o`, upper ends `≤ 2 (1 + 10^-10) o ≤ H'`, `H i ≥ 0`, least, parts `ClosedPart` with `T i`, `T i`, `T i - H i`) |
| (none) such parts: other end, larger `H` | `DoorShortPart.flip`, `DoorShortPart.mono` | PROVED (hypotheses: `DoorShortPart`; `H ≤ H₁`) |
| (none) **both for nested rows with growth `≥ 2 (1 + 10^-10)`** | `DoorShortNest.part` | PROVED (hypothesis: `DoorShortNest Ord`) |
| (none) these are nested rows of `EstimatesDoorPairs`; copies | `DoorShortNest.pairs`, `DoorShortNest.copy` | PROVED (hypotheses: `DoorShortNest`; for the second an embedding that keeps links and intervals) |
| (none) legs: price, blocks, two in a row, the plan | `doorShort_plan_nonneg`, `doorShort_leg_block`, `DoorShortLeg.series`, `DoorShortLeg.plan` | PROVED (hypotheses: span for the first two; for `series` one common node and no other link between the legs) |
| (none) **a two-door run of every length `M ≥ 1`, any open cuts** | `doorShort_run` | PROVED (hypotheses: link, `0 < M`, parts `OneSidedMixGood` and `DoorShortPart`, both beside cuts of weight `o`) |
| (none) cuts that are one link; the last one before a cut | `doorShort_single`, `doorShort_before` | PROVED (hypotheses: `into` behind a node, `out` before a node, or `one`; for the second each inner cut has one of two properties, and cut `0` the first) |
| (none) from runs to rows at the root, for parts with any property `Q` | `doorShort_row_leg` | PROVED (hypotheses: `Q` does not depend on the end, gives `OneSidedMixGood`, and holds for the parts between the ends; every two-door run with a single link behind it and parts with `Q` is a leg; span; the layout, kinds and ends of `DoorShortRow`) |
| (none) **a row at the root is a leg**; copies | `DoorShortRow.leg`, `DoorShortRow.copy` | PROVED (hypotheses: sound, span, `DoorShortRow Ord`; for the second an embedding that keeps links and intervals) |
| (none) trees and levels with this growth | `DoorShortTree.pairs`, `DoorShortTree.box`, `doorShort_box_part`, `doorShort_levels` | PROVED (hypotheses: `DoorShortTree Ord`; for the third boxes `DoorShortBox`, `o > 0` and the layout from `doorPairs_box_layout`; for the last sound, `2 (1 + 10^-10) ≤ o 0`, `2 (1 + 10^-10) o n ≤ o (n + 1)`, `DoorPairsLevels Ord`) |
| (none) patterns at the root; a plan for every copy | `DoorShortPattern.kinds`, `doorShort_root_plan` | PROVED (hypotheses: `DoorShortPattern`; for the second also those of `doorShort_tree`) |
| (none) **instances with `ϑ = 2`, ratio `≤ 2 - 1/(1.5 · 10^11)`** | `doorShort_tree` | PROVED (hypotheses: sound, `o > 0`, boxes `DoorShortTree Ord o`, lower ends in `[o, (1 + 10^-10) o]`, `DoorShortPattern`) |
| (none) the rows occur over every level, and are new | `doorShort_exists` | PROVED (hypotheses: growth as for `doorShort_levels`, `2 ≤ M`; new if `M ≤ 10^10`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorShort_no_family` | PROVED (hypotheses: sound; every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) short runs without a full cut over trees with growth in `[9/5, 2 (1 + 10^-10))` | none | NOT STATED |
| (none) short runs without a full cut inside a further level | none | NOT STATED |
| (none) a box of the trees in which `L` must be much larger than `o` | none | NOT STATED; none is known |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Growth in `[9/5, 2 (1 + 10^-10))` from one level to the next, for the parts of a two-door run with fewer than `10^10` cuts, none of them full, and no part `DoorNoFullCheap`.  Only result 1 holds there.
* Such runs in a row that is itself a part of a further row.  At the root they are covered, for the growth above; at an inner level they are not, for any growth.
* Rows at the root whose first cut is not `into` or whose last cut is not `out`, and rows at the root with inner `into` or `out` cuts, if they contain such a short run.
* Two-door runs that would have to share a single link (item (3) of #7675, now #7683): here each run has the single link behind it for itself.
* A lower bound for the numbers `L` and `g` of a box, and so the question whether `OneSidedMixInv` can be sharpened for all trees of growth `9/5`.
* Intervals of a cut outside `[o, 2 (1 + 10^-10) o]`, cuts of different weights in one row, and links other than those between the ports of neighbouring parts.
* `ϑ` other than `2`.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorShort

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

/-! ## A detour in the middle of a round trip -/

section Detour

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B U U' U₁ : Finset V} {Kn : (Sym2 V → ℝ) → Prop} {C C' : (Sym2 V → ℝ) → ℝ} {p q x : V}

/-- The walk before the first visit of `q`. -/
def doorShortTo (q : V) : List V → List V
  | [] => []
  | a :: l => if a = q then [] else a :: doorShortTo q l

/-- The walk behind the first visit of `q`. -/
def doorShortFrom (q : V) : List V → List V
  | [] => []
  | a :: l => if a = q then l else doorShortFrom q l

theorem doorShort_cut_eq : ∀ {l : List V}, q ∈ l → l = doorShortTo q l ++ q :: doorShortFrom q l
  | a :: l, h => by
    by_cases e : a = q
    · subst e; simp [doorShortTo, doorShortFrom]
    · have := doorShort_cut_eq (l := l) ((List.mem_cons.1 h).resolve_left fun h => e h.symm)
      simp only [doorShortTo, doorShortFrom, ite_eq_right e, List.cons_append]
      rw [← this]

/-- A common beginning with `q` in it fixes the walk up to `q`. -/
theorem doorShort_to_prefix : ∀ {r l : List V}, r <+: l → q ∈ r → doorShortTo q l = doorShortTo q r
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: r, [], h, _ => absurd (List.prefix_nil.1 h) (List.cons_ne_nil _ _)
  | a :: r, b :: l, h, hq => by
    obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
    by_cases e : a = q
    · simp [doorShortTo, e]
    · simp only [doorShortTo, ite_eq_right e]
      rw [doorShort_to_prefix h' ((List.mem_cons.1 hq).resolve_left fun h => e h.symm)]

/-- A beginning without `q` ends before `q`. -/
theorem doorShort_to_before : ∀ {r l : List V}, r <+: l → q ∉ r → r <+: doorShortTo q l
  | [], _, _, _ => List.nil_prefix
  | a :: r, [], h, _ => absurd (List.prefix_nil.1 h) (List.cons_ne_nil _ _)
  | a :: r, b :: l, h, hq => by
    obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
    have e : a ≠ q := fun e => hq (by simp [e])
    simp only [doorShortTo, ite_eq_right e]
    exact List.cons_prefix_cons.2 ⟨rfl, doorShort_to_before h' fun h => hq (List.mem_cons_of_mem _ h)⟩

theorem doorShort_from_prefix : ∀ {r l : List V}, r <+: l → q ∈ r → doorShortFrom q r <+: doorShortFrom q l
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: r, [], h, _ => absurd (List.prefix_nil.1 h) (List.cons_ne_nil _ _)
  | a :: r, b :: l, h, hq => by
    obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
    by_cases e : a = q
    · simpa [doorShortFrom, e] using h'
    · simp only [doorShortFrom, ite_eq_right e]
      exact doorShort_from_prefix h' ((List.mem_cons.1 hq).resolve_left fun h => e h.symm)

/-- **A round trip with a detour**: on a round trip from `p` that visits `q`, a second round trip is put in, from `p` or from `q`.  Where it starts and where it leads may depend on all weights at `p` and at `q`:
it starts at the first visit of `q`, or at the end, and then both are known. -/
theorem doorShort_detour (P : GrowthPlan G B Kn p p U C) (hq : q ∈ U)
    (h : ∀ ν : Sym2 V → ℝ, ∃ x, (x = p ∨ x = q) ∧ GrowthPlan G B (fun w => Kn w ∧ ∀ e, p ∈ e ∨ q ∈ e → w e = ν e) x x U' fun w => C' w - C w) (hU : ∀ v ∈ U₁, v ∈ U ∨ v ∈ U') :
    GrowthPlan G B Kn p p U₁ C' := by
  classical
  obtain ⟨W, w1, w2⟩ := P
  choose x hx D d1 d2 using h
  obtain ⟨N, hN⟩ : ∃ N : (Sym2 V → ℝ) → Sym2 V → ℝ, ∀ w, N w = fun e => if p ∈ e ∨ q ∈ e then w e else 0 := ⟨_, fun _ => rfl⟩
  have mq : ∀ w, q ∈ W w := fun w => (w2 w).2.1 q hq
  have cut := fun w => doorShort_cut_eq (mq w)
  have way := fun w => (w2 w).1
  have dw := fun w => (d2 (N w) w).1
  -- the walk with the detour
  obtain ⟨T, hT⟩ : ∃ T : (Sym2 V → ℝ) → List V, ∀ w, T w = if x (N w) = q then doorShortTo q (W w) ++ (D (N w) w ++ doorShortFrom q (W w)) else (W w).dropLast ++ D (N w) w := ⟨_, fun _ => rfl⟩
  have main : ∀ w, LooksWay G B p p (T w) ∧ (∀ v, v ∈ T w ↔ v ∈ W w ∨ v ∈ D (N w) w) ∧ walkWeight w (T w) = walkWeight w (W w) + walkWeight w (D (N w) w) := fun w => by
    rw [hT]
    by_cases c : x (N w) = q
    · rw [ite_eq_left c]
      have dw := dw w
      rw [c] at dw
      have L := way w
      rw [cut w] at L
      have L1 : LooksWay G B p q (doorShortTo q (W w) ++ [q]) := ⟨by rw [modes_head_mid _ _ (doorShortFrom q (W w))]; exact L.head, by simp, ((modes_chain_mid _ _ _).1 L.chain).1, fun v hv => L.sub v (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto)⟩
      have L2 : LooksWay G B q p (q :: doorShortFrom q (W w)) := ⟨rfl, by rw [← modes_last_mid (doorShortTo q (W w))]; exact L.last, ((modes_chain_mid _ _ _).1 L.chain).2, fun v hv => L.sub v (List.mem_append_right _ hv)⟩
      have e : doorShortTo q (W w) ++ (D (N w) w ++ doorShortFrom q (W w)) = (doorShortTo q (W w) ++ [q]).dropLast ++ ((D (N w) w).dropLast ++ q :: doorShortFrom q (W w)) := by
        obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 dw.last
        rw [hA]; simp
      have L3 := dw.glue L2
      refine ⟨by rw [e]; exact L1.glue L3, fun v => ?_, ?_⟩
      · conv_rhs => rw [cut w]
        have := List.mem_of_getLast? dw.last
        simp only [List.mem_append, List.mem_cons]
        constructor
        · tauto
        · rintro ((h | rfl | h) | h) <;> tauto
      · rw [e, looks_glue_weight w L1.last L3.head, looks_glue_weight w dw.last L2.head]
        conv_rhs => rw [cut w, modes_append_weight]
        ring
    · rw [ite_eq_right c]
      have dw := dw w
      rw [(hx (N w)).resolve_right c] at dw
      exact ⟨(way w).glue dw, looks_glue_mem (way w).last dw.head, looks_glue_weight w (way w).last dw.head⟩
  -- the walk up to `q` is a beginning in both cases, and it shows all weights at `p` and `q`
  have pre : ∀ w, doorShortTo q (W w) ++ [q] <+: T w := fun w => by
    rw [hT]
    by_cases c : x (N w) = q
    · rw [ite_eq_left c]
      obtain ⟨l, hl⟩ : ∃ l, D (N w) w = q :: l := by
        have := (dw w).head
        rw [c] at this
        match D (N w) w, this with
        | a :: l, h => exact ⟨l, by rw [Option.some.inj h]⟩
      rw [hl]; exact ⟨l ++ doorShortFrom q (W w), by simp⟩
    · rw [ite_eq_right c]
      have c := (hx (N w)).resolve_right c
      obtain ⟨A, T', h1, -, h3⟩ := looks_glue (way w).last ((dw w).head.trans (by rw [c]))
      rw [h3]
      refine List.IsPrefix.trans ?_ (⟨T', by simp⟩ : A ++ [p] <+: A ++ p :: T')
      rw [← h1]; nth_rw 2 [cut w]
      exact ⟨doorShortFrom q (W w), by simp⟩
  have seen : ∀ w, ∀ e : Sym2 V, (p ∈ e ∨ q ∈ e) → ∃ y ∈ doorShortTo q (W w) ++ [q], y ∈ e := fun w e he => by
    rcases he with he | he
    · refine ⟨p, ?_, he⟩
      have h1 := (way w).head
      rw [cut w, modes_head_mid _ _ []] at h1
      exact List.mem_of_head? h1
    · exact ⟨q, by simp, he⟩
  have diff : ∀ {w w'}, N w ≠ N w' → ∃ e, (p ∈ e ∨ q ∈ e) ∧ w e ≠ w' e := fun {w w'} hn => by
    by_contra c
    push Not at c
    refine hn ?_
    rw [hN, hN]; funext e
    split_ifs with he
    · exact c e he
    · rfl
  refine ⟨T, fun w w' => ?_, fun w => ⟨(main w).1, fun v hv => ((main w).2.1 v).2 ((hU v hv).imp ((w2 w).2.1 v) ((d2 _ w).2.1 v)), fun hw => ?_⟩⟩
  · have split : ∀ {r}, r <+: W w → r <+: W w' → q ∈ r → N w ≠ N w' → ∃ t e, t <+: T w ∧ t <+: T w' ∧ (∃ y ∈ t, y ∈ e) ∧ w e ≠ w' e := fun {r} h1 h2 hr hn => by
      obtain ⟨e, he, hne⟩ := diff hn
      refine ⟨_, e, pre w, ?_, seen w e he, hne⟩
      rw [doorShort_to_prefix h1 hr, ← doorShort_to_prefix h2 hr]; exact pre w'
    rcases w1 w w' with hW | ⟨r, E, h1, h2, ⟨y, hy, hyE⟩, h4⟩
    · by_cases hs : N w = N w'
      · rcases d1 (N w) w w' with h' | ⟨r, E, h1, h2, ⟨y, hy, hyE⟩, h4⟩
        · left; rw [hT, hT, ← hs, h', hW]
        · right
          rw [hs] at h2
          by_cases c : x (N w) = q
          · refine ⟨doorShortTo q (W w) ++ r, E, ?_, ?_, ⟨y, List.mem_append_right _ hy, hyE⟩, h4⟩
            · rw [hT, ite_eq_left c]; exact (List.prefix_append_right_inj _).2 (h1.trans (List.prefix_append _ _))
            · rw [hT, ite_eq_left (hs ▸ c), hW]; exact (List.prefix_append_right_inj _).2 (h2.trans (List.prefix_append _ _))
          · refine ⟨(W w).dropLast ++ r, E, ?_, ?_, ⟨y, List.mem_append_right _ hy, hyE⟩, h4⟩
            · rw [hT, ite_eq_right c]; exact (List.prefix_append_right_inj _).2 h1
            · rw [hT, ite_eq_right (hs ▸ c), hW]; exact (List.prefix_append_right_inj _).2 h2
      · exact Or.inr (split List.prefix_rfl (hW ▸ List.prefix_rfl) (mq w) hs)
    · right
      by_cases hr : q ∈ r
      · by_cases hs : N w = N w'
        · by_cases c : x (N w) = q
          · have e1 := doorShort_to_prefix h1 hr
            have e2 := doorShort_to_prefix h2 hr
            rcases d1 (N w) w w' with h' | ⟨r', E', h1', h2', ⟨y', hy', hyE'⟩, h4'⟩
            · refine ⟨doorShortTo q r ++ (D (N w) w ++ doorShortFrom q r), E, ?_, ?_, ⟨y, ?_, hyE⟩, h4⟩
              · rw [hT, ite_eq_left c, e1]; exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 (doorShort_from_prefix h1 hr))
              · rw [hT, ite_eq_left (hs ▸ c), e2, h', hs]; exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 (doorShort_from_prefix h2 hr))
              · rw [doorShort_cut_eq hr] at hy
                have := List.mem_of_getLast? (dw w).last
                rw [c] at this
                simp only [List.mem_append, List.mem_cons] at hy ⊢
                rcases hy with h | rfl | h <;> tauto
            · rw [hs] at h2'
              refine ⟨doorShortTo q r ++ r', E', ?_, ?_, ⟨y', List.mem_append_right _ hy', hyE'⟩, h4'⟩
              · rw [hT, ite_eq_left c, e1]; exact (List.prefix_append_right_inj _).2 (h1'.trans (List.prefix_append _ _))
              · rw [hT, ite_eq_left (hs ▸ c), e2]; exact (List.prefix_append_right_inj _).2 (h2'.trans (List.prefix_append _ _))
          · have long : ∀ w, ¬ x (N w) = q → W w <+: T w := fun w c => by
              obtain ⟨A, T', a1, -, a3⟩ := looks_glue (way w).last ((dw w).head.trans (by rw [(hx (N w)).resolve_right c]))
              rw [hT, ite_eq_right c, a3]; nth_rw 1 [a1]; exact ⟨T', by simp⟩
            exact ⟨r, E, h1.trans (long w c), h2.trans (long w' (hs ▸ c)), ⟨y, hy, hyE⟩, h4⟩
        · exact split h1 h2 hr hs
      · have b1 : ∀ w, r <+: W w → r <+: T w := fun w h => ((doorShort_to_before h hr).trans (List.prefix_append _ _)).trans (pre w)
        exact ⟨r, E, b1 w h1, b1 w' h2, ⟨y, hy, hyE⟩, h4⟩
  · rw [(main w).2.2]
    have e1 := (w2 w).2.2 hw
    have e2 := (d2 (N w) w).2.2 ⟨hw, fun e he => by rw [hN]; exact (ite_eq_left he).symm⟩
    linarith

end Detour

/-! ## Round trips through a row, at twice the least links -/

section Loop

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi w : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {T : ℕ → (Sym2 V → ℝ) → ℝ} {m : ℕ → (Sym2 V → ℝ) → ℝ} {Kn : (Sym2 V → ℝ) → Prop}

/-- `m i` is **the least link** of cut `i`, for all weights. -/
def DoorShortLeast (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (m : ℕ → (Sym2 V → ℝ) → ℝ) : Prop := ∀ i < N, ∀ w,
  (∃ x y, (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y ∧ m i w = w s(x, y)) ∧ ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → m i w ≤ w s(x, y)

omit [DecidableEq V] in
/-- Every cut with a link has a least one. -/
theorem doorShort_least (h : ∀ i < N, ∃ x y, (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y) : ∃ m, DoorShortLeast G N p q m := by
  classical
  have ex : ∀ i, ∀ w : Sym2 V → ℝ, ∃ t : ℝ, i < N → (∃ x y, (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y ∧ t = w s(x, y)) ∧ ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → t ≤ w s(x, y) := fun i w => by
    by_cases hi' : i < N
    · obtain ⟨x, y, h1, h2, h3⟩ := h i hi'
      obtain ⟨z, hz, le⟩ := Finset.exists_min_image (((({p i, q i} : Finset V) ×ˢ ({p (i + 1), q (i + 1)} : Finset V))).filter fun z => G.Adj z.1 z.2) (fun z => w s(z.1, z.2)) ⟨(x, y), by simp [h1, h2, h3]⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hz
      exact ⟨_, fun _ => ⟨⟨z.1, z.2, hz.1.1, hz.1.2, hz.2, rfl⟩, fun x y h1 h2 h3 => le (x, y) (by simp [h1, h2, h3])⟩⟩
    · exact ⟨0, fun h => absurd h hi'⟩
  choose m hm using ex
  exact ⟨m, fun i hi' w => hm i w hi'⟩

omit [DecidableEq V] in
/-- The least links of the row read from the other end. -/
theorem DoorShortLeast.rev (h : DoorShortLeast G N p q m) : DoorShortLeast G N (fun j => p (N - j)) (fun j => q (N - j)) fun j => m (N - 1 - j) := fun i hi' w => by
  obtain ⟨⟨x, y, h1, h2, h3, h4⟩, h5⟩ := h (N - 1 - i) (by omega) w
  have e : N - 1 - i + 1 = N - i := by omega
  have e' : N - (i + 1) = N - 1 - i := by omega
  simp only [e, e'] at h2 h5 ⊢
  exact ⟨⟨y, x, h2, h1, h3.symm, by rw [h4, Sym2.eq_swap]⟩, fun x y hx hy hxy => by rw [Sym2.eq_swap]; exact h5 y x hy hx hxy.symm⟩

/-- **The round trip through the parts `i, …, N`** from any port of part `i`: twice the parts and twice the least links, for every kind of cuts. -/
theorem doorShort_tail (sub : ∀ i ≤ N, S i ⊆ B) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (L : DoorShortLeast G N p q m) (P : ∀ i ≤ N, GrowthPlan G B Kn (p i) (p i) (S i) (fun w => 2 * T i w) ∧ GrowthPlan G B Kn (q i) (q i) (S i) fun w => 2 * T i w) :
    ∀ d i, i + d = N → ∀ a, (a = p i ∨ a = q i) → GrowthPlan G B Kn a a ((Finset.Icc i N).biUnion S) fun w => 2 * (∑ j ∈ Finset.Icc i N, T j w + ∑ j ∈ Finset.Ico i N, m j w) := by
  intro d
  induction d with
  | zero =>
    intro i hi' a ha
    obtain rfl : i = N := by omega
    have : GrowthPlan G B Kn a a (S i) fun w => 2 * T i w := by rcases ha with rfl | rfl; exacts [(P i le_rfl).1, (P i le_rfl).2]
    simpa using this
  | succ d ih =>
    intro i hi' a ha
    have hN : i < N := by omega
    obtain ⟨a', haa⟩ := oneSided_other ha
    have ha' : a' ∈ S i := by rcases haa with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [(hm i hN.le).2, (hm i hN.le).1]
    have loop : GrowthPlan G B Kn a a (S i) fun w => 2 * T i w := by rcases ha with rfl | rfl; exacts [(P i hN.le).1, (P i hN.le).2]
    refine doorShort_detour (U' := (Finset.Icc (i + 1) N).biUnion S) loop ha' (fun ν => ?_) fun v hv => growth_cover hN S hv
    obtain ⟨⟨x, y, hx, hy, hxy, e⟩, -⟩ := L i hN ν
    have hx' : x = a ∨ x = a' := miss_port haa hx
    have bx : x ∈ B := sub i hN.le (by rcases hx with rfl | rfl; exacts [(hm i hN.le).1, (hm i hN.le).2])
    have by' : y ∈ B := sub (i + 1) hN (by rcases hy with rfl | rfl; exacts [(hm _ hN).1, (hm _ hN).2])
    refine ⟨x, hx', ?_⟩
    have tail := (ih (i + 1) (by omega) y hy).mono (Kn' := fun w => Kn w ∧ ∀ e, a ∈ e ∨ a' ∈ e → w e = ν e) (fun _ h => h.1) subset_rfl fun _ _ => le_rfl
    refine oneSidedNest_then (oneSidedNest_cross ⟨hxy, bx, by'⟩) (oneSidedNest_then tail (oneSidedNest_cross ⟨hxy.symm, by', bx⟩) (U := (Finset.Icc (i + 1) N).biUnion S) (fun v hv => Or.inl hv) fun w _ => le_rfl) (fun v hv => Or.inr hv) fun w hw => ?_
    have same : w s(x, y) ≤ m i w := by
      obtain ⟨⟨u, v, hu, hv, huv, e'⟩, -⟩ := L i hN w
      have see : ∀ {z z'}, (z = p i ∨ z = q i) → w s(z, z') = ν s(z, z') := fun {z z'} hz => hw.2 _ (by rcases miss_port haa hz with rfl | rfl; exacts [Or.inl (Sym2.mem_mk_left _ _), Or.inr (Sym2.mem_mk_left _ _)])
      rw [e', see hu, see hx, ← e]
      exact (L i hN ν).2 u v hu hv huv
    have Ic : ∀ a, Finset.Icc a N = Finset.Ico a (N + 1) := fun a => by ext; simp
    have s1 : ∑ j ∈ Finset.Icc i N, T j w = T i w + ∑ j ∈ Finset.Icc (i + 1) N, T j w := by rw [Ic, Ic]; exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have s2 : ∑ j ∈ Finset.Ico i N, m j w = m i w + ∑ j ∈ Finset.Ico (i + 1) N, m j w := Finset.sum_eq_sum_Ico_succ_bot hN _
    rw [s1, s2, Sym2.eq_swap (a := y)]
    linarith

/-- What a row costs: its parts and the least links of its cuts. -/
def doorShortRow (N : ℕ) (T m : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ := ∑ j ∈ Finset.range (N + 1), T j w + ∑ j ∈ Finset.range N, m j w

/-- **The round trips through a row, from both ends.** -/
theorem doorShort_loops (sub : ∀ i ≤ N, S i ⊆ B) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (L : DoorShortLeast G N p q m) (P : ∀ i ≤ N, GrowthPlan G B Kn (p i) (p i) (S i) (fun w => 2 * T i w) ∧ GrowthPlan G B Kn (q i) (q i) (S i) fun w => 2 * T i w) :
    GrowthPlan G B Kn (p 0) (p 0) (growthNodes N S) (fun w => 2 * doorShortRow N T m w) ∧ GrowthPlan G B Kn (p N) (p N) (growthNodes N S) fun w => 2 * doorShortRow N T m w := by
  have e1 : Finset.Icc 0 N = Finset.range (N + 1) := by ext; simp
  have e2 : Finset.Ico 0 N = Finset.range N := by ext; simp
  constructor
  · have := doorShort_tail sub hm L P N 0 (by omega) (p 0) (Or.inl rfl)
    rwa [e1, e2] at this
  · have := doorShort_tail (S := fun j => S (N - j)) (T := fun j => T (N - j)) (fun i _ => sub _ (Nat.sub_le _ _)) (fun i _ => hm _ (Nat.sub_le _ _)) L.rev (fun i _ => P _ (Nat.sub_le _ _)) N 0 (by omega) (p N) (Or.inl (by simp))
    rw [e1, e2] at this
    refine this.mono (fun _ h => h) (firstLinks_nodes_rev N S).ge fun w _ => ?_
    rw [growth_sum_rev N fun j => T j w, Finset.sum_range_reflect (fun j => m j w) N]
    exact le_rfl

end Loop

/-! ## Offline: no tour of a row is below its least links -/

section Off

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi w : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {T : ℕ → (Sym2 V → ℝ) → ℝ} {m : ℕ → (Sym2 V → ℝ) → ℝ} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {i j : ℕ}

/-- `1` if a cut is passed more than twice. -/
def doorShortMore : ClosedCross → ℝ
  | .more _ _ => 1
  | _ => 0

omit [DecidableEq V] in
theorem doorShort_link {x y : Bool} {M a : ℝ} (a0 : 0 ≤ a) (h : a ≤ M) (hl : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → a ≤ w s(x, y)) : a ≤ closedLink G p q M w i x y := by
  have port : ∀ i b, closedPort p q i b = p i ∨ closedPort p q i b = q i := fun i b => by cases b <;> simp [closedPort]
  unfold closedLink
  by_cases c : G.Adj (closedPort p q i x) (closedPort p q (i + 1) y)
  · rw [missWeight_adj c]; exact hl _ _ (port _ _) (port _ _) c
  · rw [missWeight_not c]; linarith

omit [DecidableEq V] in
/-- A cut that is passed an odd number of times: once, or at least three times. -/
theorem doorShort_cut_odd {σ : ClosedCross} {M a : ℝ} (hσ : σ.fits true = true) (a0 : 0 ≤ a) (h : a ≤ M) (hl : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → a ≤ w s(x, y)) :
    a + 2 * (a * doorShortMore σ) ≤ closedCut G p q true j M w i σ := by
  cases σ with
  | zero => simp [ClosedCross.fits] at hσ
  | one x y => simpa [closedCut, doorShortMore] using doorShort_link a0 h hl
  | two => simp [ClosedCross.fits] at hσ
  | more => simp only [closedCut, doorShortMore, ite_true]; linarith

omit [DecidableEq V] in
/-- A cut that is passed an even number of times: at least twice, or it is the one that is left out. -/
theorem doorShort_cut_even {σ : ClosedCross} {M a : ℝ} (hσ : σ.fits false = true) (a0 : 0 ≤ a) (h : a ≤ M) (hl : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → a ≤ w s(x, y)) :
    0 ≤ closedCut G p q false j M w i σ ∧ (i ≠ j → 2 * a ≤ closedCut G p q false j M w i σ) := by
  cases σ with
  | zero => by_cases c : i = j <;> simp only [closedCut, c, ite_true, ite_false] <;> constructor <;> first | exact fun h => absurd rfl h | (try intro _); linarith
  | one => simp [ClosedCross.fits] at hσ
  | two x y x' y' =>
    have h1 := doorShort_link (x := x) (y := y) a0 h hl
    have h2 := doorShort_link (x := x') (y := y') a0 h hl
    simp only [closedCut]
    exact ⟨by linarith, fun _ => by linarith⟩
  | more => simp only [closedCut]; exact ⟨by simp; linarith, fun _ => by simp; linarith⟩

/-- What a part costs between two cuts: at most `h` less than a walk; nothing less if it has one port, or if both cuts are passed once. -/
theorem doorShort_pay {same cut : Prop} [Decidable same] [Decidable cut] {x h : ℝ} (h0 : 0 ≤ h) (σ σ' : ClosedCross) :
    x - h ≤ closedPay same cut x x (x - h) σ σ' ∧ (same → closedPay same cut x x (x - h) σ σ' = x) ∧
      (σ.fits true = true → σ'.fits true = true → ¬ cut → x - h * (doorShortMore σ + doorShortMore σ') ≤ closedPay same cut x x (x - h) σ σ') := by
  refine ⟨?_, fun e => ite_eq_left e, fun h1 h2 hc => ?_⟩
  · unfold closedPay; split_ifs <;> linarith
  · cases σ with
    | zero => simp [ClosedCross.fits] at h1
    | two => simp [ClosedCross.fits] at h1
    | more =>
      have : 0 ≤ h * doorShortMore σ' := mul_nonneg h0 (by cases σ' <;> simp [doorShortMore])
      simp only [doorShortMore] at this ⊢
      unfold closedPay; split_ifs <;> linarith
    | one a b =>
      cases σ' with
      | zero => simp [ClosedCross.fits] at h2
      | two => simp [ClosedCross.fits] at h2
      | more => simp only [doorShortMore]; unfold closedPay; split_ifs <;> linarith
      | one a' b' => simp [doorShortMore, closedPay, ClosedCross.headSolo, ClosedCross.tailSolo, hc]

/-- **No tour of a row is below its least links**, if two closed tours in a part save at most `H i`, and the cuts beside the part weigh at least `H i`; two closed tours in the row save at most one cut.
For every number of parts, every kind of cuts and all weights. -/
theorem doorShort_off (F : MissFrame G lo N S p q H (fun _ => o) k H') (high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (H0 : ∀ i ≤ N, 0 ≤ H i) (grow : 2 * fullCutsBand * o ≤ H') (L : DoorShortLeast G N p q m) (P : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (T i) (T i) fun w => T i w - H i) :
    ClosedPart G lo hi (growthNodes N S) (p 0) (p N) (doorShortRow N T m) (doorShortRow N T m) fun w => doorShortRow N T m w - H' := by
  have o0 : 0 < o := F.pos 0 F.some
  have t1 := (doorWalks_band o0).2
  have mem : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun hi' hx => growth_sub hi' S (by rcases hx with rfl | rfl; exacts [(P _ hi').memp, (P _ hi').memq])
  have key : ∀ w, GrowthOk G (growthNodes N S) lo hi w → (∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Odd (closedDeg (growthNodes N S) μ (p 0)) → doorShortRow N T m w ≤ closedCost (growthNodes N S) μ w) ∧
      (∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Even (closedDeg (growthNodes N S) μ (p 0)) → ClosedJoin (growthNodes N S) (p 0) (p N) μ → doorShortRow N T m w ≤ closedCost (growthNodes N S) μ w) ∧
      ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Even (closedDeg (growthNodes N S) μ (p 0)) → doorShortRow N T m w - H' ≤ closedCost (growthNodes N S) μ w := fun w hw => by
    have num : ∀ i < N, o ≤ m i w ∧ m i w ≤ 2 * fullCutsBand * o := fun i hi' => by
      obtain ⟨⟨x, y, hx, hy, hxy, e⟩, -⟩ := L i hi' w
      have := hw x y ⟨hxy, mem hi'.le hx, mem hi' hy⟩
      rw [e]
      exact ⟨(F.low i hi' x y hx hy hxy).trans this.1, this.2.trans (high i hi' x y hx hy hxy)⟩
    have F' : MissFrame G w N S p q H (fun i => m i w) k (4 * o) := ⟨F.some, F.first, F.last, fun i hi' => o0.trans_le (num i hi').1, F.cut, fun i hi' => (L i hi' w).2, F.apart, F.only,
      fun i hi' => ⟨(F.heavy i hi').1.trans (num i hi').1, (F.heavy i hi').2.trans (num i hi').1⟩, fun i hi' => by linarith [(num i hi').2]⟩
    have R := closed_row (lo := w) (hi := w) (X := fun i _ => T i w) (C := fun i _ => T i w) (D := fun i _ => T i w - H i) F' fun i hi' => doorBoth_part (P i hi') (port_row_sub hi' hw) fun _ _ _ _ => ⟨Iff.rfl, rfl⟩
    have ok : GrowthOk G (growthNodes N S) w w w := fun _ _ _ => ⟨le_rfl, le_rfl⟩
    have cutge : ∀ i < N, m i w ≤ missCut G p q (4 * o) (fun i => m i w) i w := fun i hi' => doorAlone_cut_ge (o := m i w) (by linarith [(num i hi').2]) (by linarith [(num i hi').1]) (L i hi' w).2
    have pos : ∀ i < N, 0 ≤ m i w := fun i hi' => by linarith [(num i hi').1]
    have same0 : p 0 = q 0 := F.first
    have heavy : ∀ i, 1 ≤ i → i < N → H i ≤ m (i - 1) w ∧ H i ≤ m i w := fun i h1 h2 => by
      have := (F'.heavy (i - 1) (by omega)).2
      rw [Nat.sub_add_cancel h1] at this
      exact ⟨this, (F'.heavy i h2).1⟩
    -- odd numbers of passages
    have odd : doorShortRow N T m w ≤ closedRow G N p q (4 * o) (fun i => m i w) (fun i _ => T i w) (fun i _ => T i w) (fun i _ => T i w - H i) true N 0 w := by
      unfold closedRow
      obtain ⟨c, hc, e⟩ := closed_least_eq (b := true) (P := fun i => closedPay (p i = q i) (i = 0) (T i w) (T i w) (T i w - H i)) (K := fun i => closedCut G p q true N (missCut G p q (4 * o) (fun i => m i w) i w) w i) (N := N)
      have hc := fun i => closed_mem.1 (hc i)
      rw [e, ((doorShort_pay (H0 N le_rfl) (c N) .zero).2.1 F.last)]
      have step : ∀ n ≤ N, ∑ i ∈ Finset.range n, (T i w + m i w) + (if n = 0 then 0 else m (n - 1) w * doorShortMore (c n)) ≤
          closedSum (fun i => closedPay (p i = q i) (i = 0) (T i w) (T i w) (T i w - H i)) (fun i => closedCut G p q true N (missCut G p q (4 * o) (fun i => m i w) i w) w i) c n := by
        intro n
        induction n with
        | zero => intro _; simp [closedSum]
        | succ n ih =>
          intro hn
          have ih := ih (by omega)
          unfold closedSum at ih ⊢
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have h1 := doorShort_cut_odd (j := N) (hc (n + 1)) (pos n hn) (cutge n hn) (L n hn w).2
          have more0 : ∀ σ, 0 ≤ doorShortMore σ := fun σ => by cases σ <;> simp [doorShortMore]
          have h4 := mul_nonneg (pos n hn) (more0 (c (n + 1)))
          rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
          by_cases n0 : n = 0
          · subst n0
            have h2 := (doorShort_pay (cut := (0 : ℕ) = 0) (x := T 0 w) (H0 0 (Nat.zero_le _)) (c 0) (c (0 + 1))).2.1 same0
            simp only [ite_true] at ih
            linarith
          · have h2 := (doorShort_pay (same := p n = q n) (cut := n = 0) (x := T n w) (H0 n (by omega)) (c n) (c (n + 1))).2.2 (hc n) (hc (n + 1)) n0
            obtain ⟨a, b⟩ := heavy n (by omega) (by omega)
            have h5 := mul_le_mul_of_nonneg_right a (more0 (c n))
            have h6 := mul_le_mul_of_nonneg_right b (more0 (c (n + 1)))
            rw [ite_eq_right n0] at ih
            linarith
      have := step N le_rfl
      have more0 : 0 ≤ m (N - 1) w * doorShortMore (c N) := mul_nonneg (pos _ (by have := F.some; omega)) (by cases c N <;> simp [doorShortMore])
      rw [ite_eq_right (by have := F.some; omega), Finset.sum_add_distrib] at this
      unfold doorShortRow
      rw [Finset.sum_range_succ]
      linarith
    -- even numbers of passages; cut `j` may be left out
    have even : ∀ j ≤ N, ∀ l, doorShortRow N T m w - (if j < N then H' else 0) ≤ closedRow G N p q (4 * o) (fun i => m i w) (fun i _ => T i w) (fun i _ => T i w) (fun i _ => T i w - H i) false j l w := fun j hj l => by
      unfold closedRow
      obtain ⟨c, hc, e⟩ := closed_least_eq (b := false) (P := fun i => closedPay (p i = q i) (i = l) (T i w) (T i w) (T i w - H i)) (K := fun i => closedCut G p q false j (missCut G p q (4 * o) (fun i => m i w) i w) w i) (N := N)
      have hc := fun i => closed_mem.1 (hc i)
      rw [e, ((doorShort_pay (H0 N le_rfl) (c N) .zero).2.1 F.last)]
      have step : ∀ n ≤ N, ∑ i ∈ Finset.range n, (T i w + m i w) + (if n = 0 then 0 else if n ≤ j then m (n - 1) w else -m j w) ≤
          closedSum (fun i => closedPay (p i = q i) (i = l) (T i w) (T i w) (T i w - H i)) (fun i => closedCut G p q false j (missCut G p q (4 * o) (fun i => m i w) i w) w i) c n := by
        intro n
        induction n with
        | zero => intro _; simp [closedSum]
        | succ n ih =>
          intro hn
          have ih := ih (by omega)
          unfold closedSum at ih ⊢
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          obtain ⟨h0, h1⟩ := doorShort_cut_even (j := j) (hc (n + 1)) (pos n hn) (cutge n hn) (L n hn w).2
          rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
          have pn := pos n hn
          by_cases n0 : n = 0
          · subst n0
            have h2 := (doorShort_pay (cut := (0 : ℕ) = l) (x := T 0 w) (H0 0 (Nat.zero_le _)) (c 0) (c (0 + 1))).2.1 same0
            simp only [ite_true] at ih
            by_cases c1 : 0 = j
            · subst c1; rw [ite_eq_right (by omega)]; linarith
            · rw [ite_eq_left (by omega)]; linarith [h1 c1]
          · have h2 := (doorShort_pay (same := p n = q n) (cut := n = l) (x := T n w) (H0 n (by omega)) (c n) (c (n + 1))).1
            obtain ⟨a, b⟩ := heavy n (by omega) (by omega)
            rw [ite_eq_right n0] at ih
            rcases lt_trichotomy n j with c1 | c1 | c1
            · rw [ite_eq_left (by omega)] at ih ⊢; linarith [h1 c1.ne]
            · subst c1; rw [ite_eq_left le_rfl] at ih; rw [ite_eq_right (by omega)]; linarith
            · rw [ite_eq_right (by omega)] at ih ⊢; linarith [h1 c1.ne']
      have := step N le_rfl
      rw [ite_eq_right (by have := F.some; omega), Finset.sum_add_distrib] at this
      unfold doorShortRow
      rw [Finset.sum_range_succ]
      by_cases c1 : j < N
      · rw [ite_eq_right (by omega)] at this
        rw [ite_eq_left c1]
        linarith [(num j c1).2]
      · rw [ite_eq_left (by omega)] at this
        rw [ite_eq_right c1]
        linarith [pos (N - 1) (by have := F.some; omega)]
    refine ⟨fun μ U h => odd.trans (R.walk w ok μ U h), fun μ U h J => ?_, fun μ U h => le_trans ?_ (R.split w ok μ U h)⟩
    · have := even N le_rfl 0
      rw [ite_eq_right (lt_irrefl N), sub_zero] at this
      exact this.trans (R.round w ok μ U h J)
    · have H'0 : 0 ≤ H' := by linarith [(doorWalks_band o0).1]
      have le : ∀ j ≤ N, ∀ l, doorShortRow N T m w - H' ≤ closedRow G N p q (4 * o) (fun i => m i w) (fun i _ => T i w) (fun i _ => T i w) (fun i _ => T i w - H i) false j l w := fun j hj l => le_trans (by split_ifs <;> linarith) (even j hj l)
      exact le_min (Finset.le_inf' _ _ fun j hj => le j (by have := Finset.mem_range.1 hj; omega) 0) (Finset.le_inf' _ _ fun l _ => le N le_rfl l)
  exact ⟨mem (Nat.zero_le _) (Or.inl rfl), mem le_rfl (Or.inl rfl), fun w hw => (key w hw).1, fun w hw => (key w hw).2.1, fun w hw => (key w hw).2.2⟩

end Off

/-! ## Parts of the trees whose growth is at least `2 (1 + 10^-10)` -/

section Parts

variable {V V' : Type} [DecidableEq V] [DecidableEq V'] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H H₁ τ : ℝ} {T : (Sym2 V → ℝ) → ℝ} {Ord : ℕ → (ℕ → MissKind) → Prop}

/-- **The least links of nested rows**: the sum, over all rows at all levels, of the least link of each cut. -/
inductive DoorShortSum (G : SimpleGraph V) : Finset V → V → V → ((Sym2 V → ℝ) → ℝ) → Prop
  | node (v : V) : DoorShortSum G {v} v v fun _ => 0
  | flip {S : Finset V} {p q : V} {T : (Sym2 V → ℝ) → ℝ} (h : DoorShortSum G S p q T) : DoorShortSum G S q p T
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {T m : ℕ → (Sym2 V → ℝ) → ℝ} (L : DoorShortLeast G N p q m) (h : ∀ i, i ≤ N → DoorShortSum G (S i) (p i) (q i) (T i)) : DoorShortSum G (growthNodes N S) (p 0) (p N) (doorShortRow N T m)

/-- **Round trips through any box of the trees**, from both ports, at any growth, for any kinds and orders of cuts: at most twice the least links `T`.  So the depth and the length do not make round trips dear against `T`. -/
theorem doorShort_round (h : DoorPairsNest Ord G lo hi S p q H) : ∃ T, DoorShortSum G S p q T ∧ ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p p S (fun w => 2 * T w) ∧ GrowthPlan G B (GrowthOk G B lo hi) q q S fun w => 2 * T w := by
  induction h with
  | node v _ =>
    refine ⟨_, .node v, fun B hB => ?_⟩
    have := growth_stay (G := G) (B := B) (Kn := GrowthOk G B lo hi) (U := {v}) (C := fun _ => 2 * 0) (hB (Finset.mem_singleton_self v)) (by simp) fun _ _ => by simp
    exact ⟨this, this⟩
  | flip _ ih => obtain ⟨T, h1, h2⟩ := ih; exact ⟨T, h1.flip, fun B hB => (h2 B hB).symm⟩
  | @row N S p q H o k H' X h ih =>
    have ex : ∀ i, ∃ T, i ≤ N → DoorShortSum G (S i) (p i) (q i) T ∧ ∀ B, S i ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p i) (p i) (S i) (fun w => 2 * T w) ∧ GrowthPlan G B (GrowthOk G B lo hi) (q i) (q i) (S i) fun w => 2 * T w := fun i => by
      by_cases c : i ≤ N
      · obtain ⟨T, h⟩ := ih i c; exact ⟨T, fun _ => h⟩
      · exact ⟨fun _ => 0, fun h => absurd h c⟩
    choose T hT using ex
    obtain ⟨m, L⟩ := doorShort_least fun i hi' => oneSidedNest_some (X.frame.cut i hi')
    exact ⟨_, .row L fun i hi' => (hT i hi').1, fun B hB => doorShort_loops (fun i hi' => (growth_sub hi' S).trans hB) (fun i hi' => (h i hi').mem) L fun i hi' => (hT i hi').2 B ((growth_sub hi' S).trans hB)⟩

/-- **A part whose tours are never below `T`**, with round trips at `2 T`.  Two closed tours that together visit all nodes save at most `H`.  `T` lies in `[τ, 201/100 τ]`. -/
structure DoorShortPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H : ℝ) (T : (Sym2 V → ℝ) → ℝ) (τ : ℝ) : Prop where
  pos : 0 ≤ H
  off : ClosedPart G lo hi S p q T T fun w => T w - H
  loop : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p p S fun w => 2 * T w
  pool : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q q S fun w => 2 * T w
  base : 0 ≤ τ
  num : ∀ w, GrowthOk G S lo hi w → τ ≤ T w ∧ T w ≤ 201 / 100 * τ

theorem DoorShortPart.flip (P : DoorShortPart G lo hi S p q H T τ) : DoorShortPart G lo hi S q p H T τ := by
  have m1 := P.off.memp
  have m2 := P.off.memq
  have ev : ∀ {μ}, ClosedUse G S q p μ → (Even (closedDeg S μ p) ↔ Even (closedDeg S μ q)) := fun U => oneSidedNest_ports (oneSidedNest_use_swap U) m1 m2
  exact ⟨P.pos, ⟨m2, m1, fun w hw μ U h => P.off.walk w hw μ (oneSidedNest_use_swap U) (by rw [← Nat.not_even_iff_odd] at h ⊢; exact fun e => h ((ev U).1 e)),
    fun w hw μ U h J => P.off.round w hw μ (oneSidedNest_use_swap U) ((ev U).2 h) (oneSidedNest_join_swap J m2), fun w hw μ U h => P.off.split w hw μ (oneSidedNest_use_swap U) ((ev U).2 h)⟩, P.pool, P.loop, P.base, P.num⟩

omit [DecidableEq V] in
theorem DoorShortPart.mono (P : DoorShortPart G lo hi S p q H T τ) (h : H ≤ H₁) : DoorShortPart G lo hi S p q H₁ T τ :=
  ⟨P.pos.trans h, ⟨P.off.memp, P.off.memq, P.off.walk, P.off.round, fun w hw μ U e => (sub_le_sub_left h _).trans (P.off.split w hw μ U e)⟩, P.loop, P.pool, P.base, P.num⟩

/-- **Nested rows with growth at least `2 (1 + 10^-10)`**: as `DoorPairsNest`, but the cuts beside a row weigh at least as much as the dearest link of its own cuts can. -/
inductive DoorShortNest (Ord : ℕ → (ℕ → MissKind) → Prop) (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : DoorShortNest Ord G lo hi {v} v v H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : DoorShortNest Ord G lo hi S p q H) : DoorShortNest Ord G lo hi S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (grow : 2 * fullCutsBand * o ≤ H') (h : ∀ i, i ≤ N → DoorShortNest Ord G lo hi (S i) (p i) (q i) (H i)) :
      DoorShortNest Ord G lo hi (growthNodes N S) (p 0) (p N) H'

theorem DoorShortNest.pairs (h : DoorShortNest Ord G lo hi S p q H) : DoorPairsNest Ord G lo hi S p q H := by
  induction h with
  | node v hH => exact .node v hH
  | flip _ ih => exact .flip ih
  | row X _ _ ih => exact .row X ih

/-- **No tour of such a box is below its least links**, whatever its depth, its lengths and its cuts are. -/
theorem DoorShortNest.part (h : DoorShortNest Ord G lo hi S p q H) : ∃ T τ, DoorShortSum G S p q T ∧ DoorShortPart G lo hi S p q H T τ := by
  induction h with
  | @node v H hH =>
    have st : ∀ B, {v} ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) v v {v} fun _ => 2 * (0 : ℝ) := fun B hB => growth_stay (hB (Finset.mem_singleton_self v)) (by simp) fun _ _ => by simp
    have c := closed_node (G := G) (lo := lo) (hi := hi) v
    exact ⟨_, 0, .node v, hH, ⟨c.memp, c.memq, c.walk, c.round, fun w hw μ U e => (by simpa using hH : (0 : ℝ) - H ≤ 0).trans (c.split w hw μ U e)⟩, st, st, le_rfl, fun _ _ => by simp⟩
  | flip _ ih => obtain ⟨T, τ, h1, h2⟩ := ih; exact ⟨T, τ, h1.flip, h2.flip⟩
  | @row N S p q H o k H' X grow h ih =>
    have ex : ∀ i, ∃ T τ, i ≤ N → DoorShortSum G (S i) (p i) (q i) T ∧ DoorShortPart G lo hi (S i) (p i) (q i) (H i) T τ := fun i => by
      by_cases c : i ≤ N
      · obtain ⟨T, τ, h⟩ := ih i c; exact ⟨T, τ, fun _ => h⟩
      · exact ⟨fun _ => 0, 0, fun h => absurd h c⟩
    choose T τ hT using ex
    obtain ⟨m, L⟩ := doorShort_least fun i hi' => oneSidedNest_some (X.frame.cut i hi')
    have o0 : 0 < o := X.frame.pos 0 X.frame.some
    obtain ⟨t0, t1⟩ := doorWalks_band o0
    have mem : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun hi' hx => growth_sub hi' S (by rcases hx with rfl | rfl; exacts [(h _ hi').pairs.mem.1, (h _ hi').pairs.mem.2])
    have loops := fun B (hB : growthNodes N S ⊆ B) => doorShort_loops (Kn := GrowthOk G B lo hi) (fun i hi' => (growth_sub hi' S).trans hB) (fun i hi' => (h i hi').pairs.mem) L fun i hi' => ⟨(hT i hi').2.loop B ((growth_sub hi' S).trans hB), (hT i hi').2.pool B ((growth_sub hi' S).trans hB)⟩
    refine ⟨_, ∑ i ∈ Finset.range (N + 1), τ i + N * o, .row L fun i hi' => (hT i hi').1, by linarith, doorShort_off X.frame X.high (fun i hi' => (hT i hi').2.pos) grow L fun i hi' => (hT i hi').2.off, fun B hB => (loops B hB).1, fun B hB => (loops B hB).2, ?_, fun w hw => ?_⟩
    · exact add_nonneg (Finset.sum_nonneg fun i hi' => (hT i (by have := Finset.mem_range.1 hi'; omega)).2.base) (mul_nonneg (Nat.cast_nonneg _) o0.le)
    · have a := fun i (hi' : i ∈ Finset.range (N + 1)) => (hT i (by have := Finset.mem_range.1 hi'; omega)).2.num w (port_row_sub (by have := Finset.mem_range.1 hi'; omega) hw)
      have b := fun i (hi' : i ∈ Finset.range N) => (show o ≤ m i w ∧ m i w ≤ 201 / 100 * o by
        have hN := Finset.mem_range.1 hi'
        obtain ⟨⟨x, y, hx, hy, hxy, e⟩, -⟩ := L i hN w
        have := hw x y ⟨hxy, mem hN.le hx, mem hN hy⟩
        rw [e]
        exact ⟨(X.frame.low i hN x y hx hy hxy).trans this.1, (this.2.trans (X.high i hN x y hx hy hxy)).trans t1⟩)
      have a1 := Finset.sum_le_sum fun i hi' => (a i hi').1
      have a2 := Finset.sum_le_sum fun i hi' => (a i hi').2
      have b1 := Finset.sum_le_sum fun i hi' => (b i hi').1
      have b2 := Finset.sum_le_sum fun i hi' => (b i hi').2
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a2 b1 b2
      unfold doorShortRow
      constructor <;> linarith

/-- A copy of such rows inside another graph. -/
theorem DoorShortNest.copy (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorShortNest Ord G lo hi S p q H) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorShortNest Ord G' lo' hi' (S.map f) (f p) (f q) H := by
  induction h with
  | node v hH => intro _; rw [Finset.map_singleton]; exact .node _ hH
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H o k H' X grow h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).pairs.mem) hf
    rw [firstLinks_nodes_map]
    exact DoorShortNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩ grow
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Parts

/-! ## Legs: pieces that are passed once, with a ratio below `2` -/

section Legs

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S T : Finset V} {a b h : V} {o r : ℝ}

/-- **A leg from `a` to `b`**: plans in both directions with the ratio `fullCutsRatio` against an offline bound that adds up over legs.  Unlike a block (`OneSidedMixBlock`) a leg has no reserve for further levels. -/
def DoorShortLeg (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (a b : V) : Prop :=
  ∃ (κc κ : ℝ) (Y F : (Sym2 V → ℝ) → ℝ), 0 ≤ κc ∧ ClosedPart G lo hi S a b Y (fun w => Y w + κc) (fun w => Y w + κ) ∧ (∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) a b S F ∧ GrowthPlan G B (GrowthOk G B lo hi) b a S F) ∧
    ∀ w, GrowthOk G S lo hi w → F w ≤ fullCutsRatio * Y w

omit [DecidableEq V] in
/-- The price of a plan is not negative. -/
theorem doorShort_plan_nonneg (hs : OneSidedMixSpan G lo hi) {C : (Sym2 V → ℝ) → ℝ} {U : Finset V} (P : GrowthPlan G S (GrowthOk G S lo hi) a b U C) {w : Sym2 V → ℝ} (hw : GrowthOk G S lo hi w) : 0 ≤ C w := by
  obtain ⟨W, -, h⟩ := P
  exact (walkWeight_nonneg (R := BranchLink G S) (fun x y hxy => (hs x y hxy.1).1.le.trans (hw x y hxy).1) _ (h w).1.chain).trans ((h w).2.2 hw)

omit [DecidableEq V] in
/-- Every block of a row is a leg. -/
theorem doorShort_leg_block (hs : OneSidedMixSpan G lo hi) (P : OneSidedMixBlock G lo hi o S a b r) : DoorShortLeg G lo hi S a b := by
  obtain ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', ⟨-, -, -, a4, -⟩, P⟩ := P
  refine ⟨κc, κ, Yh, F, a4, P.low, fun B hB => ⟨P.thru B hB, P.back B hB⟩, fun w hw => ?_⟩
  obtain ⟨β1, -, β3⟩ := oneSidedMix_ratio
  have h1 := P.walk w hw
  have h0 : 0 ≤ Yh w := by
    have := (doorShort_plan_nonneg hs (P.thru S subset_rfl) hw).trans h1
    exact nonneg_of_mul_nonneg_right this (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_right β3 h0)

/-- **Two legs with one common node are a leg.** -/
theorem DoorShortLeg.series (P : DoorShortLeg G lo hi S a h) (Q : DoorShortLeg G lo hi T h b) (hi' : ∀ v ∈ S, v ∈ T → v = h) (ho : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → x = h ∨ y = h) : DoorShortLeg G lo hi (S ∪ T) a b := by
  obtain ⟨c₁, d₁, Y₁, F₁, p1, p2, p3, p4⟩ := P
  obtain ⟨c₂, d₂, Y₂, F₂, q1, q2, q3, q4⟩ := Q
  refine ⟨c₁ + c₂, min (c₁ + d₂) (d₁ + c₂), fun w => Y₁ w + Y₂ w, fun w => F₁ w + F₂ w, add_nonneg p1 q1, oneSidedMix_off p2 q2 p1 q1 hi' ho, fun B hB => ?_, fun w hw => ?_⟩
  · have a1 := p3 B (Finset.subset_union_left.trans hB)
    have a2 := q3 B (Finset.subset_union_right.trans hB)
    exact ⟨oneSidedNest_then a1.1 a2.1 (fun v hv => Finset.mem_union.1 hv) fun _ _ => le_rfl, oneSidedNest_then a2.2 a1.2 (fun v hv => (Finset.mem_union.1 hv).symm) fun _ _ => (add_comm _ _).le⟩
  · have b1 := p4 w fun x y h => hw x y ⟨h.1, Finset.mem_union_left _ h.2.1, Finset.mem_union_left _ h.2.2⟩
    have b2 := q4 w fun x y h => hw x y ⟨h.1, Finset.mem_union_right _ h.2.1, Finset.mem_union_right _ h.2.2⟩
    linarith

/-- A leg has a plan with the ratio `fullCutsRatio` against every walk through all nodes. -/
theorem DoorShortLeg.plan (P : DoorShortLeg G lo hi S a b) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S a b fullCutsRatio T := by
  obtain ⟨c, d, Y, F, h1, h2, h3, h4⟩ := P
  obtain ⟨T, t1, t2⟩ := (h3 S subset_rfl).1
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw Q hQ => ((t2 w).2.2 hw).trans ((h4 w hw).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [fullCuts_ratio_bounds.1])))⟩
  by_cases e : a = b
  · subst e; exact (le_add_of_nonneg_right h1).trans (closed_round_le h2 hw hQ)
  · exact closed_walk_le h2 e hw hQ

end Legs

/-! ## A two-door run of any length `M ≥ 1` -/

section Run

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind}

/-- **A two-door run with a single link behind it is a leg at every length `M ≥ 1`**, whatever its open cuts are (all may be pairs), if its parts are boxes as in `DoorShortNest`, of any depth.
The robot turns in the part `j` with the least `τ`; the round trip there costs `2 T j`, no tour of the part is below `T j`, and what another part gains pays for the ratio. -/
theorem doorShort_run (X : DoorBothLink G lo hi M S p q o k) (M0 : 0 < M) (P : ∀ i ≤ M, OneSidedMixGood G lo hi (S i) (p i) (q i) o) (Q : ∀ i ≤ M, ∃ T τ, DoorShortPart G lo hi (S i) (p i) (q i) o T τ) :
    DoorShortLeg G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) := by
  have o0 := X.pos
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', W, κ0⟩ := doorBoth_choose P
  have ex : ∀ i, ∃ T τ, i ≤ M → DoorShortPart G lo hi (S i) (p i) (q i) o T τ := fun i => by
    by_cases c : i ≤ M
    · obtain ⟨T, τ, h⟩ := Q i c; exact ⟨T, τ, fun _ => h⟩
    · exact ⟨fun _ => 0, 0, fun h => absurd h c⟩
  choose T τ hT using ex
  obtain ⟨j, hj, least⟩ := Finset.exists_min_image (Finset.range (M + 1)) τ ⟨0, by simp⟩
  have hj : j ≤ M := by have := Finset.mem_range.1 hj; omega
  obtain ⟨l, hl, lj⟩ : ∃ l ≤ M, l ≠ j := by
    by_cases c : j = 0
    · exact ⟨1, M0, by omega⟩
    · exact ⟨0, Nat.zero_le _, fun e => c e.symm⟩
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have eγ : fullCutsRatio = 2 - 1 / 150000000000 := rfl
  have ok : ∀ {w i}, GrowthOk G (growthNodes (M + 1) S) lo hi w → i ≤ M → GrowthOk G (S i) lo hi w := fun hw hi' => port_row_sub (by omega) hw
  -- the plans of a part cost at least `T`
  have low : ∀ {w i}, GrowthOk G (S i) lo hi w → i ≤ M → T i w ≤ oneSidedMixRatio * Yh i w := fun {w i} hw hi' => by
    obtain ⟨t, -, t2⟩ := (W i hi').2.thru (S i) subset_rfl
    exact ((closed_walk_le (hT i hi').off (X.two i hi') hw ((t2 w).1.tour (t2 w).2.1)).trans ((t2 w).2.2 hw)).trans ((W i hi').2.walk w hw)
  have T0 : ∀ {w i}, GrowthOk G (S i) lo hi w → i ≤ M → 0 ≤ T i w := fun hw hi' => (hT _ hi').base.trans ((hT _ hi').num _ hw).1
  have Y0 : ∀ {w i}, GrowthOk G (S i) lo hi w → i ≤ M → 0 ≤ Yh i w := fun hw hi' => nonneg_of_mul_nonneg_right ((T0 hw hi').trans (low hw hi')) (by linarith)
  -- the numbers of the robot (`Zr`) and those of the offline bound (`Zo`)
  obtain ⟨Zr, hZr⟩ : ∃ Zr : ℕ → (Sym2 V → ℝ) → ℝ, ∀ i, Zr i = if i = j then fun w => max (oneSidedMixRatio / 2 * Yh j w) (T j w) else fun w => oneSidedMixRatio / 2 * Yh i w := ⟨_, fun _ => rfl⟩
  obtain ⟨Zo, hZo⟩ : ∃ Zo : ℕ → (Sym2 V → ℝ) → ℝ, ∀ i, Zo i = if i = j then fun w => max (Yh j w) (T j w) else Yh i := ⟨_, fun _ => rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ℕ → ℝ, ∀ i, g' i = if i = j then 0 else g i := ⟨_, fun _ => rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : ℕ → ℝ, ∀ i, L' i = if i = j then 0 else L i := ⟨_, fun _ => rfl⟩
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ℕ → ℝ, ∀ i, κ' i = if i = j then -o else κ i := ⟨_, fun _ => rfl⟩
  have run : ∀ B, growthNodes (M + 1) S ⊆ B → ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) ((fun _ => (0 : ℝ)) i) (threeW (g' i)) (L' i) (Zr i) := fun B hB i hi' => by
    have sB : S i ⊆ B := (growth_sub (by omega) S).trans hB
    have sub : ∀ {w}, GrowthOk G B lo hi w → GrowthOk G (S i) lo hi w := fun hw a b h => hw a b ⟨h.1, sB h.2.1, sB h.2.2⟩
    have m := X.mem i hi'
    rw [hZr, hg', hL']
    by_cases c : i = j
    · subst c
      simp only [ite_true]
      have w1 := fun w (hw : GrowthOk G B lo hi w) => (W i hi').2.walk w (sub hw)
      refine ⟨m.1, m.2, le_rfl, by simp [threeW], le_rfl, ((W i hi').2.thru B sB).mono (fun _ h => h) subset_rfl fun w hw => ?_, ((W i hi').2.back B sB).mono (fun _ h => h) subset_rfl fun w hw => ?_, ((hT i hi').loop B sB).mono (fun _ h => h) subset_rfl fun w hw => ?_, ((hT i hi').pool B sB).mono (fun _ h => h) subset_rfl fun w hw => ?_⟩
      · rw [threeRow_thru]; linarith [w1 w hw, le_max_left (oneSidedMixRatio / 2 * Yh i w) (T i w)]
      · rw [threeRow_thru]; linarith [w1 w hw, le_max_left (oneSidedMixRatio / 2 * Yh i w) (T i w)]
      · linarith [le_max_right (oneSidedMixRatio / 2 * Yh i w) (T i w)]
      · linarith [le_max_right (oneSidedMixRatio / 2 * Yh i w) (T i w)]
    · simp only [ite_eq_right c]
      have r := (W i hi').2.run B sB
      have w1 := fun w (hw : GrowthOk G B lo hi w) => (W i hi').2.one w (sub hw)
      refine ⟨m.1, m.2, le_rfl, r.posW, r.posL, r.thru.mono (fun _ h => h) subset_rfl fun w hw => ?_, r.back.mono (fun _ h => h) subset_rfl fun w hw => ?_, r.loop.mono (fun _ h => h) subset_rfl fun w hw => ?_, r.pool.mono (fun _ h => h) subset_rfl fun w hw => ?_⟩
      · rw [threeRow_thru, threeRow_thru]; linarith [w1 w hw]
      · rw [threeRow_thru, threeRow_thru]; linarith [w1 w hw]
      · linarith [w1 w hw]
      · linarith [w1 w hw]
  have parts : ∀ i ≤ M, ClosedPart G lo hi (S i) (p i) (q i) (Zo i) (fun w => Zo i w + max 0 (κ' i)) (fun w => Zo i w + κ' i) := fun i hi' => by
    have a := (W i hi').2.low
    have b := (hT i hi').off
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
        rcases max_choice (Yh i w) (T i w) with e | e <;> rw [e] <;> linarith
    · simp only [ite_eq_right c]; exact a
  have κ'1 : κ' (M + 1) = 0 := by rw [hκ', ite_eq_right (by omega)]; exact κ0
  have κ'0 : ∀ i ≤ M, -o ≤ κ' i := fun i hi' => by
    rw [hκ']; split_ifs
    exacts [le_rfl, (W i hi').1.2.2.2]
  have off := doorBoth_off X M0 κ'0 κ'1 parts
  refine ⟨doorRunsJoin (M + 1) o κ', _, _, fun w => 2 * doorBothLow G M p q o Zr w - ∑ i ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L' i) (g' i), ?_, off, fun B hB => doorNoFull_light X hB (run B hB) hj fun w => ?_, fun w hw => ?_⟩
  · refine doorRuns_join_nonneg (fun i hi' => ?_) o0.le κ'1.ge
    rcases Nat.lt_or_ge M i with c | c
    · obtain rfl : i = M + 1 := by omega
      rw [κ'1]; linarith
    · exact κ'0 i c
  · rw [hL' j, hg' j, ite_eq_left rfl, ite_eq_left rfl, add_zero, max_eq_left o0.le]
    simp
  · have tj : T j w ≤ 402 / 100 * Yh l w := by
      have h1 := ((hT j hj).num w (ok hw hj)).2
      have h2 := least l (Finset.mem_range.2 (by omega))
      have h3 := ((hT l hl).num w (ok hw hl)).1
      have h4 := low (ok hw hl) hl
      have h5 := mul_le_mul_of_nonneg_right β2 (Y0 (ok hw hl) hl)
      linarith
    have tj0 := T0 (ok hw hj) hj
    have s1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range (M + 1)) => (show 2 * Zr i w ≤ fullCutsRatio * Zo i w + ((if i = j then 1 / 150000000000 * T j w else 0) - if i = l then 1 / 150000000000 * T j w else 0) by
      have hi' : i ≤ M := by have := Finset.mem_range.1 hi'; omega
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
    have s2 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range (M + 1)) => (show 165 / 10000000 * o ≤ rowLengthsGain o (2 * fullCutsBand * o) (L' i) (g' i) by
      have hi' : i ≤ M := by have := Finset.mem_range.1 hi'; omega
      rw [hL', hg']
      split_ifs with c
      · linarith [rowLengths_gain_zero o0]
      · have h1 := doorNoFull_gain_gap o0 (W i hi').1
        obtain ⟨a, b, -, -⟩ := (W i hi').1
        linarith [le_max_left 0 (-κ i)])
    have s3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range M) => (show missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ 9 / 5 * o from (min_le_right _ _).trans (min_le_left _ _))
    have s4 := min_le_right (w s(q M, p (M + 1))) (9 / 5 * o)
    have mj : j ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
    have ml : l ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', ite_eq_left mj, ite_eq_left ml, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2 s3
    push_cast at s2
    unfold doorBothLow missLow
    rw [eγ] at s1 ⊢
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) o0.le
    linarith

end Run

/-! ## Rows at the root: chains of short runs, each with a single link behind it -/

section Root

variable {V V' : Type} [DecidableEq V] [DecidableEq V'] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {i j : ℕ} {E : Finset V} {a b : V} {Ord : ℕ → (ℕ → MissKind) → Prop}

/-- Cut `i` is one link, from `c` to `b`. -/
def DoorShortSingle (G : SimpleGraph V) (p q : ℕ → V) (i : ℕ) (c b : V) : Prop :=
  (c = p i ∨ c = q i) ∧ (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj c b ∧ ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → x = c ∧ y = b

omit [DecidableEq V] in
/-- An `into` cut behind a node, an `out` cut before a node, and a single link are one link. -/
theorem doorShort_single (h : MissCut G p q i (k i)) (c : (k i = .into ∧ p i = q i) ∨ (k i = .out ∧ p (i + 1) = q (i + 1)) ∨ k i = .one) : ∃ c b, DoorShortSingle G p q i c b := by
  rcases c with ⟨e, e'⟩ | ⟨e, e'⟩ | e <;> rw [e] at h
  · obtain ⟨b, b', hb, h⟩ := h
    refine ⟨p i, b, Or.inl rfl, hb.left, (h _ (Or.inl rfl)).1, fun x y hx hy hxy => ⟨hx.elim id fun h => h.trans e'.symm, (miss_port hb hy).resolve_right fun e => (h x hx).2 (e ▸ hxy)⟩⟩
  · obtain ⟨c, c', hc, h⟩ := h
    refine ⟨c, p (i + 1), hc.left, Or.inl rfl, (h _ (Or.inl rfl)).1, fun x y hx hy hxy => ⟨(miss_port hc hx).resolve_right fun e => (h y hy).2 (e ▸ hxy), hy.elim id fun h => h.trans e'.symm⟩⟩
  · obtain ⟨c, c', b, b', hc, hb, h1, h2, h3, h4⟩ := h
    refine ⟨c, b, hc.left, hb.left, h1, fun x y hx hy hxy => ?_⟩
    rcases miss_port hc hx with rfl | rfl <;> rcases miss_port hb hy with rfl | rfl
    exacts [⟨rfl, rfl⟩, absurd hxy h2, absurd hxy h3, absurd hxy h4]

/-- **A row at the root**: from a node to a node; the first and the last cut are one link; every inner cut is open (full, a pair, three links) or a single link.  So it is a chain of two-door runs of **any** lengths, neighbours with one single link between them.
The parts are boxes as in `DoorShortNest`, of any depth. -/
structure DoorShortRow (Ord : ℕ → (ℕ → MissKind) → Prop) (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H : ℕ → ℝ) (o : ℝ) (k : ℕ → MissKind) (H' : ℝ) : Prop where
  layout : DoorPairsLayout (fun _ _ => True) G lo hi N S p q H o k H'
  long : 2 ≤ N
  first : k 0 = .into
  final : k (N - 1) = .out
  inner : ∀ i, 0 < i → i + 1 < N → ThreeOpen (k i) ∨ k i = .one
  start : S 0 = {p 0}
  stop : S N = {p N}
  parts : ∀ i ≤ N, DoorShortNest Ord G lo hi (S i) (p i) (q i) (H i)

/-- Before each cut there is a cut with one link, and only open cuts between. -/
theorem doorShort_before {P Q : ℕ → Prop} (h0 : P 0) (h : ∀ i, 0 < i → i < N → P i ∨ Q i) : ∀ i, 0 < i → i ≤ N → ∃ j < i, P j ∧ ∀ l, j < l → l < i → Q l
  | 0, h, _ => absurd h (lt_irrefl _)
  | i + 1, _, hi' => by
    by_cases i0 : i = 0
    · subst i0; exact ⟨0, by omega, h0, fun l _ _ => by omega⟩
    · rcases h i (by omega) (by omega) with c | c
      · exact ⟨i, by omega, c, fun l _ _ => by omega⟩
      · obtain ⟨j, j1, j2, j3⟩ := doorShort_before h0 h i (by omega) (by omega)
        refine ⟨j, by omega, j2, fun l l1 l2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 l2 with e | rfl
        exacts [j3 l l1 e, c]

/-- **A row at the root is a leg if every two-door run in it is one**: the step from runs to rows, for parts with any property `Q` that does not depend on the end from which a part is read. -/
theorem doorShort_row_leg {Q : Finset V → V → V → Prop} (flip : ∀ {S p q}, Q S p q → Q S q p) (good : ∀ {S p q}, Q S p q → OneSidedMixGood G lo hi S p q o)
    (run : ∀ {M S p q k}, DoorBothLink G lo hi M S p q o k → 0 < M → (∀ i ≤ M, Q (S i) (p i) (q i)) → DoorShortLeg G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)))
    (hs : OneSidedMixSpan G lo hi) (X : DoorPairsLayout (fun _ _ => True) G lo hi N S p q H o k H') (N2 : 2 ≤ N) (first : k 0 = .into) (final : k (N - 1) = .out) (inner : ∀ i, 0 < i → i + 1 < N → ThreeOpen (k i) ∨ k i = .one)
    (start : S 0 = {p 0}) (stop : S N = {p N}) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (parts : ∀ i, 0 < i → i < N → Q (S i) (p i) (q i)) : DoorShortLeg G lo hi (growthNodes N S) (p 0) (p N) := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have lim : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o := fun i hi' x y hx hy hxy => ⟨F.low i hi' x y hx hy hxy, X.high i hi' x y hx hy hxy⟩
  have single : ∀ i < N, (i = 0 ∨ i + 1 = N ∨ k i = .one) → ∃ c b, DoorShortSingle G p q i c b := fun i hi' h => doorShort_single (F.cut i hi') (by
    rcases h with rfl | rfl | h
    exacts [Or.inl ⟨first, F.first⟩, Or.inr (Or.inl ⟨final, F.last⟩), Or.inr (Or.inr h)])
  have inS : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ S i := fun hi' hx => by rcases hx with rfl | rfl; exacts [(hm _ hi').1, (hm _ hi').2]
  have disj : ∀ {i j x}, i ≤ N → j ≤ N → x ∈ S i → x ∈ S j → i = j := fun hi' hj h1 h2 => by_contra fun e => Finset.disjoint_left.1 (F.apart _ hi' _ hj e) h1 h2
  -- the way to the port behind each single link
  have main : ∀ n, ∀ i ≤ n, i < N → ∀ c b, DoorShortSingle G p q i c b → DoorShortLeg G lo hi (growthNodes i S ∪ {b}) (p 0) b := by
    intro n
    induction n with
    | zero =>
      intro i hi' hN c b h
      obtain rfl : i = 0 := by omega
      obtain ⟨h1, h2, h3, -⟩ := h
      obtain rfl : c = p 0 := h1.elim id fun e => e.trans F.first.symm
      have := doorShort_leg_block hs (oneSidedMix_link h3 o0 (lim 0 hN _ _ h1 h2 h3).1 (lim 0 hN _ _ h1 h2 h3).2)
      rwa [show growthNodes 0 S ∪ {b} = {p 0, b} by ext v; simp [growthNodes, start]]
    | succ n ih =>
      intro i hi' hN c b h
      rcases Nat.lt_or_ge i (n + 1) with u | u
      · exact ih i (by omega) hN c b h
      obtain rfl : i = n + 1 := by omega
      obtain ⟨j, j1, j2, j3⟩ := doorShort_before (N := N) (P := fun i => i = 0 ∨ i + 1 = N ∨ k i = .one) (Q := fun i => ThreeOpen (k i)) (Or.inl rfl) (fun i i0 i1 => by
        by_cases e : i + 1 = N
        · exact Or.inl (Or.inr (Or.inl e))
        · exact (inner i i0 (by omega)).symm.imp (fun h => Or.inr (Or.inr h)) id) (n + 1) (by omega) hN.le
      obtain ⟨d, e, hj⟩ := single j (by omega) j2
      have L := ih j (by omega) (by omega) d e hj
      obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨g1, g2, g3, g4⟩ := hj
      have be : b ∈ S (n + 1 + 1) := inS hN h2
      obtain ⟨E, hE⟩ : ∃ E : Finset V, ∀ v, v ∈ E ↔ (∃ m, m ≤ n - j ∧ v ∈ S (j + 1 + m)) ∨ v = b := ⟨(Finset.range (n - j + 1)).biUnion (fun m => S (j + 1 + m)) ∪ {b}, fun v => by simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_singleton]⟩
      -- the parts between the two single links, and the second of these links
      have R : DoorShortLeg G lo hi E e b := by
        rcases Nat.eq_zero_or_pos (n - j) with D0 | D1
        · obtain rfl : j = n := by omega
          have lk := doorShort_leg_block hs (oneSidedMix_link h3 o0 (lim _ hN _ _ h1 h2 h3).1 (lim _ hN _ _ h1 h2 h3).2)
          have B := (good (parts (j + 1) (by omega) hN)).block le_rfl o0.le
          have pt : DoorShortLeg G lo hi (S (j + 1)) e c := by
            rcases g2 with rfl | rfl <;> rcases h1 with rfl | rfl
            exacts [doorShort_leg_block hs (B.close hs o0), doorShort_leg_block hs B, doorShort_leg_block hs B.flip, doorShort_leg_block hs (B.flip.close hs o0)]
          have := pt.series lk (fun v hv hv' => by
            rcases Finset.mem_insert.1 hv' with h | h
            · exact h
            · rw [Finset.mem_singleton.1 h] at hv; exact absurd (disj hN.le hN hv be) (by omega)) fun x hx y hy hxy => by
            rcases Finset.mem_insert.1 hy with h | h
            · exact Or.inr h
            · obtain ⟨-, u1, u2⟩ := F.only (j + 1) (j + 1 + 1) (by omega) hN x hx y (Finset.mem_singleton.1 h ▸ be) hxy
              exact Or.inl (h4 x y u1 u2 hxy).1
          rwa [show E = S (j + 1) ∪ {c, b} by
            ext v
            rw [hE, Nat.sub_self]
            simp only [Nat.le_zero, exists_eq_left, Nat.add_zero, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.imp_right Or.inr, fun h => by rcases h with h | rfl | h; exacts [Or.inl h, Or.inl (inS hN.le h1), Or.inr h]⟩]
        · have ix : ∀ m, m ≤ n - j → 0 < j + 1 + m ∧ j + 1 + m < N := fun m hm => by omega
          have eD : j + 1 + (n - j) = n + 1 := by omega
          obtain ⟨Q, p', q', Y, y1, y2, y3, y4⟩ := doorBoth_link_make (G := G) (lo := lo) (hi := hi) (o := o) (S := fun m => S (j + 1 + m)) (p := fun m => p (j + 1 + m)) (q := fun m => q (j + 1 + m)) (k := fun m => k (j + 1 + m)) (D := n - j) (b := e) (d := c) (h := b) D1 g2
            (by simp only [eD]; exact h1) o0 (fun m hm' => hm _ (ix m hm').2.le) (fun m hm' => X.two _ (ix m hm').1 (ix m hm').2) (fun m hm' => F.cut _ (ix m hm'.le).2) (fun m hm' => j3 _ (by omega) (by omega)) (fun m hm' => lim _ (ix m hm'.le).2)
            (fun a b hab hb => F.apart _ (ix a (by omega)).2.le _ (ix b hb).2.le (by omega)) (fun a b hab hb x hx y hy hxy => by
              obtain ⟨u0, u1, u2⟩ := F.only _ _ (by omega : j + 1 + a < j + 1 + b) (ix b hb).2.le x hx y hy hxy
              exact ⟨by omega, u1, u2⟩) (fun m hm' hb => absurd (disj (ix m hm').2.le hN hb be) (by omega)) h3 (fun m hm' x hx hxy => by
              obtain ⟨u0, u1, u2⟩ := F.only _ _ (by omega : j + 1 + m < n + 1 + 1) hN x hx b be hxy
              have u3 : j + 1 + m = n + 1 := by omega
              rw [u3] at u1
              exact ⟨by omega, (h4 x b u1 u2 hxy).1⟩) (lim _ hN _ _ h1 h2 h3) hE
          have := run Y D1 fun m hm' => by
            obtain ⟨e1, ⟨e2, e3⟩ | ⟨e2, e3⟩⟩ := y1 m hm' <;> rw [e1, e2, e3]
            exacts [parts _ (ix m hm').1 (ix m hm').2, flip (parts _ (ix m hm').1 (ix m hm').2)]
          rwa [y2, y3, y4] at this
      have eS : e ∈ S (j + 1) := inS (by omega) g2
      have := L.series R (fun v hv hv' => ?_) fun x hx y hy hxy => ?_
      · rwa [show growthNodes (n + 1) S ∪ {b} = growthNodes j S ∪ {e} ∪ E by
          ext v
          simp only [Finset.mem_union, Finset.mem_singleton, closed_nodes, hE]
          constructor
          · rintro (⟨m, h1, h2⟩ | h)
            · rcases Nat.lt_or_ge j m with c | c
              · exact Or.inr (Or.inl ⟨m - (j + 1), by omega, by rwa [show j + 1 + (m - (j + 1)) = m by omega]⟩)
              · exact Or.inl (Or.inl ⟨m, c, h2⟩)
            · exact Or.inr (Or.inr h)
          · rintro ((⟨m, h1, h2⟩ | rfl) | ⟨m, h1, h2⟩ | h)
            exacts [Or.inl ⟨m, by omega, h2⟩, Or.inl ⟨j + 1, by omega, eS⟩, Or.inl ⟨_, by omega, h2⟩, Or.inr h]]
      · rcases Finset.mem_union.1 hv with h | h
        · obtain ⟨m, m1, m2⟩ := closed_nodes.1 h
          rcases (hE v).1 hv' with ⟨m', m3, m4⟩ | rfl
          · exact absurd (disj (by omega) (by omega) m2 m4) (by omega)
          · exact absurd (disj (by omega) hN m2 be) (by omega)
        · exact Finset.mem_singleton.1 h
      · rcases Finset.mem_union.1 hx with h | h
        · obtain ⟨m, m1, m2⟩ := closed_nodes.1 h
          have far : ∀ {l}, j < l → l ≤ N → y ∈ S l → y = e := fun {l} l1 l2 l3 => by
            obtain ⟨u0, u1, u2⟩ := F.only m l (by omega) l2 x m2 y l3 hxy
            obtain rfl : m = j := by omega
            subst u0
            exact (g4 x y u1 u2 hxy).2
          rcases (hE y).1 hy with ⟨m', m3, m4⟩ | rfl
          · exact Or.inr (far (by omega) (by omega) m4)
          · exact Or.inr (far (by omega) hN be)
        · exact Or.inl (Finset.mem_singleton.1 h)
  obtain ⟨c, b, h⟩ := single (N - 1) (by omega) (Or.inr (Or.inl (by omega)))
  have key := main (N - 1) (N - 1) le_rfl (by omega) c b h
  have e : N - 1 + 1 = N := by omega
  obtain rfl : b = p N := by
    have := h.2.1
    rw [e] at this
    exact this.elim id fun h => h.trans F.last.symm
  rwa [show growthNodes (N - 1) S ∪ {p N} = growthNodes N S by
    ext v
    simp only [Finset.mem_union, Finset.mem_singleton, closed_nodes]
    constructor
    · rintro (⟨m, h1, h2⟩ | rfl)
      exacts [⟨m, by omega, h2⟩, ⟨N, le_rfl, (hm N le_rfl).1⟩]
    · rintro ⟨m, h1, h2⟩
      rcases Nat.lt_or_ge m N with c | c
      · exact Or.inl ⟨m, by omega, h2⟩
      · obtain rfl : m = N := by omega
        rw [stop] at h2; exact Or.inr (Finset.mem_singleton.1 h2)] at key

/-- **A row at the root is a leg.** -/
theorem DoorShortRow.leg (snd : DoorPairsSound Ord) (hs : OneSidedMixSpan G lo hi) (X : DoorShortRow Ord G lo hi N S p q H o k H') : DoorShortLeg G lo hi (growthNodes N S) (p 0) (p N) :=
  doorShort_row_leg (Q := fun S p q => OneSidedMixGood G lo hi S p q o ∧ ∃ T τ, DoorShortPart G lo hi S p q o T τ) (fun h => ⟨h.1.flip, by obtain ⟨T, τ, h⟩ := h.2; exact ⟨T, τ, h.flip⟩⟩) (fun h => h.1)
    (fun Y M0 h => doorShort_run Y M0 (fun i hi' => (h i hi').1) fun i hi' => (h i hi').2) hs X.layout X.long X.first X.final X.inner X.start X.stop (fun i hi' => (X.parts i hi').pairs.mem) fun i _ h2 =>
      ⟨((X.parts i h2.le).pairs.good snd hs).mono (X.layout.frame.heavy i h2).1, by obtain ⟨T, τ, -, h⟩ := (X.parts i h2.le).part; exact ⟨T, τ, h.mono (X.layout.frame.heavy i h2).1⟩⟩

/-- A copy of such a row inside another graph. -/
theorem DoorShortRow.copy (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (X : DoorShortRow Ord G lo hi N S p q H o k H')
    (hf : ∀ x ∈ growthNodes N S, ∀ y ∈ growthNodes N S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) :
    DoorShortRow Ord G' lo' hi' N (fun i => (S i).map f) (fun i => f (p i)) (fun i => f (q i)) H o k H' := by
  have Z := X.layout.old.copy f (fun i hi => (X.parts i hi).pairs.mem) hf
  exact ⟨⟨Z.frame, Z.high, fun i h0 h1 e => X.layout.two i h0 h1 (f.injective e), trivial⟩, X.long, X.first, X.final, X.inner, by simp only [X.start, Finset.map_singleton], by simp only [X.stop, Finset.map_singleton],
    fun i hi => (X.parts i hi).copy f fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)⟩

end Root

/-! ## Boxes, trees, levels and the strategy -/

section Boxes

variable {Ord : ℕ → (ℕ → MissKind) → Prop} {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ}

/-- **Trees with growth at least `2 (1 + 10^-10)`**, compare `DoorPairsTree`, where it is `9/5`. -/
inductive DoorShortTree (Ord : ℕ → (ℕ → MissKind) → Prop) : ℝ → GrowthBox → Prop
  | flip {o : ℝ} {X : GrowthBox} (h : DoorShortTree Ord o X) : DoorShortTree Ord o (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ} (h0 : 0 < o) (h : ∀ j, DoorShortTree Ord o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ)
      (ho : 2 * fullCutsBand * o ≤ o') : DoorShortTree Ord o' (missBox X o c κ)

theorem DoorShortTree.pairs {X : GrowthBox} (h : DoorShortTree Ord o X) : DoorPairsTree Ord o X := by
  induction h with
  | flip _ ih => exact .flip ih
  | row h0 _ hc hκ ho ih => exact .row h0 ih hc hκ (by linarith [(doorWalks_band h0).1])

/-- The levels of `EstimatesDoorPairs` are such trees if the growth is at least `2 (1 + 10^-10)`. -/
theorem doorShort_levels {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (snd : DoorPairsSound Ord) (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels Ord o n X) : DoorShortTree Ord (o n) X := by
  have b : (2 : ℝ) ≤ 2 * fullCutsBand := by unfold fullCutsBand; norm_num
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => exact (mul_pos (by linarith) ih).trans_le (h1 n)
  induction h with
  | zero => exact .row one_pos (fun j => j.elim0) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, snd.full _⟩ (by rw [mul_one]; exact h0)
  | flip _ ih => exact .flip ih
  | @succ n _ _ _ _ _ hc _ hκ ih => exact .row (pos n) ih hc hκ (h1 n)

/-- The nested rows of such a tree. -/
def DoorShortBox (Ord : ℕ → (ℕ → MissKind) → Prop) (X : GrowthBox) (o : ℝ) : Prop :=
  @DoorShortNest X.V X.dec Ord X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) o

/-- Part `i` of a row of boxes. -/
theorem doorShort_box_part (h : ∀ j, DoorShortBox Ord (X j) o) (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} {κ : ℕ → MissKind} {S : ℕ → Finset (GrowthSum X)} (e0 : S 0 = {firstDoor X false 0}) (e1 : S (M + 1) = {firstDoor X false (M + 1)})
    (parts : ∀ j : Fin M, ∃ f : (X j).V ↪ GrowthSum X, S (j + 1) = (@Finset.univ _ (X j).fin).map f ∧ firstDoor X false (j + 1) = f ((X j).port false) ∧ firstDoor X true (j + 1) = f ((X j).port true) ∧
      ∀ x y, ((missBox X o c κ).G.Adj (f x) (f y) ↔ (X j).G.Adj x y) ∧ (missBox X o c κ).lo s(f x, f y) = (X j).lo s(x, y) ∧ (missBox X o c κ).hi s(f x, f y) = (X j).hi s(x, y)) {i : ℕ} (hi : i ≤ M + 1) :
    @DoorShortNest (GrowthSum X) (missBox X o c κ).dec Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) o := by
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
  · rw [e0]; exact .node _ h0.le
  · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .node _ h0.le
  · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
    let fj := (X j).fin
    let dj := (X j).dec
    rw [f1, f2, f3]; exact (h j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩

theorem DoorShortTree.box {X : GrowthBox} (h : DoorShortTree Ord o X) : DoorShortBox Ord X o := by
  induction h with
  | @flip o X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorShortNest.flip ih
  | @row M X o o' h0 h c hc κ hκ ho ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ (by linarith [(doorWalks_band h0).1] : 9 / 5 * o ≤ o')
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have := DoorShortNest.row K ho fun i hi => doorShort_box_part ih h0 e0 e1 parts hi
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **The kinds of the cuts `0, …, M` of a row at the root**: one link at both ends, and between them open cuts and single links in any order. -/
structure DoorShortPattern (M : ℕ) (κ : ℕ → MissKind) : Prop where
  some : 1 ≤ M
  first : κ 0 = .into
  final : κ M = .out
  inner : ∀ i, 0 < i → i < M → ThreeOpen (κ i) ∨ κ i = .one

theorem DoorShortPattern.kinds {κ : ℕ → MissKind} (h : DoorShortPattern M κ) : DoorPairsPattern (fun _ _ => True) M κ :=
  ⟨fun i hi => by
    have := h.some
    rcases Nat.eq_zero_or_pos i with rfl | c
    · exact Or.inr (Or.inl ⟨h.first, by omega⟩)
    · rcases Nat.lt_or_ge i M with d | d
      · exact Or.inr (Or.inr (Or.inr ⟨c, d⟩))
      · obtain rfl : i = M := by omega
        exact Or.inr (Or.inr (Or.inl ⟨h.final, c⟩)), trivial⟩

/-- **Every copy of a row at the root has a plan with the ratio `fullCutsRatio`.** -/
theorem doorShort_root_plan (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorShortTree Ord o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) {m : ℕ} (e : (missBox X o c κ).V ≃ Fin m)
    {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ (missBox X o c κ).G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = (missBox X o c κ).lo s(a, b) ∧ hi s(e a, e b) = (missBox X o c κ).hi s(a, b)) :
    ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e ((missBox X o c κ).port false)) (e ((missBox X o c κ).port true)) fullCutsRatio T := by
  obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ.kinds (le_refl (9 / 5 * o))
  let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
  have R : DoorShortRow Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (M + 1) S (firstDoor X false) (firstDoor X true) (fun _ => o) o κ (9 / 5 * o) :=
    ⟨K, by have := hκ.some; omega, hκ.first, hκ.final, fun i i0 i1 => hκ.inner i i0 (by omega), e0, e1, fun i hi => doorShort_box_part (fun j => (h j).box) h0 e0 e1 parts hi⟩
  have Z := R.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  have hs : OneSidedMixSpan G lo hi := fun a b hab => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨a1, a2, a3⟩ := doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc a b ((h1 a b).1 hab)
    rw [(h2 a b).1, (h2 a b).2]
    exact ⟨a1, a2, by linarith⟩
  have P := (Z.leg snd hs).plan
  have u : (growthNodes (M + 1) fun i => (S i).map e.toEmbedding) = Finset.univ := by
    refine (firstLinks_nodes_map (V := (missBox X o c κ).V) e.toEmbedding (M + 1) S).symm.trans ?_
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, iff_true]
    exact ⟨e.symm v, nodes.ge (@Finset.mem_univ _ fR _), e.apply_symm_apply v⟩
  rw [u, firstLinks_door_zero, firstLinks_door_last] at P
  exact P

/-- **Chains of two-door runs of every length `M ≥ 1`, at the root.**  The row goes from a node to a node, its first and last cut are one link, and its inner cuts are full, pairs, cuts with three links, or single links, in any order.
So a run may have one cut or two, and all its cuts may be pairs.  The parts are any trees with growth at least `2 (1 + 10^-10)`, of any depth.  The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorShort_tree (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorShortTree Ord o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) :
    (∃ K : Known, FirstCopy (missBox X o c κ) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (missBox X o c κ) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  refine ⟨doorPairs_known_of (doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc) (fun h => by cases h) (fun e _ _ _ h1 h2 => ?_) (rowLengths_link _ _ _), fun I hI => ?_⟩
  · obtain ⟨T, hT⟩ := doorShort_root_plan snd h0 h hc hκ e h1 h2
    exact ⟨T, hT.tour⟩
  · refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
    obtain ⟨e, h1, h2, h3, h4⟩ := hI
    obtain ⟨T, hT⟩ := doorShort_root_plan snd h0 h hc hκ e h1 h2
    rw [← h3, ← h4] at hT
    have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
      funext a b; simp [BranchLink]
    have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
      ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
    exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **These rows occur over levels of every depth**, for every number `M ≥ 2` of parts: here all inner cuts are pairs, one run of `M - 1` cuts, so `M = 2` is one pair cut between two boxes of level `n`.
With `M ≤ 10^10` parts they are no patterns of `EstimatesDoorNoFull`. -/
theorem doorShort_exists {o : ℕ → ℝ} (g0 : 2 * fullCutsBand ≤ o 0) (g1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (hM : 2 ≤ M) (n : ℕ) : ∃ (Y : Fin M → GrowthBox) (κ : ℕ → MissKind), (∀ j, DoorPairsLevels DoorNoFullOrder o n (Y j)) ∧ DoorShortPattern M κ ∧ (∀ i, 0 < i → i < M → κ i = .pair) ∧ (M ≤ 10 ^ 10 → ¬ DoorPairsPattern DoorNoFullOrder M κ) ∧
    ∃ K : Known, FirstCopy (missBox Y (o n) (fun _ => 1) κ) K ∧ K.vartheta = 2 ∧ ∀ I : Instance, I.known = K → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have snd := doorNoFull_sound
  have ex : ∀ n, ∃ Y, DoorPairsLevels DoorNoFullOrder o n Y := fun n => by
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih => obtain ⟨Y, h⟩ := ih; exact ⟨_, .succ (M := 1) le_rfl (X := fun _ => Y) (fun _ => h) (c := fun _ => 1) (fun _ => rowLengths_one) (κ := fun _ => .full) ⟨fun _ _ => Or.inl rfl, snd.full _⟩⟩
  obtain ⟨Y, hY⟩ := ex n
  obtain ⟨κ, k0, k1, k2⟩ : ∃ κ : ℕ → MissKind, κ 0 = .into ∧ κ M = .out ∧ ∀ i, 0 < i → i < M → κ i = .pair :=
    ⟨fun i => if i = 0 then .into else if i = M then .out else .pair, by simp, by simp [show M ≠ 0 by omega], fun i i0 i1 => by simp [show i ≠ 0 by omega, show i ≠ M by omega]⟩
  have b : (2 : ℝ) ≤ 2 * fullCutsBand := by unfold fullCutsBand; norm_num
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => exact (mul_pos (by linarith) ih).trans_le (g1 n)
  have pat : DoorShortPattern M κ := ⟨by omega, k0, k1, fun i i0 i1 => Or.inl (Or.inr (Or.inl (k2 i i0 i1)))⟩
  obtain ⟨⟨K, K1, K2⟩, r⟩ := doorShort_tree (X := fun _ : Fin M => Y) snd (pos n) (fun _ => doorShort_levels snd g0 g1 hY) (c := fun _ => 1) (fun _ => rowLengths_one) pat
  refine ⟨fun _ => Y, κ, fun _ => hY, pat, k2, fun small bad => ?_, K, K1, K2, fun I hI => r I (hI ▸ K1)⟩
  rcases bad.order.rich 0 M le_rfl ⟨Or.inr k0, Or.inr k1, by omega, fun l l0 l1 => Or.inr (Or.inl (k2 l l0 l1))⟩ with h | h
  · refine h.ne' (Finset.sum_eq_zero fun n hn => ?_)
    have := Finset.mem_range.1 hn
    rw [k2 _ (by omega) (by omega)]; rfl
  · omega

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorShort_no_family (snd : DoorPairsSound Ord) {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (M : ℕ) (X : Fin M → GrowthBox) (o : ℝ) (c : Sym2 (GrowthSum X) → ℝ) (κ : ℕ → MissKind),
    0 < o ∧ (∀ j, DoorShortTree Ord o (X j)) ∧ (∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) ∧ DoorShortPattern M κ ∧ FirstCopy (missBox X o c κ) I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨M, X, o, c, κ, h0, h1, h2, h3, h4⟩, h5⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h5.trans ((doorShort_tree snd h0 h1 h2 h3).2 I h4)

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorShort
