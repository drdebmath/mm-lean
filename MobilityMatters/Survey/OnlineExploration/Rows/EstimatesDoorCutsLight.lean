module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorCutsBare

@[expose] public section

/-!
# Online exploration, variant `estimates`: rows of any number of cuts over much lighter parts, and links of any weight, at `ϑ = 2`

Hub task #8111 (continues #8095, `EstimatesDoorCutsBare`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.

*Growth* is the factor from the lower end `o` of the cuts of a row to the lower end of the cuts beside that row.  The words for cuts are those of `EstimatesDoorForced` and `EstimatesDoorEndPort`.  "A part" means a part for `DoorCutsBareCosts` of `EstimatesDoorCutsBare`.
The *price* `h` of a part (`DoorCutsLightWay`) is a number such that the robot can go from each port to each port, through all nodes, for at most `h`.  A link has the price `2 hi`.  In a row, `s` is the sum of the prices of the parts.

## Answers to the items of the task

1. **Item (1): yes, it is a part**, for every number `N ≥ 2` of cuts of any kinds (`doorCutsLight_links`, `doorCutsLight_layout`).  With links of weight close to `0` the row is the same as a row between single nodes, and its gain is `N o` for `N ≥ 3` (`doorCutsLight_exact`: `N o - 3 s` is possible, more than `(1 + 10^-10) N o + 4 s` is not).
2. **Item (2): yes.**  One theorem covers all links with `0 < lo ≤ hi ≤ (1 - 10^-8) o`, so all links at growth `19/9`, each with a weight of its own (`doorCutsLight_links`; for instances `doorCutsLight_any_links`).
3. **Item (3): open.**  No family that forces ratio `2` is given.  The instances of this file are no such family (`doorCutsLight_no_family`).

## Results

* **A row over light parts is a part** (`doorCutsLight_row`), if `g + 3 s ≤ N o` and `g + 3 s ≤ 2 N o - 61/10 o + 2 H'` for its gain `g`, where `H'` is the next cut, and `g` pays for the caps.  For `N ≥ 2` and growth `9/5` it is enough that `s ≤ N o / 5` (`doorCutsLight_pays`).
  Only the prices of the parts are used: they need not be parts themselves, and the growth inside them is free.
* **Up to `5` levels of rows with any growth from `9/5` on** (`19/9` above links) consist of parts, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on them (`doorCutsLight_deep`).  The older file needed growth at most `10^7`, but had no bound on the depth.
* **What is left is smaller than before** (`doorCutsLight_rest`).  `DoorCutsLightNest` contains the nests of `EstimatesDoorCutsBare` (constructor `old`).  At growth `19/10` a row with `N ≥ 2` cuts that pays in neither way has more than `5 · 10^8` cuts, its parts leave less than the room `120 o` for each cut, *and now also* `s > N o / 5`.
  The rows with `s ≤ N o / 5` are taken out, and all of them are parts.

## Why it works

*The robot can look at a whole cut before it chooses.*  If a part is cheap, the robot visits both of its ports, and then knows all links of the next cut.  It takes the least one.  So the kind of the cut plays no role, and a cut costs the robot what it costs offline.
With `W` for the sum of the least links, the walk costs `W + 2 s` and the round trip `2 W + 3 s`.  Offline pays at least `W` on a walk and `2 W` on a closed tour, where it may leave out one cut.  Twice the offline cost is therefore `W ≥ N o` more than the price of the walk.

*Every cut adds to the gain.*  The older proofs let a row lose `5 / 10^10 · o` for each cut, and took the payment from the parts.  Light links cannot pay, but they need not.

*Links of any weight.*  If `s ≤ N o / 5` the row is light.  Else the links leave the room `995 s > 199 N o`, and `doorCutsBare_layout` applies, which needs `120 N o`.  No plan that mixes both is needed.

*Levels.*  Let the parts leave `K` times their prices as room.  Then the row is light and leaves far more, or it leaves `(K - 600) / 28` times its own price (`doorCutsLight_step`).  Links at growth `19/9` start with `4 · 10^9`, which is enough for `5` levels.

No computation, search or simulation was used, neither in the proofs nor to find them.  The proofs about copies, trees and instances follow those of the same names in `EstimatesDoorCutsBare`.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) prices | `DoorCutsLightWay` | definition |
| (none) ports; the other order; a node; a link | `DoorCutsLightWay.port`, `DoorCutsLightWay.flip`, `doorCutsLight_node`, `doorCutsLight_link` | PROVED (hypotheses: `DoorCutsLightWay` for the first two; `0 ≤ lo ≤ hi` and the link is there for the last) |
| (none) rows for the robot | `DoorCutsLightRun` | definition |
| (none) read from the other end; look at both ports; walk; round trip; both; from both ends | `DoorCutsLightRun.rev`, `.see`, `.onward`, `.turn`, `.half`, `.plans` | PROVED (hypothesis: `DoorCutsLightRun`; all but the first: the robot may use the nodes of the row; `see` also asks for a plan from the other port on) |
| (none) the least link of a cut | `doorCutsLightLeast` | definition |
| (none) facts on it | `doorCutsLight_least_le`, `doorCutsLight_least_pick`, `doorCutsLight_some`, `doorCutsLight_least_range` | PROVED (hypotheses: a link is there; some link is there; `MissCut`; `MissFrame`, upper ends at most `2 (1 + 10^-10) o`, prices, weights in the intervals) |
| (none) the row for the robot; passages of a cut | `doorCutsLight_run`, `doorCutsLight_over` | PROVED (hypotheses: `MissFrame` and prices; `ClosedRun`) |
| (none) **what offline pays** | `doorCutsLight_offline` | PROVED (hypotheses: `MissFrame`, upper ends at most `2 (1 + 10^-10) o`, prices, weights in the intervals, `ClosedUse`) |
| (none) **a row over light parts is a part** | `doorCutsLight_row` | PROVED (hypotheses: `MissFrame`, upper ends at most `2 (1 + 10^-10) o`, prices, `g ≥ 0`, `t' ≥ 0`, the three conditions of `DoorCutsLightPays`) |
| (none) **no gain is greater** | `doorCutsLight_gain_le` | PROVED (hypotheses: `MissFrame`, the same upper ends, prices, `DoorInnerCosts` for the row, weights in the intervals) |
| (none) what a light row needs | `DoorCutsLightPays` | definition |
| (none) `s ≤ N o / 5` is enough | `doorCutsLight_pays` | PROVED (hypotheses: `o > 0`, `N ≥ 2`, growth `9/5`, `t' ≤ 10^10 N o`) |
| (none) **what is left** | `doorCutsLight_rest` | PROVED (hypotheses: `o > 0`, `N ≥ 2`, `T ≥ 0`, growth `19/10`, the row pays in neither way with `t' = 0`) |
| (none) **from the parts to the row** | `doorCutsLight_step` | PROVED (hypotheses: `o > 0`, `N ≥ 2`, growth `9/5`, `s ≥ 0`, `0 ≤ K' ≤ 10^9`, `600 + 28 K' ≤ K`, `K s ≤ T`) |
| (none) the same for the layout of `EstimatesDoorPairs`; the price of a row | `doorCutsLight_layout`, `doorCutsLight_price` | PROVED (hypotheses: `DoorPairsLayout` with any order, prices; for the first `t' ≥ 0`, `DoorCutsLightPays`) |
| (none) **a row between links of any weight** | `doorCutsLight_links` | PROVED (hypotheses: `DoorPairsLayout` with any order, `N ≥ 2`, single nodes at both ends, inner parts that are one link with `0 < lo ≤ hi ≤ 2 (1 + 10^-10) lo`, `hi ≤ (1 - 10^-8) o`) |
| (none) **the exact gain, up to `s`** | `doorCutsLight_exact` | PROVED (hypotheses: `MissFrame`, upper ends at most `2 (1 + 10^-10) o`, prices, `N ≥ 3`, `s ≤ N o / 5`, `lo ≤ hi` on all links, each cut has a link with `lo ≤ (1 + 10^-10) o`) |
| (none) nested rows with prices; nested rows | `DoorCutsLightSpan`, `DoorCutsLightNest` | definitions |
| (none) **nested rows are parts** | `doorCutsLight_nest` | PROVED (hypothesis: `DoorCutsLightNest`) |
| (none) prices; ports; copies | `DoorCutsLightSpan.way`, `DoorCutsLightNest.mem`, `DoorCutsLightSpan.copy`, `DoorCutsLightNest.copy` | PROVED (hypothesis: `DoorCutsLightSpan` or `DoorCutsLightNest`; for copies the same links and intervals) |
| (none) trees of boxes with prices; intervals and ports of a box; trees | `DoorCutsLightPrice`, `DoorCutsLightFine`, `DoorCutsLightTree` | definitions |
| (none) facts on them | `doorCutsLight_fine_box`, `DoorCutsLightPrice.fine`, `DoorCutsLightPrice.nonneg`, `DoorCutsLightPrice.box`, `DoorCutsLightTree.fine`, `DoorCutsLightTree.box` | PROVED (hypotheses: the tree; for the first fine boxes, `o > 0`, factors in `[1, 1 + 10^-10]`) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorCutsLight_tree` | PROVED (hypothesis: `DoorCutsLightTree`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorCutsLight_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) levels with a lower bound for the growth only; the factor `K` of a level | `DoorCutsLightDeep`, `doorCutsLightKeep` | definitions |
| (none) the factors fit | `doorCutsLight_keep` | PROVED (no hypotheses) |
| (none) **up to `5` levels, any growth from `9/5` on** | `DoorCutsLightDeep.tree`, `doorCutsLight_deep` | PROVED (hypotheses: `DoorCutsLightDeep`, which contains growth `19/9` above links and `9/5` above rows and at least two cuts in each row; at most `5` levels) |
| (none) **instances with links of any weights** | `doorCutsLight_any_links` | PROVED (hypotheses: `M ≥ 1`, `0 < x j ≤ 9/19`, `DoorPairsPattern`) |
| (none) the older condition fails for such rows | `doorCutsLight_new` | PROVED (hypotheses: `o > 0`, `N ≥ 5 · 10^8`, `T ≤ N o`, `t' ≥ 0`, next cut exactly `9/5 o`; it is about `DoorCutsBarePays` only, not about the other constructors of `DoorCutsBareNest`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- **Item (3)**: a family that forces ratio `2` under every rule.
- **Long rows over parts that are neither light nor leave room**: more than `5 · 10^8` cuts (`3 · 10^8` if the next cut is below `19/10 o`), not in `DoorCutsManyOrder`, not in an older nest, parts with less than the room `120 o` for each cut in sum, and with prices above `o / 5` for each cut in sum.
  Rows over single links with `hi ≤ (1 - 10^-8) o` are not among them.  What remains are links with an upper end above `(1 - 10^-8) o`, and parts that are rows themselves: more than `5` levels where the growth exceeds `10^7` again and again, or parts that are known only through `old` or `many` with the room `0`.  Neither a proof nor a row of this sort that is not a part is given.
- Rows of one cut, but for a single link between two nodes, and for light rows that meet `DoorCutsLightPays` with `N = 1` (the next cut is then above `2 o`).
- The exact gain for `N = 2`, and for rows whose parts are not light.  In `doorCutsLight_exact` the two bounds differ by `7 s + 10^-10 N o`.
- Growth below `9/5` above a row, and between `2 (1 - 4 · 10^-11)` and `2 + 10^-8` above a single link in long rows, unless the row is light.  It is not shown that `9/5` is needed.
- Rows that pay by the numbers `|Q_i|` (`DoorCutsHeavyFits`) over parts that are parts only in `EstimatesDoorCutsBare` or here.
- Parts that satisfy `DoorInnerCosts` but not the stronger caps, as parts of rows that are not light.
- Cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constants `2 - 1/(1.5 · 10^11)`, `1/5`, `120`, `600`, `28`, `5 · 10^8`, `10^-8`, `9/5`, `19/10` and the `5` levels are not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsLight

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
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorThrees
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorTurns
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorForced
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorPacked
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorPackedTurns
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorEndPort
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorManyCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsBound
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsAny
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsMixed
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsMany
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsHeavy
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsBare

/-! ## Light parts, and rows whose cuts the robot can see in full -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {B : Finset V}

/-- **The price `h` of a part**: from each port to each port, also back to the same one, there is a plan through all nodes for at most `h`.  Nothing is said about a gain, so such a part need not be a part for `DoorInnerCosts`. -/
structure DoorCutsLightWay (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (h : ℝ) : Prop where
  memp : p ∈ S
  memq : q ∈ S
  nonneg : 0 ≤ h
  low : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → 0 ≤ lo s(x, y)
  go : ∀ B, S ⊆ B → ∀ a b, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort p q a) (doorInnerPort p q b) S fun _ => h

omit [DecidableEq V] in
theorem DoorCutsLightWay.port {S : Finset V} {p q : V} {h : ℝ} (P : DoorCutsLightWay G lo hi S p q h) (b : Bool) : doorInnerPort p q b ∈ S := by
  cases b
  exacts [P.memp, P.memq]

omit [DecidableEq V] in
theorem DoorCutsLightWay.flip {S : Finset V} {p q : V} {h : ℝ} (P : DoorCutsLightWay G lo hi S p q h) : DoorCutsLightWay G lo hi S q p h :=
  ⟨P.memq, P.memp, P.nonneg, P.low, fun B hB a b => by
    have := P.go B hB (!a) !b
    cases a <;> cases b <;> exact this⟩

omit [DecidableEq V] in
/-- A single node costs nothing. -/
theorem doorCutsLight_node (v : V) : DoorCutsLightWay G lo hi {v} v v 0 := by
  refine ⟨by simp, by simp, le_rfl, fun x hx y hy a => ?_, fun B hB a b => ?_⟩
  · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at a
    exact absurd a (G.loopless.irrefl v)
  · rw [doorInner_port_self, doorInner_port_self]
    exact growth_stay (hB (Finset.mem_singleton_self v)) (by simp) fun _ _ => le_rfl

/-- A single link costs twice its upper end. -/
theorem doorCutsLight_link {a b : V} (hab : G.Adj a b) (l0 : 0 ≤ lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) : DoorCutsLightWay G lo hi {a, b} a b (2 * hi s(a, b)) := by
  have one : ∀ {x y : V}, G.Adj x y → ∀ B, {x, y} ⊆ B → 0 ≤ hi s(x, y) → GrowthPlan G B (GrowthOk G B lo hi) x y {x, y} (fun _ => 2 * hi s(x, y)) ∧ GrowthPlan G B (GrowthOk G B lo hi) x x {x, y} fun _ => 2 * hi s(x, y) := fun {x y} hxy B hB h0 => by
    have hx : x ∈ B := hB (by simp)
    have hy : y ∈ B := hB (by simp)
    have l : BranchLink G B x y := ⟨hxy, hx, hy⟩
    have st : ∀ z ∈ B, GrowthPlan G B (GrowthOk G B lo hi) z z {z} fun _ => 0 := fun z hz => growth_stay hz (by simp) fun _ _ => le_rfl
    have cov : ∀ v ∈ ({x, y} : Finset V), v ∈ ({x} : Finset V) ∨ v ∈ ({y} : Finset V) := fun v hv => by simpa using hv
    constructor
    · refine (st x hx).seq (fun ν => growth_cross l fun ν' => (st y hy).mono (fun w hw => hw.1.1) subset_rfl fun w hw => ?_) cov
      have := (hw.1.1 x y l).2
      linarith
    · refine (st x hx).seq (fun ν => growth_cross l fun ν' => ((st y hy).mono (fun _ k => k.1.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₂ => growth_cross (U := ∅) l.symm fun ν₃ => growth_stay hx (by simp) fun w hw => ?_) fun v hv => Or.inl hv) cov
      have := (hw.1.1.1.1 x y l).2
      rw [Sym2.eq_swap (a := y)]
      linarith
  have h0 := l0.trans h
  refine ⟨by simp, by simp, by linarith, fun x hx y hy e => ?_, fun B hB c d => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [absurd e (G.loopless.irrefl _), l0, by rwa [Sym2.eq_swap], absurd e (G.loopless.irrefl _)]
  · obtain ⟨u1, u2⟩ := one hab B hB h0
    obtain ⟨u3, u4⟩ := one hab.symm B (by rwa [Finset.pair_comm]) (by rwa [Sym2.eq_swap])
    rw [Finset.pair_comm, Sym2.eq_swap] at u3 u4
    cases c <;> cases d
    exacts [u2, u1, u3, u4]

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {h : ℕ → ℝ} {m : ℕ → (Sym2 V → ℝ) → ℝ}

/-- **A row over parts with prices.**  `m i w` is the least weight of a link of cut `i`: whoever knows the weights of all links of the cut knows a link of this weight (`pick`). -/
structure DoorCutsLightRun (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (h : ℕ → ℝ) (m : ℕ → (Sym2 V → ℝ) → ℝ) : Prop where
  way : ∀ i ≤ N, DoorCutsLightWay G lo hi (S i) (p i) (q i) (h i)
  pick : ∀ i < N, ∀ ν : Sym2 V → ℝ, ∃ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) ∧
    ∀ w : Sym2 V → ℝ, (∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) → w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) = ν s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b)) →
      w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) = m i w

omit [DecidableEq V] in
theorem DoorCutsLightRun.rev (R : DoorCutsLightRun G lo hi N S p q h m) : DoorCutsLightRun G lo hi N (fun j => S (N - j)) (fun j => p (N - j)) (fun j => q (N - j)) (fun j => h (N - j)) fun j => m (N - 1 - j) := by
  refine ⟨fun i _ => R.way (N - i) (Nat.sub_le _ _), fun i hi' ν => ?_⟩
  obtain ⟨a, b, ad, e⟩ := R.pick (N - 1 - i) (by omega) ν
  simp only [show N - i = N - 1 - i + 1 by omega, show N - (i + 1) = N - 1 - i by omega]
  refine ⟨b, a, ad.symm, fun w hw => ?_⟩
  rw [Sym2.eq_swap]
  exact e w fun a b hab => by rw [Sym2.eq_swap]; exact hw b a hab.symm

/-- **The robot looks at both ports of a part before it goes on**: it walks from the port `x` through the part to the other port, and then knows all links at both. -/
theorem DoorCutsLightRun.see (R : DoorCutsLightRun G lo hi N S p q h m) (hB : growthNodes N S ⊆ B) {i : ℕ} (hi' : i ≤ N) (x : Bool) {c : V} {U U' : Finset V} {C : (Sym2 V → ℝ) → ℝ}
    (H : ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ (a : Bool) (e : Sym2 V), doorInnerPort (p i) (q i) a ∈ e → w e = ν e) (doorInnerPort (p i) (q i) !x) c U' fun w => C w - h i) (hU : ∀ v ∈ U, v ∈ S i ∨ v ∈ U') :
    GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) c U C := by
  classical
  have sub := (growth_sub hi' S).trans hB
  refine growth_look (sub ((R.way i hi').port x)) fun ν₁ => (((R.way i hi').go B sub x !x).mono (fun _ k => k.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₂ => (H fun e => if doorInnerPort (p i) (q i) x ∈ e then ν₁ e else ν₂ e).mono (fun w hw => ⟨hw.1.1, fun a e he => ?_⟩) subset_rfl fun _ _ => le_rfl) hU
  split_ifs with c
  · exact hw.1.2 e c
  · refine hw.2 e ?_
    cases a <;> cases x <;> first | exact he | exact absurd he c

/-- **The walk to the last part**: the least link of each cut, and twice the price of each part. -/
theorem DoorCutsLightRun.onward (R : DoorCutsLightRun G lo hi N S p q h m) (hB : growthNodes N S ⊆ B) : ∀ d i, i + d = N → ∀ x y, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) (doorInnerPort (p N) (q N) y) ((Finset.Icc i N).biUnion S)
    fun w => ∑ j ∈ Finset.Ico i N, (m j w + 2 * h j) + h N := by
  intro d
  induction d with
  | zero =>
    rintro i rfl x y
    refine ((R.way i le_rfl).go B ((growth_sub le_rfl S).trans hB) x y).mono (fun _ k => k) (by simp) fun w _ => by simp
  | succ d ih =>
    intro i hi' x y
    have iN : i < N := by omega
    refine R.see hB iN.le x (U' := (Finset.Icc (i + 1) N).biUnion S) (fun ν => ?_) fun v hv => growth_cover iN S hv
    obtain ⟨a, b, ad, e⟩ := R.pick i iN ν
    have s0 := (growth_sub iN.le S).trans hB
    have s1 := (growth_sub (show i + 1 ≤ N from iN) S).trans hB
    refine (((R.way i iN.le).go B s0 (!x) a).mono (fun _ k => k.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₁ => growth_cross ⟨ad, s0 ((R.way i iN.le).port a), s1 ((R.way (i + 1) iN).port b)⟩ fun ν₂ =>
      (ih (i + 1) (by omega) b y).mono (fun _ k => k.1.1.1) subset_rfl fun w hw => ?_) fun v hv => Or.inr hv
    have := e w fun a b _ => hw.1.1.2 a _ (Sym2.mem_mk_left _ _)
    rw [Finset.sum_eq_sum_Ico_succ_bot iN, this]
    linarith

/-- **The round trip**: twice the least link of each cut, and three times the price of each part. -/
theorem DoorCutsLightRun.turn (R : DoorCutsLightRun G lo hi N S p q h m) (hB : growthNodes N S ⊆ B) : ∀ d i, i + d = N → ∀ x y, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) (doorInnerPort (p i) (q i) y) ((Finset.Icc i N).biUnion S)
    fun w => ∑ j ∈ Finset.Ico i N, (2 * m j w + 3 * h j) + h N := by
  intro d
  induction d with
  | zero =>
    rintro i rfl x y
    refine ((R.way i le_rfl).go B ((growth_sub le_rfl S).trans hB) x y).mono (fun _ k => k) (by simp) fun w _ => by simp
  | succ d ih =>
    intro i hi' x y
    have iN : i < N := by omega
    refine R.see hB iN.le x (U' := (Finset.Icc (i + 1) N).biUnion S) (fun ν => ?_) fun v hv => growth_cover iN S hv
    obtain ⟨a, b, ad, e⟩ := R.pick i iN ν
    have s0 := (growth_sub iN.le S).trans hB
    have s1 := (growth_sub (show i + 1 ≤ N from iN) S).trans hB
    have l : BranchLink G B _ _ := ⟨ad, s0 ((R.way i iN.le).port a), s1 ((R.way (i + 1) iN).port b)⟩
    refine (((R.way i iN.le).go B s0 (!x) a).mono (fun _ k => k.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₁ => growth_cross l fun ν₂ =>
      ((ih (i + 1) (by omega) b b).mono (fun _ k => k.1.1.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₃ => growth_cross l.symm fun ν₄ => ((R.way i iN.le).go B s0 a y).mono (U₁ := ∅) (fun _ k => k.1.1.1.1.1) (Finset.empty_subset _) fun w hw => ?_) fun v hv => Or.inl hv) fun v hv => Or.inr hv
    have := e w fun a b _ => hw.1.1.1.1.2 a _ (Sym2.mem_mk_left _ _)
    rw [Finset.sum_eq_sum_Ico_succ_bot iN, Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) b), this]
    linarith

/-- The plans from the first part. -/
theorem DoorCutsLightRun.half (R : DoorCutsLightRun G lo hi N S p q h m) (hB : growthNodes N S ⊆ B) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (fun w => ∑ j ∈ Finset.range N, m j w + 2 * ∑ j ∈ Finset.range (N + 1), h j) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 2 * ∑ j ∈ Finset.range N, m j w + 3 * ∑ j ∈ Finset.range (N + 1), h j := by
  have sub : growthNodes N S ⊆ (Finset.Icc 0 N).biUnion S := fun v hv => by
    obtain ⟨i, hi', hv⟩ := closed_nodes.1 hv
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_Icc.2 ⟨Nat.zero_le _, hi'⟩, hv⟩
  have hN := (R.way N le_rfl).nonneg
  refine ⟨(R.onward hB N 0 (Nat.zero_add _) false false).mono (fun _ k => k) sub fun w _ => ?_, (R.turn hB N 0 (Nat.zero_add _) false false).mono (fun _ k => k) sub fun w _ => ?_⟩
  all_goals
    rw [← Finset.range_eq_Ico, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_succ (fun j => h j)]
  · linarith
  · rw [← Finset.mul_sum]; linarith

/-- **The plans of a row**, from both ends. -/
theorem DoorCutsLightRun.plans (R : DoorCutsLightRun G lo hi N S p q h m) (hB : growthNodes N S ⊆ B) :
    (GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (fun w => ∑ j ∈ Finset.range N, m j w + 2 * ∑ j ∈ Finset.range (N + 1), h j) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 2 * ∑ j ∈ Finset.range N, m j w + 3 * ∑ j ∈ Finset.range (N + 1), h j) ∧
    GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) (fun w => ∑ j ∈ Finset.range N, m j w + 2 * ∑ j ∈ Finset.range (N + 1), h j) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) fun w => 2 * ∑ j ∈ Finset.range N, m j w + 3 * ∑ j ∈ Finset.range (N + 1), h j := by
  have nodes : growthNodes N (fun j => S (N - j)) = growthNodes N S := by
    ext v
    rw [closed_nodes, closed_nodes]
    constructor
    · rintro ⟨i, _, hv⟩; exact ⟨N - i, Nat.sub_le _ _, hv⟩
    · rintro ⟨i, hi', hv⟩; exact ⟨N - i, Nat.sub_le _ _, by rwa [Nat.sub_sub_self hi']⟩
  have := R.rev.half (B := B) (by rwa [nodes])
  rw [nodes] at this
  simp only [Nat.sub_zero, Nat.sub_self, growth_sum_rev N h, fun w => Finset.sum_range_reflect (fun j => m j w) N] at this
  exact ⟨R.half hB, this⟩

end Plans

/-! ## The least link of a cut -/

section Least

variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {i : ℕ} {w : Sym2 V → ℝ}

open Classical in
/-- **The least weight of a link of cut `i`**, among the links that are there. -/
noncomputable def doorCutsLightLeast (G : SimpleGraph V) (p q : ℕ → V) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  if c : (Finset.univ.filter fun c : Bool × Bool => G.Adj (doorInnerPort (p i) (q i) c.1) (doorInnerPort (p (i + 1)) (q (i + 1)) c.2)).Nonempty then
    Finset.inf' _ c fun c => w s(doorInnerPort (p i) (q i) c.1, doorInnerPort (p (i + 1)) (q (i + 1)) c.2) else 0

theorem doorCutsLight_least_le {a b : Bool} (h : G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b)) :
    doorCutsLightLeast G p q i w ≤ w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) := by
  classical
  have m : (a, b) ∈ Finset.univ.filter fun c : Bool × Bool => G.Adj (doorInnerPort (p i) (q i) c.1) (doorInnerPort (p (i + 1)) (q (i + 1)) c.2) := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  unfold doorCutsLightLeast
  rw [dite_eq_left ⟨_, m⟩]
  exact Finset.inf'_le (fun c : Bool × Bool => w s(doorInnerPort (p i) (q i) c.1, doorInnerPort (p (i + 1)) (q (i + 1)) c.2)) m

/-- Some link has this weight, and it is known from the weights of the links of the cut. -/
theorem doorCutsLight_least_pick (some : ∃ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b)) (ν : Sym2 V → ℝ) :
    ∃ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) ∧
      ∀ w : Sym2 V → ℝ, (∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) → w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) = ν s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b)) →
        w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) = doorCutsLightLeast G p q i w := by
  classical
  obtain ⟨a₀, b₀, h₀⟩ := some
  have ne : (Finset.univ.filter fun c : Bool × Bool => G.Adj (doorInnerPort (p i) (q i) c.1) (doorInnerPort (p (i + 1)) (q (i + 1)) c.2)).Nonempty := ⟨(a₀, b₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨⟨a, b⟩, hc, least⟩ := Finset.exists_min_image _ (fun c : Bool × Bool => ν s(doorInnerPort (p i) (q i) c.1, doorInnerPort (p (i + 1)) (q (i + 1)) c.2)) ne
  have ad := (Finset.mem_filter.1 hc).2
  refine ⟨a, b, ad, fun w hw => le_antisymm ?_ (doorCutsLight_least_le ad)⟩
  unfold doorCutsLightLeast
  rw [dite_eq_left ne]
  refine Finset.le_inf' _ _ fun c hc' => ?_
  rw [hw a b ad, hw c.1 c.2 (Finset.mem_filter.1 hc').2]
  exact least c hc'

/-- Every cut has a link. -/
theorem doorCutsLight_some {k : MissKind} (c : MissCut G p q i k) : ∃ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) := by
  have go : ∀ {x x' y y'}, GrowthPair p q i x x' → GrowthPair p q (i + 1) y y' → G.Adj x y → ∃ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) := fun h1 h2 h => by
    obtain ⟨a, rfl, -⟩ := doorInner_pair_port h1
    obtain ⟨b, rfl, -⟩ := doorInner_pair_port h2
    exact ⟨a, b, h⟩
  have own : ∀ i, GrowthPair p q i (p i) (q i) := fun i => Or.inl ⟨rfl, rfl⟩
  cases k with
  | full => exact go (own i) (own (i + 1)) (c _ _ (Or.inl rfl) (Or.inl rfl))
  | pair => obtain ⟨a, a', b, b', h1, h2, h, -⟩ := c; exact go h1 h2 h
  | into => obtain ⟨b, b', h2, h⟩ := c; exact go (own i) h2 (h _ (Or.inl rfl)).1
  | out => obtain ⟨b, b', h1, h⟩ := c; exact go h1 (own (i + 1)) (h _ (Or.inl rfl)).1
  | one => obtain ⟨a, a', b, b', h1, h2, h, -⟩ := c; exact go h1 h2 h
  | three => obtain ⟨a, a', b, b', h1, h2, h, -⟩ := c; exact go h1 h2 h

end Least

/-! ## A row over light parts is a part -/

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H h : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {w : Sym2 V → ℝ} {μ : Sym2 V → ℕ}

omit [DecidableEq V] in
/-- The row as one of `DoorCutsLightRun`. -/
theorem doorCutsLight_run (E : MissFrame G lo N S p q H (fun _ => o) k H') (P : ∀ i ≤ N, DoorCutsLightWay G lo hi (S i) (p i) (q i) (h i)) : DoorCutsLightRun G lo hi N S p q h (doorCutsLightLeast G p q) :=
  ⟨P, fun i hi' => doorCutsLight_least_pick (doorCutsLight_some (E.cut i hi'))⟩

/-- The least link of a cut weighs between `o` and `2 (1 + 10^-10) o`. -/
theorem doorCutsLight_least_range (E : MissFrame G lo N S p q H (fun _ => o) k H') (up : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, DoorCutsLightWay G lo hi (S i) (p i) (q i) (h i)) (hw : GrowthOk G (growthNodes N S) lo hi w) {i : ℕ} (hi' : i < N) : o ≤ doorCutsLightLeast G p q i w ∧ doorCutsLightLeast G p q i w ≤ 2 * fullCutsBand * o := by
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  obtain ⟨a, b, ad, e⟩ := doorCutsLight_least_pick (doorCutsLight_some (E.cut i hi')) w
  rw [← e w fun _ _ _ => rfl]
  obtain ⟨x1, x2⟩ := hw _ _ ⟨ad, growth_sub hi'.le S ((P i hi'.le).port a), growth_sub hi' S ((P (i + 1) hi').port b)⟩
  exact ⟨(E.low i hi' _ _ (po i a) (po _ b) ad).trans x1, x2.trans (up i hi' _ _ (po i a) (po _ b) ad)⟩

/-- The passages of a cut weigh at least its least link each. -/
theorem doorCutsLight_over (D : ClosedRun G lo N S p q H (fun _ => o) k H' μ) {i : ℕ} (hi' : i < N) : (closedBetween μ (S i) (S (i + 1)) : ℝ) * doorCutsLightLeast G p q i w ≤ closedOver S μ w i := by
  unfold closedBetween closedOver
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases c : μ s(x, y) = 0
  · simp [c]
  · obtain ⟨-, ad, h1, h2⟩ := D.link (Nat.lt_succ_self i) hi' hx hy c
    obtain ⟨a, rfl⟩ := doorInner_port_of h1
    obtain ⟨b, rfl⟩ := doorInner_port_of h2
    exact mul_le_mul_of_nonneg_left (doorCutsLight_least_le ad) (Nat.cast_nonneg _)

open Classical in
/-- **What offline pays**, whatever it does inside the parts: on a walk the least link of each cut; on a closed tour twice that, but for one cut that it may leave out. -/
theorem doorCutsLight_offline (E : MissFrame G lo N S p q H (fun _ => o) k H') (up : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, DoorCutsLightWay G lo hi (S i) (p i) (q i) (h i)) (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) :
    (Odd (closedDeg (growthNodes N S) μ (p 0)) → ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ closedCost (growthNodes N S) μ w) ∧
      (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z, z ≤ 61 / 10 * o ∧ (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z = 0) ∧
        3 * (N * o) + ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ 2 * closedCost (growthNodes N S) μ w + z ∧ 2 * (N * o) + 2 * ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ 2 * closedCost (growthNodes N S) μ w + z) := by
  have o0 : 0 < o := E.pos 0 E.some
  have D : ClosedRun G lo N S p q H (fun _ => o) k H' μ := ⟨E, fun i hi' => ⟨(P i hi').memp, (P i hi').memq⟩, U⟩
  have inside : 0 ≤ ∑ a ∈ Finset.range (N + 1), closedCost (S a) μ w := Finset.sum_nonneg fun a ha => by
    have ha : a ≤ N := by have := Finset.mem_range.1 ha; omega
    have sub := growth_sub ha S
    exact doorCutsBound_cost_nonneg (D.part ha) fun x hx y hy e => ((P a ha).low x hx y hy e).trans (hw x y ⟨e, sub hx, sub hy⟩).1
  rw [D.weight w]
  constructor
  · intro odd
    have : ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ ∑ a ∈ Finset.range N, closedOver S μ w a := Finset.sum_le_sum fun i hi' => by
      have hi' := Finset.mem_range.1 hi'
      have pos : 1 ≤ closedBetween μ (S i) (S (i + 1)) := (Nat.not_even_iff_odd.1 fun e => Nat.not_even_iff_odd.2 odd ((D.parity hi').1 e)).pos
      have c : (1 : ℝ) ≤ closedBetween μ (S i) (S (i + 1)) := by exact_mod_cast pos
      have := mul_le_mul_of_nonneg_right c (o0.le.trans (doorCutsLight_least_range E up P hw hi').1)
      linarith [doorCutsLight_over (w := w) D hi']
    linarith
  · intro even
    obtain ⟨a1, a2⟩ := doorInner_apart D o0
    have b0 : 0 ≤ ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    have z0 : 0 ≤ ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    have cut : ∀ i ∈ Finset.range N, 3 * o + doorCutsLightLeast G p q i w ≤ 2 * closedOver S μ w i + (if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) ∧
        2 * o + 2 * doorCutsLightLeast G p q i w ≤ 2 * closedOver S μ w i + if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := fun i hi' => by
      have hi' := Finset.mem_range.1 hi'
      obtain ⟨r1, r2⟩ := doorCutsLight_least_range E up P hw hi'
      have ov := doorCutsLight_over (w := w) D hi'
      by_cases c : closedBetween μ (S i) (S (i + 1)) = 0
      · rw [ite_eq_left c]
        rw [c, Nat.cast_zero, zero_mul] at ov
        unfold fullCutsBand at r2
        constructor <;> linarith
      · rw [ite_eq_right c]
        have e := (D.parity hi').2 even
        have two : (2 : ℝ) ≤ closedBetween μ (S i) (S (i + 1)) := by exact_mod_cast (show 2 ≤ closedBetween μ (S i) (S (i + 1)) by obtain ⟨r, hr⟩ := e; omega)
        have := mul_le_mul_of_nonneg_right two (o0.le.trans r1)
        constructor <;> linarith
    have s1 := Finset.sum_le_sum fun i hi' => (cut i hi').1
    have s2 := Finset.sum_le_sum fun i hi' => (cut i hi').2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
    exact ⟨∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0, by linarith, fun J => by linarith [a1 J], by linarith, by linarith⟩

/-- **A row over light parts is a part**, for any number `N` of cuts of any kinds, whatever the parts are.  `s` is the sum of the prices of the parts, `g` the gain.
With `s` close to `0` the gain is `N o` for `N ≥ 3`, as if the parts were single nodes. -/
theorem doorCutsLight_row {g t' : ℝ} (E : MissFrame G lo N S p q H (fun _ => o) k H') (up : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, DoorCutsLightWay G lo hi (S i) (p i) (q i) (h i)) (g0 : 0 ≤ g) (t0 : 0 ≤ t') (once : g + 3 * ∑ i ∈ Finset.range (N + 1), h i ≤ N * o) (apart : g + 3 * ∑ i ∈ Finset.range (N + 1), h i ≤ 2 * (N * o) - 61 / 10 * o + 2 * H')
    (pays : t' + g + 6 * ∑ i ∈ Finset.range (N + 1), h i + 5 * (N * o) ≤ 100000000000 * g) :
    ∃ Q F R, DoorCutsBareCosts G lo hi (growthNodes N S) (p 0) (p N) H' t' g Q F R := by
  have o0 : 0 < o := E.pos 0 E.some
  have H0 : 0 ≤ H' := by have := E.cap 0 E.some; linarith
  have R := doorCutsLight_run E P
  have s0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), h i := Finset.sum_nonneg fun i hi' => (P i (by have := Finset.mem_range.1 hi'; omega)).nonneg
  have No : 0 ≤ (N : ℝ) * o := by positivity
  have most : ∀ w, GrowthOk G (growthNodes N S) lo hi w → N * o ≤ ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ∧ 2 * ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ 5 * (N * o) := fun w hw => by
    have a := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (doorCutsLight_least_range E up P hw (Finset.mem_range.1 hi')).1
    have b := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (doorCutsLight_least_range E up P hw (Finset.mem_range.1 hi')).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a b
    unfold fullCutsBand at b
    exact ⟨a, by linarith⟩
  have aQ : |g + 3 * ∑ i ∈ Finset.range (N + 1), h i| = g + 3 * ∑ i ∈ Finset.range (N + 1), h i := abs_of_nonneg (by linarith)
  refine ⟨g + 3 * ∑ i ∈ Finset.range (N + 1), h i, fun w => ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w + 2 * ∑ i ∈ Finset.range (N + 1), h i, fun w => 2 * ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w + 3 * ∑ i ∈ Finset.range (N + 1), h i,
    ⟨⟨growth_sub (Nat.zero_le _) S (P 0 (Nat.zero_le _)).memp, growth_sub le_rfl S (P N le_rfl).memp, g0, fun B hB => (R.plans hB).1.1, fun B hB => (R.plans hB).2.1, fun B hB => (R.plans hB).1.2, fun B hB => (R.plans hB).2.2,
      fun w hw μ U e => ?_, fun w hw μ U e J => ?_, fun w hw μ U e => ?_, fun w hw => ?_, fun w hw => ?_⟩, ?_, fun w hw => ?_, fun w hw => ?_⟩⟩
  · have a := (doorCutsLight_offline E up P hw U).1 e
    have := most w hw
    constructor <;> linarith
  · obtain ⟨z, -, z0, a, b⟩ := (doorCutsLight_offline E up P hw U).2 e
    rw [z0 J] at a b
    constructor <;> linarith
  · obtain ⟨z, z1, -, a, b⟩ := (doorCutsLight_offline E up P hw U).2 e
    constructor <;> linarith
  · have := most w hw; linarith
  · have := most w hw; linarith
  · rw [aQ]; linarith
  · have := most w hw; rw [aQ]; linarith
  · have := most w hw; rw [aQ]; linarith

/-- **No gain is greater**: the robot's walk is a walk offline too, so in any numbers for `DoorInnerCosts` the gain of the row is at most the sum of the least links, and four times the prices of the parts. -/
theorem doorCutsLight_gain_le {g Q : ℝ} {F R : (Sym2 V → ℝ) → ℝ} (E : MissFrame G lo N S p q H (fun _ => o) k H') (up : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, DoorCutsLightWay G lo hi (S i) (p i) (q i) (h i)) (X : DoorInnerCosts G lo hi (growthNodes N S) (p 0) (p N) H' g Q F R) (hw : GrowthOk G (growthNodes N S) lo hi w) :
    g ≤ ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w + 4 * ∑ i ∈ Finset.range (N + 1), h i := by
  have N0 := E.some
  have ne : p 0 ≠ p N := fun e => Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (P 0 (Nat.zero_le _)).memp (e ▸ (P N le_rfl).memp)
  obtain ⟨W, -, t⟩ := ((doorCutsLight_run E P).plans subset_rfl).1.1
  obtain ⟨c1, -, c3, c4⟩ := closed_tour (w := w) ((t w).1.tour (t w).2.1)
  have a := (X.odd w hw _ c1 (c4 ne)).1
  have a' := (t w).2.2 hw
  obtain ⟨W', -, t'⟩ := X.thru _ subset_rfl
  obtain ⟨d1, -, d3, d4⟩ := closed_tour (w := w) ((t' w).1.tour (t' w).2.1)
  have b := (doorCutsLight_offline E up P hw d1).1 (d4 ne)
  have b' := (t' w).2.2 hw
  linarith

end Row

/-! ## Rows with names for the cuts, and links of any weight -/

/-- **What a row over light parts needs to be a part with the room `t'`**: `N` cuts from `o` on, the next cut `H'`, and the sum `s` of the prices of its parts.  `g` is its gain. -/
def DoorCutsLightPays (N : ℕ) (o H' s t' : ℝ) : Prop :=
  ∃ g : ℝ, 0 ≤ g ∧ g + 3 * s ≤ N * o ∧ g + 3 * s ≤ 2 * (N * o) - 61 / 10 * o + 2 * H' ∧ t' + g + 6 * s + 5 * (N * o) ≤ 100000000000 * g

section Pays

variable {N : ℕ} {o H' s t' T : ℝ}

/-- **Prices up to `o / 5` for each cut are light enough**, for `N ≥ 2` and growth `9/5`; the row leaves the room `10^10 o` for each cut. -/
theorem doorCutsLight_pays (o0 : 0 < o) (N2 : 2 ≤ N) (grow : 9 / 5 * o ≤ H') (light : s ≤ 1 / 5 * (N * o)) (h : t' ≤ 10000000000 * (N * o)) : DoorCutsLightPays N o H' s t' := by
  have two : 2 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N2) o0.le
  exact ⟨3 / 20 * (N * o), by linarith, by linarith, by linarith, by linarith⟩

/-- **What is left**: a row of `N ≥ 2` cuts at growth `19/10` that neither its light parts nor the room of its parts pay has more than `5 · 10^8` cuts, its parts leave less than the room `120 o` for each cut, and they cost more than `o / 5` for each cut. -/
theorem doorCutsLight_rest (o0 : 0 < o) (N2 : 2 ≤ N) (T0 : 0 ≤ T) (grow : 19 / 10 * o ≤ H') (h : ¬ DoorCutsBarePays N o H' T 0) (h' : ¬ DoorCutsLightPays N o H' s 0) : 5 * 10 ^ 8 < N ∧ T < 120 * (N * o) ∧ 1 / 5 * (N * o) < s := by
  obtain ⟨a, b⟩ := doorCutsBare_rest o0 T0 grow h
  exact ⟨a, b, not_le.1 fun c => h' (doorCutsLight_pays o0 N2 (by linarith) c (by positivity))⟩

/-- **The step from the parts to the row**: if the parts have the prices `s` and leave `K` times that as room, and `K ≥ 600 + 28 K'`, the row is a part, and it leaves `K'` times its own price `3 s + 5 N o` as room.  Nothing is asked about the growth but `9/5`, and nothing about the number of cuts but `N ≥ 2`. -/
theorem doorCutsLight_step {K K' : ℝ} (o0 : 0 < o) (N2 : 2 ≤ N) (grow : 9 / 5 * o ≤ H') (s0 : 0 ≤ s) (k0 : 0 ≤ K') (k1 : K' ≤ 1000000000) (k2 : 600 + 28 * K' ≤ K) (hT : K * s ≤ T) :
    ∃ t', 0 ≤ t' ∧ K' * (3 * s + 5 * (N * o)) ≤ t' ∧ (DoorCutsLightPays N o H' s t' ∨ DoorCutsBarePays N o H' T t') := by
  have No : 0 ≤ (N : ℝ) * o := by positivity
  have p0 : 0 ≤ 3 * s + 5 * (N * o) := by linarith
  refine ⟨K' * (3 * s + 5 * (N * o)), mul_nonneg k0 p0, le_rfl, ?_⟩
  by_cases c : s ≤ 1 / 5 * (N * o)
  · refine Or.inl (doorCutsLight_pays o0 N2 grow c ?_)
    have := mul_le_mul_of_nonneg_right k1 p0
    linarith
  · refine Or.inr (doorCutsBare_pays_long o0 grow ?_)
    have a : K' * (3 * s + 5 * (N * o)) ≤ K' * (28 * s) := mul_le_mul_of_nonneg_left (by linarith) k0
    have b := mul_le_mul_of_nonneg_right k2 s0
    linarith

end Pays

section Names

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H h : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **A layout of a row over light parts is a part**, for cuts of any kinds in any order.  The parts need prices only. -/
theorem doorCutsLight_layout {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (P : ∀ i ≤ N, DoorCutsLightWay G lo hi (S i) (p i) (q i) (h i)) {t' : ℝ} (t0 : 0 ≤ t')
    (pays : DoorCutsLightPays N o H' (∑ i ∈ Finset.range (N + 1), h i) t') : DoorCutsBareGood G lo hi (growthNodes N S) (p 0) (p N) H' t' := by
  obtain ⟨g, g0, c1, c2, c3⟩ := pays
  obtain ⟨Q, F, R, Y⟩ := doorCutsLight_row X.frame X.high P g0 t0 c1 c2 c3
  have N0 := X.frame.some
  exact ⟨g, Q, F, R, Y, fun e => absurd e fun e => Finset.disjoint_left.1 (X.frame.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (P 0 (Nat.zero_le _)).memp (e ▸ (P N le_rfl).memp)⟩

/-- **The price of a row**: three times the prices of its parts, and `5 o` for each cut. -/
theorem doorCutsLight_price {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (P : ∀ i ≤ N, DoorCutsLightWay G lo hi (S i) (p i) (q i) (h i)) :
    DoorCutsLightWay G lo hi (growthNodes N S) (p 0) (p N) (3 * ∑ i ∈ Finset.range (N + 1), h i + 5 * (N * o)) := by
  have E := X.frame
  have o0 : 0 < o := E.pos 0 E.some
  have R := doorCutsLight_run E P
  have s0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), h i := Finset.sum_nonneg fun i hi' => (P i (by have := Finset.mem_range.1 hi'; omega)).nonneg
  have most : ∀ w, GrowthOk G (growthNodes N S) lo hi w → 0 ≤ ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ∧ 2 * ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ 5 * (N * o) := fun w hw => by
    have b := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (doorCutsLight_least_range E X.high P hw (Finset.mem_range.1 hi')).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b
    have : 0 ≤ (N : ℝ) * o := by positivity
    unfold fullCutsBand at b
    exact ⟨Finset.sum_nonneg fun i hi' => o0.le.trans (doorCutsLight_least_range E X.high P hw (Finset.mem_range.1 hi')).1, by linarith⟩
  refine ⟨growth_sub (Nat.zero_le _) S (P 0 (Nat.zero_le _)).memp, growth_sub le_rfl S (P N le_rfl).memp, by positivity, fun x hx y hy e => ?_, fun B hB a b => ?_⟩
  · obtain ⟨i, i1, hx⟩ := closed_nodes.1 hx
    obtain ⟨j, j1, hy⟩ := closed_nodes.1 hy
    rcases lt_trichotomy i j with c | rfl | c
    · obtain ⟨rfl, u, v⟩ := E.only i j c j1 x hx y hy e
      exact o0.le.trans (E.low i (by omega) x y u v e)
    · exact (P i i1).low x hx y hy e
    · obtain ⟨rfl, u, v⟩ := E.only j i c i1 y hy x hx e.symm
      rw [Sym2.eq_swap]
      exact o0.le.trans (E.low j (by omega) y x u v e.symm)
  · obtain ⟨⟨u1, u2⟩, u3, u4⟩ := R.plans hB
    have sub : ∀ {w}, GrowthOk G B lo hi w → GrowthOk G (growthNodes N S) lo hi w := fun hw x y l => hw x y ⟨l.1, hB l.2.1, hB l.2.2⟩
    cases a <;> cases b
    · exact u2.mono (fun _ k => k) subset_rfl fun w hw => by linarith [(most w (sub hw)).2]
    · exact u1.mono (fun _ k => k) subset_rfl fun w hw => by linarith [most w (sub hw)]
    · exact u3.mono (fun _ k => k) subset_rfl fun w hw => by linarith [most w (sub hw)]
    · exact u4.mono (fun _ k => k) subset_rfl fun w hw => by linarith [(most w (sub hw)).2]

/-- **Items (1) and (2): a row between single links of any weight is a part**, for every number `N ≥ 2` of cuts of any kinds in any order.  Each link has a lower end above `0`, and an upper end up to `(1 - 10^-8) o`; the weights may differ from link to link without bound.
At growth `19/9` the upper ends are at most `18/19 o`.  The row leaves the room `2.5 · 10^9 o`.  This is `doorCutsBare_links` without its condition `o ≤ 3 · 10^8 lo`. -/
theorem doorCutsLight_links {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q (fun _ => o) o k H') (long : 2 ≤ N) (s0 : S 0 = {p 0}) (sN : S N = {p N})
    (link : ∀ i, 0 < i → i < N → S i = {p i, q i} ∧ G.Adj (p i) (q i) ∧ 0 < lo s(p i, q i) ∧ lo s(p i, q i) ≤ hi s(p i, q i) ∧ hi s(p i, q i) ≤ 2 * fullCutsBand * lo s(p i, q i) ∧ hi s(p i, q i) ≤ (1 - 1 / 100000000) * o) :
    DoorCutsBareGood G lo hi (growthNodes N S) (p 0) (p N) H' (2500000000 * o) := by
  have E := X.frame
  have o0 : 0 < o := E.pos 0 E.some
  have grow : 9 / 5 * o ≤ H' := E.cap 0 E.some
  have two : 2 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast long) o0.le
  let h : ℕ → ℝ := fun i => if 0 < i ∧ i < N then 2 * hi s(p i, q i) else 0
  have ends : ∀ i ≤ N, ¬ (0 < i ∧ i < N) → S i = {p i} ∧ q i = p i := fun i hi' c => by
    have : i = 0 ∨ i = N := by omega
    rcases this with rfl | rfl
    exacts [⟨s0, E.first.symm⟩, ⟨sN, E.last.symm⟩]
  by_cases c : ∑ i ∈ Finset.range (N + 1), h i ≤ 1 / 5 * (N * o)
  · refine doorCutsLight_layout X (h := h) (fun i hi' => ?_) (by positivity) (doorCutsLight_pays o0 long grow c (by linarith))
    by_cases d : 0 < i ∧ i < N
    · obtain ⟨e, a, l0, h1, -⟩ := link i d.1 d.2
      simp only [h, ite_eq_left d]
      rw [e]
      exact doorCutsLight_link a l0.le h1
    · obtain ⟨e, e'⟩ := ends i hi' d
      simp only [h, ite_eq_right d]
      rw [e, e']
      exact doorCutsLight_node _
  · refine doorCutsBare_layout X long (t := fun i => 995 * h i) (fun i hi' => ?_) (by positivity) ?_
    · by_cases d : 0 < i ∧ i < N
      · obtain ⟨e, a, l0, h1, h2, h3⟩ := link i d.1 d.2
        simp only [h, ite_eq_left d]
        rw [e]
        have h2' := h2
        unfold fullCutsBand at h2'
        exact doorCutsBare_link a l0 h1 h2 (by linarith) (by linarith) (by linarith)
      · obtain ⟨e, e'⟩ := ends i hi' d
        simp only [h, ite_eq_right d, mul_zero]
        rw [e, e']
        exact doorCutsBare_of_any (doorCutsAny_node _ o0.le)
    · rw [← Finset.mul_sum]
      by_cases few : N ≤ 3 * 10 ^ 8
      · exact doorCutsBare_pays_short o0 few grow (by linarith)
      · have big : (300000000 : ℝ) * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 300000000 ≤ N)) o0.le
        exact doorCutsBare_pays_long o0 grow (by linarith)

/-- **The exact gain of a row of `N ≥ 3` cuts over light parts**, up to the prices `s` of the parts and the width `10^-10` of the band: the gain `N o - 3 s` is possible, and no gain above `(1 + 10^-10) N o + 4 s` is.
So with links of weight close to `0` the row gains `N o`, just as a row between single nodes. -/
theorem doorCutsLight_exact (E : MissFrame G lo N S p q H (fun _ => o) k H') (up : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, DoorCutsLightWay G lo hi (S i) (p i) (q i) (h i)) (long : 3 ≤ N) (light : ∑ i ∈ Finset.range (N + 1), h i ≤ 1 / 5 * (N * o)) (fit : ∀ x y, G.Adj x y → lo s(x, y) ≤ hi s(x, y))
    (least : ∀ i < N, ∃ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) ∧ lo s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) ≤ fullCutsBand * o) :
    (∃ Q F R, DoorCutsBareCosts G lo hi (growthNodes N S) (p 0) (p N) H' 0 (N * o - 3 * ∑ i ∈ Finset.range (N + 1), h i) Q F R) ∧
      ∀ g Q F R, DoorInnerCosts G lo hi (growthNodes N S) (p 0) (p N) H' g Q F R → g ≤ fullCutsBand * (N * o) + 4 * ∑ i ∈ Finset.range (N + 1), h i := by
  have o0 : 0 < o := E.pos 0 E.some
  have grow : 9 / 5 * o ≤ H' := E.cap 0 E.some
  have three : 3 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast long) o0.le
  refine ⟨doorCutsLight_row E up P (by linarith) le_rfl (by linarith) (by linarith) (by linarith), fun g Q F R X => ?_⟩
  refine (doorCutsLight_gain_le (w := lo) E up P X fun x y l => ⟨le_rfl, fit x y l.1⟩).trans (add_le_add ?_ le_rfl)
  have := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => show doorCutsLightLeast G p q i lo ≤ fullCutsBand * o by
    obtain ⟨a, b, ad, l⟩ := least i (Finset.mem_range.1 hi')
    exact (doorCutsLight_least_le ad).trans l
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  linarith

end Names

/-! ## Nested rows -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **Nested rows with their prices** only: a node costs nothing, a link twice its upper end, and a row three times the prices of its parts and `5 o` for each of its cuts.  Nothing is asked about the growth inside, nor about gains. -/
inductive DoorCutsLightSpan (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) : DoorCutsLightSpan G lo hi {v} v v 0
  | link {a b : V} (hab : G.Adj a b) (l0 : 0 ≤ lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) : DoorCutsLightSpan G lo hi {a, b} a b (2 * hi s(a, b))
  | flip {S : Finset V} {p q : V} {h : ℝ} (P : DoorCutsLightSpan G lo hi S p q h) : DoorCutsLightSpan G lo hi S q p h
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H h : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (P : ∀ i, i ≤ N → DoorCutsLightSpan G lo hi (S i) (p i) (q i) (h i)) :
      DoorCutsLightSpan G lo hi (growthNodes N S) (p 0) (p N) (3 * ∑ i ∈ Finset.range (N + 1), h i + 5 * (N * o))

variable {S : Finset V} {p q : V} {H h t : ℝ}

/-- These are prices. -/
theorem DoorCutsLightSpan.way (P : DoorCutsLightSpan G lo hi S p q h) : DoorCutsLightWay G lo hi S p q h := by
  induction P with
  | node v => exact doorCutsLight_node v
  | link hab l0 h => exact doorCutsLight_link hab l0 h
  | flip _ ih => exact ih.flip
  | row X _ ih => exact doorCutsLight_price X ih

theorem DoorCutsLightSpan.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (P : DoorCutsLightSpan G lo hi S p q h) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorCutsLightSpan G' lo' hi' (S.map f) (f p) (f q) h := by
  induction P with
  | node v => intro _; rw [Finset.map_singleton]; exact .node _
  | @link a b hab l0 h =>
    intro hf
    obtain ⟨e, e'⟩ := hf a (by simp) b (by simp)
    obtain ⟨e1, e2⟩ := e' hab
    rw [Finset.map_insert, Finset.map_singleton, ← e2]
    exact .link (e.2 hab) (by rwa [e1]) (by rwa [e1, e2])
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H h o k H' X P ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => ⟨(P i hi).way.memp, (P i hi).way.memq⟩) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsLightSpan.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

/-- **Nested rows** with the room that they leave: the rows of `EstimatesDoorCutsBare`, rows of the two sorts there over parts of this file (`many`, `row`), and rows over parts that are light (`light`).  Of the parts of a light row only the prices are used. -/
inductive DoorCutsLightNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → Prop
  | old {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsBareNest G lo hi S p q H t) : DoorCutsLightNest G lo hi S p q H t
  | flip {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsLightNest G lo hi S p q H t) : DoorCutsLightNest G lo hi S q p H t
  | many {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} {t : ℕ → ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H') (ord : DoorCutsManyOrder M k) (grow : 19 / 10 * o ≤ H') (t0 : ∀ i, 0 ≤ t i)
      (h : ∀ i, i ≤ M + 1 → DoorCutsLightNest G lo hi (S i) (p i) (q i) (9 / 10 * o) (t i)) : DoorCutsLightNest G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' 0
  | row {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' t' : ℝ} {t : ℕ → ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H') (M1 : 1 ≤ M) (t0 : 0 ≤ t') (pays : DoorCutsBarePays (M + 1) o H' (∑ i ∈ Finset.range (M + 1 + 1), t i) t')
      (h : ∀ i, i ≤ M + 1 → DoorCutsLightNest G lo hi (S i) (p i) (q i) (H i) (t i)) : DoorCutsLightNest G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' t'
  | light {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H h : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' t' : ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (t0 : 0 ≤ t') (pays : DoorCutsLightPays N o H' (∑ i ∈ Finset.range (N + 1), h i) t')
      (P : ∀ i, i ≤ N → DoorCutsLightSpan G lo hi (S i) (p i) (q i) (h i)) : DoorCutsLightNest G lo hi (growthNodes N S) (p 0) (p N) H' t'

/-- **Nested rows of any depth are parts**, and leave the room that is stated. -/
theorem doorCutsLight_nest (h : DoorCutsLightNest G lo hi S p q H t) : DoorCutsBareGood G lo hi S p q H t := by
  induction h with
  | old h => exact doorCutsBare_nest h
  | flip _ ih => exact ih.flip
  | many X ord grow t0 _ ih => exact doorCutsBare_of_any (doorCutsMany_layout X ord grow fun i hi' => (ih i hi').any (t0 i))
  | row X M1 t0 pays _ ih => exact doorCutsBare_layout X (by omega) ih t0 pays
  | light X t0 pays P => exact doorCutsLight_layout X (fun i hi' => (P i hi').way) t0 pays

theorem DoorCutsLightNest.mem (h : DoorCutsLightNest G lo hi S p q H t) : p ∈ S ∧ q ∈ S := by
  obtain ⟨_, _, _, _, P, -⟩ := doorCutsLight_nest h
  exact ⟨P.costs.memp, P.costs.memq⟩

theorem DoorCutsLightNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorCutsLightNest G lo hi S p q H t) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorCutsLightNest G' lo' hi' (S.map f) (f p) (f q) H t := by
  induction h with
  | old h => exact fun hf => .old (h.copy f hf)
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @many M S p q H o k H' t X ord grow t0 h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsLightNest.many (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ ord grow t0
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
  | @row M S p q H o k H' t' t X M1 t0 pays h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsLightNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ M1 t0 pays
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
  | @light N S p q H h o k H' t' X t0 pays P =>
    intro hf
    have Z := X.old.copy f (fun i hi => ⟨(P i hi).way.memp, (P i hi).way.memq⟩) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsLightNest.light (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ t0 pays
      fun i hi => (P i hi).copy f fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

/-! ## Instances of any length and depth -/

section Boxes

variable {M : ℕ} {o H t h : ℝ} {X : GrowthBox}

/-- **Trees of boxes with their prices** only: a row of `M` boxes costs three times their prices and `5 o` for each of its `M + 1` cuts.  The growth inside is free. -/
inductive DoorCutsLightPrice : ℝ → GrowthBox → Prop
  | flip {h : ℝ} {X : GrowthBox} (P : DoorCutsLightPrice h X) : DoorCutsLightPrice h (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o : ℝ} {h : Fin M → ℝ} (h0 : 0 < o) (P : ∀ j, DoorCutsLightPrice (h j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ) :
      DoorCutsLightPrice (3 * ∑ j, h j + 5 * ((M + 1 : ℕ) * o)) (missBox X o c κ)

/-- What every box needs: intervals `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`, and two ports. -/
def DoorCutsLightFine (X : GrowthBox) : Prop := (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

theorem doorCutsLight_fine_box {X : Fin M → GrowthBox} (h : ∀ j, DoorCutsLightFine (X j)) (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} : DoorCutsLightFine (missBox X o c κ) :=
  ⟨doorPairs_box_range (fun j => (h j).1) h0 hc, fun h => by cases h⟩

theorem DoorCutsLightPrice.fine (P : DoorCutsLightPrice h X) : DoorCutsLightFine X := by
  induction P with
  | flip _ ih => exact ⟨ih.1, ih.2.symm⟩
  | row h0 _ hc _ ih => exact doorCutsLight_fine_box ih h0 hc

theorem DoorCutsLightPrice.nonneg (P : DoorCutsLightPrice h X) : 0 ≤ h := by
  induction P with
  | flip _ ih => exact ih
  | row h0 _ _ _ ih => have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ih j; positivity

/-- **The nested rows of such a tree.** -/
theorem DoorCutsLightPrice.box (P : DoorCutsLightPrice h X) : @DoorCutsLightSpan X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) h := by
  induction P with
  | @flip h X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorCutsLightSpan.flip ih
  | @row M X o h h0 P c hc κ hκ ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (P j).fine.2) h0 hc hκ (le_refl (9 / 5 * o))
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorCutsLightSpan (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) (doorCutsBareAt M h i) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0, doorCutsBare_at_end (by omega)]; exact .node _
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last], doorCutsBare_at_end (by omega)]; exact .node _
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3, doorCutsBare_at_part]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsLightSpan.row K part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last, doorCutsBare_at_sum] at this

/-- **Trees of boxes** for `DoorCutsLightNest`.  The first number is the bound of the box: the cuts of the row around it weigh at least that much.  The second one is the room it leaves. -/
inductive DoorCutsLightTree : ℝ → ℝ → GrowthBox → Prop
  | flip {H t : ℝ} {X : GrowthBox} (h : DoorCutsLightTree H t X) : DoorCutsLightTree H t (oneSidedFlip X)
  | old {H t : ℝ} {X : GrowthBox} (h : DoorCutsBareTree H t X) : DoorCutsLightTree H t X
  | many {M : ℕ} {X : Fin M → GrowthBox} {o H : ℝ} {t : Fin M → ℝ} (h0 : 0 < o) (tj : ∀ j, 0 ≤ t j) (h : ∀ j, DoorCutsLightTree (9 / 10 * o) (t j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind}
      (hκ : DoorPairsPattern DoorManyCutsAny M κ) (ord : DoorCutsManyOrder M κ) (grow : 19 / 10 * o ≤ H) : DoorCutsLightTree H 0 (missBox X o c κ)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o H t' : ℝ} {t : Fin M → ℝ} (h0 : 0 < o) (M1 : 1 ≤ M) (h : ∀ j, DoorCutsLightTree o (t j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ)
      (grow : 9 / 5 * o ≤ H) (t0 : 0 ≤ t') (pays : DoorCutsBarePays (M + 1) o H (∑ j, t j) t') : DoorCutsLightTree H t' (missBox X o c κ)
  | light {M : ℕ} {X : Fin M → GrowthBox} {o H t' : ℝ} {h : Fin M → ℝ} (h0 : 0 < o) (P : ∀ j, DoorCutsLightPrice (h j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ)
      (grow : 9 / 5 * o ≤ H) (t0 : 0 ≤ t') (pays : DoorCutsLightPays (M + 1) o H (∑ j, h j) t') : DoorCutsLightTree H t' (missBox X o c κ)

theorem DoorCutsLightTree.fine (T : DoorCutsLightTree H t X) : DoorCutsLightFine X := by
  induction T with
  | flip _ ih => exact ⟨ih.1, ih.2.symm⟩
  | old h => exact (h.pairs le_rfl).good.2
  | many h0 _ _ hc _ _ _ ih => exact doorCutsLight_fine_box ih h0 hc
  | row h0 _ _ hc _ _ _ _ ih => exact doorCutsLight_fine_box ih h0 hc
  | light h0 P hc => exact doorCutsLight_fine_box (fun j => (P j).fine) h0 hc

/-- **The nested rows of such a tree.** -/
theorem DoorCutsLightTree.box (T : DoorCutsLightTree H t X) : @DoorCutsLightNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) H t := by
  induction T with
  | @flip H t X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorCutsLightNest.flip ih
  | @old H t X h =>
    let _ : DecidableEq X.V := X.dec
    let _ : Fintype X.V := X.fin
    exact DoorCutsLightNest.old h.box
  | @many M X o H t h0 tj h c hc κ hκ ord grow ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).fine.2) h0 hc hκ (show 9 / 5 * o ≤ H by linarith)
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorCutsLightNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) (9 / 10 * o) (doorCutsBareAt M t i) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0, doorCutsBare_at_end (by omega)]; exact .old (.node _ (by linarith))
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last], doorCutsBare_at_end (by omega)]; exact .old (.node _ (by linarith))
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3, doorCutsBare_at_part]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsLightNest.many K ord grow (doorCutsBare_at_nonneg tj) part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this
  | @row M X o H t' t h0 M1 h c hc κ hκ grow t0 pays ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).fine.2) h0 hc hκ grow
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorCutsLightNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) o (doorCutsBareAt M t i) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0, doorCutsBare_at_end (by omega)]; exact .old (.node _ h0.le)
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last], doorCutsBare_at_end (by omega)]; exact .old (.node _ h0.le)
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3, doorCutsBare_at_part]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsLightNest.row K M1 t0 (by rw [doorCutsBare_at_sum]; exact pays) part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this
  | @light M X o H t' h h0 P c hc κ hκ grow t0 pays =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (P j).fine.2) h0 hc hκ grow
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorCutsLightSpan (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) (doorCutsBareAt M h i) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0, doorCutsBare_at_end (by omega)]; exact .node _
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last], doorCutsBare_at_end (by omega)]; exact .node _
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3, doorCutsBare_at_part]; exact (P j).box.copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsLightNest.light K t0 (by rw [doorCutsBare_at_sum]; exact pays) part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **Trees of any depth** are instances with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem doorCutsLight_tree (T : DoorCutsLightTree H t X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have bare : ∀ {H t : ℝ} {X : GrowthBox}, DoorCutsBareTree H t X → ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := fun h => by
    induction h with
    | flip _ ih => exact ih
    | old h => exact doorCutsBare_span h
    | link => exact rowLengths_link _ _ _
    | many => exact rowLengths_link _ _ _
    | row => exact rowLengths_link _ _ _
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction T with
    | flip _ ih => exact ih
    | old h => exact bare h
    | many => exact rowLengths_link _ _ _
    | row => exact rowLengths_link _ _ _
    | light => exact rowLengths_link _ _ _
  refine doorForced_solved_of T.fine.1 T.fine.2 link fun {m} e {G lo hi} h1 h2 => ?_
  let fX : Fintype X.V := X.fin
  let dX : DecidableEq X.V := X.dec
  have Y : DoorCutsLightNest G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) H t :=
    DoorCutsLightNest.copy e.toEmbedding (show DoorCutsLightNest X.G X.lo X.hi Finset.univ (X.port false) (X.port true) H t from T.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Y
  exact doorForced_plan_good (doorCutsLight_nest Y).inner

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorCutsLight_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (H t : ℝ), DoorCutsLightTree H t X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, H, t, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorCutsLight_tree h1).2 I h2)

/-! ## A few levels with any growth from `9/5` on -/

/-- **Trees of `n` levels of rows over links, with a lower bound for the growth only.**  The second number is the least lower end of the cuts beside the box: `19/9` times the weight of a link, `9/5` times that of the cuts of a row.  There is no upper bound for the growth: the parts of a row may be lighter than its cuts by any factor, each by its own.
The kinds of the cuts, their order and the number `M ≥ 1` of the boxes of a row are free. -/
inductive DoorCutsLightDeep : ℕ → ℝ → GrowthBox → Prop
  | flip {n : ℕ} {H : ℝ} {X : GrowthBox} (h : DoorCutsLightDeep n H X) : DoorCutsLightDeep n H (oneSidedFlip X)
  | up {n : ℕ} {H : ℝ} {X : GrowthBox} (h : DoorCutsLightDeep n H X) : DoorCutsLightDeep (n + 1) H X
  | link {X : Fin 0 → GrowthBox} {o : ℝ} (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny 0 κ) : DoorCutsLightDeep 0 (19 / 9 * o) (missBox X o c κ)
  | row {n M : ℕ} {X : Fin M → GrowthBox} {o : ℝ} {H : Fin M → ℝ} (h0 : 0 < o) (M1 : 1 ≤ M) (h : ∀ j, DoorCutsLightDeep n (H j) (X j)) (low : ∀ j, H j ≤ o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind}
      (hκ : DoorPairsPattern DoorManyCutsAny M κ) : DoorCutsLightDeep (n + 1) (9 / 5 * o) (missBox X o c κ)

/-- How many times its price a box of level `n` leaves as room.  From level `5` on nothing is claimed. -/
noncomputable def doorCutsLightKeep : ℕ → ℝ
  | 0 => 4000000000
  | 1 => 140000000
  | 2 => 4900000
  | 3 => 170000
  | 4 => 6000
  | _ => 0

theorem doorCutsLight_keep : ∀ n, 0 ≤ doorCutsLightKeep (n + 1) ∧ doorCutsLightKeep (n + 1) ≤ 1000000000 ∧ doorCutsLightKeep (n + 1) ≤ doorCutsLightKeep n ∧ (n + 1 ≤ 5 → 600 + 28 * doorCutsLightKeep (n + 1) ≤ doorCutsLightKeep n)
  | 0 | 1 | 2 | 3 | 4 => by norm_num [doorCutsLightKeep]
  | n + 5 => ⟨le_rfl, by norm_num [doorCutsLightKeep], le_rfl, fun h => by omega⟩

/-- **Up to `5` levels of rows are parts**, each beside every cut that its bound allows. -/
theorem DoorCutsLightDeep.tree {n : ℕ} (D : DoorCutsLightDeep n H X) : n ≤ 5 → ∀ {o}, H ≤ o → ∃ t h, 0 ≤ t ∧ doorCutsLightKeep n * h ≤ t ∧ DoorCutsLightTree o t X ∧ DoorCutsLightPrice h X := by
  induction D with
  | flip _ ih =>
    intro n5 o l
    obtain ⟨t, h, t0, k, T, P⟩ := ih n5 l
    exact ⟨t, h, t0, k, .flip T, .flip P⟩
  | @up n _ _ _ ih =>
    intro n5 o l
    obtain ⟨t, h, t0, k, T, P⟩ := ih (by omega) l
    exact ⟨t, h, t0, (mul_le_mul_of_nonneg_right (doorCutsLight_keep n).2.2.1 P.nonneg).trans k, T, P⟩
  | @link X x h0 c hc κ hκ =>
    intro _ o l
    have o1 := le_mul_of_one_le_left h0.le (hc s(firstDoor X false 0, firstDoor X false 1)).1
    have o2 := mul_le_mul_of_nonneg_right (hc s(firstDoor X false 0, firstDoor X false 1)).2 h0.le
    unfold fullCutsBand at o2
    refine ⟨20000000000 * x, _, by positivity, ?_, .old (.link h0 hc hκ (by positivity) (by linarith) (by linarith)), .row (h := fun _ => 0) h0 (fun j => j.elim0) hc hκ⟩
    simp only [doorCutsLightKeep, Finset.univ_eq_empty, Finset.sum_empty]
    push_cast
    linarith
  | @row n M X u H h0 M1 h low c hc κ hκ ih =>
    intro n5 o l
    choose t s t0 k T P using fun j => ih j (by omega) (low j)
    obtain ⟨k0, k1, -, k2⟩ := doorCutsLight_keep n
    obtain ⟨t', a, b, e⟩ := doorCutsLight_step (N := M + 1) (T := ∑ j, t j) (s := ∑ j, s j) h0 (by omega) l (Finset.sum_nonneg fun j _ => (P j).nonneg) k0 k1 (k2 n5) (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => k j)
    refine ⟨t', _, a, b, ?_, .row h0 P hc hκ⟩
    rcases e with e | e
    exacts [.light h0 P hc hκ l a e, .row h0 M1 T hc hκ l a e]

/-- **Up to `5` levels of rows, with any growth from `9/5` on** (`19/9` above links), without an upper bound for the growth or for the numbers of the cuts: these are instances with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`. -/
theorem doorCutsLight_deep {n : ℕ} (D : DoorCutsLightDeep n H X) (n5 : n ≤ 5) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  obtain ⟨_, _, _, _, T, _⟩ := D.tree n5 le_rfl
  exact doorCutsLight_tree T

/-- **Item (2) for instances: links of any weights**, each its own `x j`, up to `9/19` of the weight `1` of the cuts, in a row of any number `M ≥ 1` of links, with cuts `[1, 2]` of any kinds in any order.  The row is a part beside cuts of `9/5`, and the ratio stays below `2`. -/
theorem doorCutsLight_any_links (M1 : 1 ≤ M) {x : Fin M → ℝ} (hx : ∀ j, 0 < x j ∧ x j ≤ 9 / 19) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ) :
    (∃ t, 0 ≤ t ∧ DoorCutsLightTree (9 / 5) t (missBox (fun j => doorCutsBoundLink (x j)) 1 (fun _ => 1) κ)) ∧
      (∃ K : Known, FirstCopy (missBox (fun j => doorCutsBoundLink (x j)) 1 (fun _ => 1) κ) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (missBox (fun j => doorCutsBoundLink (x j)) 1 (fun _ => 1) κ) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have D : DoorCutsLightDeep 1 (9 / 5 * 1) (missBox (fun j => doorCutsBoundLink (x j)) 1 (fun _ => 1) κ) :=
    .row (n := 0) (H := fun j => 19 / 9 * x j) one_pos M1 (fun j => .link (hx j).1 (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, trivial⟩) (fun j => by linarith [(hx j).2]) (fun _ => rowLengths_one) hκ
  obtain ⟨t, _, t0, _, T, _⟩ := D.tree (o := 9 / 5) (by norm_num) (by norm_num)
  exact ⟨⟨t, t0, T⟩, doorCutsLight_deep D (by norm_num)⟩

/-- **The condition of `EstimatesDoorCutsBare` does not reach these rows**: at growth `9/5`, with at least `5 · 10^8` cuts and parts that leave at most the room `o` for each cut, `DoorCutsBarePays` fails.  Links with lower ends up to `10^-11 o` leave no more (`t ≤ 99999999994 lo` in `doorCutsBare_link`). -/
theorem doorCutsLight_new {N : ℕ} {T t' : ℝ} (o0 : 0 < o) (big : 5 * 10 ^ 8 ≤ N) (hT : T ≤ N * o) (t0 : 0 ≤ t') : ¬ DoorCutsBarePays N o (9 / 5 * o) T t' := by
  rintro ⟨m, -, -, room, pays⟩
  have : (500000000 : ℝ) * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast big) o0.le
  linarith

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsLight
