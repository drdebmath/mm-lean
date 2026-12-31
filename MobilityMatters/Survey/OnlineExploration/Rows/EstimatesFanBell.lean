module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanVary
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with links `q ^ min(j, n - j)` and a change in every column

Hub task #7798 (continues `EstimatesFanVary`, #7794), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is proved for every `q > 1`, so also for `q = 2`, if `5/3 ≤ ϑ ≤ 2` and the short side changes in every column.**  Other patterns of changes stay open for middle `q`.
**Item (2) is proved only for `q ≥ 1500`** (before: `16000`).  Below `1500` it is open.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  A *change* is a column where the shorter side link moves to the other side.  All prices in the conditions are lower ends.

1. **Links `q ^ min(j, n - j)`, a change in every column** (`fanBell_ratio`): for `q > 1` and `C ≥ 1` there is one `E` such that the ratio is at most `min(ϑ, 2) - 10^-E` for all lengths `n`, all `5/3 ≤ ϑ ≤ 2`, all rungs between `q ^ min(i, n - i) / C` and `C q ^ min(i, n - i)`, all shorter links up to the longer one, any `s` and `t`.
   `E` depends on `q` and `C` only.  `fanBell_two` is the case `q = 2` with rungs `2 ^ min(i, n - i)`.  `fanBell_plan` is the same for walks, with longer links known up to the factor `C`.
2. **Growing links, `1 ≤ ϑ ≤ 4`** (`fanBell_fast`): links `q ^ j` with `q ≥ 1500`, a last rung at least as long as the last long link, and a last short link of at most `1/4000` of it.  One rule has ratio at most `8/5`.  This contains `2 < ϑ < 941/251`.  Only the constants are better than in `fanVary_fast`; the argument is the same.

## Proof of result 1

*Where the old argument fails.*  `fanVary_slow_ratio` pays for cuts with a window of columns in which the links differ by at most the factor `2`.  For `q = 2` the window has two columns, and the cuts cost more than the parts gain.  So no cuts are made here.

*Follow the least walk* `P`.  Let `T` be its price and `Z` any other tour.  Look at a window of constant width on a growing stretch near the peak.
If `P` and `Z` share a long link or a rung there, following `P` gains a fixed part of `T`, because one price is known to count for both.
If they share none, a count (`fanBell_once`) shows that at most one of these links is used by neither.  So in one half of the window each long link and each rung is used by exactly one of the two walks.

*Four walks* (`fanBell_core`).  In that half, walks that start at the light end can be led along the links of `P` and `Z`; four of them together cost as much as `P` and `Z` once, up to a small start.  They stop behind a gap whose long link is used an odd number of times by its only user; one of two neighbouring gaps is of this kind, by parity.  There they change to the right parts of `P` and `Z`, each taken twice (`fanBell_glue`).
The extra passage saves a rung or a long link two columns before.  So `4 T + 2 D ≤ 2 P + 2 Z + small`, with `D` a fixed part of `T`.  Hence `Z` is dearer than `P` by a fixed part of `T` (`fanBell_dearer`), and following `P` gains again (`fanBell_rise`).

*Positions of `s` and `t`* (`fanBell_plan`).  If they are few columns apart, `fanMany_plan` (#7721) applies.  If both are far from the peak on one side, the part of the ladder near them is light against every tour and `fanBell_tail` applies.  Otherwise a long growing stretch lies between them (`fanBell_climb`), if needed after reading the ladder from right to left (`FanBell.turn`).

## Computation

No theorem here rests on a computation.  Before the proof, a dynamic program looked for ladders with two disjoint cheap tours (`q` from `1.2` to `3`, rungs of this size up to a factor of at most `30`, some tens of columns, random and local search).  It found none without a gain.  This was only a reason to look for the proof.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "changes" means that the shorter link changes sides at each inner column of the range named, "no common link" means that the two tours share no long link and no rung of the window.

| source | Lean | status |
|---|---|---|
| (none) a tour's passages | `fanBell_count` | PROVED (hypotheses: ladder, the ends in columns `≤ K`, a tour) |
| (none) a new beginning for a tour | `fanBell_glue` | PROVED (hypotheses: ladder, positive, `x < v < y ≤ K`, a way that visits all columns before `v` and ends in column `v`, a tour that uses the side link before `v` an odd number of times on that side and an even number on the other, and the way visits the other node of column `v` if the tour uses that other link) |
| (none) the least tour, the start | `fanBell_least`, `fanBell_start` | PROVED (hypotheses: ladder, positive; for the first a tour of least price; for the second `x ≤ u`, `z ≤ u`, `u ≤ K`) |
| (none) four walks along a stretch | `fanBell_four` | PROVED (hypotheses: ladder, `1 ≤ u`, `v ≤ K`, changes in `u, …, v - 1`, the start states at cost `κ`) |
| (none) the switch | `fanBell_switch` | PROVED (hypotheses: ladder, positive, `1 ≤ u ≤ p`, `p + 1 ≤ K`, changes, the start states) |
| (none) a state with nothing left; the first states | `fanBell_filled`, `fanBell_begin` | PROVED (hypotheses: ladder, `1 ≤ v ≤ K`, such a state; ladder, positive, `x ≤ u ≤ v ≤ K`) |
| (none) **two disjoint tours cost more than two least ones** | `fanBell_core` | PROVED (hypotheses: ladder, positive, `1 ≤ u`, `x ≤ u ≤ i`, `i + 4 < y ≤ K`, changes in `u, …, i + 3`, start cost `κ`, `T` at most each tour, two tours, each long link and rung of the stretch used by exactly one of them, long link `i + 3` used an odd number of times by the second, `D` at most rung `i + 1` and long link `i`, long links not falling from `i` to `i + 3`) |
| (none) a growing stretch | `FanBellRise` | DEFINED |
| (none) sums of links | `fanBell_sum`, `fanBell_first` | PROVED (hypotheses: `q > 1`; for the second also `C ≥ 1`, `FanBellRise`, `u ≤ Y`) |
| (none) disjoint parts of a sum | `fanBell_part` | PROVED (hypotheses: as stated there, about finite sums only) |
| (none) one half of the window is used exactly once | `fanBell_once` | PROVED (hypotheses: ladder, `X + 1 + 2 N ≤ K`, two tours, no common link) |
| (none) **the other tour is dearer** | `fanBell_dearer` | PROVED (hypotheses: ladder, positive, `q > 1`, `C ≥ 1`, `48 C² q / (q - 1) ≤ q ^ L`, `x ≤ X`, `X + 1 + 2 (L + 5) < y ≤ K`, `FanBellRise`, the shorter links light (`20 C` times their sum at most `q ^ X`), `P` of least price, no common link) |
| (none) what following `P` needs | `FanBellFixed` | DEFINED |
| (none) its reversal and its gain | `FanBellFixed.symm`, `FanBellFixed.gain` | PROVED (hypotheses: `FanBellFixed` and those written there) |
| (none) following `P` on a growing stretch | `fanBell_fixed` | PROVED (the hypotheses of `fanBell_dearer` without `P` and "no common link", and `θ ≥ 5/3`) |
| (none) the plan for a growing stretch | `fanBell_rise` | PROVED (the hypotheses of `fanBell_fixed` without the light shorter links, `θ ≤ 2`, `A ≥ 1`, twice all links at most `A q ^ X`) |
| (none) both sides of the peak | `FanBell` | DEFINED |
| (none) reversal, left half | `FanBell.turn`, `FanBell.rise` | PROVED (hypotheses: `FanBell`; for the second `Y ≤ n / 2`) |
| (none) sums over the ladder | `fanBell_powers`, `fanBell_all` | PROVED (hypotheses: `q > 1`; for the second also `C ≥ 1`, `FanBell`) |
| (none) both ends far from the peak | `fanBell_tail` | PROVED (hypotheses: ladder, positive, `FanBell`, `5/3 ≤ θ ≤ 2`, `q > 1`, `C ≥ 1`, `x ≤ y`, `y + M + 1 ≤ n / 2`, `120 C² q / (q - 1) · q · 10^1000 ≤ q ^ M`) |
| (none) a long growing stretch between the ends | `fanBell_climb` | PROVED (hypotheses: ladder, positive, `FanBell`, `5/3 ≤ θ ≤ 2`, `q > 1`, `C ≥ 1`, the condition of `fanBell_dearer` on `L`, `x + 1 + 2 (L + 5) ≤ min(n / 2, y - 1)`, `n / 2 ≤ y + M`, `y ≤ n`) |
| (none) **the plan for item (1)** | `fanBell_plan` | PROVED (hypotheses: `q > 1`, `C ≥ 1`, ladder, positive, `FanBell`, `5/3 ≤ θ ≤ 2`, `x ≤ n`, `y ≤ n`) |
| (none) **links `q ^ min(j, n - j)`, a change in every column** (item (1)) | `fanBell_ratio` | PROVED (hypotheses: `q > 1`, `C ≥ 1`, rungs between `q ^ min(i, n - i) / C` and `C q ^ min(i, n - i)`, shorter links in `(0, q ^ min(j, n - j)]`, `5/3 ≤ θ ≤ 2`, changes at all columns `0 < j < n`, two different nodes; `E` is not given as a formula) |
| (none) **the case `q = 2`** (item (1)) | `fanBell_two` | PROVED (the same hypotheses with `q = 2`, rungs exactly `2 ^ min(i, n - i)`) |
| (none) one long gap, the other side links light | `fanBell_gap` | PROVED (hypotheses: ladder, `θ ≤ 4`, positive, the ends are nodes, `m < K`, `δ > 0`, on one side all links and on the other all but link `m` together at most `δ`, each tour at least `1040 δ`) |
| (none) **growing links, `ϑ ≤ 4`** (item (2) in part) | `fanBell_fast` | PROVED (hypotheses: `q ≥ 1500`, rungs `> 0`, last rung at least the last long link, shorter links in `(0, q ^ j]`, the last one at most `1/4000` of the last long link, `1 ≤ θ ≤ 4`, two different nodes) |
| (none) a family on which the ratio of every strategy tends to `min(ϑ, 2)` | none | NOT STATED: not found, and not excluded outside the classes above |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Growing links with `q < 1500` for `2 < ϑ < 941/251`** (the rest of item (2)).  The argument needs three groups of nodes that are light against each tour.  For small `q` the links before the last gap are together as dear as the last one, so there are no such groups.  Result 1 does not help: following the least walk gives `ϑ - η`, which is above `2`.  Also open for `ϑ > 2`: a last short link above `1/4000` of the last long link, a last rung below it, and links that shrink (the ladder read from right to left is not stated).
2. **Links `q ^ min(j, n - j)` with other changes**: some inner columns without a change, and the changes not so far apart as in `fanVary_bell_apart`.  The four walks use a change in every column of the window.
3. Rungs outside `q ^ min(i, n - i) / C` to `C q ^ min(i, n - i)`, lighter or dearer.
4. Longer links of another shape.  `fanBell_plan` allows a factor `C`, but they must not fall on the left half and not grow on the right half.
5. The gain of result 1 is extremely small, depends on `q` and `C`, and is not uniform for `q → 1` or `C → ∞`.  The constants are not optimised.
6. **Links `q ^ min(j, n - j)` with `2 < ϑ < 941/251`**, for every `q > 1`, also with a change in every column: result 1 needs `ϑ ≤ 2`.
7. `ϑ < 5/3` for result 1; graphs that are not ladders; randomised algorithms; lower bounds; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanBell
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanHubs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanChange
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanWays
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanApart
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanEnds
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMany
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanShared
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLight
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSizes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLong
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMiddle
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanVary
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates

/-! ## The left part of one walk and the right part of another -/

section Glue

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {g e : V}

/-- **The passages of a tour, counted**, with the numbers `longRungsUse`. -/
theorem fanBell_count (H : RungsLadder G B K c) {x y : ℕ} {b b' : Bool} (hx : x ≤ K) (hy : y ≤ K) {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) :
    ∃ m n, FanStatesIn K m n ∧ (∀ w, fanStatesCost K c w m n = walkWeight w Q) ∧ (∀ v, Even (fanStatesDeg m n v + (if v = (b, x) then 1 else 0) + if v = (b', y) then 1 else 0)) ∧
      (∀ U, FanStatesClosed m n U → U b x → ∀ a j, j ≤ K → U a j) ∧ (∀ a, ∀ j < K, m a j = longRungsUse c Q (some a, j)) ∧ ∀ i ≤ K, n i = longRungsUse c Q (none, i) := by
  obtain ⟨m, n, h1, h2, h3, h4⟩ := fanStates_count H Q (b, x) (b', y) hx hy (looks_way hQ)
  have ev : ∀ z ∈ oppositeLinks K, ∃ φ : Sym2 V → ℝ, (∀ i ≤ K, rungsRung c φ i = if ((none, i) : Option Bool × ℕ) = z then 1 else 0) ∧ ∀ a, ∀ j < K, rungsSide c φ a j = if ((some a, j) : Option Bool × ℕ) = z then 1 else 0 := fun z _ => by
    obtain ⟨φ, hφ⟩ := longRungs_extend H fun u => if u = z then (1 : ℝ) else 0
    exact ⟨φ, fun i hi => hφ (none, i) (opposite_links.2 ⟨hi, Or.inl rfl⟩), fun a j hj => hφ (some a, j) (opposite_links.2 ⟨hj.le, Or.inr hj⟩)⟩
  have same : ∀ φ, ∑ j ∈ Finset.range K, ((m false j : ℝ) * rungsSide c φ false j + (m true j : ℝ) * rungsSide c φ true j) + ∑ i ∈ Finset.range (K + 1), (n i : ℝ) * rungsRung c φ i =
      ∑ j ∈ Finset.range K, ((longRungsUse c Q (some false, j) : ℝ) * rungsSide c φ false j + (longRungsUse c Q (some true, j) : ℝ) * rungsSide c φ true j) + ∑ i ∈ Finset.range (K + 1), (longRungsUse c Q (none, i) : ℝ) * rungsRung c φ i := fun φ => by
    have a1 := h2 φ
    have a2 := longRungs_weight H φ hQ
    unfold fanStatesCost at a1
    linarith
  refine ⟨m, n, h1, h2, h3, fun U hU h0 a j hj => h4 U hU h0 a j hj ((hQ.mem _).2 (H.node a hj)), fun a j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨φ, r1, r2⟩ := ev (some a, j) (opposite_links.2 ⟨hj.le, Or.inr hj⟩)
    have e := same φ
    have z1 : ∀ k : ℕ → ℕ, ∑ i ∈ Finset.range (K + 1), (k i : ℝ) * rungsRung c φ i = 0 := fun k => Finset.sum_eq_zero fun i hi => by
      rw [r1 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]; simp
    have z2 : ∀ k : Bool → ℕ → ℕ, ∑ i ∈ Finset.range K, ((k false i : ℝ) * rungsSide c φ false i + (k true i : ℝ) * rungsSide c φ true i) = k a j := fun k => by
      rw [Finset.sum_eq_single j (fun i hi hij => by rw [r2 _ i (Finset.mem_range.1 hi), r2 _ i (Finset.mem_range.1 hi)]; simp [hij]) (fun h => absurd (Finset.mem_range.2 hj) h), r2 _ j hj, r2 _ j hj]
      cases a <;> simp
    rw [z1, z1 fun i => longRungsUse c Q (none, i), z2, z2 fun a i => longRungsUse c Q (some a, i), add_zero, add_zero] at e
    exact_mod_cast e
  · obtain ⟨φ, r1, r2⟩ := ev (none, i) (opposite_links.2 ⟨hi, Or.inl rfl⟩)
    have e := same φ
    have z1 : ∀ k : Bool → ℕ → ℕ, ∑ i ∈ Finset.range K, ((k false i : ℝ) * rungsSide c φ false i + (k true i : ℝ) * rungsSide c φ true i) = 0 := fun k => Finset.sum_eq_zero fun i hi => by
      rw [r2 _ i (Finset.mem_range.1 hi), r2 _ i (Finset.mem_range.1 hi)]; simp
    have z2 : ∀ k : ℕ → ℕ, ∑ j ∈ Finset.range (K + 1), (k j : ℝ) * rungsRung c φ j = k i := fun k => by
      rw [Finset.sum_eq_single i (fun j hj hij => by rw [r1 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]; simp [hij]) (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi)) h), r1 i hi]
      simp
    rw [z1, z1 fun a i => longRungsUse c Q (some a, i), z2, z2 fun i => longRungsUse c Q (none, i), zero_add, zero_add] at e
    exact_mod_cast e

/-- **A new beginning for a tour.**  `Q` is a tour from column `x < v` to column `y > v`, and `M` a way that visits all columns before `v` and ends at the node of column `v` on the side `σ`.
If `Q` uses the side link before column `v` an odd number of times on the side `σ` and an even number of times on the other side, and `M` visits the node there if `Q` uses this link, then `M` and the part of `Q` from column `v` on are together a tour.  The part of `Q` before column `v` is saved. -/
theorem fanBell_glue (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {x y u v : ℕ} {b b' σ : Bool} (hx : x < v) (hv : v < y) (hy : y ≤ K) {f : ℕ → Bool} {M Q : List V}
    (hM : LooksWay G B (c b x) (c σ v) M) (mM : ∀ a, ∀ i < v, c a i ∈ M) (hQ : ModesTour G B (c b x) (c b' y) Q) (o1 : longRungsUse c Q (some σ, v - 1) % 2 = 1) (o2 : longRungsUse c Q (some (!σ), v - 1) % 2 = 0)
    (o3 : longRungsUse c Q (some (!σ), v - 1) ≠ 0 → c (!σ) v ∈ M) :
    ∃ W, ModesTour G B (c b x) (c b' y) W ∧ walkWeight lo W + ∑ j ∈ Finset.Ico u v, ((longRungsUse c Q (some (!f j), j) : ℝ) * rungsSide c lo (!f j) j + (longRungsUse c Q (none, j) : ℝ) * rungsRung c lo j) ≤ walkWeight lo M + walkWeight lo Q := by
  obtain ⟨m₁, n₁, i1, k1, d1, u1⟩ := fanStates_count H M (b, x) (σ, v) (by dsimp only; omega) (by dsimp only; omega) hM
  obtain ⟨m₂, n₂, i2, k2, d2, u2, e2, e3⟩ := fanBell_count H (by omega) hy hQ
  let mr : Bool → ℕ → ℕ := fun a j => if v ≤ j then m₂ a j else 0
  let nr : ℕ → ℕ := fun i => if v ≤ i then n₂ i else 0
  have odd : ∀ a, (m₂ a (v - 1) + if a = σ then 1 else 0) % 2 = 0 := fun a => by
    rw [e2 a _ (by omega)]
    by_cases h : a = σ
    · subst h; rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right h]
      obtain rfl : a = !σ := by revert h; cases a <;> cases σ <;> simp
      omega
  have deg : ∀ z : Bool × ℕ, Even (fanStatesDeg mr nr z + (if z = (σ, v) then 1 else 0) + if z = (b', y) then 1 else 0) := fun ⟨a, i⟩ => by
    have h := d2 (a, i)
    rw [Nat.even_iff] at h ⊢
    have ho := odd a
    simp only [fanStatesDeg, mr, nr, Prod.mk.injEq] at h ⊢
    rcases lt_trichotomy i v with hi | rfl | hi
    · rw [ite_eq_right (by omega : ¬ v ≤ i), ite_eq_right (by omega : ¬ v ≤ i), ite_eq_right (by omega : ¬ v ≤ i - 1), ite_eq_right (by omega : ¬ (a = σ ∧ i = v)), ite_eq_right (by omega : ¬ (a = b' ∧ i = y))]
      simp
    · rw [ite_eq_right (by omega : ¬ (a = b' ∧ i = y))] at h ⊢
      rw [ite_eq_right (by omega : ¬ (a = b ∧ i = x)), ite_eq_right (by omega : ¬ i = 0)] at h
      rw [ite_eq_left le_rfl, ite_eq_left le_rfl, ite_eq_right (by omega : ¬ i = 0), ite_eq_right (by omega : ¬ i ≤ i - 1)]
      simp only [and_true]
      omega
    · rw [ite_eq_right (by omega : ¬ (a = b ∧ i = x)), ite_eq_right (by omega : ¬ i = 0)] at h
      rw [ite_eq_left hi.le, ite_eq_left hi.le, ite_eq_right (by omega : ¬ i = 0), ite_eq_left (by omega : v ≤ i - 1), ite_eq_right (by omega : ¬ (a = σ ∧ i = v))]
      omega
  obtain ⟨W, w1, w2, w3, -⟩ := fanStates_euler H (m := fun a j => m₁ a j + mr a j) (n := fun i => n₁ i + nr i) (x := (b, x)) (y := (b', y))
    ⟨fun a j h => by
      by_cases h1 : m₁ a j = 0
      · have h' : mr a j ≠ 0 := fun h0 => h (by dsimp only; omega)
        by_cases hj : v ≤ j
        · simp only [mr, ite_eq_left hj] at h'; exact i2.1 a j h'
        · simp only [mr, ite_eq_right hj] at h'; exact absurd rfl h'
      · exact i1.1 a j h1, fun j h => by
      by_cases h1 : n₁ j = 0
      · have h' : nr j ≠ 0 := fun h0 => h (by dsimp only; omega)
        by_cases hj : v ≤ j
        · simp only [nr, ite_eq_left hj] at h'; exact i2.2 j h'
        · simp only [nr, ite_eq_right hj] at h'; exact absurd rfl h'
      · exact i1.2 j h1⟩ hy (fun h => by have := congrArg Prod.snd h; dsimp only at this; omega) fun z => by
      have h1 := d1 z
      have h2 := deg z
      rw [fanStates_deg_add]
      rw [Nat.even_iff] at h1 h2 ⊢
      omega
  have c1 : FanStatesClosed m₁ n₁ fun a j => c a j ∈ W := ⟨fun a j h => w3.1 a j (by dsimp only; omega), fun j h => w3.2 j (by dsimp only; omega)⟩
  have inM : ∀ a j, j ≤ K → c a j ∈ M → c a j ∈ W := u1 _ c1 (List.mem_of_mem_head? (by rw [w1.head]; rfl))
  have vM : ∀ a, m₂ a (v - 1) ≠ 0 → c a v ∈ W := fun a h => by
    refine inM a v (by omega) ?_
    by_cases ha : a = σ
    · subst ha; exact List.mem_of_mem_getLast? hM.last
    · obtain rfl : a = !σ := by revert ha; cases a <;> cases σ <;> simp
      rw [e2 _ _ (by omega)] at h; exact o3 h
  have all := u2 (fun a j => j < v ∨ c a j ∈ W) ⟨fun a j h => by
      rcases lt_trichotomy (j + 1) v with hj | hj | hj
      · exact ⟨fun _ => Or.inl hj, fun _ => Or.inl (by omega)⟩
      · refine ⟨fun _ => Or.inr ?_, fun _ => Or.inl (by omega)⟩
        rw [hj]; exact vM a (by rwa [show v - 1 = j by omega])
      · have := w3.1 a j (by simp only [mr, ite_eq_left (by omega : v ≤ j)]; omega)
        simp only [show ¬ j < v by omega, show ¬ j + 1 < v by omega, false_or]; exact this, fun j h => by
      by_cases hj : j < v
      · exact ⟨fun _ => Or.inl hj, fun _ => Or.inl hj⟩
      · have := w3.2 j (by simp only [nr, ite_eq_left (by omega : v ≤ j)]; omega)
        simp only [hj, false_or]; exact this⟩ (Or.inl hx)
  refine ⟨W, w1.tour fun z hz => ?_, ?_⟩
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem z).1 hz
    rcases all a j hj with h | h
    · exact inM a j hj (mM a j h)
    · exact h
  · have p0 := w2 lo fun a b h => (hlo a b h).le
    have s0 : ∀ a, ∀ j < K, 0 ≤ rungsSide c lo a j := fun a j hj => (hlo _ _ (H.side a hj)).le
    have r0 : ∀ j ≤ K, 0 ≤ rungsRung c lo j := fun j hj => (hlo _ _ (H.rung false hj)).le
    have k1' := k1 lo
    have k2' := k2 lo
    unfold fanStatesCost at p0 k1' k2'
    have q1 : ∑ j ∈ Finset.Ico u v, (longRungsUse c Q (some (!f j), j) : ℝ) * rungsSide c lo (!f j) j + ∑ j ∈ Finset.range K, ((mr false j : ℝ) * rungsSide c lo false j + (mr true j : ℝ) * rungsSide c lo true j) ≤
        ∑ j ∈ Finset.range K, ((m₂ false j : ℝ) * rungsSide c lo false j + (m₂ true j : ℝ) * rungsSide c lo true j) := by
      have a1 : ∑ j ∈ Finset.Ico u v, (longRungsUse c Q (some (!f j), j) : ℝ) * rungsSide c lo (!f j) j ≤ ∑ j ∈ Finset.Ico u v, (if j < v then ((m₂ false j : ℝ) * rungsSide c lo false j + (m₂ true j : ℝ) * rungsSide c lo true j) else 0) := Finset.sum_le_sum fun j hj => by
        have hj := (Finset.mem_Ico.1 hj).2
        rw [ite_eq_left hj, ← e2 _ j (by omega)]
        have b1 := mul_nonneg (Nat.cast_nonneg (m₂ false j) : (0 : ℝ) ≤ _) (s0 false j (by omega))
        have b2 := mul_nonneg (Nat.cast_nonneg (m₂ true j) : (0 : ℝ) ≤ _) (s0 true j (by omega))
        cases f j
        · simp only [Bool.not_false]; linarith
        · simp only [Bool.not_true]; linarith
      have a2 : ∑ j ∈ Finset.Ico u v, (if j < v then ((m₂ false j : ℝ) * rungsSide c lo false j + (m₂ true j : ℝ) * rungsSide c lo true j) else 0) ≤ ∑ j ∈ Finset.range K, (if j < v then ((m₂ false j : ℝ) * rungsSide c lo false j + (m₂ true j : ℝ) * rungsSide c lo true j) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => by
          have hj := Finset.mem_range.1 hj
          split_ifs
          · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (s0 false j hj)) (mul_nonneg (Nat.cast_nonneg _) (s0 true j hj))
          · exact le_rfl
      refine (add_le_add (a1.trans a2) le_rfl).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : j < v
      · simp only [mr, ite_eq_left h, ite_eq_right (by omega : ¬ v ≤ j)]; simp
      · simp only [mr, ite_eq_right h, ite_eq_left (by omega : v ≤ j)]; simp
    have q2 : ∑ j ∈ Finset.Ico u v, (longRungsUse c Q (none, j) : ℝ) * rungsRung c lo j + ∑ j ∈ Finset.range (K + 1), (nr j : ℝ) * rungsRung c lo j ≤ ∑ j ∈ Finset.range (K + 1), (n₂ j : ℝ) * rungsRung c lo j := by
      have a1 : ∑ j ∈ Finset.Ico u v, (longRungsUse c Q (none, j) : ℝ) * rungsRung c lo j = ∑ j ∈ Finset.Ico u v, (if j < v then (n₂ j : ℝ) * rungsRung c lo j else 0) := Finset.sum_congr rfl fun j hj => by
        have hj := (Finset.mem_Ico.1 hj).2
        rw [ite_eq_left hj, ← e3 j (by omega)]
      have a2 : ∑ j ∈ Finset.Ico u v, (if j < v then (n₂ j : ℝ) * rungsRung c lo j else 0) ≤ ∑ j ∈ Finset.range (K + 1), (if j < v then (n₂ j : ℝ) * rungsRung c lo j else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => by
          have hj := Finset.mem_range.1 hj
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (r0 j (by omega))
          · exact le_rfl
      rw [a1]
      refine (add_le_add a2 le_rfl).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : j < v
      · simp only [nr, ite_eq_left h, ite_eq_right (by omega : ¬ v ≤ j)]; simp
      · simp only [nr, ite_eq_right h, ite_eq_left (by omega : v ≤ j)]; simp
    have q3 : ∑ j ∈ Finset.range K, (((m₁ false j + mr false j : ℕ) : ℝ) * rungsSide c lo false j + ((m₁ true j + mr true j : ℕ) : ℝ) * rungsSide c lo true j) =
        ∑ j ∈ Finset.range K, ((m₁ false j : ℝ) * rungsSide c lo false j + (m₁ true j : ℝ) * rungsSide c lo true j) + ∑ j ∈ Finset.range K, ((mr false j : ℝ) * rungsSide c lo false j + (mr true j : ℝ) * rungsSide c lo true j) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    have q4 : ∑ j ∈ Finset.range (K + 1), ((n₁ j + nr j : ℕ) : ℝ) * rungsRung c lo j = ∑ j ∈ Finset.range (K + 1), (n₁ j : ℝ) * rungsRung c lo j + ∑ j ∈ Finset.range (K + 1), (nr j : ℝ) * rungsRung c lo j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [q3, q4] at p0
    rw [Finset.sum_add_distrib]
    linarith

/-- **A least walk is not dearer than twice all links.** -/
theorem fanBell_least (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {P : List V} (hP : ModesTour G B g e P) (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q) :
    walkWeight lo P ≤ 2 * ∑ i ∈ Finset.range (K + 1), rungsRung c lo i + 2 * ∑ i ∈ Finset.range K, (rungsSide c lo false i + rungsSide c lo true i) := by
  rw [longRungs_weight H lo hP, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum fun i hi => ?_)
  · have h := H.rung false (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    exact mul_le_mul_of_nonneg_right (fanLight_twice hlo hP hmin h) (hlo _ _ h).le
  · have h1 := H.side false (Finset.mem_range.1 hi)
    have h2 := H.side true (Finset.mem_range.1 hi)
    have a1 : (longRungsUse c P (some false, i) : ℝ) * rungsSide c lo false i ≤ 2 * rungsSide c lo false i := mul_le_mul_of_nonneg_right (fanLight_twice hlo hP hmin h1) (hlo _ _ h1).le
    have a2 : (longRungsUse c P (some true, i) : ℝ) * rungsSide c lo true i ≤ 2 * rungsSide c lo true i := mul_le_mul_of_nonneg_right (fanLight_twice hlo hP hmin h2) (hlo _ _ h2).le
    linarith

/-- **A cheap way through the first columns**, between any two of their nodes: at most twice all their links. -/
theorem fanBell_start [Fintype V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {x z u : ℕ} (hx : x ≤ u) (hz : z ≤ u) (hu : u ≤ K) (b σ : Bool) :
    ∃ l, LooksWay G B (c b x) (c σ z) l ∧ (∀ a, ∀ i ≤ u, c a i ∈ l) ∧ walkWeight lo l ≤ 2 * ∑ i ∈ Finset.range (u + 1), rungsRung c lo i + 2 * ∑ i ∈ Finset.range u, (rungsSide c lo false i + rungsSide c lo true i) := by
  have hB := fanGate_block H (show 0 + (u - 0) ≤ K by omega)
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanSizes_part_tour H b σ (Nat.zero_le x) hx (Nat.zero_le z) hz hu) (fanSizes_part_pos H hlo (Nat.zero_le u) hu)
  have h := fanBell_least hB (fanSizes_part_pos H hlo (Nat.zero_le u) hu) hP hmin
  refine ⟨P, fanGate_lift (fanGate_sub H (by omega)) (looks_way hP), fun a i hi => (hP.mem _).2 (fanGate_mem.2 ⟨a, i, by omega, by rw [Nat.zero_add]⟩), ?_⟩
  simpa only [rungsRung, rungsSide, Nat.zero_add, Nat.sub_zero] using h

end Glue

/-! ## Four walks from the light end, and the switch -/

section Four

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {g : V} {f : ℕ → Bool}

/-- **Four walks at once, with a change in every column**: two walks `α` on the side of the long link of gap `j`, and `δ₁`, `δ₂` on the other side as in `fanShared_four`. -/
theorem fanBell_four (H : RungsLadder G B K c) {u v : ℕ} (hu : 1 ≤ u) (hv : v ≤ K) (hf : ∀ j, u ≤ j → j < v → f (j - 1) = !f j) {κ : ℝ} (st : ∀ σ d, FanSharedSt G B c lo g f 0 v u σ d κ) :
    ∀ j, u ≤ j → j < v → ∃ α δ₁ δ₂, FanSharedSt G B c lo g f 0 v j (!f j) false α ∧ FanSharedSt G B c lo g f 0 v j (f j) true δ₁ ∧ FanSharedSt G B c lo g f 0 v j (f j) false δ₂ ∧
      2 * α + δ₁ + δ₂ ≤ 4 * κ + 2 * ∑ i ∈ Finset.Ico u j, (rungsSide c lo (!f i) i + rungsRung c lo i + rungsSide c lo (f i) i) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; exact ⟨κ, κ, κ, st _ _, st _ _, st _ _, by simp; linarith⟩
  | succ j hj ih =>
    intro hjv
    obtain ⟨α, δ₁, δ₂, a1, a2, a3, p⟩ := ih (by omega)
    have e : f j = !f (j + 1) := by simpa using hf (j + 1) (by omega) hjv
    have e' : f (j + 1) = !f j := by rw [e, Bool.not_not]
    rw [Finset.sum_Ico_succ_top hj]
    have b1 : FanSharedSt G B c lo g f 0 v (j + 1) (!f (j + 1)) false (α + rungsRung c lo j + rungsSide c lo (f j) j) := by
      have := fanShared_over H a1 (by omega) false
      rw [Bool.not_not] at this
      rw [← e]; exact this
    have b2 : FanSharedSt G B c lo g f 0 v (j + 1) (!f (j + 1)) false (δ₂ + rungsSide c lo (f j) j) := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hi : f (i + 1) = !f i := by have := hf (i + 1) hj (by omega); rw [Nat.add_sub_cancel] at this; rw [this, Bool.not_not]
      rw [hi] at a3
      have := fanShared_done H a3 (by omega) (Nat.zero_le _) (by omega) false
      rw [← hi] at this
      rw [← e]; exact this
    have b3 : FanSharedSt G B c lo g f 0 v (j + 1) (f (j + 1)) true (α + rungsSide c lo (!f j) j) := by
      rw [e']; exact fanShared_long H a1 (by omega) (Nat.zero_le _) (by omega)
    have b4 : FanSharedSt G B c lo g f 0 v (j + 1) (f (j + 1)) false (δ₁ + rungsRung c lo j + rungsSide c lo (!f j) j) := by
      rw [e']; exact fanShared_over H a2 (by omega) false
    rcases le_total (α + rungsRung c lo j + rungsSide c lo (f j) j) (δ₂ + rungsSide c lo (f j) j) with h | h
    · exact ⟨_, _, _, b1, b3, b4, by linarith⟩
    · exact ⟨_, _, _, b2, b3, b4, by linarith⟩

/-- **The switch.**  Behind column `p` there are a walk on the side of the short link of gap `p` and a walk on the side of its long link, both with nothing left behind.  Twice both cost what the four walks cost, and `2 m`, where `m` is the rung `p` or the long link before it. -/
theorem fanBell_switch (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {u p : ℕ} (hu : 1 ≤ u) (hp : u ≤ p) (hv : p + 1 ≤ K) (hf : ∀ j, u ≤ j → j < p + 1 → f (j - 1) = !f j) {κ : ℝ} (st : ∀ σ d, FanSharedSt G B c lo g f 0 (p + 1) u σ d κ) :
    ∃ A D, FanSharedSt G B c lo g f 0 (p + 1) (p + 1) (f p) false A ∧ FanSharedSt G B c lo g f 0 (p + 1) (p + 1) (!f p) false D ∧ ∀ m, m = rungsRung c lo p ∨ m = rungsSide c lo (!f (p - 1)) (p - 1) →
      2 * A + 2 * D ≤ 4 * κ + 2 * ∑ i ∈ Finset.Ico u (p + 1), (rungsSide c lo (!f i) i + rungsRung c lo i + rungsSide c lo (f i) i) + 2 * m := by
  obtain ⟨α, δ₁, δ₂, a1, a2, a3, q⟩ := fanBell_four H hu hv hf st p hp (Nat.lt_succ_self p)
  rw [Finset.sum_Ico_succ_top hp]
  obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
  have hi : f (i + 1) = !f i := by have := hf (i + 1) hp (by omega); rw [Nat.add_sub_cancel] at this; rw [this, Bool.not_not]
  have b1 : FanSharedSt G B c lo g f 0 (i + 1 + 1) (i + 1 + 1) (f (i + 1)) false (α + rungsRung c lo (i + 1) + rungsSide c lo (f (i + 1)) (i + 1)) := by
    have := fanShared_over H a1 (by omega) false
    rwa [Bool.not_not] at this
  have b2 : FanSharedSt G B c lo g f 0 (i + 1 + 1) (i + 1 + 1) (f (i + 1)) false (δ₂ + rungsSide c lo (f (i + 1)) (i + 1)) := by
    rw [hi] at a3
    have := fanShared_done H a3 (by omega) (Nat.zero_le _) (by omega) false
    rwa [← hi] at this
  have b4 : FanSharedSt G B c lo g f 0 (i + 1 + 1) (i + 1 + 1) (!f (i + 1)) false (δ₁ + rungsRung c lo (i + 1) + rungsSide c lo (!f (i + 1)) (i + 1)) := fanShared_over H a2 (by omega) false
  have b5 : FanSharedSt G B c lo g f 0 (i + 1 + 1) (i + 1 + 1) (!f (i + 1)) false (α + rungsSide c lo (!f (i + 1)) (i + 1) + 2 * rungsRung c lo (i + 1)) := fanShared_along H hlo a1 (by omega) false
  have b6 : FanSharedSt G B c lo g f 0 (i + 1 + 1) (i + 1 + 1) (!f (i + 1)) false (α + rungsSide c lo (!f (i + 1)) (i + 1) + 2 * rungsSide c lo (!f i) i) := by
    have := fanShared_left H hlo a1 (by omega) (Nat.zero_le _) false
    rw [Bool.not_not] at this
    rw [hi] at this ⊢
    exact this
  simp only [Nat.add_sub_cancel]
  obtain ⟨A, c1, c2, c3⟩ : ∃ A, FanSharedSt G B c lo g f 0 (i + 1 + 1) (i + 1 + 1) (f (i + 1)) false A ∧ A ≤ α + rungsRung c lo (i + 1) + rungsSide c lo (f (i + 1)) (i + 1) ∧ A ≤ δ₂ + rungsSide c lo (f (i + 1)) (i + 1) := by
    rcases le_total (α + rungsRung c lo (i + 1) + rungsSide c lo (f (i + 1)) (i + 1)) (δ₂ + rungsSide c lo (f (i + 1)) (i + 1)) with h | h
    · exact ⟨_, b1, le_rfl, h⟩
    · exact ⟨_, b2, h, le_rfl⟩
  obtain ⟨D, d1, d2, d3, d4⟩ : ∃ D, FanSharedSt G B c lo g f 0 (i + 1 + 1) (i + 1 + 1) (!f (i + 1)) false D ∧ D ≤ δ₁ + rungsRung c lo (i + 1) + rungsSide c lo (!f (i + 1)) (i + 1) ∧
      D ≤ α + rungsSide c lo (!f (i + 1)) (i + 1) + 2 * rungsRung c lo (i + 1) ∧ D ≤ α + rungsSide c lo (!f (i + 1)) (i + 1) + 2 * rungsSide c lo (!f i) i := by
    rcases le_total (α + rungsSide c lo (!f (i + 1)) (i + 1) + 2 * rungsRung c lo (i + 1)) (α + rungsSide c lo (!f (i + 1)) (i + 1) + 2 * rungsSide c lo (!f i) i) with h | h
    · rcases le_total (δ₁ + rungsRung c lo (i + 1) + rungsSide c lo (!f (i + 1)) (i + 1)) (α + rungsSide c lo (!f (i + 1)) (i + 1) + 2 * rungsRung c lo (i + 1)) with h' | h'
      · exact ⟨_, b4, le_rfl, h', h'.trans h⟩
      · exact ⟨_, b5, h', le_rfl, h⟩
    · rcases le_total (δ₁ + rungsRung c lo (i + 1) + rungsSide c lo (!f (i + 1)) (i + 1)) (α + rungsSide c lo (!f (i + 1)) (i + 1) + 2 * rungsSide c lo (!f i) i) with h' | h'
      · exact ⟨_, b4, le_rfl, h'.trans h, h'⟩
      · exact ⟨_, b6, h', h, le_rfl⟩
  exact ⟨A, D, c1, d1, fun m hm => by rcases hm with rfl | rfl <;> linarith⟩

/-- **A walk that has nothing left behind, made whole**: it visits all columns before `v`, and the other node of column `v` if the short link before it leads there. -/
theorem fanBell_filled (H : RungsLadder G B K c) {v : ℕ} (hv : 1 ≤ v) (hvK : v ≤ K) {σ : Bool} {κ : ℝ} (h : FanSharedSt G B c lo g f 0 v v σ false κ) :
    ∃ M, LooksWay G B g (c σ v) M ∧ (∀ a, ∀ i < v, c a i ∈ M) ∧ c (f (v - 1)) v ∈ M ∧ walkWeight lo M ≤ κ := by
  obtain ⟨l, X, h1, h2, h3, h4, h5⟩ := h
  have near : ∀ a, ∀ i < v, ∃ w ∈ l, Relation.ReflTransGen (FanSharedLink G B X) (c a i) w := fun a i hi => by
    obtain ⟨w, w1, w2⟩ := h5 a i (Nat.zero_le _) hi
    exact ⟨w, by simpa using w1, w2⟩
  obtain ⟨M, m1, -, m3, m4⟩ := fanShared_fill (fun z => (∃ a, ∃ i < v, z = c a i) ∨ z = c (f (v - 1)) v) X.card X rfl h2 l h1 fun z hz => by
    rcases hz with ⟨a, i, hi, rfl⟩ | rfl
    · exact near a i hi
    · obtain ⟨w, w1, w2⟩ := near (f (v - 1)) (v - 1) (by omega)
      refine ⟨w, w1, Relation.ReflTransGen.head ⟨?_, ?_⟩ w2⟩
      · have := looks_symm (H.side (f (v - 1)) (show v - 1 < K by omega))
        rwa [Nat.sub_add_cancel hv] at this
      · have := h3 (v - 1) (Nat.zero_le _) (by omega)
        rw [Nat.sub_add_cancel hv] at this
        rwa [Sym2.eq_swap]
  exact ⟨M, m1, fun a i hi => m3 _ (Or.inl ⟨a, i, hi, rfl⟩), m3 _ (Or.inr rfl), m4.trans h4⟩

/-- **The start of the four walks**: twice all links before column `u`, and twice all short links up to column `v`. -/
theorem fanBell_begin [Fintype V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {x u v : ℕ} (hx : x ≤ u) (huv : u ≤ v) (hv : v ≤ K) (b σ d : Bool) :
    FanSharedSt G B c lo (c b x) f 0 v u σ d (2 * ∑ i ∈ Finset.range (u + 1), rungsRung c lo i + 2 * ∑ i ∈ Finset.range u, (rungsSide c lo false i + rungsSide c lo true i) + 2 * ∑ i ∈ Finset.range v, rungsSide c lo (f i) i) := by
  obtain ⟨l, l1, l2, l3⟩ := fanBell_start H hlo hx le_rfl (huv.trans hv) b σ
  have s0 : ∀ i < v, 0 ≤ rungsSide c lo (f i) i := fun i hi => (hlo _ _ (H.side _ (by omega))).le
  refine ⟨l, (Finset.range v).image fun i => s(c (f i) i, c (f i) (i + 1)), l1, fun E hE => ?_, fun i _ i2 => Finset.mem_image_of_mem _ (Finset.mem_range.2 i2), ?_, fun a i _ i2 => ⟨_, Or.inl (l2 a i i2.le), Relation.ReflTransGen.refl⟩⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hE
    exact s0 i (Finset.mem_range.1 hi)
  · have := Finset.sum_image_le_of_nonneg (s := Finset.range v) (g := fun i => s(c (f i) i, c (f i) (i + 1))) (f := lo) fun E hE => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hE
      exact s0 i (Finset.mem_range.1 hi)
    have e : ∑ i ∈ Finset.range v, lo s(c (f i) i, c (f i) (i + 1)) = ∑ i ∈ Finset.range v, rungsSide c lo (f i) i := rfl
    linarith

/-- **The core.**  In the gaps and at the rungs `u, …, i + 3` each long link and each rung is used by exactly one of the tours `P` and `Q`; `Q` uses the long link of gap `i + 3` an odd number of times.  The prices there are at least `D`, and the long links do not get shorter.
Then `P` and `Q` together cost more than two least tours, by `D`, up to the price `κ` of a walk through the columns before `u` and the short links. -/
theorem fanBell_core (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {x y u i : ℕ} {b b' : Bool} (hu : 1 ≤ u) (hx : x ≤ u) (hi : u ≤ i) (hy : i + 4 < y) (hyK : y ≤ K) (hf : ∀ j, u ≤ j → j < i + 4 → f (j - 1) = !f j)
    {κ D T : ℝ} (hκ : ∀ σ d, FanSharedSt G B c lo (c b x) f 0 (i + 4) u σ d κ) (hT : ∀ W, ModesTour G B (c b x) (c b' y) W → T ≤ walkWeight lo W) {P Q : List V} (hP : ModesTour G B (c b x) (c b' y) P) (hQ : ModesTour G B (c b x) (c b' y) Q)
    (one : ∀ j, u ≤ j → j < i + 4 → ¬ (longRungsUse c P (some (!f j), j) ≠ 0 ↔ longRungsUse c Q (some (!f j), j) ≠ 0) ∧ ¬ (longRungsUse c P (none, j) ≠ 0 ↔ longRungsUse c Q (none, j) ≠ 0))
    (odd : longRungsUse c Q (some (!f (i + 3)), i + 3) % 2 = 1) (d1 : D ≤ rungsRung c lo (i + 1)) (d2 : D ≤ rungsSide c lo (!f i) i) (mono : ∀ j, i ≤ j → j < i + 3 → rungsSide c lo (!f j) j ≤ rungsSide c lo (!f (j + 1)) (j + 1)) :
    4 * T + 2 * D ≤ 4 * κ + 2 * ∑ j ∈ Finset.Ico u (i + 4), rungsSide c lo (f j) j + 2 * walkWeight lo P + 2 * walkWeight lo Q := by
  have l0 : ∀ j < K, 0 ≤ rungsSide c lo (!f j) j := fun j hj => (hlo _ _ (H.side _ hj)).le
  have r0 : ∀ j ≤ K, 0 ≤ rungsRung c lo j := fun j hj => (hlo _ _ (H.rung false hj)).le
  obtain ⟨A, D', s1, s2, s3⟩ := fanBell_switch H hlo hu (by omega : u ≤ i + 3) (by omega) hf hκ
  obtain ⟨M, m1, m2, m3, m4⟩ := fanBell_filled H (by omega) (by omega) s1
  obtain ⟨N, n1, n2, n3, n4⟩ := fanBell_filled H (by omega) (by omega) s2
  -- the two side links of gap `i + 3`
  have cut : ∀ R, ModesTour G B (c b x) (c b' y) R → (longRungsUse c R (some (f (i + 3)), i + 3) + longRungsUse c R (some (!f (i + 3)), i + 3)) % 2 = 1 := fun R hR => by
    have e : oppositeCut K (fun _ m => m ≤ i + 3) = {(some (f (i + 3)), i + 3), (some (!f (i + 3)), i + 3)} := by
      ext ⟨z, m⟩
      rw [opposite_mem_cut, opposite_links]
      rcases z with _ | z
      · simp [oppositeTail, oppositeHead]
      · simp only [oppositeTail, oppositeHead, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        cases z <;> cases f (i + 3) <;> simp <;> omega
    have h := fanShared_parity H (by omega) hyK hR fun _ m => m ≤ i + 3
    rw [e, Finset.sum_insert (by simp), Finset.sum_singleton] at h
    by_contra h0
    have := (h.1 (by omega)).1 (by omega)
    omega
  have cP := cut P hP
  have cQ := cut Q hQ
  have hP0 : longRungsUse c P (some (!f (i + 3)), i + 3) = 0 := by
    by_contra h0
    exact (one (i + 3) (by omega) (by omega)).1 ⟨fun _ h => by rw [h] at odd; omega, fun _ => h0⟩
  obtain ⟨W, w1, w2⟩ := fanBell_glue (u := u) (f := f) H hlo (by omega : x < i + 3 + 1) (by omega) hyK m1 m2 hP (by rw [Nat.add_sub_cancel]; omega) (by rw [Nat.add_sub_cancel]; omega) fun h => absurd (by rw [Nat.add_sub_cancel]; exact hP0) h
  obtain ⟨W', w1', w2'⟩ := fanBell_glue (u := u) (f := f) H hlo (by omega : x < i + 3 + 1) (by omega) hyK n1 n2 hQ (by rw [Nat.add_sub_cancel]; exact odd) (by rw [Nat.add_sub_cancel, Bool.not_not]; omega) fun _ => by
    rw [Nat.add_sub_cancel] at n3; rw [Bool.not_not]; exact n3
  have t1 := hT W w1
  have t2 := hT W' w1'
  -- what both walks pay in a gap, beyond one passage of each link
  let a : ℕ → ℕ := fun j => longRungsUse c P (some (!f j), j) + longRungsUse c Q (some (!f j), j)
  let r : ℕ → ℕ := fun j => longRungsUse c P (none, j) + longRungsUse c Q (none, j)
  have a1 : ∀ j, u ≤ j → j < i + 4 → 1 ≤ a j ∧ 1 ≤ r j := fun j j1 j2 => by
    have := one j j1 j2
    simp only [a, r]; omega
  let E : ℕ → ℝ := fun j => ((a j : ℝ) - 1) * rungsSide c lo (!f j) j + ((r j : ℝ) - 1) * rungsRung c lo j
  have sa : ∀ j, u ≤ j → j < i + 4 → 0 ≤ ((a j : ℝ) - 1) * rungsSide c lo (!f j) j ∧ 0 ≤ ((r j : ℝ) - 1) * rungsRung c lo j := fun j j1 j2 => by
    obtain ⟨h1, h2⟩ := a1 j j1 j2
    have h1' : (1 : ℝ) ≤ a j := by exact_mod_cast h1
    have h2' : (1 : ℝ) ≤ r j := by exact_mod_cast h2
    exact ⟨mul_nonneg (by linarith) (l0 j (by omega)), mul_nonneg (by linarith) (r0 j (by omega))⟩
  have extra : ∀ j, u ≤ j → j + 1 < i + 4 → ∀ X, X ≤ rungsRung c lo (j + 1) → X ≤ rungsSide c lo (!f j) j → X ≤ rungsSide c lo (!f (j + 1)) (j + 1) → X ≤ E j + E (j + 1) := fun j j1 j2 X x1 x2 x3 => by
    have e : f j = !f (j + 1) := by simpa using hf (j + 1) (by omega) j2
    have o1 := fanShared_change H hyK hP (!f (j + 1)) (j := j) (by omega) (by omega)
    have o2 := fanShared_change H hyK hQ (!f (j + 1)) (j := j) (by omega) (by omega)
    have e' : (!!f (j + 1)) = !f j := by rw [← e]
    rw [e'] at o1 o2
    have p1 := a1 j j1 (by omega)
    have p2 := a1 (j + 1) (by omega) j2
    have q1 := sa j j1 (by omega)
    have q2 := sa (j + 1) (by omega) j2
    have key : ∀ (k : ℕ) (Y : ℝ), 2 ≤ k → 0 ≤ Y → Y ≤ ((k : ℝ) - 1) * Y := fun k Y hk hY => by
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      exact le_mul_of_one_le_left hY (by linarith)
    have or : 2 ≤ r (j + 1) ∨ 2 ≤ a j ∨ 2 ≤ a (j + 1) := by simp only [a, r] at p1 p2 ⊢; omega
    simp only [E]
    rcases or with h | h | h
    · linarith [key _ _ h (r0 (j + 1) (by omega))]
    · linarith [key _ _ h (l0 j (by omega))]
    · linarith [key _ _ h (l0 (j + 1) (by omega))]
  have E0 : ∀ j, u ≤ j → j < i + 4 → 0 ≤ E j := fun j j1 j2 => add_nonneg (sa j j1 j2).1 (sa j j1 j2).2
  have x1 : D ≤ E i + E (i + 1) := extra i hi (by omega) D d1 d2 (d2.trans (mono i le_rfl (by omega)))
  obtain ⟨m, hm, x2⟩ : ∃ m, (m = rungsRung c lo (i + 3) ∨ m = rungsSide c lo (!f (i + 3 - 1)) (i + 3 - 1)) ∧ m ≤ E (i + 2) + E (i + 3) := by
    rcases le_total (rungsRung c lo (i + 3)) (rungsSide c lo (!f (i + 2)) (i + 2)) with h | h
    · exact ⟨_, Or.inl rfl, extra (i + 2) (by omega) (by omega) _ le_rfl h (h.trans (mono (i + 2) (by omega) (by omega)))⟩
    · exact ⟨_, Or.inr rfl, extra (i + 2) (by omega) (by omega) _ h le_rfl (mono (i + 2) (by omega) (by omega))⟩
  have x3 : D + m ≤ ∑ j ∈ Finset.Ico u (i + 3 + 1), E j := by
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega : u ≤ i + 2), Finset.sum_Ico_succ_top (by omega : u ≤ i + 1), Finset.sum_Ico_succ_top hi]
    have : 0 ≤ ∑ j ∈ Finset.Ico u i, E j := Finset.sum_nonneg fun j hj => E0 j (Finset.mem_Ico.1 hj).1 (by have := (Finset.mem_Ico.1 hj).2; omega)
    linarith
  have x4 : ∑ j ∈ Finset.Ico u (i + 3 + 1), ((longRungsUse c P (some (!f j), j) : ℝ) * rungsSide c lo (!f j) j + (longRungsUse c P (none, j) : ℝ) * rungsRung c lo j) + ∑ j ∈ Finset.Ico u (i + 3 + 1), ((longRungsUse c Q (some (!f j), j) : ℝ) * rungsSide c lo (!f j) j + (longRungsUse c Q (none, j) : ℝ) * rungsRung c lo j) =
      ∑ j ∈ Finset.Ico u (i + 3 + 1), E j + ∑ j ∈ Finset.Ico u (i + 3 + 1), (rungsSide c lo (!f j) j + rungsRung c lo j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [E, a, r]; push_cast; ring
  have x5 := s3 m hm
  rw [Finset.sum_add_distrib] at x5
  change _ ≤ 4 * κ + 2 * ∑ j ∈ Finset.Ico u (i + 3 + 1), rungsSide c lo (f j) j + _ + _
  linarith

end Four

/-! ## Growing links: the least walk against any other walk -/

section Rise

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ q C : ℝ} {g e : V} {f : ℕ → Bool} {x y X Y L n : ℕ} {b b' : Bool}

/-- **Growing links in the columns `0, …, Y`**: the longer link of gap `j` and the rung `j` are `q ^ j` up to the factor `C`, the longer links do not get shorter, and the short side changes in every column. -/
structure FanBellRise (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) (q C : ℝ) (Y : ℕ) : Prop where
  link : ∀ j < Y, q ^ j ≤ C * rungsSide c lo (!f j) j ∧ rungsSide c lo (!f j) j ≤ C * q ^ j
  rung : ∀ j ≤ Y, q ^ j ≤ C * rungsRung c lo j ∧ rungsRung c lo j ≤ C * q ^ j
  mono : ∀ j, j + 1 < Y → rungsSide c lo (!f j) j ≤ rungsSide c lo (!f (j + 1)) (j + 1)
  short : ∀ j < Y, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j
  change : ∀ j, 0 < j → j < Y → f (j - 1) = !f j

/-- A geometric sum. -/
theorem fanBell_sum (hq : 1 < q) (u : ℕ) : ∑ i ∈ Finset.range (u + 1), q ^ i ≤ q / (q - 1) * q ^ u := by
  have h := fanVary_geometric hq (u + 1) 0 u
  rw [pow_zero, mul_one] at h
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) h
  rw [ite_eq_left (by have := Finset.mem_range.1 hi; omega)]

omit [DecidableEq V] [Fintype V] in
/-- All links of the first columns together. -/
theorem fanBell_first (d : FanBellRise c lo f q C Y) (hq : 1 < q) (hC : 1 ≤ C) {u : ℕ} (hu : u ≤ Y) :
    2 * ∑ i ∈ Finset.range (u + 1), rungsRung c lo i + 2 * ∑ i ∈ Finset.range u, (rungsSide c lo false i + rungsSide c lo true i) ≤ 6 * C * (q / (q - 1)) * q ^ u := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have s := fanBell_sum hq u
  have a1 : ∑ i ∈ Finset.range (u + 1), rungsRung c lo i ≤ C * ∑ i ∈ Finset.range (u + 1), q ^ i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (d.rung i (by have := Finset.mem_range.1 hi; omega)).2
  have a2 : ∑ i ∈ Finset.range u, (rungsSide c lo false i + rungsSide c lo true i) ≤ 2 * C * ∑ i ∈ Finset.range (u + 1), q ^ i := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ u)) fun i _ _ => by have := p i; positivity)
    have hi := Finset.mem_range.1 hi
    have h1 := d.link i (by omega)
    have h2 := d.short i (by omega)
    cases h : f i <;> simp only [h, Bool.not_false, Bool.not_true] at h1 h2 <;> linarith
  have a3 := mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ C)
  linarith

/-- Two sets of columns that do not meet. -/
theorem fanBell_part (S : Finset ℕ) (p z : ℕ → ℕ) (h : ∀ j ∈ S, ¬ (p j ≠ 0 ∧ z j ≠ 0)) :
    (S.filter fun j => p j ≠ 0).card + (S.filter fun j => z j ≠ 0).card + (S.filter fun j => p j = 0 ∧ z j = 0).card = S.card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := h j hj
  by_cases h1 : p j = 0 <;> by_cases h2 : z j = 0 <;> simp [h1, h2] at this ⊢

omit [Fintype V] in
/-- **At most one link is used by neither walk.**  If two tours share no long link and no rung in `2 N + 1` gaps, then in the first or in the last `N` of them each link is used by exactly one of the tours. -/
theorem fanBell_once (H : RungsLadder G B K c) {N : ℕ} (hY : X + 1 + 2 * N ≤ K) {P Z : List V} (hP : ModesTour G B g e P) (hZ : ModesTour G B g e Z) (h0 : fanSharedBoth c f X (X + 1 + 2 * N) P Z = 0) :
    ∃ u, (u = X + 1 ∨ u = X + 1 + N) ∧ ∀ j, u ≤ j → j < u + N →
      ¬ (longRungsUse c P (some (!f j), j) ≠ 0 ↔ longRungsUse c Z (some (!f j), j) ≠ 0) ∧ ¬ (longRungsUse c P (none, j) ≠ 0 ↔ longRungsUse c Z (none, j) ≠ 0) := by
  have c1 := fanShared_count (f := f) H (by omega : X ≤ X + 1 + 2 * N) hY hP
  have c2 := fanShared_count (f := f) H (by omega : X ≤ X + 1 + 2 * N) hY hZ
  unfold fanSharedBoth at h0
  have h1 := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.eq_zero_of_add_eq_zero_right h0))
  have h2 := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.eq_zero_of_add_eq_zero_left h0))
  have k1 := fanBell_part (Finset.Ico X (X + 1 + 2 * N)) (fun j => longRungsUse c P (some (!f j), j)) (fun j => longRungsUse c Z (some (!f j), j)) fun j hj => h1 hj
  have k2 := fanBell_part (Finset.Ico (X + 1) (X + 1 + 2 * N)) (fun j => longRungsUse c P (none, j)) (fun j => longRungsUse c Z (none, j)) fun j hj => h2 hj
  rw [Nat.card_Ico] at k1 k2
  set NL := (Finset.Ico X (X + 1 + 2 * N)).filter fun j => longRungsUse c P (some (!f j), j) = 0 ∧ longRungsUse c Z (some (!f j), j) = 0 with hNL
  set NR := (Finset.Ico (X + 1) (X + 1 + 2 * N)).filter fun j => longRungsUse c P (none, j) = 0 ∧ longRungsUse c Z (none, j) = 0 with hNR
  have few : NL.card + NR.card ≤ 1 := by omega
  have pick : ∀ u, X + 1 ≤ u → u + N ≤ X + 1 + 2 * N → (∀ j, u ≤ j → j < u + N → ¬ (longRungsUse c P (some (!f j), j) ≠ 0 ↔ longRungsUse c Z (some (!f j), j) ≠ 0) ∧ ¬ (longRungsUse c P (none, j) ≠ 0 ↔ longRungsUse c Z (none, j) ≠ 0)) ∨
      ∃ j, u ≤ j ∧ j < u + N ∧ (j ∈ NL ∨ j ∈ NR) := fun u u1 u2 => by
    by_contra hn
    push Not at hn
    obtain ⟨⟨j, j1, j2, hj⟩, hn⟩ := hn
    obtain ⟨m1, m2⟩ := hn j j1 j2
    have q1 := h1 (Finset.mem_Ico.2 ⟨by omega, by omega⟩ : j ∈ _)
    have q2 := h2 (Finset.mem_Ico.2 ⟨by omega, by omega⟩ : j ∈ _)
    have q3 : ¬ (longRungsUse c P (some (!f j), j) = 0 ∧ longRungsUse c Z (some (!f j), j) = 0) := fun h => m1 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, h⟩)
    have q4 : ¬ (longRungsUse c P (none, j) = 0 ∧ longRungsUse c Z (none, j) = 0) := fun h => m2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, h⟩)
    have := hj (by omega)
    omega
  rcases pick (X + 1) le_rfl (by omega) with h | ⟨i, i1, i2, hi⟩
  · exact ⟨_, Or.inl rfl, h⟩
  rcases pick (X + 1 + N) (by omega) (by omega) with h | ⟨j, j1, j2, hj⟩
  · exact ⟨_, Or.inr rfl, h⟩
  exfalso
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · have := Finset.one_lt_card.2 ⟨i, hi, j, hj, by omega⟩; omega
  · have := Finset.card_pos.2 ⟨i, hi⟩; have := Finset.card_pos.2 ⟨j, hj⟩; omega
  · have := Finset.card_pos.2 ⟨i, hi⟩; have := Finset.card_pos.2 ⟨j, hj⟩; omega
  · have := Finset.one_lt_card.2 ⟨i, hi, j, hj, by omega⟩; omega

/-- **No common link, a dearer walk.**  Links grow up to column `Y = X + 1 + 2 (L + 5)`, `q ^ L ≥ 48 C² q / (q - 1)`; `s` lies up to column `X` and `t` behind column `Y`.  The shorter links are light together.
A tour that shares no long link and no rung of the gaps `X, …, Y - 1` with the least tour is dearer by `q ^ X / (2 C)`. -/
theorem fanBell_dearer (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hq : 1 < q) (hC : 1 ≤ C) (hL : 48 * C ^ 2 * (q / (q - 1)) ≤ q ^ L) (hx : x ≤ X) (hY : X + 1 + 2 * (L + 5) < y) (hy : y ≤ K) (d : FanBellRise c lo f q C (X + 1 + 2 * (L + 5)))
    (hS : 20 * C * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ≤ q ^ X) {P Z : List V} (hP : ModesTour G B (c b x) (c b' y) P) (hmin : ∀ Q, ModesTour G B (c b x) (c b' y) Q → walkWeight lo P ≤ walkWeight lo Q) (hZ : ModesTour G B (c b x) (c b' y) Z)
    (h0 : fanSharedBoth c f X (X + 1 + 2 * (L + 5)) P Z = 0) : walkWeight lo P + q ^ X / (2 * C) ≤ walkWeight lo Z := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have C0 : 0 < C := by linarith
  obtain ⟨u, hu, one⟩ := fanBell_once H (by omega) hP hZ h0
  have u1 : X + 1 ≤ u := by omega
  have u2 : u + (L + 5) ≤ X + 1 + 2 * (L + 5) := by omega
  -- one long link is used an odd number of times
  obtain ⟨i, i1, i2, hi⟩ : ∃ i, u + L ≤ i ∧ i + 4 ≤ u + (L + 5) ∧ (longRungsUse c P (some (!f (i + 3)), i + 3) % 2 = 1 ∨ longRungsUse c Z (some (!f (i + 3)), i + 3) % 2 = 1) := by
    by_contra hn
    push Not at hn
    have n1 := hn (u + L) le_rfl (by omega)
    have n2 := hn (u + L + 1) (by omega) (by omega)
    have o1 := fanShared_change H hy hP (!f (u + L + 3 + 1)) (j := u + L + 3) (by omega) (by omega)
    have o2 := fanShared_change H hy hZ (!f (u + L + 3 + 1)) (j := u + L + 3) (by omega) (by omega)
    have e : f (u + L + 3) = !f (u + L + 3 + 1) := by simpa using d.change (u + L + 3 + 1) (by omega) (by omega)
    have e' : (!!f (u + L + 3 + 1)) = !f (u + L + 3) := by rw [← e]
    rw [e'] at o1 o2
    rw [show u + L + 1 + 3 = u + L + 3 + 1 by omega] at n2
    have := (one (u + L + 3 + 1) (by omega) (by omega)).2
    omega
  -- the start
  let κ := 2 * ∑ i ∈ Finset.range (u + 1), rungsRung c lo i + 2 * ∑ i ∈ Finset.range u, (rungsSide c lo false i + rungsSide c lo true i) + 2 * ∑ j ∈ Finset.range (i + 4), rungsSide c lo (f j) j
  have hκ : ∀ σ d, FanSharedSt G B c lo (c b x) f 0 (i + 4) u σ d κ := fun σ d => fanBell_begin H hlo (by omega) (by omega) (by omega) b σ d
  have m0 : ∀ j < K, 0 ≤ fanTwoGatesMin c lo j := fun j hj => le_min (hlo _ _ (H.side false hj)).le (hlo _ _ (H.side true hj)).le
  set S := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hSdef
  have S1 : ∑ j ∈ Finset.range (i + 4), rungsSide c lo (f j) j ≤ S := by
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega : i + 4 ≤ K)) fun j hj _ => m0 j (Finset.mem_range.1 hj))
    have := d.short j (by have := Finset.mem_range.1 hj; omega)
    unfold fanTwoGatesMin
    cases h : f j <;> simp only [h, Bool.not_false, Bool.not_true] at this ⊢
    · exact le_min le_rfl this
    · exact le_min this le_rfl
  have S2 : ∑ j ∈ Finset.Ico u (i + 4), rungsSide c lo (f j) j ≤ ∑ j ∈ Finset.range (i + 4), rungsSide c lo (f j) j :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2) fun j hj _ => (hlo _ _ (H.side _ (by have := Finset.mem_range.1 hj; omega))).le
  have F := fanBell_first d hq hC (by omega : u ≤ X + 1 + 2 * (L + 5))
  -- prices near the end of the four walks
  have w1 : q ^ i / C ≤ rungsRung c lo (i + 1) := by
    rw [div_le_iff₀ C0]
    have := (d.rung (i + 1) (by omega)).1
    have : q ^ i ≤ q ^ (i + 1) := pow_le_pow_right₀ hq.le (Nat.le_succ i)
    linarith
  have w2 : q ^ i / C ≤ rungsSide c lo (!f i) i := by
    rw [div_le_iff₀ C0]; linarith [(d.link i (by omega)).1]
  have core : 4 * walkWeight lo P + 2 * (q ^ i / C) ≤ 4 * κ + 2 * ∑ j ∈ Finset.Ico u (i + 4), rungsSide c lo (f j) j + 2 * walkWeight lo P + 2 * walkWeight lo Z := by
    have hf : ∀ j, u ≤ j → j < i + 4 → f (j - 1) = !f j := fun j j1 j2 => d.change j (by omega) (by omega)
    have mono : ∀ j, i ≤ j → j < i + 3 → rungsSide c lo (!f j) j ≤ rungsSide c lo (!f (j + 1)) (j + 1) := fun j _ j2 => d.mono j (by omega)
    rcases hi with hi | hi
    · have := fanBell_core H hlo (by omega) (by omega) (by omega : u ≤ i) (by omega) hy hf hκ hmin hZ hP (fun j j1 j2 => by have := one j j1 (by omega); exact ⟨fun h => this.1 h.symm, fun h => this.2 h.symm⟩) hi w1 w2 mono
      linarith
    · exact fanBell_core H hlo (by omega) (by omega) (by omega : u ≤ i) (by omega) hy hf hκ hmin hP hZ (fun j j1 j2 => one j j1 (by omega)) hi w1 w2 mono
  -- the constants
  have t1 : 12 * C * (q / (q - 1)) * q ^ u ≤ q ^ i / (4 * C) := by
    rw [le_div_iff₀ (by positivity)]
    calc 12 * C * (q / (q - 1)) * q ^ u * (4 * C) = 48 * C ^ 2 * (q / (q - 1)) * q ^ u := by ring
      _ ≤ q ^ L * q ^ u := mul_le_mul_of_nonneg_right hL (p u).le
      _ = q ^ (u + L) := by rw [pow_add]; ring
      _ ≤ q ^ i := pow_le_pow_right₀ hq.le i1
  have t2 : q ^ X ≤ q ^ i := pow_le_pow_right₀ hq.le (by omega)
  have t3 : 5 * S ≤ q ^ X / (4 * C) := by rw [le_div_iff₀ (by positivity)]; linarith
  have t4 : q ^ X / (4 * C) ≤ q ^ i / (4 * C) := div_le_div_of_nonneg_right t2 (by positivity)
  have e1 : q ^ i / C = 4 * (q ^ i / (4 * C)) := by field_simp
  have e2 : q ^ X / (2 * C) = 2 * (q ^ X / (4 * C)) := by field_simp; norm_num
  have k1 : κ ≤ 6 * C * (q / (q - 1)) * q ^ u + 2 * S := by simp only [κ]; linarith
  rw [e1] at core
  rw [e2]
  linarith

/-- **A walk that gains without looking**: one tour that is good enough for all weights. -/
def FanBellFixed (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (θ : ℝ) (g e : V) (γ : ℝ) : Prop :=
  ∃ P, ModesTour G B g e P ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w P + γ ≤ θ * walkWeight w Z

omit [DecidableEq V] [Fintype V] in
/-- It may be read backwards. -/
theorem FanBellFixed.symm {γ : ℝ} (h : FanBellFixed G B lo θ g e γ) : FanBellFixed G B lo θ e g γ := by
  obtain ⟨P, hP, h⟩ := h
  refine ⟨P.reverse, fanShared_reverse hP, fun w hw Z hZ => ?_⟩
  have := h w hw Z.reverse (fanShared_reverse hZ)
  rw [looks_reverse] at this ⊢
  exact this

omit [DecidableEq V] [Fintype V] in
/-- It is a plan with a gain. -/
theorem FanBellFixed.gain {γ : ℝ} (h : FanBellFixed G B lo θ g e γ) : FanChangeGain G B lo θ g e γ := by
  obtain ⟨P, hP, h⟩ := h
  exact ⟨fun _ => P, modes_online_const P, fun _ => hP, h⟩

/-- **Following the least walk through growing links gains** a part of the links at the end of the window. -/
theorem fanBell_fixed (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hq : 1 < q) (hC : 1 ≤ C) (hL : 48 * C ^ 2 * (q / (q - 1)) ≤ q ^ L) (hx : x ≤ X) (hY : X + 1 + 2 * (L + 5) < y) (hy : y ≤ K)
    (d : FanBellRise c lo f q C (X + 1 + 2 * (L + 5))) (hS : 20 * C * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ≤ q ^ X) (b b' : Bool) : FanBellFixed G B lo θ (c b x) (c b' y) (q ^ X / (2 * C)) := by
  have C0 : 0 < C := by linarith
  have pX : 0 < q ^ X := pow_pos (by linarith) X
  have g0 : 0 < q ^ X / (2 * C) := by positivity
  have e1 : q ^ X / C = 2 * (q ^ X / (2 * C)) := by field_simp
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H b b' (by omega : x ≤ K) hy) hlo
  refine ⟨P, hP, fun w hw Z hZ => ?_⟩
  have z1 := hmin Z hZ
  have z2 := fanSizes_low hw hZ
  by_cases h0 : fanSharedBoth c f X (X + 1 + 2 * (L + 5)) P Z = 0
  · have a1 := fanBell_dearer H hlo hq hC hL hx hY hy d hS hP hmin hZ h0
    have a2 := walkWeight_le_mul (c := θ) (fun x y h => (hw x y h).2) P hP.chain
    have a3 := mul_le_mul_of_nonneg_left (a1.trans z2) (by linarith : 0 ≤ θ)
    have a4 : 1 * (q ^ X / (2 * C)) ≤ θ * (q ^ X / (2 * C)) := mul_le_mul_of_nonneg_right (by linarith) g0.le
    linarith
  · have low : ∀ j, X ≤ j → ∀ r, q ^ j ≤ C * r → q ^ X / C ≤ r := fun j hj r hr => by
      rw [div_le_iff₀ C0]
      linarith [pow_le_pow_right₀ hq.le hj]
    have a1 := fanShared_gain (θ := θ) (w := w) (x := X) (y := X + 1 + 2 * (L + 5)) (f := f) (D := q ^ X / C) H (by linarith) hw (by omega) (fun j j1 j2 => low j j1 _ (d.link j j2).1) (fun j j1 j2 => low j j1.le _ (d.rung j j2.le).1) hP hZ
    have a2 : (1 : ℝ) ≤ fanSharedBoth c f X (X + 1 + 2 * (L + 5)) P Z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ q ^ X / C)
    have a4 := mul_le_mul (by linarith : 2 / 3 ≤ θ - 1) a3 (by positivity) (by linarith)
    have a5 := mul_le_mul_of_nonneg_left z1 (by linarith : 0 ≤ θ)
    rw [e1] at a1 a4
    linarith

/-- **Growing links, a plan in both directions.**  `A q ^ X` bounds twice all links. -/
theorem fanBell_rise (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hq : 1 < q) (hC : 1 ≤ C) (hL : 48 * C ^ 2 * (q / (q - 1)) ≤ q ^ L) (hx : x ≤ X) (hY : X + 1 + 2 * (L + 5) < y) (hy : y ≤ K)
    (d : FanBellRise c lo f q C (X + 1 + 2 * (L + 5))) {A : ℝ} (hA : 1 ≤ A) (hT : 2 * ∑ i ∈ Finset.range (K + 1), rungsRung c lo i + 2 * ∑ i ∈ Finset.range K, (rungsSide c lo false i + rungsSide c lo true i) ≤ A * q ^ X) (b b' : Bool) :
    (∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / (2 * (60 * 10 ^ 175 * C * A))) W) ∧ ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b' y) (c b x) (θ - 1 / (2 * (60 * 10 ^ 175 * C * A))) W := by
  have C0 : 0 < C := by linarith
  have pX : 0 < q ^ X := pow_pos (by linarith) X
  have hx' : x ≤ K := by omega
  have N1 : (1 : ℝ) ≤ 10 ^ 175 := one_le_pow₀ (by norm_num)
  have key : FanChangeGain G B lo θ (c b x) (c b' y) (q ^ X / (60 * 10 ^ 175 * C)) ∧ FanChangeGain G B lo θ (c b' y) (c b x) (q ^ X / (60 * 10 ^ 175 * C)) := by
    by_cases hS : 20 * C * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ≤ q ^ X
    · have h := fanBell_fixed H h1 hlo hq hC hL hx hY hy d hS b b'
      have : q ^ X / (60 * 10 ^ 175 * C) ≤ q ^ X / (2 * C) := by
        generalize (10 : ℝ) ^ 175 = N at N1
        exact div_le_div_of_nonneg_left pX.le (by positivity) (mul_le_mul_of_nonneg_right (by linarith) C0.le)
      exact ⟨h.gain.mono this, h.symm.gain.mono this⟩
    · have S0 := not_le.1 hS
      have weak : q ^ X / (60 * 10 ^ 175 * C) ≤ (∑ n ∈ Finset.range K, fanTwoGatesMin c lo n) / (3 * 10 ^ 175) := by
        generalize (10 : ℝ) ^ 175 = N at N1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left S0.le (by linarith : 0 ≤ 3 * N)
        linarith
      exact ⟨FanChangeGain.mono (fanSides_gain H h1 h2 hlo (H.node b hx') (H.node b' hy)) weak, FanChangeGain.mono (fanSides_gain H h1 h2 hlo (H.node b' hy) (H.node b hx')) weak⟩
  have fin : ∀ g e, g ∈ B → e ∈ B → (∃ l, ModesTour G B g e l) → FanChangeGain G B lo θ g e (q ^ X / (60 * 10 ^ 175 * C)) → ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / (2 * (60 * 10 ^ 175 * C * A))) W := fun g e _ _ hl h => by
    obtain ⟨P, hP, hmin⟩ := chords_shortest hl hlo
    have a1 := (fanBell_least H hlo hP hmin).trans hT
    refine fanWays_of_gain h2 (by linarith) hlo ?_ hP (a1.trans_eq ?_) h
    · have : 1 ≤ C * A := one_le_mul_of_one_le_of_one_le hC hA
      nlinarith
    · field_simp
  exact ⟨fin _ _ (H.node b hx') (H.node b' hy) (fanGate_tour H b b' hx' hy) key.1, fin _ _ (H.node b' hy) (H.node b hx') (fanGate_tour H b' b hy hx') key.2⟩

end Rise

/-! ## Links that grow to the middle and then shrink -/

section Bell

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {n : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ q C : ℝ} {f : ℕ → Bool} {x y : ℕ} {b b' : Bool}

/-- **A bell**: up to the factor `C` the rung `i` is `q ^ min(i, n - i)` and the longer link of gap `j` is `q ^ min(j, n - 1 - j)`; the longer links do not get shorter towards the middle; the short side changes in every column.  (Read from right to left it is a bell again.) -/
structure FanBell (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) (q C : ℝ) (n : ℕ) : Prop where
  link : ∀ j < n, q ^ min j (n - 1 - j) ≤ C * rungsSide c lo (!f j) j ∧ rungsSide c lo (!f j) j ≤ C * q ^ min j (n - 1 - j)
  rung : ∀ i ≤ n, q ^ min i (n - i) ≤ C * rungsRung c lo i ∧ rungsRung c lo i ≤ C * q ^ min i (n - i)
  up : ∀ j, j + 1 < n / 2 → rungsSide c lo (!f j) j ≤ rungsSide c lo (!f (j + 1)) (j + 1)
  down : ∀ j, n - n / 2 ≤ j → j + 1 < n → rungsSide c lo (!f (j + 1)) (j + 1) ≤ rungsSide c lo (!f j) j
  short : ∀ j < n, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j
  change : ∀ j, 0 < j → j < n → f (j - 1) = !f j

omit [DecidableEq V] [Fintype V] in
/-- Read from right to left. -/
theorem FanBell.turn (d : FanBell c lo f q C n) : FanBell (fun a j => c a (n - j)) lo (fun j => f (n - 1 - j)) q C n := by
  have side : ∀ a, ∀ j < n, rungsSide (fun a j => c a (n - j)) lo a j = rungsSide c lo a (n - 1 - j) := fun a j hj => fanApart_turned_side c lo a hj
  refine ⟨fun j hj => ?_, fun i hi => ?_, fun j hj => ?_, fun j j1 j2 => ?_, fun j hj => ?_, fun j j1 j2 => ?_⟩
  · have h := d.link (n - 1 - j) (by omega)
    rw [side _ j hj]
    rwa [show min (n - 1 - j) (n - 1 - (n - 1 - j)) = min j (n - 1 - j) by omega] at h
  · have h := d.rung (n - i) (by omega)
    rwa [show min (n - i) (n - (n - i)) = min i (n - i) by omega] at h
  · have h := d.down (n - 1 - (j + 1)) (by omega) (by omega)
    rw [side _ j (by omega), side _ (j + 1) (by omega)]
    rwa [show n - 1 - (j + 1) + 1 = n - 1 - j by omega] at h
  · have h := d.up (n - 1 - (j + 1)) (by omega)
    rw [side _ j (by omega), side _ (j + 1) (by omega)]
    rwa [show n - 1 - (j + 1) + 1 = n - 1 - j by omega] at h
  · rw [side _ j hj, side _ j hj]; exact d.short _ (by omega)
  · have h := d.change (n - 1 - j + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    change f (n - 1 - (j - 1)) = !f (n - 1 - j)
    rw [show n - 1 - (j - 1) = n - 1 - j + 1 by omega, h, Bool.not_not]

omit [DecidableEq V] [Fintype V] in
/-- The left half has growing links. -/
theorem FanBell.rise (d : FanBell c lo f q C n) {Y : ℕ} (hY : Y ≤ n / 2) : FanBellRise c lo f q C Y := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => d.up j (by omega), fun j hj => d.short j (by omega), fun j j1 j2 => d.change j j1 (by omega)⟩
  · have h := d.link j (by omega)
    rwa [show min j (n - 1 - j) = j by omega] at h
  · have h := d.rung j (by omega)
    rwa [show min j (n - j) = j by omega] at h

/-- The powers of a bell together. -/
theorem fanBell_powers (hq : 1 < q) (m : ℕ) : ∑ i ∈ Finset.range (m + 1), q ^ min i (m - i) ≤ 2 * (q / (q - 1)) * q ^ (m / 2) := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have h := fanVary_geometric hq (m + 1) 0 (m / 2)
  rw [pow_zero, mul_one] at h
  set g : ℕ → ℝ := fun i => if i + 0 ≤ m / 2 then q ^ i else 0 with hg
  have g0 : ∀ i, 0 ≤ g i := fun i => by simp only [hg]; split_ifs; exacts [(p i).le, le_rfl]
  have r : ∑ i ∈ Finset.range (m + 1), g (m - i) = ∑ i ∈ Finset.range (m + 1), g i := by simpa using Finset.sum_range_reflect g (m + 1)
  have a : ∑ i ∈ Finset.range (m + 1), q ^ min i (m - i) ≤ ∑ i ∈ Finset.range (m + 1), (g i + g (m - i)) := Finset.sum_le_sum fun i hi => by
    have hi := Finset.mem_range.1 hi
    rcases le_total i (m - i) with h' | h'
    · rw [min_eq_left h']
      have : g i = q ^ i := ite_eq_left (by omega)
      linarith [g0 (m - i)]
    · rw [min_eq_right h']
      have : g (m - i) = q ^ (m - i) := ite_eq_left (by omega)
      linarith [g0 i]
  rw [Finset.sum_add_distrib, r] at a
  linarith

omit [DecidableEq V] [Fintype V] in
/-- All links of a bell together. -/
theorem fanBell_all (d : FanBell c lo f q C n) (hq : 1 < q) (hC : 1 ≤ C) :
    2 * ∑ i ∈ Finset.range (n + 1), rungsRung c lo i + 2 * ∑ i ∈ Finset.range n, (rungsSide c lo false i + rungsSide c lo true i) ≤ 12 * C * (q / (q - 1)) * q ^ (n / 2) := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have t0 : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  have C0 : 0 < C := by linarith
  have a1 : ∑ i ∈ Finset.range (n + 1), rungsRung c lo i ≤ C * (2 * (q / (q - 1)) * q ^ (n / 2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fanBell_powers hq n) C0.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (d.rung i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2
  have a2 : ∑ i ∈ Finset.range n, (rungsSide c lo false i + rungsSide c lo true i) ≤ 2 * C * (2 * (q / (q - 1)) * q ^ (n / 2)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.range_zero, Finset.sum_empty]; have := p (0 / 2); positivity
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have b1 := fanBell_powers hq m
    have b2 : q ^ (m / 2) ≤ q ^ ((m + 1) / 2) := pow_le_pow_right₀ hq.le (by omega)
    have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 2 * (q / (q - 1)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b1.trans b3) (by positivity : 0 ≤ 2 * C))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have h1 := (d.link i hi).2
    have h2 := d.short i hi
    rw [Nat.add_sub_cancel] at h1
    cases h : f i <;> simp only [h, Bool.not_false, Bool.not_true] at h1 h2 <;> linarith
  linarith

/-- **Both ends far on the left**: they are near to each other against every tour. -/
theorem fanBell_tail (H : RungsLadder G B n c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hq : 1 < q) (hC : 1 ≤ C) (d : FanBell c lo f q C n) {M : ℕ} (hM : 120 * C ^ 2 * (q / (q - 1)) * q * 10 ^ 1000 ≤ q ^ M)
    (hxy : x ≤ y) (hy : y + M + 1 ≤ n / 2) (b b' : Bool) : (∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ 1000 / 2) W) ∧ ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b' y) (c b x) (θ - 1 / 10 ^ 1000 / 2) W := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have C0 : 0 < C := by linarith
  have q0 : 0 < q := by linarith
  have t0 : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  have F := fanBell_first (d.rise le_rfl) hq hC (by omega : y ≤ n / 2)
  obtain ⟨h, hh⟩ : ∃ h, n / 2 = h + 1 := ⟨n / 2 - 1, by omega⟩
  -- every tour is dear
  have tour : ∀ g e Q, ModesTour G B g e Q → q ^ h / C ≤ walkWeight lo Q := fun g e Q hQ => by
    have e1 : q ^ h ≤ q ^ (h + 1) := pow_le_pow_right₀ hq.le (Nat.le_succ h)
    refine fanVary_pay (f := f) (h := h) H hlo (by omega) ?_ ?_ ?_ hQ <;> rw [div_le_iff₀ C0]
    · have := (d.rung (h + 1) (by omega)).1
      rw [show min (h + 1) (n - (h + 1)) = h + 1 by omega] at this
      linarith
    · have := (d.link h (by omega)).1
      rw [show min h (n - 1 - h) = h by omega] at this
      linarith
    · have := (d.link (h + 1) (by omega)).1
      have e2 : q ^ h ≤ q ^ min (h + 1) (n - 1 - (h + 1)) := pow_le_pow_right₀ hq.le (by omega)
      linarith
  have small : 6 * C * (q / (q - 1)) * q ^ y ≤ 1 / 10 ^ 1000 / 20 * (q ^ h / C) := by
    have N0 : (0 : ℝ) < 10 ^ 1000 := by positivity
    generalize (10 : ℝ) ^ 1000 = N at N0 hM
    have e1 : q ^ y * q ^ M ≤ q ^ h := by rw [← pow_add]; exact pow_le_pow_right₀ hq.le (by omega)
    have e2 : 120 * C ^ 2 * (q / (q - 1)) * N ≤ q ^ M := le_trans (le_mul_of_one_le_right (by positivity) hq.le) (by linarith)
    have e3 := mul_le_mul_of_nonneg_left e2 (p y).le
    rw [show 1 / N / 20 * (q ^ h / C) = q ^ h / (20 * N * C) by field_simp, le_div_iff₀ (by positivity)]
    linarith
  have κ0 : (0 : ℝ) < 1 / 10 ^ 1000 := by positivity
  have hx' : x ≤ n := by omega
  have hy' : y ≤ n := by omega
  obtain ⟨l, l1, -, l3⟩ := fanBell_start H hlo hxy le_rfl hy' b b'
  obtain ⟨l', l1', -, l3'⟩ := fanBell_start H hlo le_rfl hxy hy' b' b
  have near : ∀ Z g e, walkWeight lo Z ≤ 2 * ∑ i ∈ Finset.range (y + 1), rungsRung c lo i + 2 * ∑ i ∈ Finset.range y, (rungsSide c lo false i + rungsSide c lo true i) → ∀ Q, ModesTour G B g e Q → walkWeight lo Z ≤ 1 / 10 ^ 1000 / 20 * walkWeight lo Q := fun Z g e hZ Q hQ =>
    (hZ.trans (F.trans small)).trans (mul_le_mul_of_nonneg_left (tour g e Q hQ) (div_nonneg κ0.le (by norm_num)))
  exact ⟨fanEnds_near h2 κ0 hlo (fanEnds_closed H h1 h2 hlo b hx') l1 (near l _ _ l3), fanEnds_near h2 κ0 hlo (fanEnds_closed H h1 h2 hlo b' hy') l1' (near l' _ _ l3')⟩

/-- **A long way up between the ends**: `2 (L + 5) + 1` growing gaps behind `s`, and `t` not far on the left. -/
theorem fanBell_climb (H : RungsLadder G B n c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hq : 1 < q) (hC : 1 ≤ C) (d : FanBell c lo f q C n) {L M : ℕ} (hL : 48 * C ^ 2 * (q / (q - 1)) ≤ q ^ L)
    (hx : x + (1 + 2 * (L + 5)) ≤ min (n / 2) (y - 1)) (hM : n / 2 ≤ y + M) (hy : y ≤ n) (b b' : Bool) :
    (∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / (2 * (60 * 10 ^ 175 * C * (12 * C * (q / (q - 1)) * q ^ (M + 1 + (1 + 2 * (L + 5))))))) W) ∧
      ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b' y) (c b x) (θ - 1 / (2 * (60 * 10 ^ 175 * C * (12 * C * (q / (q - 1)) * q ^ (M + 1 + (1 + 2 * (L + 5))))))) W := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have t1 : 1 ≤ q / (q - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  obtain ⟨X, hX⟩ : ∃ X, min (n / 2) (y - 1) = X + 1 + 2 * (L + 5) := ⟨min (n / 2) (y - 1) - (1 + 2 * (L + 5)), by omega⟩
  refine fanBell_rise H h1 h2 hlo hq hC hL (X := X) (by omega) (by omega) hy (d.rise (by omega)) ?_ ?_ b b'
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) t1) (one_le_pow₀ hq.le)
  · refine (fanBell_all d hq hC).trans ?_
    rw [mul_assoc (12 * C * (q / (q - 1))), ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le (by omega)) (by positivity)

/-- **A plan for every bell**: one gain for all lengths, all shorter links and all pairs of ends. -/
theorem fanBell_plan (hq : 1 < q) (hC : 1 ≤ C) : ∃ η : ℝ, 0 < η ∧ ∀ {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {n : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {f : ℕ → Bool}, RungsLadder G B n c → 5 / 3 ≤ θ → θ ≤ 2 →
    (∀ a b, BranchLink G B a b → 0 < lo s(a, b)) → FanBell c lo f q C n → ∀ {x y : ℕ}, x ≤ n → y ≤ n → ∀ b b' : Bool, ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - η) W := by
  have t0 : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  have C0 : 0 < C := by linarith
  have q0 : 0 < q := by linarith
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (48 * C ^ 2 * (q / (q - 1))) hq
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (120 * C ^ 2 * (q / (q - 1)) * q * 10 ^ 1000) hq
  obtain ⟨η₁, e1⟩ : ∃ η₁ : ℝ, η₁ = 1 / 10 ^ (1218 * (2 * (1 + 2 * (L + 5)) + 1) + 3700) := ⟨_, rfl⟩
  obtain ⟨η₂, e2⟩ : ∃ η₂ : ℝ, η₂ = 1 / 10 ^ 1000 / 2 := ⟨_, rfl⟩
  obtain ⟨η₃, e3⟩ : ∃ η₃ : ℝ, η₃ = 1 / (2 * (60 * 10 ^ 175 * C * (12 * C * (q / (q - 1)) * q ^ (M + 1 + (1 + 2 * (L + 5)))))) := ⟨_, rfl⟩
  have p1 : 0 < η₁ := by rw [e1]; positivity
  have p2 : 0 < η₂ := by rw [e2]; positivity
  have p3 : 0 < η₃ := by rw [e3]; positivity
  refine ⟨min η₁ (min η₂ η₃), lt_min p1 (lt_min p2 p3), ?_⟩
  intro V _ _ G B n c lo θ f H h1 h2 hlo d
  have m1 : min η₁ (min η₂ η₃) ≤ η₁ := min_le_left _ _
  have m2 : min η₁ (min η₂ η₃) ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min η₁ (min η₂ η₃) ≤ η₃ := (min_le_right _ _).trans (min_le_right _ _)
  generalize min η₁ (min η₂ η₃) = η at m1 m2 m3
  -- the ends in order
  have key : ∀ {x y : ℕ}, x ≤ y → y ≤ n → ∀ b b' : Bool, (∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - η) W) ∧ ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b' y) (c b x) (θ - η) W := by
    intro x y hxy hy b b'
    have up : ∀ {η' : ℝ} {g e : V}, η ≤ η' → (∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η') W) → ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := fun h => fanWays_mono hlo (by linarith)
    have ex : n - (n - x) = x := by omega
    have ey : n - (n - y) = y := by omega
    by_cases k1 : y ≤ x + (2 * (1 + 2 * (L + 5)) + 1)
    · have few : ∀ i k, min i k = x → max i k = y → ((Finset.Ico (min i k + 1) (max i k)).filter fun j => f (j - 1) ≠ f j).card ≤ 2 * (1 + 2 * (L + 5)) + 1 := fun i k h h' =>
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico, h, h']; omega)
      have sh : ∀ j, j < y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j := fun j hj => d.short j (by omega)
      exact ⟨up (m1.trans e1.le) (fanMany_plan H h1 h2 hlo _ (hxy.trans hy) hy b b' f (fun j _ j2 => sh j (by rwa [max_eq_right hxy] at j2)) (few x y (min_eq_left hxy) (max_eq_right hxy))),
        up (m1.trans e1.le) (fanMany_plan H h1 h2 hlo _ hy (hxy.trans hy) b' b f (fun j _ j2 => sh j (by rwa [max_eq_left hxy] at j2)) (few y x (min_eq_right hxy) (max_eq_left hxy)))⟩
    by_cases k2 : y + M + 1 ≤ n / 2
    · obtain ⟨r1, r2⟩ := fanBell_tail H h1 h2 hlo hq hC d hM.le hxy k2 b b'
      exact ⟨up (m2.trans e2.le) r1, up (m2.trans e2.le) r2⟩
    by_cases k3 : n - x + M + 1 ≤ n / 2
    · obtain ⟨r1, r2⟩ := fanBell_tail H.turn h1 h2 hlo hq hC d.turn hM.le (by omega : n - y ≤ n - x) k3 b' b
      simp only [ex, ey] at r1 r2
      exact ⟨up (m2.trans e2.le) r2, up (m2.trans e2.le) r1⟩
    by_cases k4 : x + (1 + 2 * (L + 5)) ≤ min (n / 2) (y - 1)
    · obtain ⟨r1, r2⟩ := fanBell_climb (M := M) H h1 h2 hlo hq hC d hL.le k4 (by omega) hy b b'
      exact ⟨up (m3.trans e3.le) r1, up (m3.trans e3.le) r2⟩
    · obtain ⟨r1, r2⟩ := fanBell_climb (M := M) H.turn h1 h2 hlo hq hC d.turn hL.le (by omega : n - y + (1 + 2 * (L + 5)) ≤ min (n / 2) (n - x - 1)) (by omega) (by omega) b' b
      simp only [ex, ey] at r1 r2
      exact ⟨up (m3.trans e3.le) r2, up (m3.trans e3.le) r1⟩
  intro x y hx hy b b'
  rcases le_total x y with h | h
  · exact (key h hy b b').1
  · exact (key h hx b' b).2

/-- **Links `q ^ min(j, n - j)` with a change in every column, any `q > 1`** (item (1) of the task): rungs between `q ^ min(i, n - i) / C` and `C q ^ min(i, n - i)`, shorter links of any size up to the longer one, `s` and `t` any two nodes.
The gain `10 ^ -E` depends on `q` and `C`, not on the length `n`, the rungs, the shorter links, `s`, `t` or `θ`. -/
theorem fanBell_ratio (hq : 1 < q) (hC : 1 ≤ C) : ∃ E : ℕ, ∀ (n : ℕ) (θ : ℝ) (r σ : ℕ → ℝ), (∀ i, q ^ min i (n - i) / C ≤ r i ∧ r i ≤ C * q ^ min i (n - i)) → (∀ j, 0 < σ j ∧ σ j ≤ q ^ min j (n - j)) → 5 / 3 ≤ θ → θ ≤ 2 →
    ∀ f : ℕ → Bool, (∀ j, 0 < j → j < n → f (j - 1) ≠ f j) → ∀ (b b' : Bool) (x y : ℕ), x ≤ n → y ≤ n → (b, x) ≠ (b', y) →
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else q ^ min j (n - j)) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then q ^ min j (n - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ E)) J ≤ min θ 2 - 1 / 10 ^ E := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have C0 : 0 < C := by linarith
  obtain ⟨η, η0, plan⟩ := fanBell_plan (q := q) (C := C * q) hq (one_le_mul_of_one_le_of_one_le hC hq.le)
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt (1 / η) (by norm_num : (1 : ℝ) < 10)
  have hE' : 1 / 10 ^ (E + 1) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ η0] at hE
    have : (10 : ℝ) ^ E ≤ 10 ^ (E + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ E)
    have := mul_le_mul_of_nonneg_left this η0.le
    linarith
  refine ⟨E + 1, fun n θ r σ hr hσ h1 h2 f hf b b' x y hx hy hne => ?_⟩
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (fun i => (div_pos (p _) C0).trans_le (hr i).1) (α := fun j => if f j then q ^ min j (n - j) else σ j) (β := fun j => if f j then σ j else q ^ min j (n - j)) (fun j => by
    split_ifs
    exacts [p _, (hσ j).1]) (fun j => by
    split_ifs
    exacts [(hσ j).1, p _]) (by linarith : 1 ≤ θ) hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have a1 : ∀ j < n, rungsSide c I'.lo (!f j) j = q ^ min j (n - j) := fun j hj => by
    cases h : f j
    · rw [Bool.not_false, e2 j hj]; simp [h]
    · rw [Bool.not_true, e3 j hj]; simp [h]
  have a2 : ∀ j < n, rungsSide c I'.lo (f j) j = σ j := fun j hj => by
    cases h : f j
    · rw [e3 j hj]; simp [h]
    · rw [e2 j hj]; simp [h]
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  have d : FanBell c I'.lo f q (C * q) n := by
    refine ⟨fun j hj => ?_, fun i hi => ?_, fun j hj => ?_, fun j j1 j2 => ?_, fun j hj => ?_, fun j j1 j2 => ?_⟩
    · rw [a1 j hj]
      have b1 : q ^ min j (n - 1 - j) ≤ q ^ min j (n - j) := pow_le_pow_right₀ hq.le (by omega)
      have b2 : q ^ min j (n - j) ≤ q * q ^ min j (n - 1 - j) := by rw [← pow_succ']; exact pow_le_pow_right₀ hq.le (by omega)
      have b3 := le_mul_of_one_le_left (p (min j (n - j))).le (one_le_mul_of_one_le_of_one_le hC hq.le)
      have b4 := le_mul_of_one_le_left (mul_pos (by linarith : 0 < q) (p (min j (n - 1 - j)))).le hC
      exact ⟨b1.trans b3, b2.trans (by rw [mul_assoc]; exact b4)⟩
    · rw [e1 i hi]
      obtain ⟨b1, b2⟩ := hr i
      have r0 : 0 < r i := (div_pos (p _) C0).trans_le b1
      rw [div_le_iff₀ C0] at b1
      have b3 := le_mul_of_one_le_right (mul_pos C0 r0).le hq.le
      have b4 := le_mul_of_one_le_right (mul_pos C0 (p (min i (n - i)))).le hq.le
      exact ⟨by linarith, by linarith⟩
    · rw [a1 j (by omega), a1 (j + 1) (by omega)]; exact pow_le_pow_right₀ hq.le (by omega)
    · rw [a1 j (by omega), a1 (j + 1) (by omega)]; exact pow_le_pow_right₀ hq.le (by omega)
    · rw [a1 j hj, a2 j hj]; exact (hσ j).2
    · have := hf j j1 j2
      revert this
      cases f (j - 1) <;> cases f j <;> simp
  have fin := fanWays_mono pos (sub_le_sub_left hE' _) (plan H (h1.trans hv.ge) (hv.le.trans h2) pos d hx hy b b')
  rw [← g1, ← g2] at fin
  have := fanManyGates_rule (I := ⟨I', w, h'⟩) (hv.le.trans h2) (fanLight_exp_lt (Nat.le_add_left 1 E)) fin
  rwa [hv] at this

/-- **The first open case, `q = 2`**: longer links and rungs `2 ^ min(j, n - j)`, a change in every column, shorter links of any size up to the longer one.  One gain for all lengths and any two ends. -/
theorem fanBell_two : ∃ E : ℕ, ∀ (n : ℕ) (θ : ℝ) (σ : ℕ → ℝ), (∀ j, 0 < σ j ∧ σ j ≤ 2 ^ min j (n - j)) → 5 / 3 ≤ θ → θ ≤ 2 →
    ∀ f : ℕ → Bool, (∀ j, 0 < j → j < n → f (j - 1) ≠ f j) → ∀ (b b' : Bool) (x y : ℕ), x ≤ n → y ≤ n → (b, x) ≠ (b', y) →
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else 2 ^ min j (n - j)) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then 2 ^ min j (n - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ E)) J ≤ min θ 2 - 1 / 10 ^ E := by
  obtain ⟨E, h⟩ := fanBell_ratio (q := 2) (C := 1) (by norm_num) le_rfl
  exact ⟨E, fun n θ σ hσ => h n θ (fun i => 2 ^ min i (n - i)) σ (fun i => by simp) hσ⟩

end Bell

/-! ## Fast growing links, also for `ϑ > 2` -/

section Fast

/-- **One long gap, the other side links light**: `fanMiddle_gap_plan` with `1040` in place of `2000`.  The groups are the short side with its side links, and the two parts of the long side. -/
theorem fanBell_gap {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ δ : ℝ} {g e : V} {c : Bool → ℕ → V} {K m : ℕ} (H : RungsLadder G B K c) (hm : m < K) (a : Bool) (h2 : θ ≤ 4) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (hδ : 0 < δ)
    (s1 : ∑ j ∈ Finset.range K, rungsSide c lo a j ≤ δ) (s2 : ∑ j ∈ (Finset.range K).erase m, rungsSide c lo (!a) j ≤ δ) (hT : ∀ Q, ModesTour G B g e Q → 1040 * δ ≤ walkWeight lo Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (8 / 5) W := by
  have ps : ∀ a, ∀ j < K, 0 ≤ rungsSide c lo a j := fun a j hj => (hlo _ _ (H.side a hj)).le
  have ha : ∀ b, b ≠ a → b = !a := fun b hb => by cases a <;> cases b <;> simp_all
  suffices hh : (∀ i : Fin 3, ∃ s p q, LooksWay G B p q s ∧ (∀ b, ∀ j ≤ K, (if b = a then (0 : Fin 3) else if j ≤ m then 1 else 2) = i → c b j ∈ s) ∧ walkWeight lo s ≤ δ) ∧ ∀ i : Fin 3, ∃ b, ∃ j ≤ K, (if b = a then (0 : Fin 3) else if j ≤ m then 1 else 2) = i by
    obtain ⟨sp, ne⟩ := hh
    obtain ⟨P, hP, -⟩ := fanGrow_round H hlo hg he
    set lab : Bool → ℕ → Fin 3 := fun b j => if b = a then 0 else if j ≤ m then 1 else 2 with hlab
    have sp' : FanMiddleSpines G B (fun E => θ * lo E) (fanMiddleLab c K lab) (8 * δ) := fun i => by
      obtain ⟨s, p, q, s1, s2, s3⟩ := sp i
      have a1 := walkWeight_le_mul (f := fun E => θ * lo E) (g := lo) (c := θ) (fun a b _ => le_rfl) s s1.chain
      have a2 := mul_le_mul h2 s3 (fanLadders_nonneg hlo s1.chain) (by norm_num)
      refine ⟨s, p, q, s1, fun v hv h => ?_, by linarith⟩
      obtain ⟨b, j, hj, rfl⟩ := (H.mem v).1 hv
      exact s2 b j hj (by rwa [fanMiddle_lab H lab b hj] at h)
    have ne' : ∀ i, ∃ v ∈ B, fanMiddleLab c K lab v = i := fun i => by
      obtain ⟨b, j, hj, h⟩ := ne i
      exact ⟨c b j, H.node b hj, by rw [fanMiddle_lab H lab b hj]; exact h⟩
    have hT' : ∀ Q, ModesTour G B g e Q → 130 * (8 * δ) ≤ walkWeight lo Q := fun Q hQ => by linarith [hT Q hQ]
    by_cases h : fanMiddleLab c K lab e = fanMiddleLab c K lab g
    · exact fanMiddle_same hlo (by linarith) hg hP sp' hT' ne' h
    · exact fanMiddle_apart hlo (by linarith) hg hP sp' hT' ne' h
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨l₀, a1, a2, a3⟩ := longRungs_between H a (Nat.zero_le K) le_rfl
    obtain ⟨l₁, b1, b2, b3⟩ := longRungs_along H (!a) 0 m (by omega)
    obtain ⟨l₂, d1, d2, d3⟩ := longRungs_along H (!a) (m + 1) (K - (m + 1)) (by omega)
    have w1 : walkWeight lo l₁ ≤ δ := by
      rw [b2]
      simp only [Nat.zero_add]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_).trans s2
      · have := Finset.mem_range.1 hj
        exact Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
      · exact ps _ j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
    have w2 : walkWeight lo l₂ ≤ δ := by
      rw [d2, ← Finset.sum_Ico_eq_sum_range (fun j => rungsSide c lo (!a) j)]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_).trans s2
      · have := Finset.mem_Ico.1 hj
        exact Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
      · exact ps _ j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl | rfl | rfl
    · refine ⟨l₀, _, _, a1, fun b j hj h => ?_, (a2 lo (ps a)).trans s1⟩
      by_cases hb : b = a
      · subst hb; exact a3 j (Or.inl ⟨Nat.zero_le _, hj⟩)
      · rw [ite_eq_right hb] at h
        split_ifs at h <;> exact absurd h (by decide)
    · refine ⟨l₁, _, _, b1, fun b j hj h => ?_, w1⟩
      by_cases hb : b = a
      · simp [hb] at h
      · rw [ite_eq_right hb] at h
        by_cases k : j ≤ m
        · have := b3 j k
          rwa [Nat.zero_add, ← ha b hb] at this
        · simp [k] at h
    · refine ⟨l₂, _, _, d1, fun b j hj h => ?_, w2⟩
      by_cases hb : b = a
      · simp [hb] at h
      · rw [ite_eq_right hb] at h
        by_cases k : j ≤ m
        · simp [k] at h
        · have := d3 (j - (m + 1)) (by omega)
          rwa [show m + 1 + (j - (m + 1)) = j by omega, ← ha b hb] at this
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    have na : (!a) ≠ a := by cases a <;> simp
    rcases hi with rfl | rfl | rfl
    · exact ⟨a, 0, Nat.zero_le _, by simp⟩
    · exact ⟨!a, 0, Nat.zero_le _, by simp [na]⟩
    · exact ⟨!a, K, le_rfl, by simp [na, hm]⟩

/-- **Growing links, `ϑ ≤ 4`** (item (2) of the task in part): the longer link of gap `j` costs `q ^ j`, `q ≥ 1500`; the last rung is at least the last long link, and the last short link at most `1 / 4000` of it.  One rule has ratio at most `8 / 5`.  `fanVary_fast` has this for `q ≥ 16000`.
Nothing is asked of the other rungs, the other shorter links, the sides, the length, or `s` and `t`.  The range contains `2 < ϑ < 941 / 251`. -/
theorem fanBell_fast {n : ℕ} {q θ : ℝ} {r σ : ℕ → ℝ} (hq : 1500 ≤ q) (hr : ∀ i, 0 < r i) (hrn : q ^ n ≤ r (n + 1)) (hσ : ∀ j, 0 < σ j ∧ σ j ≤ q ^ j) (hσn : 4000 * σ n ≤ q ^ n) (h1 : 1 ≤ θ) (h2 : θ ≤ 4) (f : ℕ → Bool) (b b' : Bool)
    {x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = r i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else q ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then q ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves fanMiddleRule J ∧ ratio fanMiddleRule J ≤ 8 / 5 := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n + 1) hr (α := fun j => if f j then q ^ j else σ j) (β := fun j => if f j then σ j else q ^ j) (fun j => by
    split_ifs
    exacts [p _, (hσ j).1]) (fun j => by
    split_ifs
    exacts [(hσ j).1, p _]) h1 hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have a1 : ∀ a, ∀ j < n + 1, rungsSide c I'.lo a j ≤ q ^ j := fun a j hj => by
    have := (hσ j).2
    cases a
    · rw [e3 j hj]; split_ifs <;> linarith
    · rw [e2 j hj]; split_ifs <;> linarith
  have a2 : rungsSide c I'.lo (f n) n = σ n := by
    cases h : f n
    · rw [e3 n (Nat.lt_succ_self n)]; simp [h]
    · rw [e2 n (Nat.lt_succ_self n)]; simp [h]
  have a3 : rungsSide c I'.lo (!f n) n = q ^ n := by
    cases h : f n
    · rw [Bool.not_false, e2 n (Nat.lt_succ_self n)]; simp [h]
    · rw [Bool.not_true, e3 n (Nat.lt_succ_self n)]; simp [h]
  -- the links before the last gap
  have a4 : ∀ m, 1499 * ∑ j ∈ Finset.range m, q ^ j ≤ q ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [p m]
  have a5 : ∀ a, ∑ j ∈ Finset.range n, rungsSide c I'.lo a j ≤ ∑ j ∈ Finset.range n, q ^ j := fun a => Finset.sum_le_sum fun j hj => a1 a j (by have := Finset.mem_range.1 hj; omega)
  have a6 : (Finset.range (n + 1)).erase n = Finset.range n := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega
  have a7 := a4 n
  have a8 := a5 (f n)
  have a9 := a5 (!f n)
  have a10 := p n
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  refine fanMiddle_rule (I := ⟨I', w, h'⟩) (fanBell_gap (δ := q ^ n / 1040) H (Nat.lt_succ_self n) (f n) (hv.le.trans h2) pos (Finset.mem_univ _) (Finset.mem_univ _) (by linarith) ?_ ?_ fun Q hQ => ?_)
  · rw [Finset.sum_range_succ, a2]
    linarith
  · rw [a6]
    linarith
  · have low : q ^ n ≤ walkWeight I'.lo Q := fanMiddle_heavy_right H (Nat.lt_succ_self n) (f n) pos a3.ge (fun i i1 i2 => by
      obtain rfl : i = n + 1 := by omega
      rw [e1 _ le_rfl]; exact hrn) hQ
    linarith

end Fast

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanBell
