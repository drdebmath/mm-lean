module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanLight
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with light rungs of any sizes between `s` and `t`, one constant

Hub task #7753 (continues `EstimatesFanLight`, #7740), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
The task asks for (a) one gain for all light rungs, or (b) a family of ladders of this class on which the ratio of every strategy tends to `min(ϑ, 2)`.
**(a) is proved** (`fanSizes_ratio`), so there is no family (b) in this class.

## Results

Between the columns of `s` and `t` the longer side link of each gap has its lower end in `[D, M D]`, for any `D > 0` and a natural number `M ≥ 1`, and no rung is dearer than `M D`.  `5/3 ≤ ϑ ≤ 2`.

1. **The ratio** (`fanSizes_ratio`): at most `min(ϑ, 2) - 10^-fanSizesExp M`, with `fanSizesExp M = 1218 · 442368 M² 10^4921 + 3 M + 13550`.
   Nothing is asked of the light rungs: not their sizes, the number of sizes, their order or their sum.  Nothing is asked of the shorter side links, of the number of changes and columns, or of the ladder before and behind these columns.
   `fanLight_ratio_sum`, `fanLight_ratio_any` and `fanLight_ratio_sizes` had the same class with one more hypothesis on the light rungs; for one or two sizes their constants are better.
2. **Geometric rungs** (`fanSizes_geometric`, item (1) of the task): rungs `q ^ i`, long links `1`, short links `δ ≤ 1` on any sides.  One gain for all `0 < q < 1`, all lengths, all `δ`; it does not depend on `q`.
3. `fanSizes_example` gives the instances.

## Proof

Let `P` be a tour of least price `T`, `R` the sum of the rungs at the changes strictly between `s` and `t`, and `S` the sum of the short links there.  Let `ρ = 10^-4921`; `N` depends on `M` and `ρ`, and `ε` on `M`, `ρ` and `N`.  Gains are absolute: `W + γ ≤ θ Z` for every offline tour `Z` (`FanChangeGain`), so they add up.

*A cut costs one rung* (`fanSizes_cut`).  Cutting the ladder at a column `p` between the ends loses at most `24` times the rung `p`, whatever this rung is: an offline tour of least price uses each link at most twice, and is folded to both parts.

*Short links, cheap ways.*  If `S` is a constant part of `T`: `fanSides_gain`.  If `R + S` is a small part of `T` (`fanSizes_near`): cut at the first and the last change.  The outer parts have no change inside; the ends of the middle part are near to each other, or this part is small.

*Rungs left out* (`fanSizes_unused`).  At a column whose rung a walk does not use it uses a long link next to it.  So if the walk pays `T`, all but `2 T / D` columns between the ends have a used rung.
Then following `P` gains, unless the rungs, each capped at `ε D`, cost together less than `8 ε T` (`fanSizes_follow`).  So at most `8 T / D` columns are left with a rung of at least `ε D`, a number that does not depend on `ε`; the other rungs are *very light*.

*The core, by prices* (`fanSizes_core`).  The account of `fanShared_core` holds for rungs of any size, if a change saves its own rung (at most `D`) in place of `D`.
So for a block without very light rungs inside, whose changes cost together `R'`, large against `M² D`: either `Z` is dearer than `P` by a part of `R'`, or both walks share many links of price at least `ε D`.  The gain is at least `ε R' / (72 M²)` (`fanSizes_long`).

*Blocks* (`fanSizes_block`, `fanSizes_reach`).  Give the columns between two neighbouring very light rungs the value `R' - (ρ D / 64) · (number of columns) - 112 M · (short links)`.
If it is positive, the block is long and `fanSizes_long` pays both cuts (`48 ε D`); or it has at most `N` columns, and `fanMany_plan` gains a part of `R'` that does not depend on `ε`, which pays the cuts because `ε` was chosen after `N`.  A block without a positive value is not cut out.
The values add up to at least `ρ T / 4` (`fanSizes_right_gain`).

*Why there is no tower as in #7740.*  There a light rung either was cut, for the price of a constant number of rungs, or counted as heavy, which made the gain between two cuts much smaller than this rung.  Here the saving in the core does not get smaller with the lightest rung, and only blocks that pay for their cuts are cut out.  So one threshold `ε` is enough.

No program was run for this file: everything here is a proof, nothing is a computation.

## Status

"Ladder data" means: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0` on the links, both ends in the ladder.  "Long links at least `D`" is for the gaps between the columns `x` and `y` of the ends, with `D > 0`.
"The class" is `FanLightSizes`: between `x` and `y` the longer side links lie in `[D, M D]` and the rungs are at most `M D`.  `FanSizesRun` is ladder data, the class, `M ≥ 1`, `D > 0`, `x < y ≤ K`, and the choice of `ρ`, `N`, `ε`.  A *part* is the columns `m, …, k` of a ladder.

| source | Lean | status |
|---|---|---|
| (none) the account of two walks, by prices | `fanSizes_account` | PROVED (hypotheses: numbers with the parities, the count and the pairs of `fanShared_account`, `0 < D ≤ U`, long links in `[D, U]`, rungs in `[0, U]`, short links `≥ 0`, `x < y`) |
| (none) **two walks, rungs of any size** | `fanSizes_core` | PROVED (hypotheses: ladder, lower ends `> 0`, `x < y ≤ K`, long links in `[D, U]`, rungs at most `U`, `P` a tour of least price, `Z` a tour) |
| (none) prices of walks | `fanSizes_nonneg`, `fanSizes_low`, `fanSizes_used` | PROVED (hypotheses: prices `≥ 0` and a walk; true weights in the intervals and a tour; `RungsLadder`, prices `≥ 0`, a tour and columns whose rung it uses) |
| (none) from a ratio to a gain, no gain | `fanSizes_of_plan`, `fanSizes_zero` | PROVED (hypotheses: `P` of least price; a plan with ratio `θ - γ`, `γ ≥ 0`, or `θ ≥ 0` and `P` a tour) |
| (none) **rungs left out**, what a walk pays | `fanSizes_unused`, `fanSizes_pay` | PROVED (hypotheses: `RungsLadder`, lower ends `> 0`, `x ≤ y ≤ K`, long links at least `D`, a tour) |
| (none) many rungs of any size | `fanSizes_follow` | PROVED (hypotheses: ladder data, `x ≤ y`, long links at least `D`, `0 < ε ≤ 1/2`, `P` a tour of least price, the rungs capped at `ε D` at least `8 ε` times its price) |
| (none) a long block, a block with few changes | `fanSizes_long`, `fanSizes_few` | PROVED (hypotheses: ladder data, the class, `x < y`, `M ≥ 1`; for the first `0 < ε ≤ 1`, inner rungs at least `ε D`, `R ≥ 6912 M² D` and `R ≥ 112 M S`; for the second at most `N` changes) |
| (none) one block pays two cuts | `fanSizes_block` | PROVED (hypotheses: ladder data, the class, `x < y`, `M ≥ 1`, `0 < ρ ≤ 1`, the choice of `N` and `ε`, inner rungs at least `ε D`, `R > 0`, `R` at least `ρ D / 64` for each column and at least `112 M S`) |
| (none) **one cut** | `fanSizes_cut`, `fanSizes_cut_part` | PROVED (hypotheses: `RungsLadder`, `0 ≤ θ ≤ 2`, lower ends `> 0`, a column strictly between the ends, a gain for each of the two parts; for the second the start in the part) |
| (none) parts of a ladder | `fanSizes_shift`, `fanSizes_sum`, `fanSizes_part_pos`, `fanSizes_part_tour`, `fanSizes_part_zero` | PROVED (the first two without hypothesis; else `RungsLadder`, the columns in order, and lower ends `> 0` for `_pos` and `_zero`, `θ ≥ 0` for `_zero`) |
| (none) a part without a change inside | `fanSizes_part_plain` | PROVED (hypotheses: ladder data, the columns in order, the short sides, no change strictly between the ends, `P` of least price) |
| (none) the way along the short links | `fanSizes_way` | PROVED (hypotheses: `RungsLadder`, `x < y ≤ K`) |
| (none) a cheap way between the ends | `fanSizes_near` | PROVED (hypotheses: ladder data, `x < y`, the short sides, `P` a tour of least price `T`, `ρ = 10^-4921`, `R + S ≤ 2 ρ T`) |
| (none) values | `fanSizes_val_self`, `fanSizes_val_add` | PROVED (the first without hypothesis; for the second `u < v ≤ y`, and `v = y` or a rung `v` cheaper than `t`) |
| (none) a block with positive value, all blocks | `fanSizes_piece`, `fanSizes_reach` | PROVED (hypotheses: `FanSizesRun`, the columns in order; for the first inner rungs at least `ε D` and a positive value; for the second `u` is the start, the end or a column with a very light rung) |
| (none) the constants | `FanSizesRun.small`, `fanSizes_cols_any`, `fanSizes_const` | PROVED (hypotheses: `FanSizesRun`; none; `M ≥ 1`) |
| (none) **the gain** | `fanSizes_right_gain` | PROVED (hypotheses: `FanSizesRun`, `P` a tour of least price) |
| (none) **the plan** | `fanSizes_right_plan`, `fanSizes_plan` | PROVED (hypotheses: ladder data, `D > 0`, `M ≥ 1`, the class; for the first `x ≤ y`) |
| (none) **the ratio, light rungs of any sizes** (option (a)) | `fanSizes_ratio` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, `D > 0`, `M ≥ 1`, and between the columns of `s` and `t` the longer side links in `[D, M D]` and the rungs at most `M D`) |
| (none) the instances | `fanSizes_example` | PROVED (hypotheses: all rungs and side links `> 0`, `5/3 ≤ θ ≤ 2`, two different nodes, `D > 0`, `M ≥ 1`, prices as before) |
| (none) **geometric rungs** (item (1)) | `fanSizes_geometric` | PROVED (hypotheses: `n ≥ 1`, `0 < q < 1`, `0 < δ ≤ 1`, `5/3 ≤ θ ≤ 2`) |
| (none) a family of such ladders on which the ratio of every strategy tends to `min(ϑ, 2)` (option (b)) | none | NOT STATED: `fanSizes_ratio` excludes it for each fixed `M` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Longer side links of very different sizes** between `s` and `t`, and rungs there that are dearer than `M D`.  The gain falls with `M`, and no absolute constant is known for these ladders.
2. The cases of earlier files stay as they are: a bounded number of changes between `s` and `t` (`fanMany_ratio`), ends near to each other (`fanEnds_ratio_near`), at most two heavy changes in the ladder and light ones (`fanApart_ratio`), and the classes of `EstimatesFanHubs` and `EstimatesFanForce`.
3. `ϑ > 2` and `ϑ < 5/3`; graphs that are not ladders (only `fanSizes_nonneg`, `fanSizes_low`, `fanSizes_of_plan` and `fanSizes_zero` hold in any graph); randomised algorithms; lower bounds.

The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSizes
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

/-! ## The account of two walks, by prices -/

section Account

variable {x y : ℕ} {f : ℕ → Bool} {a z a' z' : ℕ → ℕ} {r l s : ℕ → ℝ} {D U : ℝ}

/-- **The account of two walks, by prices.**  As `fanShared_account`, but nothing is asked of the rungs from below: a change `j` saves `min (r j) D`, the price of its own rung, and not `D`. -/
theorem fanSizes_account (hxy : x < y) (hD : 0 < D) (hDU : D ≤ U) (l1 : ∀ j, x ≤ j → j < y → D ≤ l j ∧ l j ≤ U) (r1 : ∀ j, x < j → j < y → 0 ≤ r j ∧ r j ≤ U) (s1 : ∀ j, x ≤ j → j < y → 0 ≤ s j)
    (n1 : ∀ j, x < j → j < y → f (j - 1) = f j → (a' j + a (j - 1) + a j) % 2 = 0 ∧ a' j + a (j - 1) + a j ≠ 0) (n2 : ∀ j, x < j → j < y → f (j - 1) = f j → (z' j + z (j - 1) + z j) % 2 = 0 ∧ z' j + z (j - 1) + z j ≠ 0)
    (c1 : ∀ j, x < j → j < y → f (j - 1) ≠ f j → (a' j + a (j - 1) + a j) % 2 = 1) (c2 : ∀ j, x < j → j < y → f (j - 1) ≠ f j → (z' j + z (j - 1) + z j) % 2 = 1)
    (p1 : ∀ j, x < j → j + 1 < y → f (j - 1) = f j → f j = f (j + 1) → ¬ (a' j = 0 ∧ a (j - 1) = 0 ∧ a' (j + 1) = 0 ∧ a (j + 1) = 0))
    (p2 : ∀ j, x < j → j + 1 < y → f (j - 1) = f j → f j = f (j + 1) → ¬ (z' j = 0 ∧ z (j - 1) = 0 ∧ z' (j + 1) = 0 ∧ z (j + 1) = 0))
    (q1 : y - x ≤ ((Finset.Ico x y).filter fun j => a j ≠ 0).card + ((Finset.Ico (x + 1) y).filter fun j => a' j ≠ 0).card + 1)
    (q2 : y - x ≤ ((Finset.Ico x y).filter fun j => z j ≠ 0).card + ((Finset.Ico (x + 1) y).filter fun j => z' j ≠ 0).card + 1) :
    ∃ k : ℕ → Option Bool, (∀ j, k j ≠ none → x < j ∧ j < y ∧ f (j - 1) = f j) ∧ (∀ j, ¬ (k j = some true ∧ k (j + 1) = some false)) ∧
      ∑ j ∈ Finset.Ico (x + 1) y, fanSharedInc r l s f k j + ∑ j ∈ Finset.Ico (x + 1) y, (if f (j - 1) ≠ f j then min (r j) D else 0) ≤
        2 * ∑ j ∈ Finset.Ico x y, ((a j : ℝ) + z j) * l j + 2 * ∑ j ∈ Finset.Ico (x + 1) y, ((a' j : ℝ) + z' j) * r j + 2 * ∑ j ∈ Finset.Ico x y, s j +
          12 * U * (2 * (((Finset.Ico x y).filter fun j => a j ≠ 0 ∧ z j ≠ 0).card + ((Finset.Ico (x + 1) y).filter fun j => a' j ≠ 0 ∧ z' j ≠ 0).card : ℕ) + 1) := by
  classical
  have U0 : 0 < U := hD.trans_le ((l1 x le_rfl hxy).1.trans (l1 x le_rfl hxy).2)
  -- a column is good if exactly one of the walks uses each of its three links
  let good : ℕ → Prop := fun j => ¬ (a (j - 1) ≠ 0 ↔ z (j - 1) ≠ 0) ∧ ¬ (a' j ≠ 0 ↔ z' j ≠ 0) ∧ ¬ (a j ≠ 0 ↔ z j ≠ 0)
  have pick : ∀ j, ∃ v : Option Bool, (v ≠ none → x < j ∧ j < y ∧ f (j - 1) = f j ∧ good j) ∧ (v = some true → ¬ (a j ≠ 0 ↔ a (j - 1) ≠ 0) ∧ ¬ (a j ≠ 0 ↔ a' j ≠ 0)) ∧
      (v = some false → ¬ (a (j - 1) ≠ 0 ↔ a j ≠ 0) ∧ ¬ (a (j - 1) ≠ 0 ↔ a' j ≠ 0)) ∧
      (v = none → x < j → j < y → f (j - 1) = f j → good j → ¬ (¬ (a j ≠ 0 ↔ a (j - 1) ≠ 0) ∧ ¬ (a j ≠ 0 ↔ a' j ≠ 0)) ∧ ¬ (¬ (a (j - 1) ≠ 0 ↔ a j ≠ 0) ∧ ¬ (a (j - 1) ≠ 0 ↔ a' j ≠ 0))) := fun j => by
    by_cases h : x < j ∧ j < y ∧ f (j - 1) = f j ∧ good j
    · by_cases h1 : ¬ (a j ≠ 0 ↔ a (j - 1) ≠ 0) ∧ ¬ (a j ≠ 0 ↔ a' j ≠ 0)
      · exact ⟨some true, fun _ => h, fun _ => h1, fun h => by simp at h, fun h => by simp at h⟩
      by_cases h2 : ¬ (a (j - 1) ≠ 0 ↔ a j ≠ 0) ∧ ¬ (a (j - 1) ≠ 0 ↔ a' j ≠ 0)
      · exact ⟨some false, fun _ => h, fun h => by simp at h, fun _ => h2, fun h => by simp at h⟩
      · exact ⟨none, fun h => absurd rfl h, fun h => by simp at h, fun h => by simp at h, fun _ _ _ _ _ => ⟨h1, h2⟩⟩
    · exact ⟨none, fun h => absurd rfl h, fun h => by simp at h, fun h => by simp at h, fun _ h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  choose k k1 k2 k3 k4 using pick
  have kr : ∀ j, k j = some true → x < j ∧ j < y ∧ f (j - 1) = f j ∧ good j ∧ ¬ (a j ≠ 0 ↔ a (j - 1) ≠ 0) ∧ ¬ (a j ≠ 0 ↔ a' j ≠ 0) := fun j h => by
    obtain ⟨h1, h2, h3, h4⟩ := k1 j (by rw [h]; simp)
    exact ⟨h1, h2, h3, h4, k2 j h⟩
  have kl : ∀ j, k j = some false → x < j ∧ j < y ∧ f (j - 1) = f j ∧ good j ∧ ¬ (a (j - 1) ≠ 0 ↔ a j ≠ 0) ∧ ¬ (a (j - 1) ≠ 0 ↔ a' j ≠ 0) := fun j h => by
    obtain ⟨h1, h2, h3, h4⟩ := k1 j (by rw [h]; simp)
    exact ⟨h1, h2, h3, h4, k3 j h⟩
  have kk : ∀ j, ¬ (k j = some true ∧ k (j + 1) = some false) := fun j ⟨h, h'⟩ => by
    obtain ⟨b1, b2, b3, ⟨b4, b5, b6⟩, b7, b8⟩ := kr j h
    obtain ⟨d1, d2, d3, ⟨d4, d5, d6⟩, d7, d8⟩ := kl (j + 1) h'
    have := p1 j b1 d2 b3 d3
    have := p2 j b1 d2 b3 d3
    simp only [Nat.add_sub_cancel] at d4 d7 d8
    omega
  refine ⟨k, fun j h => ⟨(k1 j h).1, (k1 j h).2.1, (k1 j h).2.2.1⟩, kk, ?_⟩
  -- the counts
  let eL : ℕ → ℕ := fun j => if k j = some true then 1 else 0
  let eL' : ℕ → ℕ := fun j => if k (j + 1) = some false then 1 else 0
  let pL : ℕ → ℕ := fun j => if 2 ≤ a j + z j ∧ k j ≠ some true ∧ k (j + 1) ≠ some false then 1 else 0
  let bL : ℕ → ℕ := fun j => if (a j ≠ 0 ↔ z j ≠ 0) then 1 else 0
  let bR : ℕ → ℕ := fun j => if (a' j ≠ 0 ↔ z' j ≠ 0) then 1 else 0
  let eR : ℕ → ℕ := fun j => if f (j - 1) = f j ∧ k j = none then 1 else 0
  let pR : ℕ → ℕ := fun j => if f (j - 1) ≠ f j ∧ 2 ≤ a' j + z' j then 1 else 0
  let gd : ℕ → ℕ := fun j => if good j then 0 else 1
  have hL : ∀ j, x ≤ j → j < y → 1 + eL j + eL' j + pL j ≤ a j + z j + bL j := fun j j1 j2 => by
    have h1 := kr j
    have h2 := kl (j + 1)
    simp only [Nat.add_sub_cancel] at h2
    have h3 := kk j
    by_cases e1 : k j = some true
    · obtain ⟨b1, b2, b3, ⟨b4, b5, b6⟩, b7, b8⟩ := h1 e1
      have := n1 j b1 b2 b3
      have := n2 j b1 b2 b3
      have e2 : k (j + 1) ≠ some false := fun h => h3 ⟨e1, h⟩
      simp only [eL, eL', pL, bL, e1, e2, ite_true, ite_false, not_true_eq_false, false_and, and_false, ne_eq]
      omega
    by_cases e2 : k (j + 1) = some false
    · obtain ⟨b1, b2, b3, ⟨b4, b5, b6⟩, b7, b8⟩ := h2 e2
      have q1 := n1 (j + 1) b1 b2 b3
      have q2 := n2 (j + 1) b1 b2 b3
      simp only [Nat.add_sub_cancel] at b4 q1 q2
      simp only [eL, eL', pL, bL, e1, e2, ite_true, ite_false, not_true_eq_false, and_false, ne_eq]
      omega
    · simp only [eL, eL', pL, bL, e1, e2, ite_false, ne_eq, not_false_eq_true, and_true]
      split_ifs <;> omega
  have hR : ∀ j, x < j → j < y → 1 + eR j + pR j ≤ a' j + z' j + 2 * gd j := fun j j1 j2 => by
    by_cases hg : good j
    · obtain ⟨b4, b5, b6⟩ := hg
      by_cases hf : f (j - 1) = f j
      · by_cases hk : k j = none
        · have h1 := k4 j hk j1 j2 hf ⟨b4, b5, b6⟩
          have := n1 j j1 j2 hf
          have := n2 j j1 j2 hf
          have hg : good j := ⟨b4, b5, b6⟩
          simp only [eR, pR, gd, hf, hk, hg, ite_true, ite_false, ne_eq, not_true_eq_false, false_and, and_self]
          omega
        · have hg : good j := ⟨b4, b5, b6⟩
          simp only [eR, pR, gd, hf, hk, hg, ite_true, ite_false, ne_eq, not_true_eq_false, false_and, and_false]
          omega
      · have hg : good j := ⟨b4, b5, b6⟩
        simp only [eR, pR, gd, hf, hg, ite_true, ite_false, ne_eq, not_false_eq_true, true_and, false_and]
        split_ifs <;> omega
    · simp only [eR, pR, gd, hg, ite_false]
      by_cases hf : f (j - 1) = f j
      · simp only [hf, ne_eq, not_true_eq_false, false_and, ite_false, true_and]
        split_ifs <;> omega
      · simp only [hf, ne_eq, not_false_eq_true, true_and, false_and, ite_false]
        split_ifs <;> omega
  have hC : ∀ j, x < j → j < y → f (j - 1) ≠ f j → ¬ (k (j - 1) = some true ∨ k (j + 1) = some false) → 1 ≤ pL (j - 1) + pL j + pR j + gd j := fun j j1 j2 hf hs => by
    push Not at hs
    by_cases hg : good j
    · obtain ⟨b4, b5, b6⟩ := hg
      have hk : k j = none := by
        by_contra h; exact hf (k1 j h).2.2.1
      have := c1 j j1 j2 hf
      have := c2 j j1 j2 hf
      have e1 : j - 1 + 1 = j := by omega
      by_cases m1 : 2 ≤ a (j - 1) + z (j - 1)
      · have : pL (j - 1) = 1 := ite_eq_left ⟨m1, hs.1, by rw [e1, hk]; simp⟩
        omega
      by_cases m2 : 2 ≤ a j + z j
      · have : pL j = 1 := ite_eq_left ⟨m2, by rw [hk]; simp, hs.2⟩
        omega
      · have : pR j = 1 := ite_eq_left ⟨hf, by omega⟩
        omega
    · have : gd j = 1 := ite_eq_right hg
      omega
  have hG : ∀ j, gd j ≤ bL (j - 1) + bR j + bL j := fun j => by
    simp only [gd, bL, bR, good]
    split_ifs <;> omega
  -- one column
  have col : ∀ j ∈ Finset.Ico (x + 1) y, fanSharedInc r l s f k j + (if f (j - 1) ≠ f j then min (r j) D else 0) ≤
      ((2 * l j + 2 * s j + 2 * eL j * l j + D * pL j) + (2 * eL' (j - 1) * l (j - 1) + D * pL (j - 1))) + (2 * r j + 2 * eR j * r j + min (r j) D * pR j + D * gd j) := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    have r0 := r1 j (by omega) hj.2
    have l0 := l1 j (by omega) hj.2
    have l0' := l1 (j - 1) (by omega) (by omega)
    have t1 : 0 ≤ D * (pL j : ℝ) := by positivity
    have t2 : 0 ≤ D * (pL (j - 1) : ℝ) := by positivity
    have d0 : 0 ≤ min (r j) D := le_min r0.1 hD.le
    have dr : min (r j) D ≤ r j := min_le_left _ _
    have dD : min (r j) D ≤ D := min_le_right _ _
    have t3 : 0 ≤ min (r j) D * (pR j : ℝ) := mul_nonneg d0 (Nat.cast_nonneg _)
    have t4 : 0 ≤ D * (gd j : ℝ) := by positivity
    have t5 : 0 ≤ 2 * (eL j : ℝ) * l j := mul_nonneg (by positivity) (by linarith)
    have t6 : 0 ≤ 2 * (eL' (j - 1) : ℝ) * l (j - 1) := mul_nonneg (by positivity) (by linarith)
    have t7 : 0 ≤ 2 * (eR j : ℝ) * r j := mul_nonneg (by positivity) (by linarith)
    unfold fanSharedInc
    by_cases hf : f (j - 1) = f j
    · rw [ite_eq_left hf, ite_eq_right (not_not.2 hf)]
      have e1 : j - 1 + 1 = j := by omega
      rcases hk : k j with _ | _ | _
      · have e2 : (eR j : ℝ) = 1 := by simp only [eR]; rw [ite_eq_left ⟨hf, hk⟩, Nat.cast_one]
        simp only [fanSharedE, hk]; rw [e2] at t7 ⊢; linarith
      · have e2 : (eL' (j - 1) : ℝ) = 1 := by simp only [eL']; rw [ite_eq_left (by rw [e1, hk]), Nat.cast_one]
        simp only [fanSharedE, hk]; rw [e2] at t6 ⊢; linarith
      · have e2 : (eL j : ℝ) = 1 := by simp only [eL]; rw [ite_eq_left hk, Nat.cast_one]
        simp only [fanSharedE, hk]; rw [e2] at t5 ⊢; linarith
    · rw [ite_eq_right hf, ite_eq_left hf]
      by_cases hs : k (j - 1) = some true ∨ k (j + 1) = some false
      · rw [ite_eq_left hs]; linarith
      · rw [ite_eq_right hs]
        have h1 : (1 : ℝ) ≤ pL (j - 1) + pL j + pR j + gd j := by exact_mod_cast hC j (by omega) hj.2 hf hs
        have := mul_le_mul_of_nonneg_left h1 d0
        have g1 := mul_le_mul_of_nonneg_right dD (Nat.cast_nonneg (pL (j - 1)) : (0 : ℝ) ≤ _)
        have g2 := mul_le_mul_of_nonneg_right dD (Nat.cast_nonneg (pL j) : (0 : ℝ) ≤ _)
        have g3 := mul_le_mul_of_nonneg_right dD (Nat.cast_nonneg (gd j) : (0 : ℝ) ≤ _)
        linarith
  have sL : ∀ j ∈ Finset.Ico x y, (2 * l j + 2 * s j + 2 * eL j * l j + D * pL j) + (2 * eL' j * l j + D * pL j) ≤ 2 * (((a j : ℝ) + z j) * l j) + 2 * s j + 2 * U * bL j := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    have l0 := l1 j hj.1 hj.2
    have h1 : (1 : ℝ) + eL j + eL' j + pL j ≤ a j + z j + bL j := by exact_mod_cast hL j hj.1 hj.2
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ l j)
    have h3 : D * (pL j : ℝ) ≤ l j * pL j := mul_le_mul_of_nonneg_right l0.1 (Nat.cast_nonneg _)
    have h4 : l j * (bL j : ℝ) ≤ U * bL j := mul_le_mul_of_nonneg_right l0.2 (Nat.cast_nonneg _)
    linarith
  have sR : ∀ j ∈ Finset.Ico (x + 1) y, 2 * r j + 2 * eR j * r j + min (r j) D * pR j + D * gd j ≤ 2 * (((a' j : ℝ) + z' j) * r j) + 5 * U * gd j := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    have r0 := r1 j (by omega) hj.2
    have h1 : (1 : ℝ) + eR j + pR j ≤ a' j + z' j + 2 * gd j := by exact_mod_cast hR j (by omega) hj.2
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ r j)
    have h3 : min (r j) D * (pR j : ℝ) ≤ r j * pR j := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    have h4 : r j * (gd j : ℝ) ≤ U * gd j := mul_le_mul_of_nonneg_right r0.2 (Nat.cast_nonneg _)
    have h6 : 0 ≤ r j * (pR j : ℝ) := mul_nonneg r0.1 (Nat.cast_nonneg _)
    have h5 : D * (gd j : ℝ) ≤ U * gd j := mul_le_mul_of_nonneg_right hDU (Nat.cast_nonneg _)
    linarith
  -- the sums
  have T1 := Finset.sum_le_sum col
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at T1
  have T2 := fanShared_shift (x := x) (y := y) (F := fun j => 2 * eL' j * l j + D * pL j) fun j j1 j2 => by
    have := l1 j j1 j2
    have : 0 ≤ 2 * (eL' j : ℝ) * l j := mul_nonneg (by positivity) (by linarith)
    positivity
  have T3 : ∑ j ∈ Finset.Ico (x + 1) y, (2 * l j + 2 * s j + 2 * eL j * l j + D * pL j) ≤ ∑ j ∈ Finset.Ico x y, (2 * l j + 2 * s j + 2 * eL j * l j + D * pL j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun j hj _ => by
      have hj := Finset.mem_Ico.1 hj
      have := l1 j hj.1 hj.2
      have := s1 j hj.1 hj.2
      have : 0 ≤ 2 * (eL j : ℝ) * l j := mul_nonneg (by positivity) (by linarith)
      have : 0 ≤ D * (pL j : ℝ) := by positivity
      linarith
  have T4 := Finset.sum_le_sum sL
  have E4 : ∑ j ∈ Finset.Ico x y, (2 * (((a j : ℝ) + z j) * l j) + 2 * s j + 2 * U * bL j) = 2 * ∑ j ∈ Finset.Ico x y, ((a j : ℝ) + z j) * l j + 2 * ∑ j ∈ Finset.Ico x y, s j + 2 * U * ∑ j ∈ Finset.Ico x y, (bL j : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [E4, Finset.sum_add_distrib] at T4
  have T5 := Finset.sum_le_sum sR
  rw [Finset.sum_add_distrib (f := fun j => 2 * (((a' j : ℝ) + z' j) * r j)), ← Finset.mul_sum, ← Finset.mul_sum] at T5
  have T6 : ∑ j ∈ Finset.Ico (x + 1) y, (gd j : ℝ) ≤ 2 * ∑ j ∈ Finset.Ico x y, (bL j : ℝ) + ∑ j ∈ Finset.Ico (x + 1) y, (bR j : ℝ) := by
    have h1 : ∑ j ∈ Finset.Ico (x + 1) y, (gd j : ℝ) ≤ ∑ j ∈ Finset.Ico (x + 1) y, ((bL (j - 1) : ℝ) + bR j + bL j) := Finset.sum_le_sum fun j _ => by exact_mod_cast hG j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have h2 := fanShared_shift (x := x) (y := y) (F := fun j => (bL j : ℝ)) fun j _ _ => Nat.cast_nonneg _
    have h3 : ∑ j ∈ Finset.Ico (x + 1) y, (bL j : ℝ) ≤ ∑ j ∈ Finset.Ico x y, (bL j : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun j _ _ => Nat.cast_nonneg _
    linarith
  -- few links are bad
  have cnt : ∀ (S : Finset ℕ) (u v : ℕ → ℕ), (S.filter fun j => u j ≠ 0).card + (S.filter fun j => v j ≠ 0).card + ∑ j ∈ S, (if (u j ≠ 0 ↔ v j ≠ 0) then 1 else 0) = S.card + 2 * (S.filter fun j => u j ≠ 0 ∧ v j ≠ 0).card := fun S u v => by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : u j = 0 <;> by_cases h2 : v j = 0 <;> simp [h1, h2]
  have B1 := cnt (Finset.Ico x y) a z
  have B2 := cnt (Finset.Ico (x + 1) y) a' z'
  rw [Nat.card_Ico] at B1 B2
  set qs := ((Finset.Ico x y).filter fun j => a j ≠ 0 ∧ z j ≠ 0).card + ((Finset.Ico (x + 1) y).filter fun j => a' j ≠ 0 ∧ z' j ≠ 0).card with hqs
  have B3 : ∑ j ∈ Finset.Ico x y, bL j + ∑ j ∈ Finset.Ico (x + 1) y, bR j ≤ 2 * qs + 1 := by
    simp only [bL, bR]; omega
  have B4 : ∑ j ∈ Finset.Ico x y, (bL j : ℝ) + ∑ j ∈ Finset.Ico (x + 1) y, (bR j : ℝ) ≤ 2 * qs + 1 := by exact_mod_cast B3
  have B5 : 0 ≤ ∑ j ∈ Finset.Ico (x + 1) y, (bR j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have B6 := mul_le_mul_of_nonneg_left T6 (by positivity : 0 ≤ 5 * U)
  have B7 := mul_le_mul_of_nonneg_left B4 (by positivity : 0 ≤ 12 * U)
  have B8 := mul_nonneg U0.le B5
  linarith

end Account

/-! ## Two walks: dearer, or many common links -/

section Core

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ : ℝ} {g e : V} {P Q Z : List V} {f : ℕ → Bool} {x y : ℕ} {b b' : Bool} {D U : ℝ}

/-- **The core, for rungs of any size.**  Between the columns `x` and `y` of the ends the long links have prices in `[D, U]`, and the rungs are at most `U`.  `P` is a walk of least price and `Z` any walk.
Then `Z` is dearer than `P` by half of `min (r j) D` for each change `j`, up to the short links, a constant, and a constant for each long link or rung that both walks use. -/
theorem fanSizes_core [Fintype V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x < y) (hy : y ≤ K) (hD : 0 < D) (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j ∧ rungsSide c lo (!f j) j ≤ U)
    (hr' : ∀ j, x ≤ j → j ≤ y → rungsRung c lo j ≤ U) (hP : ModesTour G B (c b x) (c b' y) P) (hmin : ∀ Q, ModesTour G B (c b x) (c b' y) Q → walkWeight lo P ≤ walkWeight lo Q) (hZ : ModesTour G B (c b x) (c b' y) Z) :
    2 * walkWeight lo P + ∑ j ∈ Finset.Ico (x + 1) y, (if f (j - 1) ≠ f j then min (rungsRung c lo j) D else 0) ≤ 2 * walkWeight lo Z + 14 * ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j + 64 * U + 24 * U * fanSharedBoth c f x y P Z := by
  have ps : ∀ a, ∀ i < K, 0 < rungsSide c lo a i := fun a i hi => hlo _ _ (H.side a hi)
  have hx : x ≤ K := hxy.le.trans hy
  have node : ∀ T, ModesTour G B (c b x) (c b' y) T → ∀ j, x < j → j < y → f (j - 1) = f j → (longRungsUse c T (none, j) + longRungsUse c T (some (!f (j - 1)), j - 1) + longRungsUse c T (some (!f j), j)) % 2 = 0 ∧
      longRungsUse c T (none, j) + longRungsUse c T (some (!f (j - 1)), j - 1) + longRungsUse c T (some (!f j), j) ≠ 0 := fun T hT j j1 j2 hf => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hf]
    exact fanShared_node H hx hy hT (!f (i + 1)) (by omega) (by omega) (by omega)
  have change : ∀ T, ModesTour G B (c b x) (c b' y) T → ∀ j, x < j → j < y → f (j - 1) ≠ f j → (longRungsUse c T (none, j) + longRungsUse c T (some (!f (j - 1)), j - 1) + longRungsUse c T (some (!f j), j)) % 2 = 1 := fun T hT j j1 j2 hf => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e1 : f (i + 1 - 1) = !f (i + 1) := by revert hf; cases f (i + 1 - 1) <;> cases f (i + 1) <;> simp
    rw [e1]
    exact fanShared_change H hy hT (!f (i + 1)) (by omega) (by omega)
  have pair : ∀ T, ModesTour G B (c b x) (c b' y) T → ∀ j, x < j → j + 1 < y → f (j - 1) = f j → f j = f (j + 1) →
      ¬ (longRungsUse c T (none, j) = 0 ∧ longRungsUse c T (some (!f (j - 1)), j - 1) = 0 ∧ longRungsUse c T (none, j + 1) = 0 ∧ longRungsUse c T (some (!f (j + 1)), j + 1) = 0) := fun T hT j j1 j2 hf hf' ⟨h1, h2, h3, h4⟩ => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hf] at h2
    rw [← hf'] at h4
    exact fanShared_pair H hT (!f (i + 1)) (j := i) (by omega) h1 h2 h3 h4
  obtain ⟨k, k1, k2, acc⟩ := fanSizes_account (f := f) (a := fun j => longRungsUse c P (some (!f j), j)) (z := fun j => longRungsUse c Z (some (!f j), j)) (a' := fun j => longRungsUse c P (none, j)) (z' := fun j => longRungsUse c Z (none, j))
    (r := rungsRung c lo) (l := fun j => rungsSide c lo (!f j) j) (s := fun j => rungsSide c lo (f j) j) (U := U) hxy hD ((hl x le_rfl hxy).1.trans (hl x le_rfl hxy).2) hl (fun j j1 j2 => ⟨(hlo _ _ (H.rung false (by omega : j ≤ K))).le, hr' j j1.le j2.le⟩) (fun j _ j2 => (ps _ j (by omega)).le)
    (node P hP) (node Z hZ) (change P hP) (change Z hZ) (pair P hP) (pair Z hZ) (fanShared_count H hxy.le hy hP) (fanShared_count H hxy.le hy hZ)
  obtain ⟨σ, d, κ, st, hκ⟩ := fanShared_four (f := f) H hlo (b := b) hxy hy k1 k2 le_rfl
  obtain ⟨ψ, ψ', a1, a2, a3, a4, a5, a6, a7⟩ := fanShared_parts H hlo hxy.le hy f
  obtain ⟨W, w1, w2⟩ := fanShared_whole H hlo hxy.le hy st hP a1 a2 a3 a4 a5 a6 hD
  obtain ⟨W', w1', w2'⟩ := fanShared_whole H hlo hxy.le hy st hZ a1 a2 a3 a4 a5 a6 hD
  have m1 := hmin W w1
  have m2 := hmin W' w1'
  have p1 := a7 _ _ P hP
  have p2 := a7 _ _ Z hZ
  have u0 := hl x le_rfl hxy
  have u1 := hr' x le_rfl hxy.le
  have u2 := hr' y hxy.le le_rfl
  have s0 : rungsSide c lo (f x) x ≤ ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j :=
    Finset.single_le_sum (f := fun j => rungsSide c lo (f j) j) (fun j hj => (ps _ j (by have := Finset.mem_Ico.1 hj; omega)).le) (Finset.mem_Ico.2 ⟨le_rfl, hxy⟩)
  simp only [add_mul, Finset.sum_add_distrib] at acc
  change _ + _ ≤ _ + 12 * U * (2 * (fanSharedBoth c f x y P Z : ℝ) + 1) at acc
  linarith

omit [DecidableEq V] in
/-- A walk pays at least `0` for prices `≥ 0`. -/
theorem fanSizes_nonneg {φ : Sym2 V → ℝ} (hφ : ∀ a b, BranchLink G B a b → 0 ≤ φ s(a, b)) {l : List V} (hl : l.IsChain (BranchLink G B)) : 0 ≤ walkWeight φ l := by
  have := walkWeight_le_mul (f := fun _ => 0) (g := φ) (c := 1) (fun u v h => by rw [one_mul]; exact hφ u v h) l hl
  have e0 : walkWeight (fun _ => (0 : ℝ)) l = 0 := by simpa using looks_weight_add (fun _ => (0 : ℝ)) (fun _ => 0) l
  linarith

omit [DecidableEq V] in
/-- True weights are at least the lower ends, for a whole walk. -/
theorem fanSizes_low (hw : ChordsOk G B lo θ w) (hZ : ModesTour G B g e Z) : walkWeight lo Z ≤ walkWeight w Z := by
  have := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun x y h => by rw [one_mul]; exact (hw x y h).1) Z hZ.chain
  rwa [one_mul] at this

omit [DecidableEq V] in
/-- **From a ratio to a gain**: the part `γ` of the least price. -/
theorem fanSizes_of_plan {γ : ℝ} (hγ : 0 ≤ γ) (hP : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q) (h : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - γ) W) : FanChangeGain G B lo θ g e (γ * walkWeight lo P) := by
  obtain ⟨W, hW⟩ := h
  refine ⟨W, hW.online, hW.tour, fun w hw Z hZ => ?_⟩
  have h1 := hW.cost w hw Z hZ
  have h2 := mul_le_mul_of_nonneg_left ((hP Z hZ).trans (fanSizes_low hw hZ)) hγ
  linarith

omit [DecidableEq V] in
/-- **No gain**: the walk of least price. -/
theorem fanSizes_zero (hθ : 0 ≤ θ) (hP : ModesTour G B g e P) (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q) : FanChangeGain G B lo θ g e 0 := by
  refine ⟨fun _ => P, modes_online_const P, fun _ => hP, fun w hw Z hZ => ?_⟩
  have h1 := walkWeight_le_mul (c := θ) (fun x y h => (hw x y h).2) P hP.chain
  have h2 := mul_le_mul_of_nonneg_left ((hmin Z hZ).trans (fanSizes_low hw hZ)) hθ
  linarith

/-- **Used rungs** are paid. -/
theorem fanSizes_used (H : RungsLadder G B K c) {φ : Sym2 V → ℝ} (hφ : ∀ a b, BranchLink G B a b → 0 ≤ φ s(a, b)) (hP : ModesTour G B g e P) {F : Finset ℕ} (hF : F ⊆ Finset.range (K + 1))
    (h : ∀ j ∈ F, longRungsUse c P (none, j) ≠ 0) : ∑ j ∈ F, rungsRung c φ j ≤ walkWeight φ P := by
  rw [longRungs_weight H φ hP]
  have r0 : ∀ j ∈ Finset.range (K + 1), 0 ≤ rungsRung c φ j := fun j hj => hφ _ _ (H.rung false (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  have a1 : ∑ j ∈ F, rungsRung c φ j ≤ ∑ j ∈ F, (longRungsUse c P (none, j) : ℝ) * rungsRung c φ j :=
    Finset.sum_le_sum fun j hj => le_mul_of_one_le_left (r0 j (hF hj)) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (h j hj))
  have a2 : ∑ j ∈ F, (longRungsUse c P (none, j) : ℝ) * rungsRung c φ j ≤ ∑ j ∈ Finset.range (K + 1), (longRungsUse c P (none, j) : ℝ) * rungsRung c φ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hF fun j hj _ => mul_nonneg (Nat.cast_nonneg _) (r0 j hj)
  have a3 : 0 ≤ ∑ i ∈ Finset.range K, ((longRungsUse c P (some false, i) : ℝ) * rungsSide c φ false i + (longRungsUse c P (some true, i) : ℝ) * rungsSide c φ true i) := Finset.sum_nonneg fun i hi =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hφ _ _ (H.side false (Finset.mem_range.1 hi)))) (mul_nonneg (Nat.cast_nonneg _) (hφ _ _ (H.side true (Finset.mem_range.1 hi))))
  linarith

/-- **The price of leaving out rungs.**  At a column between the ends whose rung the walk does not use, it uses a long link next to this column.  So it pays at least `D / 2` for each such column. -/
theorem fanSizes_unused (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x ≤ y) (hy : y ≤ K) (hD : 0 < D) (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j) (hQ : ModesTour G B (c b x) (c b' y) Q) :
    D * (((Finset.Ico (x + 1) y).filter fun j => longRungsUse c Q (none, j) = 0).card : ℝ) ≤ 2 * walkWeight lo Q := by
  obtain ⟨ψ, ψ', a1, a2, -, -, -, -, a7⟩ := fanShared_parts H hlo hxy hy f
  have p0 := a7 _ _ Q hQ
  have p1 := fanSizes_nonneg a1 hQ.chain
  have p2 := fanSizes_nonneg a2 hQ.chain
  have p3 : 0 ≤ ∑ j ∈ Finset.Ico (x + 1) y, (longRungsUse c Q (none, j) : ℝ) * rungsRung c lo j := Finset.sum_nonneg fun j hj =>
    mul_nonneg (Nat.cast_nonneg _) (hlo _ _ (H.rung false (by have := Finset.mem_Ico.1 hj; omega))).le
  let F : ℕ → ℝ := fun j => (longRungsUse c Q (some (!f j), j) : ℝ) * rungsSide c lo (!f j) j
  have F0 : ∀ j, x ≤ j → j < y → 0 ≤ F j := fun j j1 j2 => mul_nonneg (Nat.cast_nonneg _) (hD.le.trans (hl j j1 j2))
  have FD : ∀ j, x ≤ j → j < y → longRungsUse c Q (some (!f j), j) ≠ 0 → D ≤ F j := fun j j1 j2 h =>
    (hl j j1 j2).trans (le_mul_of_one_le_left (hD.le.trans (hl j j1 j2)) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h))
  have one : ∀ j ∈ Finset.Ico (x + 1) y, (if longRungsUse c Q (none, j) = 0 then D else 0) ≤ F (j - 1) + F j := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have f1 := F0 i (by omega) (by omega)
    have f2 := F0 (i + 1) (by omega) hj.2
    rw [Nat.add_sub_cancel]
    split_ifs with h
    · have or : longRungsUse c Q (some (!f i), i) ≠ 0 ∨ longRungsUse c Q (some (!f (i + 1)), i + 1) ≠ 0 := by
        by_cases hf : f i = f (i + 1)
        · have := (fanShared_node H (hxy.trans hy) hy hQ (!f (i + 1)) (j := i) (by omega) (by omega) (by omega)).2
          rw [hf]; omega
        · have := fanShared_change H hy hQ (!f (i + 1)) (j := i) (by omega) hj.2
          have e1 : (!!f (i + 1)) = !f i := by revert hf; cases f i <;> cases f (i + 1) <;> simp
          rw [e1] at this; omega
      rcases or with h | h
      · linarith [FD i (by omega) (by omega) h]
      · linarith [FD (i + 1) (by omega) hj.2 h]
    · linarith
  have s1 := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at s1
  have s2 := fanShared_shift F0
  have s3 : ∑ j ∈ Finset.Ico (x + 1) y, F j ≤ ∑ j ∈ Finset.Ico x y, F j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun j hj _ => F0 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
  have e : ∑ j ∈ Finset.Ico x y, F j = ∑ j ∈ Finset.Ico x y, (longRungsUse c Q (some (!f j), j) : ℝ) * rungsSide c lo (!f j) j := rfl
  linarith

/-- **What a walk pays between the ends**: a third of `min (r j) D` for each column. -/
theorem fanSizes_pay (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x ≤ y) (hy : y ≤ K) (hD : 0 < D) (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j) (hQ : ModesTour G B (c b x) (c b' y) Q) :
    ∑ j ∈ Finset.Ico (x + 1) y, min (rungsRung c lo j) D ≤ 3 * walkWeight lo Q := by
  have h1 := fanSizes_unused H hlo hxy hy hD hl hQ
  have h2 := fanSizes_used H (fun a b h => (hlo a b h).le) hQ (F := (Finset.Ico (x + 1) y).filter fun j => ¬ longRungsUse c Q (none, j) = 0)
    (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1; omega)) fun j hj => (Finset.mem_filter.1 hj).2
  rw [← Finset.sum_filter_add_sum_filter_not _ fun j => longRungsUse c Q (none, j) = 0]
  have h3 := Finset.sum_le_card_nsmul ((Finset.Ico (x + 1) y).filter fun j => longRungsUse c Q (none, j) = 0) (fun j => min (rungsRung c lo j) D) D fun j _ => min_le_right _ _
  rw [nsmul_eq_mul] at h3
  have h4 : ∑ j ∈ (Finset.Ico (x + 1) y).filter (fun j => ¬ longRungsUse c Q (none, j) = 0), min (rungsRung c lo j) D ≤ ∑ j ∈ (Finset.Ico (x + 1) y).filter (fun j => ¬ longRungsUse c Q (none, j) = 0), rungsRung c lo j :=
    Finset.sum_le_sum fun j _ => min_le_left _ _
  linarith

/-- **Following the walk of least price, many rungs of any size.**  `ε D` is a cap for the price of a rung.  If the capped rungs between the ends cost together at least `8 ε` times the walk, then almost all of them are used by both walks, and this gains the part `2 ε`. -/
theorem fanSizes_follow (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x ≤ y) (hy : y ≤ K) (hD : 0 < D) (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j)
    (h2 : θ ≤ 2) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hP : ModesTour G B (c b x) (c b' y) P) (hmin : ∀ Q, ModesTour G B (c b x) (c b' y) Q → walkWeight lo P ≤ walkWeight lo Q)
    (h : 8 * ε * walkWeight lo P ≤ ∑ j ∈ Finset.Ico (x + 1) y, min (rungsRung c lo j) (ε * D)) : FanChangeGain G B lo θ (c b x) (c b' y) (2 * ε * walkWeight lo P) := by
  refine ⟨fun _ => P, modes_online_const P, fun _ => hP, fun w hw Z hZ => ?_⟩
  have uP := fanSizes_unused H hlo hxy hy hD hl hP
  have uZ := fanSizes_unused H hlo hxy hy hD hl hZ
  set F := (Finset.Ico (x + 1) y).filter fun j => ¬ longRungsUse c P (none, j) = 0 ∧ ¬ longRungsUse c Z (none, j) = 0 with hF
  have sub : F ⊆ Finset.range (K + 1) := fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1; omega)
  have b1 := fanSizes_used (φ := fun E => θ * lo E + (-1) * w E) H (fun a b h => by linarith [(hw a b h).2]) hP sub fun j hj => (Finset.mem_filter.1 hj).2.1
  have b2 := fanSizes_used (φ := fun E => 1 * w E + (-1) * lo E) H (fun a b h => by linarith [(hw a b h).1]) hZ sub fun j hj => (Finset.mem_filter.1 hj).2.2
  rw [fanLadders_lin] at b1 b2
  have b3 : (θ - 1) * ∑ j ∈ F, rungsRung c lo j ≤ ∑ j ∈ F, rungsRung c (fun E => θ * lo E + (-1) * w E) j + θ * ∑ j ∈ F, rungsRung c (fun E => 1 * w E + (-1) * lo E) j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have := (hw _ _ (H.rung false (Nat.lt_succ_iff.1 (Finset.mem_range.1 (sub hj))))).1
    have h' : rungsRung c lo j ≤ rungsRung c w j := this
    change _ ≤ (θ * rungsRung c lo j + (-1) * rungsRung c w j) + θ * (1 * rungsRung c w j + (-1) * rungsRung c lo j)
    have := mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ θ - 1)
    linarith
  have εD : 0 < ε * D := mul_pos hε hD
  have b4 : ∑ j ∈ Finset.Ico (x + 1) y, min (rungsRung c lo j) (ε * D) ≤ ∑ j ∈ F, rungsRung c lo j + ε * D * (((Finset.Ico (x + 1) y).filter fun j => longRungsUse c P (none, j) = 0).card : ℝ) + ε * D * (((Finset.Ico (x + 1) y).filter fun j => longRungsUse c Z (none, j) = 0).card : ℝ) := by
    rw [hF, Finset.sum_filter, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have r0 : 0 < rungsRung c lo j := hlo _ _ (H.rung false (by have := Finset.mem_Ico.1 hj; omega))
    have m1 := min_le_left (rungsRung c lo j) (ε * D)
    have m2 := min_le_right (rungsRung c lo j) (ε * D)
    by_cases k1 : longRungsUse c P (none, j) = 0 <;> by_cases k2 : longRungsUse c Z (none, j) = 0 <;> simp only [k1, k2, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false, ite_true, ite_false] <;> linarith
  have uP' := mul_le_mul_of_nonneg_left uP hε.le
  have uZ' := mul_le_mul_of_nonneg_left uZ hε.le
  have T0 := fanLadders_nonneg hlo hP.chain
  have z := hmin Z hZ
  set T := walkWeight lo P
  set z' := walkWeight lo Z
  set Λ := ∑ j ∈ F, rungsRung c lo j
  have c1 : 4 * ε * T - 2 * ε * (z' - T) ≤ Λ := by linarith
  have c2 := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ θ - 1)
  have c3 : (θ - 1) * (2 * ε * (z' - T)) ≤ 1 * (1 * (z' - T)) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by have := sub_nonneg.2 z; positivity) (by norm_num)
  have c4 : 2 / 3 * (4 * ε * T) ≤ (θ - 1) * (4 * ε * T) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have c5 : 1 * (z' - T) ≤ θ * (z' - T) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have c6 : 0 ≤ ε * T := by positivity
  have c7 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ θ)
  linarith

/-- **A long block.**  All rungs strictly between the ends cost at least `ε D`; the rungs at the changes cost together `R`, which is large against `M² D` and the short links.  Following the walk of least price gains the part `ε / (72 M²)` of `R`. -/
theorem fanSizes_long [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x < y) (hy : y ≤ K) (hD : 0 < D) {M ε R : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j ∧ rungsSide c lo (!f j) j ≤ M * D) (hr' : ∀ j, x ≤ j → j ≤ y → rungsRung c lo j ≤ M * D) (hr : ∀ j, x < j → j < y → ε * D ≤ rungsRung c lo j)
    (hR : R = ∑ j ∈ Finset.Ico (x + 1) y, if f (j - 1) ≠ f j then rungsRung c lo j else 0) (r1 : 6912 * M ^ 2 * D ≤ R) (r2 : 112 * M * ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j ≤ R) :
    FanChangeGain G B lo θ (c b x) (c b' y) (ε * R / (72 * M ^ 2)) := by
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H b b' (hxy.le.trans hy) hy) hlo
  refine ⟨fun _ => P, modes_online_const P, fun _ => hP, fun w hw Z hZ => ?_⟩
  have core := fanSizes_core H hlo hxy hy hD hl hr' hP hmin hZ
  have εD : ε * D ≤ D := by have := mul_le_mul_of_nonneg_right hε1 hD.le; linarith
  have share := fanShared_gain (θ := θ) (w := w) (D := ε * D) H (by linarith) hw hy (fun j j1 j2 => εD.trans (hl j j1 j2).1) hr hP hZ
  set σ := ∑ j ∈ Finset.Ico (x + 1) y, (if f (j - 1) ≠ f j then min (rungsRung c lo j) D else 0) with hσ
  set S := ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j
  set q : ℝ := ((fanSharedBoth c f x y P Z : ℕ) : ℝ)
  have q0 : 0 ≤ q := Nat.cast_nonneg _
  have M0 : 0 < M := by linarith
  have Rσ : R ≤ M * σ := by
    rw [hR, hσ, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_Ico.1 hj
    have r0 : 0 < rungsRung c lo j := hlo _ _ (H.rung false (by omega))
    by_cases hf : f (j - 1) = f j
    · rw [ite_eq_right (not_not.2 hf), ite_eq_right (not_not.2 hf), mul_zero]
    · rw [ite_eq_left hf, ite_eq_left hf, mul_min_of_nonneg _ _ M0.le]
      exact le_min (le_mul_of_one_le_left r0.le hM) (hr' j (by omega) (by omega))
  have z := hmin Z hZ
  have a1 : 112 * S ≤ σ := by
    have : M * (112 * S) ≤ M * σ := by linarith
    exact le_of_mul_le_mul_left this M0
  have a2 : 6912 * (M * D) ≤ σ := by
    have : M * (6912 * (M * D)) ≤ M * σ := by linarith
    exact le_of_mul_le_mul_left this M0
  set d := walkWeight lo Z - walkWeight lo P with hd
  have d0 : 0 ≤ d := sub_nonneg.2 z
  have MD : 0 < M * D := mul_pos M0 hD
  have a3 : 3 / 4 * σ ≤ 2 * d + 24 * (M * D * q) := by linarith
  -- in units of `M`
  have a4 : ε * R / (72 * M ^ 2) ≤ ε * σ / (72 * M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left Rσ (by positivity : 0 ≤ ε * (72 * M))
    linarith
  have a5 : ε * σ / (72 * M) ≤ d + 2 / 3 * (ε * D * q) := by
    rw [div_le_iff₀ (by positivity)]
    have b1 := mul_le_mul_of_nonneg_left a3 hε.le
    have b2 : ε * d ≤ M * d := mul_le_mul_of_nonneg_right (by linarith) d0
    have b3 : 0 ≤ M * d := by positivity
    have b4 : 0 ≤ ε * (M * D * q) := by positivity
    linarith
  have a6 : 2 / 3 * (ε * D * q) ≤ (θ - 1) * (ε * D * q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have a7 : d ≤ θ * d := le_mul_of_one_le_left d0 (by linarith)
  have a8 : θ * d = θ * walkWeight lo Z - θ * walkWeight lo P := by rw [hd]; ring
  linarith

/-- **A block with few changes**: `fanMany_plan` gains a part of the rungs at the changes. -/
theorem fanSizes_few [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x < y) (hy : y ≤ K) (hD : 0 < D) {M R : ℝ} (hM : 1 ≤ M) {N : ℕ}
    (hs : ∀ j, x ≤ j → j < y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j) (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j) (hr' : ∀ j, x ≤ j → j ≤ y → rungsRung c lo j ≤ M * D)
    (hR : R = ∑ j ∈ Finset.Ico (x + 1) y, if f (j - 1) ≠ f j then rungsRung c lo j else 0) (hN : fanSharedChanges f x y ≤ N) :
    FanChangeGain G B lo θ (c b x) (c b' y) (1 / 10 ^ (1218 * N + 3700) * (R / (3 * M))) := by
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H b b' (hxy.le.trans hy) hy) hlo
  have e1 : min x y = x := min_eq_left hxy.le
  have e2 : max x y = y := max_eq_right hxy.le
  have h := fanMany_plan H h1 h2 hlo N (hxy.le.trans hy) hy b b' f (by rw [e1, e2]; exact hs) (by rw [e1, e2]; exact hN)
  refine (fanSizes_of_plan (by positivity) hmin h).mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have p := fanSizes_pay H hlo hxy.le hy hD hl hP
  have M0 : 0 < M := by linarith
  have q : R ≤ M * ∑ j ∈ Finset.Ico (x + 1) y, min (rungsRung c lo j) D := by
    rw [hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_Ico.1 hj
    have r0 : 0 < rungsRung c lo j := hlo _ _ (H.rung false (by omega))
    by_cases hf : f (j - 1) = f j
    · rw [ite_eq_right (not_not.2 hf)]; positivity
    · rw [ite_eq_left hf, mul_min_of_nonneg _ _ M0.le]
      exact le_min (le_mul_of_one_le_left r0.le hM) (hr' j (by omega) (by omega))
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left p M0.le
  linarith

/-- **One block pays its two cuts.**  All rungs strictly between the ends cost at least `ε D`, where `ε` is chosen after `N`; the rungs at the changes cost together `R`, more than a part `ρ D / 64` for each column and more than `112 M` times the short links.
A long block gains by `fanSizes_long`, a short one by `fanSizes_few`. -/
theorem fanSizes_block [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x < y) (hy : y ≤ K) (hD : 0 < D) {M ε ρ R : ℝ} (hM : 1 ≤ M) {N : ℕ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hN : 442368 * M ^ 2 ≤ N * ρ) (hε : ε = 1 / 10 ^ (1218 * N + 3700) * ρ / (40000 * M)) (hs : ∀ j, x ≤ j → j < y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j ∧ rungsSide c lo (!f j) j ≤ M * D) (hr' : ∀ j, x ≤ j → j ≤ y → rungsRung c lo j ≤ M * D) (hr : ∀ j, x < j → j < y → ε * D ≤ rungsRung c lo j)
    (hR : R = ∑ j ∈ Finset.Ico (x + 1) y, if f (j - 1) ≠ f j then rungsRung c lo j else 0) (R0 : 0 < R) (r1 : ρ / 64 * D * ((y - (x + 1) : ℕ) : ℝ) ≤ R) (r2 : 112 * M * ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j ≤ R) :
    FanChangeGain G B lo θ (c b x) (c b' y) (48 * (ε * D) + ε / (144 * M ^ 2) * R) := by
  have M0 : 0 < M := by linarith
  have MM : 1 ≤ M ^ 2 := one_le_pow₀ hM
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 / 10 ^ (1218 * N + 3700) := ⟨_, rfl⟩
  have γ0 : 0 < γ := by rw [hγ]; positivity
  have γ1 : γ ≤ 1 := by rw [hγ, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  rw [← hγ] at hε
  have ε0 : 0 < ε := by rw [hε]; positivity
  have εM : ε * (40000 * M) = γ * ρ := by rw [hε]; field_simp
  have γρ : γ * ρ ≤ γ := mul_le_of_le_one_right γ0.le hρ1
  have ε1 : ε ≤ 1 := by
    have : ε * 1 ≤ ε * (40000 * M) := mul_le_mul_of_nonneg_left (by linarith) ε0.le
    linarith
  by_cases big : 6912 * M ^ 2 * D ≤ R
  · refine (fanSizes_long H h1 hlo hxy hy hD hM ε0 ε1 hl hr' hr hR big r2).mono ?_
    have a1 := mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ ε / (144 * M ^ 2))
    have a2 : ε / (144 * M ^ 2) * (6912 * M ^ 2 * D) = 48 * (ε * D) := by field_simp; ring
    have a3 : ε * R / (72 * M ^ 2) = ε / (144 * M ^ 2) * R + ε / (144 * M ^ 2) * R := by field_simp; ring
    linarith
  · have big := not_le.1 big
    have n1 : 1 ≤ y - (x + 1) := by
      by_contra h
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty] at hR
      linarith
    have n2 : (1 : ℝ) ≤ ((y - (x + 1) : ℕ) : ℝ) := by exact_mod_cast n1
    have few : y - (x + 1) ≤ N := by
      have a1 : ρ / 64 * D * ((y - (x + 1) : ℕ) : ℝ) < ρ / 64 * D * N := by
        have := mul_le_mul_of_nonneg_right hN hD.le
        linarith
      have := lt_of_mul_lt_mul_left a1 (by positivity)
      exact_mod_cast this.le
    have few' : fanSharedChanges f x y ≤ N := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact few)
    refine (fanSizes_few H h1 h2 hlo hxy hy hD hM hs (fun j j1 j2 => (hl j j1 j2).1) hr' hR few').mono ?_
    rw [← hγ]
    have b1 : ρ / 64 * D ≤ R := le_trans (le_mul_of_one_le_right (by positivity) n2) r1
    have b2 : 48 * (ε * D) ≤ γ * (R / (6 * M)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have c1 : ε * D * (40000 * M) = γ * (ρ * D) := by linear_combination D * εM
      have c2 := mul_le_mul_of_nonneg_left b1 γ0.le
      have c3 : 0 ≤ γ * (ρ * D) := by positivity
      linarith
    have b3 : ε / (144 * M ^ 2) * R ≤ γ * (R / (6 * M)) := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have c1 : ε ≤ γ := by
        have : ε * 1 ≤ ε * (40000 * M) := mul_le_mul_of_nonneg_left (by linarith) ε0.le
        linarith
      have c2 : 6 * M ≤ 144 * M ^ 2 := by nlinarith
      have c3 := mul_le_mul (mul_le_mul_of_nonneg_right c1 R0.le) c2 (by positivity) (by positivity)
      linarith
    have b4 : γ * (R / (3 * M)) = γ * (R / (6 * M)) + γ * (R / (6 * M)) := by field_simp; ring
    linarith

end Core

/-! ## Cutting the ladder at a column -/

section Cut

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {f : ℕ → Bool} {x y p q m k : ℕ} {b b' σ : Bool}

/-- **Cutting at a column `p` between the ends costs at most `24` times its rung.**  Gains of the two parts add up.
An offline tour of least price is folded to both parts; it uses each link at most twice, so the two folds cost at most six more passages of the rung. -/
theorem fanSizes_cut (H : RungsLadder G B K c) (h1 : 0 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hx : x < p) (hp : p < y) (hy : y ≤ K) {γ₁ γ₂ : ℝ}
    (g1 : FanChangeGain G (fanGateBlock c 0 p) lo θ (c b x) (c σ p) γ₁) (g2 : FanChangeGain G (fanGateBlock c p (K - p)) lo θ (c σ p) (c b' y) γ₂) : FanChangeGain G B lo θ (c b x) (c b' y) (γ₁ + γ₂ - 24 * rungsRung c lo p) := by
  obtain ⟨W, w1, w2, w3⟩ := g1
  obtain ⟨T, t1, t2, t3⟩ := g2
  have s1 : fanGateBlock c 0 p ⊆ B := fanGate_sub H (by omega)
  have s2 : fanGateBlock c p (K - p) ⊆ B := fanGate_sub H (by omega)
  obtain ⟨N, n1, n2, n3, n4⟩ := fanGate_then w1 (fun w => fanGate_lift s1 (looks_way (w2 w))) t1 fun w => fanGate_lift s2 (looks_way (t2 w))
  refine ⟨N, n1, fun w => (n2 w).tour fun v hv => ?_, fun w hw Z hZ => ?_⟩
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rw [n4]
    by_cases h : j ≤ p
    · exact Or.inl (((w2 w).mem _).2 (fanGate_mem.2 ⟨a, j, h, by rw [Nat.zero_add]⟩))
    · exact Or.inr (((t2 w).mem _).2 (fanGate_mem.2 ⟨a, j - p, by omega, by rw [Nat.add_sub_cancel' (by omega)]⟩))
  · have w0 := fanLight_pos hlo hw
    obtain ⟨Q, hQ, hmin⟩ := chords_shortest (fanGate_tour H b b' (by omega : x ≤ K) hy) w0
    have two : ∀ {u v}, BranchLink G B u v → (modesUse s(u, v) Q : ℝ) ≤ 2 := fun h => fanLight_twice w0 hQ hmin h
    obtain ⟨Z₁, z1, z2⟩ := fanLight_fold H w0 (Nat.zero_le p) (by omega) (by omega : x ≤ K) hy hQ σ σ
    obtain ⟨Z₂, z3, z4⟩ := fanLight_fold H w0 (show p ≤ K by omega) le_rfl (by omega : x ≤ K) hy hQ σ σ
    have e1 : fanLightPos c 0 p σ σ b x = c b x := by unfold fanLightPos; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have e2 : fanLightPos c 0 p σ σ b' y = c σ p := by unfold fanLightPos; rw [ite_eq_right (by omega), ite_eq_left hp]
    have e3 : fanLightPos c p K σ σ b x = c σ p := by unfold fanLightPos; rw [ite_eq_left hx]
    have e4 : fanLightPos c p K σ σ b' y = c b' y := by unfold fanLightPos; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e1, e2, Nat.sub_zero] at z1
    rw [e3, e4] at z3
    rw [ite_eq_right (lt_irrefl 0), ite_eq_left (show p < K by omega), fanLight_pay_zero] at z2
    rw [ite_eq_left (show 0 < p by omega), ite_eq_right (lt_irrefl K), fanLight_pay_all H hQ] at z4
    have c1 := w3 w (fun a b h => hw a b ⟨h.1, s1 h.2.1, s1 h.2.2⟩) Z₁ z1
    have c2 := t3 w (fun a b h => hw a b ⟨h.1, s2 h.2.1, s2 h.2.2⟩) Z₂ z3
    have hr := H.rung false (show p ≤ K by omega)
    have r0 : 0 < rungsRung c w p := w0 _ _ hr
    have r1 : rungsRung c w p ≤ θ * rungsRung c lo p := (hw _ _ hr).2
    have rl : 0 < rungsRung c lo p := hlo _ _ hr
    have u1 : (longRungsUse c Q (some (!σ), p) : ℝ) * rungsRung c w p ≤ 2 * rungsRung c w p := mul_le_mul_of_nonneg_right (two (H.side (!σ) (show p < K by omega))) r0.le
    have u2 : (longRungsUse c Q (some (!σ), p - 1) : ℝ) * rungsRung c w p ≤ 2 * rungsRung c w p := mul_le_mul_of_nonneg_right (two (H.side (!σ) (show p - 1 < K by omega))) r0.le
    have u3 : fanLightRung c w Q p ≤ 2 * rungsRung c w p := mul_le_mul_of_nonneg_right (two hr) r0.le
    have r2 : rungsRung c w p ≤ 2 * rungsRung c lo p := r1.trans (mul_le_mul_of_nonneg_right h2 rl.le)
    have a1 : walkWeight w Z₁ + walkWeight w Z₂ ≤ walkWeight w Z + 12 * rungsRung c lo p := by linarith [hmin Z hZ]
    have a2 := mul_le_mul_of_nonneg_left a1 h1
    have a3 := mul_le_mul_of_nonneg_right h2 rl.le
    rw [n3]
    linarith

omit [Fintype V] in
/-- Columns of a part. -/
theorem fanSizes_shift (c : Bool → ℕ → V) (m q n : ℕ) : fanGateBlock (fun a i => c a (m + i)) q n = fanGateBlock c (m + q) n := by
  ext v
  simp only [fanGate_mem, Nat.add_assoc]

/-- Sums over the columns of a part. -/
theorem fanSizes_sum (F : ℕ → ℝ) (m i j : ℕ) : ∑ n ∈ Finset.Ico (m + i) (m + j), F n = ∑ n ∈ Finset.Ico i j, F (m + n) := by
  rw [Finset.sum_Ico_add, Nat.add_comm i, Nat.add_comm j]

/-- **The cut in a part** `m, …, K` of the ladder. -/
theorem fanSizes_cut_part (H : RungsLadder G B K c) (h1 : 0 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hm : m ≤ x) (hx : x < p) (hp : p < y) (hy : y ≤ K) {γ₁ γ₂ : ℝ}
    (g1 : FanChangeGain G (fanGateBlock c m (p - m)) lo θ (c b x) (c σ p) γ₁) (g2 : FanChangeGain G (fanGateBlock c p (K - p)) lo θ (c σ p) (c b' y) γ₂) :
    FanChangeGain G (fanGateBlock c m (K - m)) lo θ (c b x) (c b' y) (γ₁ + γ₂ - 24 * rungsRung c lo p) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ p by omega)
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ y by omega)
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ K by omega)
  have sub : fanGateBlock c m (m + K - m) ⊆ B := fanGate_sub H (by omega)
  refine fanSizes_cut (c := fun a i => c a (m + i)) (x := x) (p := p) (y := y) (σ := σ) (fanGate_block H (show m + (m + K - m) ≤ m + K by omega)) h1 h2 (fun a b h => hlo a b ⟨h.1, sub h.2.1, sub h.2.2⟩) (by omega) (by omega) (by omega) ?_ ?_
  · rw [fanSizes_shift]
    simpa only [Nat.add_zero, Nat.add_sub_cancel_left] using g1
  · rw [fanSizes_shift, Nat.add_sub_cancel_left]
    simpa only [Nat.add_sub_add_left] using g2

omit [Fintype V] in
/-- Links of a part have positive prices. -/
theorem fanSizes_part_pos (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hmk : m ≤ k) (hk : k ≤ K) : ∀ a b, BranchLink G (fanGateBlock c m (k - m)) a b → 0 < lo s(a, b) := fun a b h => by
  have sub : fanGateBlock c m (k - m) ⊆ B := fanGate_sub H (by omega)
  exact hlo a b ⟨h.1, sub h.2.1, sub h.2.2⟩

omit [Fintype V] in
/-- A part has a tour. -/
theorem fanSizes_part_tour (H : RungsLadder G B K c) (b b' : Bool) (hp : m ≤ p) (hpk : p ≤ k) (hq : m ≤ q) (hqk : q ≤ k) (hk : k ≤ K) : ∃ l, ModesTour G (fanGateBlock c m (k - m)) (c b p) (c b' q) l := by
  have := fanGate_tour (fanGate_block H (show m + (k - m) ≤ K by omega)) b b' (i := p - m) (k := q - m) (by omega) (by omega)
  simpa only [Nat.add_sub_cancel' hp, Nat.add_sub_cancel' hq] using this

/-- A part, without a gain. -/
theorem fanSizes_part_zero (H : RungsLadder G B K c) (h1 : 0 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (b b' : Bool) (hp : m ≤ p) (hpk : p ≤ k) (hq : m ≤ q) (hqk : q ≤ k) (hk : k ≤ K) : FanChangeGain G (fanGateBlock c m (k - m)) lo θ (c b p) (c b' q) 0 := by
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanSizes_part_tour H b b' hp hpk hq hqk hk) (fanSizes_part_pos H hlo (hp.trans hpk) hk)
  exact fanSizes_zero h1 hP hmin

/-- **A part without a change strictly between the ends** gains a fixed part of its least price. -/
theorem fanSizes_part_plain (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hp : m ≤ p) (hpq : p ≤ q) (hqk : q ≤ k) (hk : k ≤ K)
    (hs : ∀ j, p ≤ j → j < q → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j) (hf : ∀ j, p < j → j < q → f (j - 1) = f j) {P : List V} (hmin : ∀ Q, ModesTour G (fanGateBlock c m (k - m)) (c b p) (c b' q) Q → walkWeight lo P ≤ walkWeight lo Q) :
    FanChangeGain G (fanGateBlock c m (k - m)) lo θ (c b p) (c b' q) (1 / 10 ^ 4918 * walkWeight lo P) := by
  refine fanSizes_of_plan (by positivity) hmin ?_
  have m1 : min (p - m) (q - m) = p - m := min_eq_left (by omega)
  have m2 : max (p - m) (q - m) = q - m := max_eq_right (by omega)
  have := fanMany_plan (fanGate_block H (show m + (k - m) ≤ K by omega)) h1 h2 (fanSizes_part_pos H hlo (by omega) hk) (x := p - m) (y := q - m) 1 (by omega) (by omega) b b' (fun i => f (m + i))
    (fun j j1 j2 => by rw [m1] at j1; rw [m2] at j2; exact hs (m + j) (by omega) (by omega)) (by
      rw [m1, m2, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j hj => ?_)]
      · exact Nat.zero_le _
      · have hj := Finset.mem_Ico.1 hj
        have := hf (m + j) (by omega) (by omega)
        rw [Nat.add_sub_assoc (by omega)] at this
        exact not_not.2 this)
  simpa only [Nat.add_sub_cancel' hp, Nat.add_sub_cancel' (hp.trans hpq)] using this

omit [Fintype V] [DecidableEq V] in
/-- **The way along the short links**, with the rungs at the changes. -/
theorem fanSizes_way (H : RungsLadder G B K c) : ∀ y, x < y → y ≤ K →
    ∃ l, LooksWay G B (c (f x) x) (c (f (y - 1)) y) l ∧ walkWeight lo l = ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j + ∑ j ∈ Finset.Ico (x + 1) y, if f (j - 1) ≠ f j then rungsRung c lo j else 0 := by
  intro y hy
  induction y, hy using Nat.le_induction with
  | base =>
    intro h
    refine ⟨_, rungs_pair (H.side (f x) (by omega : x < K)), ?_⟩
    rw [rungs_pair_weight, Finset.Ico_self, Finset.sum_empty, add_zero, Nat.succ_eq_add_one, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    rfl
  | succ j hj ih =>
    intro h
    obtain ⟨l, l1, l2⟩ := ih (by omega)
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top hj]
    obtain ⟨l', l3, l4⟩ : ∃ l', LooksWay G B (c (f x) x) (c (f j) j) l' ∧ walkWeight lo l' = walkWeight lo l + if f (j - 1) ≠ f j then rungsRung c lo j else 0 := by
      by_cases hf : f (j - 1) = f j
      · rw [ite_eq_right (not_not.2 hf)]; exact ⟨l, hf ▸ l1, by simp⟩
      · rw [ite_eq_left hf]
        have e : f j = !f (j - 1) := by revert hf; cases f (j - 1) <;> cases f j <;> simp
        obtain ⟨M, m1, m2, -⟩ := longRungs_glue l1 (rungs_pair (H.rung (f (j - 1)) (by omega : j ≤ K)))
        exact ⟨M, e ▸ m1, by rw [m2, rungs_pair_weight, rungs_rung lo]⟩
    obtain ⟨M, m1, m2, -⟩ := longRungs_glue l3 (rungs_pair (H.side (f j) (by omega : j < K)))
    refine ⟨M, m1, ?_⟩
    rw [m2, rungs_pair_weight, l4, l2]
    change _ + rungsSide c lo (f j) j = _
    ring

/-- **A cheap way between the ends** (the rungs at the changes and the short links together are a small part of the tour): cut at the first and the last change.
The outer parts have no change strictly inside, and the middle part is a small part of the tour or its ends are near to each other. -/
theorem fanSizes_near (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x < y) (hy : y ≤ K) (hs : ∀ j, x ≤ j → j < y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    {P : List V} (hP : ModesTour G B (c b x) (c b' y) P) (hmin : ∀ Q, ModesTour G B (c b x) (c b' y) Q → walkWeight lo P ≤ walkWeight lo Q) {ρ : ℝ} (hρ : ρ = 1 / 10 ^ 4921)
    (h : ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j + ∑ j ∈ Finset.Ico (x + 1) y, (if f (j - 1) ≠ f j then rungsRung c lo j else 0) ≤ 2 * ρ * walkWeight lo P) : FanChangeGain G B lo θ (c b x) (c b' y) (ρ * walkWeight lo P) := by
  have T0 := fanLadders_nonneg hlo hP.chain
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have eγ : (1 : ℝ) / 10 ^ 4918 = 1000 * ρ := by
    rw [hρ, show (4921 : ℕ) = 4918 + 3 from rfl, pow_add]; field_simp; norm_num
  have ρT : 0 ≤ ρ * walkWeight lo P := by positivity
  set C := (Finset.Ico (x + 1) y).filter fun j => f (j - 1) ≠ f j with hC
  have e1 : min x y = x := min_eq_left hxy.le
  have e2 : max x y = y := max_eq_right hxy.le
  by_cases c1 : C.card ≤ 1
  · have := fanMany_plan H h1 h2 hlo 1 (hxy.le.trans hy) hy b b' f (by rw [e1, e2]; exact hs) (by rw [e1, e2]; exact c1)
    refine (fanSizes_of_plan (P := P) (γ := 1 / 10 ^ 4918) (by positivity) hmin this).mono ?_
    rw [eγ]; linarith
  have c1 := not_le.1 c1
  have ne : C.Nonempty := Finset.card_pos.1 (by omega)
  set u := C.min' ne with hu
  set v := C.max' ne with hv
  have uv : u < v := Finset.min'_lt_max'_of_card C c1
  obtain ⟨u1, u2⟩ := Finset.mem_filter.1 (C.min'_mem ne)
  obtain ⟨v1, v2⟩ := Finset.mem_filter.1 (C.max'_mem ne)
  have u1 := Finset.mem_Ico.1 u1
  have v1 := Finset.mem_Ico.1 v1
  rw [← hu] at u1 u2
  rw [← hv] at v1 v2
  have before : ∀ j, x < j → j < u → f (j - 1) = f j := fun j j1 j2 => by
    by_contra h'
    have := C.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, h'⟩)
    omega
  have after : ∀ j, v < j → j < y → f (j - 1) = f j := fun j j1 j2 => by
    by_contra h'
    have := C.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, h'⟩)
    omega
  set τ := f (v - 1) with hτ
  set S := ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j with hS
  set R := ∑ j ∈ Finset.Ico (x + 1) y, (if f (j - 1) ≠ f j then rungsRung c lo j else 0) with hR
  have r0 : ∀ j ∈ Finset.Ico (x + 1) y, 0 ≤ if f (j - 1) ≠ f j then rungsRung c lo j else 0 := fun j hj => by
    have : 0 < rungsRung c lo j := hlo _ _ (H.rung false (by have := Finset.mem_Ico.1 hj; omega))
    split_ifs <;> linarith
  have s0 : ∀ j ∈ Finset.Ico x y, 0 ≤ rungsSide c lo (f j) j := fun j hj => (hlo _ _ (H.side (f j) (by have := Finset.mem_Ico.1 hj; omega))).le
  have ru : rungsRung c lo u ≤ R := by
    have := Finset.single_le_sum r0 (Finset.mem_Ico.2 u1)
    rwa [ite_eq_left u2] at this
  have rv : rungsRung c lo v ≤ R := by
    have := Finset.single_le_sum r0 (Finset.mem_Ico.2 v1)
    rwa [ite_eq_left v2] at this
  have S0 : 0 ≤ S := Finset.sum_nonneg s0
  -- least prices of the three parts
  obtain ⟨P₁, p1, m1⟩ := chords_shortest (fanSizes_part_tour H b (f u) (m := 0) (k := u) (p := x) (q := u) (by omega) (by omega) (by omega) le_rfl (by omega)) (fanSizes_part_pos H hlo (by omega) (by omega))
  obtain ⟨P₂, p2, m2⟩ := chords_shortest (fanSizes_part_tour H (f u) τ (m := u) (k := v) (p := u) (q := v) le_rfl uv.le uv.le le_rfl (by omega)) (fanSizes_part_pos H hlo uv.le (by omega))
  obtain ⟨P₃, p3, m3⟩ := chords_shortest (fanSizes_part_tour H τ b' (m := v) (k := K) (p := v) (q := y) le_rfl (by omega) (by omega) hy le_rfl) (fanSizes_part_pos H hlo (by omega) le_rfl)
  have T1 := fanLadders_nonneg (fanSizes_part_pos H hlo (by omega) (by omega)) p1.chain
  have T2 := fanLadders_nonneg (fanSizes_part_pos H hlo uv.le (by omega)) p2.chain
  have T3 := fanLadders_nonneg (fanSizes_part_pos H hlo (by omega) le_rfl) p3.chain
  have total : walkWeight lo P ≤ walkWeight lo P₁ + walkWeight lo P₂ + walkWeight lo P₃ := by
    have b1 : fanGateBlock c 0 (u - 0) ⊆ B := fanGate_sub H (by omega)
    have b2 : fanGateBlock c u (v - u) ⊆ B := fanGate_sub H (by omega)
    have b3 : fanGateBlock c v (K - v) ⊆ B := fanGate_sub H (by omega)
    obtain ⟨L, l1, l2, l3⟩ := longRungs_glue (fanGate_lift b1 (looks_way p1)) (fanGate_lift b2 (looks_way p2))
    obtain ⟨L', l4, l5, l6⟩ := longRungs_glue l1 (fanGate_lift b3 (looks_way p3))
    rw [← l2, ← l5]
    refine hmin L' (l4.tour fun w hw => ?_)
    obtain ⟨a, j, hj, rfl⟩ := (H.mem w).1 hw
    rw [l6, l3]
    by_cases j1 : j ≤ u
    · exact Or.inl (Or.inl ((p1.mem _).2 (fanGate_mem.2 ⟨a, j, by omega, by rw [Nat.zero_add]⟩)))
    by_cases j2 : j ≤ v
    · exact Or.inl (Or.inr ((p2.mem _).2 (fanGate_mem.2 ⟨a, j - u, by omega, by rw [Nat.add_sub_cancel' (by omega)]⟩)))
    · exact Or.inr ((p3.mem _).2 (fanGate_mem.2 ⟨a, j - v, by omega, by rw [Nat.add_sub_cancel' (by omega)]⟩))
  have g1 := fanSizes_part_plain (f := f) (b := b) (b' := f u) H h1 h2 hlo (Nat.zero_le x) (by omega : x ≤ u) le_rfl (by omega) (fun j j1 j2 => hs j j1 (by omega)) before m1
  have g3 := fanSizes_part_plain (f := f) (b := τ) (b' := b') H h1 h2 hlo (le_refl v) (by omega : v ≤ y) hy le_rfl (fun j j1 j2 => hs j (by omega) j2) after m3
  -- the middle
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / 10 ^ 1000 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have ηρ : 10000 * ρ ≤ η := by
    have : 1000 * ρ ≤ η * (1 / 10) := by
      rw [← eγ, hη, show (4918 : ℕ) = 1000 + 3918 from rfl, pow_add, ← one_div_mul_one_div]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num : (10 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))) (by rw [← hη]; exact η0.le)
    linarith
  obtain ⟨γ, γ1, g2⟩ : ∃ γ : ℝ, 1000 * ρ * walkWeight lo P / 2 ≤ γ + 1000 * ρ * (walkWeight lo P₁ + walkWeight lo P₃) ∧ FanChangeGain G (fanGateBlock c u (v - u)) lo θ (c (f u) u) (c τ v) γ := by
    by_cases mid : walkWeight lo P / 2 ≤ walkWeight lo P₂
    · refine ⟨η / 2 * walkWeight lo P₂, ?_, ?_⟩
      · have k1 : 1000 * ρ ≤ η / 2 := by linarith
        have k2 := mul_le_mul_of_nonneg_right k1 T2
        have k3 := mul_le_mul_of_nonneg_left mid (by positivity : 0 ≤ 1000 * ρ)
        have k4 : 0 ≤ 1000 * ρ * (walkWeight lo P₁ + walkWeight lo P₃) := by positivity
        linarith
      · have H' := fanGate_block H (show u + (v - u) ≤ K by omega)
        have pos' := fanSizes_part_pos H hlo uv.le (show v ≤ K by omega)
        obtain ⟨l, l1, l2⟩ := fanSizes_way (lo := lo) (x := 0) (f := fun i => f (u + i)) H' (v - u) (by omega) le_rfl
        have key := fanEnds_closed H' h1 h2 pos' (f u) (Nat.zero_le (v - u))
        rw [← hη] at key
        have e3 : u + (v - u) = v := by omega
        have e4 : u + (v - u - 1) = v - 1 := by omega
        simp only [Nat.add_zero, e3, e4] at l1 key
        have l3 : walkWeight lo l ≤ S + R := by
          rw [l2]
          refine add_le_add ?_ ?_
          · have := fanSizes_sum (fun j => rungsSide c lo (f j) j) u 0 (v - u)
            rw [Nat.add_zero, e3] at this
            refine (this.symm.le).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega)) fun j hj _ => s0 j hj)
          · have := fanSizes_sum (fun j => if f (j - 1) ≠ f j then rungsRung c lo j else 0) u (0 + 1) (v - u)
            rw [e3] at this
            refine le_trans (Finset.sum_le_sum fun j hj => ?_) (this.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega)) fun j hj _ => r0 j hj))
            have hj := Finset.mem_Ico.1 hj
            rw [← Nat.add_sub_assoc (by omega)]
            exact le_rfl
        refine fanSizes_of_plan (by positivity) m2 (fanEnds_near h2 (by positivity) pos' key l1 fun Q hQ => ?_)
        have k1 : 4 * ρ ≤ η / 20 := by linarith
        have k2 := mul_le_mul_of_nonneg_right k1 T2
        have k3 := mul_le_mul_of_nonneg_left mid ρ0.le
        have k4 := mul_le_mul_of_nonneg_left (m2 Q hQ) (by positivity : 0 ≤ η / 20)
        linarith
    · refine ⟨0, ?_, fanSizes_part_zero H (by linarith) hlo _ _ le_rfl uv.le uv.le le_rfl (by omega)⟩
      have := mul_le_mul_of_nonneg_left (show walkWeight lo P / 2 ≤ walkWeight lo P₁ + walkWeight lo P₃ by linarith) (by positivity : 0 ≤ 1000 * ρ)
      linarith
  have g4 := fanSizes_cut_part H (by linarith) h2 hlo le_rfl uv (show v < y by omega) hy g2 g3
  have g5 := fanSizes_cut H (by linarith) h2 hlo (show x < u by omega) (show u < y by omega) hy (by simpa only [Nat.sub_zero] using g1) g4
  refine g5.mono ?_
  rw [eγ]
  linarith

end Cut

/-! ## The blocks between very light rungs -/

section Blocks

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ D M ρ ε : ℝ} {N : ℕ} {f : ℕ → Bool} {x y p q u v m k : ℕ} {b b' : Bool}

/-- **What is given from here on**: a ladder, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, the class between the columns `x < y`, and the constants: `ρ` depends on nothing, `N` on `M` and `ρ`, and `ε` on `N`. -/
structure FanSizesRun (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ D M ρ ε : ℝ) (N : ℕ) (f : ℕ → Bool) (x y : ℕ) : Prop where
  ladder : RungsLadder G B K c
  low : 5 / 3 ≤ θ
  high : θ ≤ 2
  pos : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)
  one : 1 ≤ M
  size : 0 < D
  sizes : FanLightSizes c lo f x y D M
  lt : x < y
  col : y ≤ K
  part : ρ = 1 / 10 ^ 4921
  many : 442368 * M ^ 2 ≤ N * ρ
  cap : ε = 1 / 10 ^ (1218 * N + 3700) * ρ / (40000 * M)

omit [Fintype V] [DecidableEq V] in
/-- The constants are small. -/
theorem FanSizesRun.small (R : FanSizesRun G B K c lo θ D M ρ ε N f x y) : 0 < ρ ∧ ρ ≤ 1 / 10 ^ 200 ∧ 0 < ε ∧ ε ≤ ρ / 40000 := by
  have hM := R.one
  have ρ0 : 0 < ρ := by rw [R.part]; positivity
  refine ⟨ρ0, by rw [R.part]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)), by rw [R.cap]; positivity, ?_⟩
  rw [R.cap]
  have g1 : (1 : ℝ) / 10 ^ (1218 * N + 3700) ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  exact div_le_div₀ ρ0.le (mul_le_of_le_one_left ρ0.le g1) (by norm_num) (by linarith)

/-- **The value of the columns `p, …, q`**: the rungs at the changes that cost at least `t`, less `a` for each column with such a rung, less `s` times the short links; all this times `κ`. -/
noncomputable def fanSizesVal (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) (κ t a s : ℝ) (p q : ℕ) : ℝ :=
  κ * (∑ j ∈ Finset.Ico (p + 1) q, (if t ≤ rungsRung c lo j then (if f (j - 1) ≠ f j then rungsRung c lo j else 0) - a else 0) - s * ∑ j ∈ Finset.Ico p q, rungsSide c lo (f j) j)

omit [Fintype V] [DecidableEq V] in
/-- No columns. -/
theorem fanSizes_val_self (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) (κ t a s : ℝ) (p : ℕ) : fanSizesVal c lo f κ t a s p p = 0 := by
  simp [fanSizesVal]

omit [Fintype V] [DecidableEq V] in
/-- **Values add up** at a column whose rung costs less than `t`. -/
theorem fanSizes_val_add (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) (κ t a s : ℝ) (huv : u < v) (hvy : v ≤ y) (h : v = y ∨ rungsRung c lo v < t) :
    fanSizesVal c lo f κ t a s u y = fanSizesVal c lo f κ t a s u v + fanSizesVal c lo f κ t a s v y := by
  rcases h with rfl | h
  · rw [fanSizes_val_self, add_zero]
  rcases hvy.eq_or_lt with rfl | hvy
  · rw [fanSizes_val_self, add_zero]
  unfold fanSizesVal
  rw [← Finset.sum_Ico_consecutive _ (show u + 1 ≤ v by omega) hvy.le, ← Finset.sum_Ico_consecutive (fun j => rungsSide c lo (f j) j) huv.le hvy.le, Finset.sum_eq_sum_Ico_succ_bot hvy, ite_eq_right (not_le.2 h)]
  ring

/-- **A block of positive value** gains its value, and `48 ε D` for two cuts. -/
theorem fanSizes_piece (R : FanSizesRun G B K c lo θ D M ρ ε N f x y) (hm : m ≤ p) (hxp : x ≤ p) (hpq : p < q) (hqy : q ≤ y) (hqk : q ≤ k) (hk : k ≤ K) (hr : ∀ j, p < j → j < q → ε * D ≤ rungsRung c lo j)
    (hv : 0 < fanSizesVal c lo f (ε / (144 * M ^ 2)) (ε * D) (ρ / 64 * D) (112 * M) p q) :
    FanChangeGain G (fanGateBlock c m (k - m)) lo θ (c b p) (c b' q) (48 * (ε * D) + fanSizesVal c lo f (ε / (144 * M ^ 2)) (ε * D) (ρ / 64 * D) (112 * M) p q) := by
  obtain ⟨ρ0, ρ1, ε0, ε1⟩ := R.small
  have H := R.ladder
  have hM := R.one
  have hD := R.size
  have M0 : 0 < M := by linarith
  have pos := fanSizes_part_pos H R.pos (show m ≤ k by omega) hk
  have e1 : m + (p - m) = p := by omega
  have e2 : m + (q - m) = q := by omega
  have e0 : m + (p - m + 1) = p + 1 := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ j ∈ Finset.Ico (p - m + 1) (q - m), if f (m + (j - 1)) ≠ f (m + j) then rungsRung (fun a i => c a (m + i)) lo j else 0 := ⟨_, rfl⟩
  have hQ' : ∑ j ∈ Finset.Ico (p + 1) q, (if f (j - 1) ≠ f j then rungsRung c lo j else 0) = Q := by
    have := fanSizes_sum (fun j => if f (j - 1) ≠ f j then rungsRung c lo j else 0) m (p - m + 1) (q - m)
    rw [e0, e2] at this
    rw [this, hQ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_Ico.1 hj
    rw [← Nat.add_sub_assoc (by omega)]
    rfl
  have hS : ∑ j ∈ Finset.Ico (p - m) (q - m), rungsSide (fun a i => c a (m + i)) lo (f (m + j)) j = ∑ j ∈ Finset.Ico p q, rungsSide c lo (f j) j := by
    have := fanSizes_sum (fun j => rungsSide c lo (f j) j) m (p - m) (q - m)
    rw [e1, e2] at this
    exact this.symm
  have hN : q - m - (p - m + 1) = q - (p + 1) := by omega
  set S := ∑ j ∈ Finset.Ico p q, rungsSide c lo (f j) j with hS'
  have S0 : 0 ≤ S := Finset.sum_nonneg fun j hj => (R.pos _ _ (H.side (f j) (by have := Finset.mem_Ico.1 hj; omega))).le
  have val : fanSizesVal c lo f (ε / (144 * M ^ 2)) (ε * D) (ρ / 64 * D) (112 * M) p q = ε / (144 * M ^ 2) * (Q - ρ / 64 * D * ((q - (p + 1) : ℕ) : ℝ) - 112 * M * S) := by
    unfold fanSizesVal
    rw [Finset.sum_congr rfl fun j hj => ite_eq_left (hr j (by have := Finset.mem_Ico.1 hj; omega) (Finset.mem_Ico.1 hj).2), Finset.sum_sub_distrib, hQ', Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    ring
  rw [val] at hv ⊢
  have κ0 : 0 < ε / (144 * M ^ 2) := by positivity
  have hv' := (mul_pos_iff_of_pos_left κ0).1 hv
  have N0 : 0 ≤ ρ / 64 * D * ((q - (p + 1) : ℕ) : ℝ) := by positivity
  have S1 : 0 ≤ 112 * M * S := by positivity
  have := fanSizes_block (fanGate_block H (show m + (k - m) ≤ K by omega)) R.low R.high pos (x := p - m) (y := q - m) (f := fun i => f (m + i)) (b := b) (b' := b') (R := Q) (N := N) (ρ := ρ) (by omega) (by omega) hD hM ρ0 (ρ1.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))) R.many R.cap
    (fun j j1 j2 => R.sizes.short (m + j) (by omega) (by omega)) (fun j j1 j2 => R.sizes.long (m + j) (by omega) (by omega)) (fun j j1 j2 => R.sizes.rung_le (m + j) (by omega) (by omega)) (fun j j1 j2 => hr (m + j) (by omega) (by omega))
    hQ (by linarith) (by rw [hN]; linarith) (by rw [hS]; linarith)
  simp only [e1, e2] at this
  refine this.mono ?_
  have := mul_le_mul_of_nonneg_left (show Q - ρ / 64 * D * ((q - (p + 1) : ℕ) : ℝ) - 112 * M * S ≤ Q by linarith) κ0.le
  linarith

/-- **The way to the end gains the value of the columns behind `u`**, for the end `y` and for each column `u` with a very light rung.
Take the next very light column `v`.  If the columns from `u` to `v` have positive value, they are cut out as a block, which pays both cuts.  Otherwise nothing is cut there. -/
theorem fanSizes_reach (R : FanSizesRun G B K c lo θ D M ρ ε N f x y) (b' : Bool) : ∀ (n u p m : ℕ) (a : Bool), y - u ≤ n → m ≤ p → x ≤ p → p ≤ u → u ≤ y → (u = p ∨ u = y ∨ rungsRung c lo u < ε * D) →
    FanChangeGain G (fanGateBlock c m (K - m)) lo θ (c a p) (c b' y) (fanSizesVal c lo f (ε / (144 * M ^ 2)) (ε * D) (ρ / 64 * D) (112 * M) u y) := by
  have H := R.ladder
  have hy := R.col
  have h1 : 0 ≤ θ := by linarith [R.low]
  obtain ⟨ρ0, ρ1, ε0, ε1⟩ := R.small
  have εD : 0 < ε * D := mul_pos ε0 R.size
  intro n
  induction n with
  | zero =>
    intro u p m a hn hm hx hp hu _
    obtain rfl : u = y := by omega
    rw [fanSizes_val_self]
    exact fanSizes_part_zero H h1 R.pos a b' hm (by omega) (by omega) hy le_rfl
  | succ n ih =>
    intro u p m a hn hm hx hp hu hc
    rcases hu.eq_or_lt with rfl | hu
    · rw [fanSizes_val_self]
      exact fanSizes_part_zero H h1 R.pos a b' hm (by omega) (by omega) hy le_rfl
    classical
    have ex : ∃ v, u < v ∧ (v = y ∨ rungsRung c lo v < ε * D) := ⟨y, hu, Or.inl rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = Nat.find ex := ⟨_, rfl⟩
    obtain ⟨uv, v1⟩ := hv ▸ Nat.find_spec ex
    have vy : v ≤ y := hv ▸ Nat.find_min' ex ⟨hu, Or.inl rfl⟩
    have inner : ∀ j, u < j → j < v → ε * D ≤ rungsRung c lo j := fun j j1 j2 => by
      have := Nat.find_min ex (hv ▸ j2)
      push Not at this
      exact (this j1).2
    have add := fanSizes_val_add c lo f (ε / (144 * M ^ 2)) (ε * D) (ρ / 64 * D) (112 * M) uv vy v1
    by_cases good : 0 < fanSizesVal c lo f (ε / (144 * M ^ 2)) (ε * D) (ρ / 64 * D) (112 * M) u v
    · have tail : ∀ (m : ℕ) (a : Bool), m ≤ u → FanChangeGain G (fanGateBlock c m (K - m)) lo θ (c a u) (c b' y) (24 * (ε * D) + fanSizesVal c lo f (ε / (144 * M ^ 2)) (ε * D) (ρ / 64 * D) (112 * M) u y) := fun m a hm => by
        rcases v1 with rfl | v1
        · exact (fanSizes_piece R hm (by omega) uv le_rfl hy le_rfl inner good).mono (by linarith)
        rcases vy.eq_or_lt with rfl | vy
        · exact (fanSizes_piece R hm (by omega) uv le_rfl hy le_rfl inner good).mono (by linarith)
        · have g1 := fanSizes_piece (b := a) (b' := f v) R hm (by omega) uv vy.le le_rfl (by omega) inner good
          have g2 := ih v v v (f v) (by omega) le_rfl (by omega) le_rfl vy.le (Or.inl rfl)
          exact (fanSizes_cut_part H h1 R.high R.pos hm uv vy hy g1 g2).mono (by linarith)
      rcases hp.eq_or_lt with rfl | hp
      · exact (tail m a hm).mono (by linarith)
      · have ru : rungsRung c lo u < ε * D := by
          rcases hc with h | h | h
          · omega
          · omega
          · exact h
        have g1 := fanSizes_part_zero H h1 R.pos a (f u) hm hp.le (show m ≤ u by omega) le_rfl (by omega)
        exact (fanSizes_cut_part H h1 R.high R.pos hm hp hu hy g1 (tail u (f u) le_rfl)).mono (by linarith)
    · exact (ih v p m a (by omega) hm hx (by omega) vy (Or.inr v1)).mono (by linarith)

/-- **The gain**, the start on the left: a part of the least price that depends on `M` only. -/
theorem fanSizes_right_gain (R : FanSizesRun G B K c lo θ D M ρ ε N f x y) (b b' : Bool) {P : List V} (hP : ModesTour G B (c b x) (c b' y) P) (hmin : ∀ Q, ModesTour G B (c b x) (c b' y) Q → walkWeight lo P ≤ walkWeight lo Q) :
    FanChangeGain G B lo θ (c b x) (c b' y) (ε * ρ / (576 * M ^ 2) * walkWeight lo P) := by
  obtain ⟨ρ0, ρ1, ε0, ε1⟩ := R.small
  have H := R.ladder
  have hM := R.one
  have hD := R.size
  have hy := R.col
  have hxy := R.lt
  have M0 : 0 < M := by linarith
  have MM : M ≤ M ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left M0.le hM
  have T0 := fanLadders_nonneg R.pos hP.chain
  have ρs : ρ ≤ 1 / 10 ^ 10 := ρ1.trans (one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have ρt : ρ ≤ 1 := ρs.trans (by norm_num)
  set T := walkWeight lo P with hT
  set S := ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j with hS
  set Q := ∑ j ∈ Finset.Ico (x + 1) y, (if f (j - 1) ≠ f j then rungsRung c lo j else 0) with hQ
  have ps : ∀ a, ∀ i < K, 0 < rungsSide c lo a i := fun a i hi => R.pos _ _ (H.side a hi)
  -- the constant is small
  have A1 : ε * ρ / (576 * M ^ 2) ≤ ε / M * ρ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) M0 (by linarith)
  have A2 : ε / M ≤ ε := div_le_self ε0.le hM
  have A3 : ε * ρ / (576 * M ^ 2) ≤ ε := A1.trans ((mul_le_of_le_one_right (by positivity) ρt).trans A2)
  have A4 : ε * ρ / (576 * M ^ 2) ≤ ρ := A1.trans (mul_le_of_le_one_left ρ0.le (A2.trans (by linarith)))
  by_cases c1 : ρ / (1000 * M) * T ≤ S
  · -- the short links
    set S' := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hS'
    have b1 : S ≤ S' := by
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico x y) (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => le_min (ps _ j (Finset.mem_range.1 hj)).le (ps _ j (Finset.mem_range.1 hj)).le)
      have hj := Finset.mem_Ico.1 hj
      have := R.sizes.short j hj.1 hj.2
      refine le_min ?_ ?_ <;> revert this <;> cases f j <;> simp
    have g : FanChangeGain G B lo θ (c b x) (c b' y) (S' / (3 * 10 ^ 175)) := fanSides_gain H R.low R.high R.pos (H.node b (hxy.le.trans hy)) (H.node b' hy)
    refine g.mono ?_
    rw [le_div_iff₀ (by positivity)]
    have e1 : ε / M * ρ * T * (3 * 10 ^ 175) = ε * (3 * 10 ^ 178) * (ρ / (1000 * M) * T) := by field_simp; norm_num
    have e2 : ε * (3 * 10 ^ 178) ≤ 1 := by
      have : ε ≤ 1 / 10 ^ 200 := by linarith
      calc ε * (3 * 10 ^ 178) ≤ 1 / 10 ^ 200 * (3 * 10 ^ 178) := mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ 1 := by norm_num
    have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right A1 T0) (by positivity : (0 : ℝ) ≤ 3 * 10 ^ 175)
    have e4 := mul_le_mul_of_nonneg_right e2 (by positivity : 0 ≤ ρ / (1000 * M) * T)
    linarith
  have c1 := (not_le.1 c1).le
  have c1' : 112 * M * S ≤ ρ / 8 * T := by
    have := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 112 * M)
    have e : 112 * M * (ρ / (1000 * M) * T) = 112 / 1000 * (ρ * T) := by field_simp
    have : 0 ≤ ρ * T := by positivity
    linarith
  have S0 : 0 ≤ S := Finset.sum_nonneg fun j hj => (ps _ j (by have := Finset.mem_Ico.1 hj; omega)).le
  have c1'' : S ≤ ρ * T := by
    have : S ≤ M * S := le_mul_of_one_le_left S0 hM
    have : 0 ≤ ρ * T := by positivity
    linarith
  by_cases c2 : Q ≤ ρ * T
  · -- a cheap way
    exact (fanSizes_near H R.low R.high R.pos hxy hy R.sizes.short hP hmin R.part (by linarith)).mono (mul_le_mul_of_nonneg_right A4 T0)
  have c2 := (not_le.1 c2).le
  by_cases c3 : 8 * ε * T ≤ ∑ j ∈ Finset.Ico (x + 1) y, min (rungsRung c lo j) (ε * D)
  · -- many rungs
    refine (fanSizes_follow H R.low R.pos hxy.le hy hD (fun j j1 j2 => (R.sizes.long j j1 j2).1) R.high ε0 (by linarith) hP hmin c3).mono (mul_le_mul_of_nonneg_right ?_ T0)
    linarith
  have c3 := (not_le.1 c3).le
  -- the blocks
  have whole : fanGateBlock c 0 (K - 0) = B := by
    ext v
    rw [fanGate_mem, H.mem]
    simp only [Nat.sub_zero, Nat.zero_add]
  have g := fanSizes_reach R b' (y - x) x x 0 b le_rfl (Nat.zero_le _) le_rfl le_rfl hxy.le (Or.inl rfl)
  rw [whole] at g
  refine g.mono ?_
  unfold fanSizesVal
  have εD : 0 < ε * D := mul_pos ε0 hD
  have a1 : Q - (1 + ρ / (64 * ε)) * ∑ j ∈ Finset.Ico (x + 1) y, min (rungsRung c lo j) (ε * D) ≤ ∑ j ∈ Finset.Ico (x + 1) y, (if ε * D ≤ rungsRung c lo j then (if f (j - 1) ≠ f j then rungsRung c lo j else 0) - ρ / 64 * D else 0) := by
    rw [hQ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have r0 : 0 < rungsRung c lo j := R.pos _ _ (H.rung false (by have := Finset.mem_Ico.1 hj; omega))
    by_cases h : ε * D ≤ rungsRung c lo j
    · rw [ite_eq_left h, min_eq_right h]
      have : (1 + ρ / (64 * ε)) * (ε * D) = ε * D + ρ / 64 * D := by field_simp
      linarith
    · rw [ite_eq_right h, min_eq_left (not_le.1 h).le]
      have k1 : 0 ≤ ρ / (64 * ε) * rungsRung c lo j := by positivity
      have k2 : (if f (j - 1) ≠ f j then rungsRung c lo j else 0) ≤ rungsRung c lo j := by split_ifs <;> linarith
      linarith
  have a2 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 1 + ρ / (64 * ε))
  have a3 : (1 + ρ / (64 * ε)) * (8 * ε * T) = 8 * (ε * T) + ρ / 8 * T := by field_simp; ring
  have a4 : ε * T ≤ ρ / 40000 * T := mul_le_mul_of_nonneg_right ε1 T0
  have a5 : 0 ≤ ρ * T := by positivity
  have a6 : ρ / 4 * T ≤ ∑ j ∈ Finset.Ico (x + 1) y, (if ε * D ≤ rungsRung c lo j then (if f (j - 1) ≠ f j then rungsRung c lo j else 0) - ρ / 64 * D else 0) - 112 * M * S := by linarith
  have a7 := mul_le_mul_of_nonneg_left a6 (by positivity : 0 ≤ ε / (144 * M ^ 2))
  refine le_trans (le_of_eq ?_) a7
  field_simp; ring

end Blocks

/-! ## The plan and the ratio -/

section Plan

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ D : ℝ} {M : ℕ} {f : ℕ → Bool} {x y : ℕ}

/-- The number of columns of a short block. -/
def fanSizesCols (M : ℕ) : ℕ := 442368 * M ^ 2 * 10 ^ 4921

/-- **The exponent of the gain.**  It depends on `M` only. -/
def fanSizesExp (M : ℕ) : ℕ := 1218 * fanSizesCols M + 3 * M + 13550

/-- The number of columns, for any exponent. -/
theorem fanSizes_cols_any (M k : ℕ) : ((442368 * M ^ 2 * 10 ^ k : ℕ) : ℝ) * (1 / 10 ^ k) = 442368 * (M : ℝ) ^ 2 := by
  have h : (10 : ℝ) ^ k ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, mul_assoc, mul_one_div_cancel h, mul_one]

/-- The constants of the plan together, for any exponent `k` of `ρ`. -/
theorem fanSizes_const (N k : ℕ) {M : ℕ} (hM : 1 ≤ M) : 2 * (1 / (10 : ℝ) ^ (1218 * N + 3 * M + (k + k + 3708))) ≤ 1 / 10 ^ (1218 * N + 3700) * (1 / 10 ^ k) / (40000 * M) * (1 / 10 ^ k) / (576 * (M : ℝ) ^ 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have Mpow : (M : ℝ) ≤ 10 ^ M := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 10)).le
  have cube : (M : ℝ) ^ 3 ≤ (10 ^ M) ^ 3 := pow_le_pow_left₀ (by linarith) Mpow 3
  have e1 : (10 : ℝ) ^ (1218 * N + 3 * M + (k + k + 3708)) = 10 ^ (1218 * N + 3700) * (10 ^ k * 10 ^ k) * (10 ^ M) ^ 3 * 10 ^ 8 := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  rw [e1]
  have X0 : (0 : ℝ) < 10 ^ (1218 * N + 3700) := by positivity
  have Y0 : (0 : ℝ) < 10 ^ k := by positivity
  have Z0 : (0 : ℝ) < 10 ^ M := by positivity
  revert X0 Y0 Z0 cube
  generalize (10 : ℝ) ^ (1218 * N + 3700) = X
  generalize (10 : ℝ) ^ k = Y
  generalize (10 : ℝ) ^ M = Z
  intro cube X0 Y0 Z0
  have e2 : 1 / X * (1 / Y) / (40000 * M) * (1 / Y) / (576 * (M : ℝ) ^ 2) = 1 / (X * (Y * Y) * (23040000 * (M : ℝ) ^ 3)) := by field_simp; norm_num
  rw [e2, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left cube (by positivity : 0 ≤ X * (Y * Y) * 46080000)
  have : 0 ≤ X * (Y * Y) * Z ^ 3 := by positivity
  linarith

/-- **The plan for light rungs of any sizes**, the start on the left. -/
theorem fanSizes_right_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hM : 1 ≤ M) (hxy : x ≤ y) (hy : y ≤ K) (hD : 0 < D) (d : FanLightSizes c lo f x y D M) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ fanSizesExp M) W := by
  rcases hxy.eq_or_lt with rfl | hxy
  · refine fanWays_mono hlo (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ?_)) θ) (fanMany_plan H h1 h2 hlo 0 hy hy b b' f (fun j j1 j2 => ?_) ?_)
    · unfold fanSizesExp; omega
    · rw [min_self] at j1; rw [max_self] at j2; omega
    · rw [min_self, max_self, Finset.Ico_eq_empty (by omega)]; simp
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have M0 : (0 : ℝ) < M := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = fanSizesCols M := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / 10 ^ 4921 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 10 ^ (1218 * N + 3700) * ρ / (40000 * M) := ⟨_, rfl⟩
  have many : 442368 * (M : ℝ) ^ 2 ≤ N * ρ := by
    rw [hN, hρ]; unfold fanSizesCols; exact (fanSizes_cols_any M 4921).ge
  have R : FanSizesRun G B K c lo θ D M ρ ε N f x y := ⟨H, h1, h2, hlo, hM', hD, d, hxy, hy, hρ, many, hε⟩
  obtain ⟨ρ0, ρ1, ε0, ε1⟩ := R.small
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H b b' (hxy.le.trans hy) hy) hlo
  have g := fanSizes_right_gain R b b' hP hmin
  have A0 : 0 < ε * ρ / (576 * (M : ℝ) ^ 2) := by positivity
  have low : 2 * (1 / 10 ^ fanSizesExp M) ≤ ε * ρ / (576 * (M : ℝ) ^ 2) := by
    have e : fanSizesExp M = 1218 * N + 3 * M + (4921 + 4921 + 3708) := by
      rw [hN]; unfold fanSizesExp; generalize fanSizesCols M = z; omega
    rw [e, hε, hρ]
    exact fanSizes_const N 4921 hM
  clear hρ hε
  refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (fanWays_of_gain (C := 1 / (ε * ρ / (576 * (M : ℝ) ^ 2))) h2 (by linarith) hlo ?_ hP (γ := ε * ρ / (576 * (M : ℝ) ^ 2) * walkWeight lo P) ?_ g)
  · rw [mul_one_div, one_div_div]; linarith
  · rw [le_div_iff₀ A0, one_mul]
    have m1 : (1 : ℝ) ≤ 576 * (M : ℝ) ^ 2 := by linarith [one_le_pow₀ (n := 2) hM']
    rw [div_le_one (by positivity)]
    have r1 : ρ ≤ 1 := ρ1.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
    have : ε * ρ ≤ 1 * 1 := mul_le_mul (by linarith) r1 ρ0.le (by norm_num)
    linarith
  · rw [← mul_assoc, one_div_mul_cancel A0.ne', one_mul]

/-- **The plan for light rungs of any sizes.** -/
theorem fanSizes_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hM : 1 ≤ M) (hx : x ≤ K) (hy : y ≤ K) (hD : 0 < D) (d : FanLightSizes c lo f (min x y) (max x y) D M) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ fanSizesExp M) W := by
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy, max_eq_right hxy] at d
    exact fanSizes_right_plan H h1 h2 hlo hM hxy hy hD d b b'
  · rw [min_eq_right hxy, max_eq_left hxy] at d
    have t : FanLightSizes (fun a j => c a (K - j)) lo (fun j => f (K - 1 - j)) (K - x) (K - y) D M := by
      obtain ⟨q1, q2, q3⟩ := d
      refine ⟨fun j j1 j2 => ?_, fun j j1 j2 => ?_, fun j j1 j2 => ?_⟩
      · rw [fanApart_turned_side c lo _ (by omega), fanApart_turned_side c lo _ (by omega)]; exact q1 _ (by omega) (by omega)
      · rw [fanApart_turned_side c lo _ (by omega)]; exact q2 _ (by omega) (by omega)
      · exact q3 (K - j) (by omega) (by omega)
    simpa only [Nat.sub_sub_self hx, Nat.sub_sub_self hy] using fanSizes_right_plan H.turn h1 h2 hlo hM (show K - x ≤ K - y by omega) (Nat.sub_le _ _) hD t b b'

end Plan

section Ratio

variable {I : Instance} {K : ℕ} {c : Bool → ℕ → Fin I.known.n} {x y : ℕ} {D : ℝ} {M : ℕ}

/-- **Light rungs of any sizes, any number of changes between `s` and `t`, one constant** (option (a) of the task).  Between the columns `x` of `s` and `y` of `t` the longer side link of each gap lies in `[D, M D]` and no rung is dearer than `M D`.
The ratio is at most `min(ϑ, 2) - 10^-fanSizesExp M`.  Nothing is asked of the light rungs: not their sizes, the number of sizes, their order or their sum.  Nothing is asked of the shorter side links, the number of changes and columns, or the ladder before and behind these columns. -/
theorem fanSizes_ratio (H : RungsLadder I.known.G Finset.univ K c) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) (hD : 0 < D) (hM : 1 ≤ M)
    (hl : ∀ j, min x y ≤ j → j < max x y → D ≤ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ∧ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ≤ M * D)
    (hr : ∀ j, min x y ≤ j → j ≤ max x y → rungsRung c I.known.lo j ≤ M * D)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ fanSizesExp M)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ fanSizesExp M := by
  refine fanManyGates_rule h2 (fanLight_exp_lt (by unfold fanSizesExp; omega)) ?_
  rw [hg, he]
  exact fanSizes_plan H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hM hx hy hD (fanLight_sides hl hr) b b'

/-- **The instances**: `n` gaps, any rungs `r > 0` and side links `α`, `β > 0`; `s` and `t` are any two different nodes.  Between their columns the longer side links lie in `[D, M D]`, and the rungs are at most `M D`. -/
theorem fanSizes_example {n : ℕ} {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) {D : ℝ} (hD : 0 < D) {M : ℕ} (hM : 1 ≤ M)
    (h3 : ∀ j, min x y ≤ j → j < max x y → D ≤ max (α j) (β j) ∧ max (α j) (β j) ≤ M * D) (h4 : ∀ j, min x y ≤ j → j ≤ max x y → r j ≤ M * D) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧ I.s = c b x ∧ I.t = c b' y ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ fanSizesExp M)) J ≤ min θ 2 - 1 / 10 ^ fanSizesExp M := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) hr hα hβ (by linarith : 1 ≤ θ) hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have hmax : max x y ≤ n := max_le hx hy
  have := fanSizes_ratio (I := ⟨_, w, h'⟩) H hx hy b b' g1 g2 hD hM (fun j j1 j2 => by
    change D ≤ max (rungsSide c I'.lo false j) (rungsSide c I'.lo true j) ∧ max (rungsSide c I'.lo false j) (rungsSide c I'.lo true j) ≤ M * D
    rw [e2 j (by omega), e3 j (by omega)]; exact h3 j j1 j2) (fun j j1 j2 => by
    change rungsRung c I'.lo j ≤ M * D
    rw [e1 j (by omega)]; exact h4 j j1 j2) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

/-- **Geometric rungs** (item (1) of the task): the rung `i` costs `q ^ i`, for any `0 < q < 1`; the long links cost `1` and the short links `δ ≤ 1`, on any sides `f`; `s` and `t` lie in the first and the last column.
One gain for every `q`, every number `n ≥ 1` of gaps, every `δ` and all sides `f`. -/
theorem fanSizes_geometric {n : ℕ} (hn : 1 ≤ n) {q δ θ : ℝ} (hq : 0 < q) (hq1 : q < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (f : ℕ → Bool) (b b' : Bool) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = q ^ i) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then δ else 1) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then 1 else δ) ∧
      I.s = c b 0 ∧ I.t = c b' n ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ fanSizesExp 1)) J ≤ min θ 2 - 1 / 10 ^ fanSizesExp 1 :=
  fanSizes_example (fun i => pow_pos hq i) (fun j => by split_ifs <;> linarith) (fun j => by split_ifs <;> linarith) h1 h2 b b' (Nat.zero_le n) le_rfl (fun h => by have := (Prod.mk.inj h).2; omega) one_pos le_rfl
    (fun j _ _ => by cases f j <;> simp [hδ1]) fun j _ _ => by simpa using pow_le_one₀ hq.le hq1.le

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSizes
