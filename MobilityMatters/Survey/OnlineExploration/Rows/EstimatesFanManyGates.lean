module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanThroughGates

@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with any number of gaps between `s` and `t`, a gain that does not fall with their number

Hub task #7643 (continues `EstimatesFanThroughGates`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).  The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, **item (2) is proved in full** (`n` equal gaps, any `n`, any rungs, any long links).  **Item (1) is proved only for gaps that are at most `C` times as long as
the gaps next to them**, with a gain that depends on `C`; in general it is open.  Item (3) is not proved; only ladders without much lighter gaps are covered for ends on the long side.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  `m j` is the lower weight of the shorter one (`fanTwoGatesMin`).

1. **The gain** (`fanManyGates_gain`), for any ladder and **any** two ends: if `μ j ≥ 0` is at most the lower ends of all side links in the gaps `j - 1`, `j`, `j + 1`, one online plan gains `(∑ μ j) / 288` against every offline walk.  Nothing is asked of the rungs, of the long
   links or of the number of gaps.
2. **The class** `FanManyGates C`: `s` and `t` are on the side `false`, in the columns `i ≤ k`, in either order; in each gap between them the side `false` is the shorter one, and its link is at most `C` times as long as those of the gaps next to it that lie between `s` and `t`; the
   side `false` together is at most `100 ∑ m j`.  The gaps outside `s` and `t` may be of any size and number.  The ratio is at most `min(ϑ, 2) - 1 / (10⁴² C²)` for `5/3 ≤ ϑ ≤ 2` (`FanManyGates.plan`, `fanManyGates_ratio`), for **any** number of gaps.
3. **Item (2)**: `n` equal gaps between `s` and `t` are in the class with `C = 1` (`fanManyGates_equal`); one algorithm has ratio at most `min(ϑ, 2) - 10⁻⁴²` on all of them (`fanManyGates_ratio_one`).
4. **Ends anywhere** (`fanManyGates_anywhere`): if every `m j` in the whole ladder is at most `C` times those next to it, and the side `false` together is at most `D ∑ m j`, the ratio is at most `θ - 1 / (10³⁴ C D)` for any two ends, on the short or the long side, and the short
   side may change from gap to gap.
5. **Example** (`fanManyGates_example`): all short links `1`, any rungs `r > 0`, any long links `β ≥ 1`, any number of gaps `n ≥ 1`, any two different nodes `s` and `t`.

## Proof

*The gain is an old theorem.*  `longRungs_gain` (`EstimatesLongRungs`) follows a walk `P` of least lower weight and looks across a short rung before a side link.  It gains `∑ μ j` times a number that depends on `θ` only, against every offline walk.  Its class `LongRungsEven` also asks
that **all** side links, the long ones too, are together at most `Λ ∑ μ j`.  But this is used only afterwards, to bound the optimum.  Here `fanThroughGates_finish` does that step, and it needs a bound for one side only.  So the quotients of the side links do not matter.

*Why the gain does not fall with the number of gaps.*  The robot looks at every gap whose two rungs are short, and comes back to `P` after each.  If the rung between two gaps is long and an offline walk shares no side link with `P` in either gap, both walks use this rung
(`longRungs_rung`), and the shared rung gains.

*The class.*  With at least three gaps between the ends take `μ j = m j / C` in all but the first and the last of them, and `0` elsewhere; the first and the last hold at most `2 C` times the others.  With at most two gaps `FanThroughGates.plan` is used, with `n = 2`.  If the gaps outside
hold more than `200` times the way between the ends, `fanTwoGates_gain` is used.

*The idea in the notes of #7638* (blocks between the gaps) is not needed for equal gaps.  Its unsettled points are harmless here: a walk that crosses a gap three times uses both links of it and so shares one with `P`; the rung between two gaps without a common link is the only one of its
column, so there is no third rung; and `longRungs_rung` holds for walks between any two nodes, so the parts outside `s` and `t` need nothing special.

## Search (evidence only, about 21 CPU-minutes, not part of any proof)

`n` equal gaps (short links `1`), `s` and `t` the short ends of the columns `0` and `n`, rungs over six orders of magnitude, long links from `1` to `50`, random and then hill climbing, exact integers.  The program computes the exact value of a **finite** game, in which the adversary picks each true
weight from `{1, θ}` times the lower end.  For the real game this is only a bound: from below for the ratio of the instance, from above for its gain.  Instances per entry: millions for `n = 1`, about 50000 for `n = 2`, about 1500 for `n = 3`, but only 100 to 290 for `n = 4`.  `n = 5` was not searched.

| `n` | largest ratio found, `θ = 5/3`, `9/5`, `2` | least (`θ` · offline − robot) `/ n` found, `θ = 5/3`, `9/5`, `2` |
|---|---|---|
| `1` | `1.124`, `1.142`, `1.166` | `0.668`, `0.802`, `1.002` |
| `2` | `1.273`, `1.316`, `1.376` | `0.557`, `0.722`, `1.002` |
| `3` | `1.249`, `1.285`, `1.338` | `0.602`, `0.750`, `1.001` |
| `4` | `1.217`, `1.215`, `1.271` | `0.593`, `0.766`, `1.002` |

## Status

| source | Lean | status |
|---|---|---|
| (none) gain `(∑ μ j) / 288`, any two ends | `fanManyGates_gain` | PROVED (hypotheses: `RungsLadder`, `θ ≥ 5/3`, lower ends `> 0`, both ends in the ladder, `μ j ≥ 0` at most the side links of the gaps `j - 1`, `j`, `j + 1`) |
| (none) from `μ` to a ratio | `fanManyGates_smooth` | PROVED (hypotheses: the same, `θ ≤ 2`, `1 ≤ D`, the side `false` at most `D ∑ μ j`, `η·10³⁴·D ≤ 1`) |
| (none) gaps like their neighbours, ends anywhere | `fanManyGates_anywhere` | PROVED (hypotheses: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, both ends in the ladder, `1 ≤ C`, `1 ≤ D`, `m j ≤ C m (j + 1)` and `m (j + 1) ≤ C m j` in the whole ladder, the side `false` at most `D ∑ m j`, `η·10³⁴·C·D ≤ 1`) |
| (none) ratio for the class, any number of gaps | `FanManyGates.plan`, `fanManyGates_ratio` | PROVED (hypotheses: `FanManyGates C`, `1 ≤ C`, `5/3 ≤ ϑ ≤ 2`; for the plan lower ends `> 0` and `η·10⁴²·C² ≤ 1`) |
| (none) from a plan to the ratio of the rule | `fanManyGates_rule` | PROVED (hypotheses: `ϑ ≤ 2`, `η < 1`, a plan with ratio `ϑ - η`) |
| (none) item (2): equal gaps are in the class | `fanManyGates_equal` | PROVED (hypotheses: `RungsLadder`, `0 < K`, `i ≤ k ≤ K`, short links `v` and long links at least `v` in the gaps `i, …, k - 1`, the side `false` at most `100 ∑ m j`, the ends on the side `false` in the columns `i` and `k`) |
| (none) item (2): ratio `min(ϑ, 2) - 10⁻⁴²` for any number of equal gaps | `fanManyGates_ratio_one` | PROVED (hypotheses: `FanManyGates 1`, `5/3 ≤ ϑ ≤ 2`) |
| (none) example, any two ends | `fanManyGates_example` | PROVED (hypotheses: `n ≥ 1`, `r > 0`, `β ≥ 1`, `5/3 ≤ θ ≤ 2`, `s ≠ t`) |
| (none) item (1): any gaps that matter, also next to much lighter ones | none | NOT STATED: open |
| (none) item (3): one gap that matters among lighter ones, `s` or `t` on the long side | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **A gap that matters next to a much lighter gap between `s` and `t`** (general item (1)), for example short links `1, ε, 1, ε, …` with `ε → 0`: the gain here falls with `C`.  Only if `∑ μ j` holds a fixed part of the short side (`fanManyGates_smooth`), or one of the earlier classes
  holds (few gaps, or one gap that outweighs the way to it), such gaps are allowed.
* **`s` or `t` on the long side** if some gap is much lighter than one next to it (this includes item (3) with other gaps that are light but not absent).
* **A gap between `s` and `t` whose link on the side of `s` and `t` is the longer one**, unless `fanManyGates_anywhere` or `fanManyGates_smooth` applies.
* **A side `false` of more than `100 ∑ m j`** in the class; in `fanManyGates_anywhere` and `fanManyGates_smooth` the constant depends on this factor `D`.
* `ϑ > 2` and `ϑ < 5/3`.  Randomised algorithms.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanThroughGates

/-! ## The gain, for any ladder and any two ends -/

section Gain

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {μ : ℕ → ℝ} {g e : V}

/-- **The gain of `longRungs_gain` as a number.**  `μ j` is at most the lower ends of the side links in gap `j` and in the gaps next to it.  One online plan gains `1/288` of `∑ μ j` against every offline walk, for `θ ≥ 5/3`.  Nothing is asked of the rungs, of the
long links, of the number of gaps, or of the ends `g` and `e`. -/
theorem fanManyGates_gain [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (hμ0 : ∀ j < K, 0 ≤ μ j)
    (hμ : ∀ a j i, j < K → i < K → i ≤ j + 1 → j ≤ i + 1 → μ j ≤ rungsSide c lo a i) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w (W w) + (∑ j ∈ Finset.range K, μ j) / 288 ≤ θ * walkWeight w Z := by
  obtain ⟨a, i, hi, rfl⟩ := (H.mem g).1 hg
  obtain ⟨b, k, hk, rfl⟩ := (H.mem e).1 he
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H a b hi hk) hlo
  obtain ⟨W, w1, w2, w3⟩ := longRungs_gain H (by linarith) hlo hμ0 hμ hP hmin
  refine ⟨W, w1, w2, fun w hw Z hZ => le_trans ?_ (w3 w hw Z hZ)⟩
  have u : 1 / 288 ≤ longRungsUnit θ := by
    unfold longRungsUnit
    have hp : 0 < 16 * θ * (θ + 2) := by nlinarith
    rw [div_le_div_iff₀ (by norm_num) hp]
    nlinarith
  have := mul_le_mul_of_nonneg_right u (Finset.sum_nonneg fun j hj => hμ0 j (Finset.mem_range.1 hj))
  linarith

/-- **From `μ` to a ratio**: if the side `false` together is at most `D ∑ μ j`, the ratio is at most `θ - 1 / (10³⁴ D)`.  The long side may be as long as it likes; this is the difference to `LongRungsEven.plan`. -/
theorem fanManyGates_smooth [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (hμ0 : ∀ j < K, 0 ≤ μ j)
    (hμ : ∀ a j i, j < K → i < K → i ≤ j + 1 → j ≤ i + 1 → μ j ≤ rungsSide c lo a i) {D : ℝ} (hD : 1 ≤ D) (hA : ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ D * ∑ j ∈ Finset.range K, μ j)
    {η : ℝ} (hη : η * (10 ^ 34 * D) ≤ 1) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  obtain ⟨W, w1, w2, w3⟩ := fanManyGates_gain H h1 hlo hg he hμ0 hμ
  refine fanThroughGates_finish H h1 h2 hlo hg he (D := 288 * D) (by linarith) (by linarith) w1 w2 w3 ?_
  rcases le_total η 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans zero_le_one
  · have := mul_nonneg h (by linarith : 0 ≤ D)
    linarith

/-- **Gaps that differ from their neighbours by a factor of at most `C`, ends anywhere.**  The shorter side link of each gap is at most `C` times that of the gaps next to it; the shorter one may be on either side, and may change its side.  `g` and `e` are **any** two nodes, on
the short or the long side.  Ratio `θ - 1 / (10³⁴ C D)`, if the side `false` together is at most `D` times the shorter side links together. -/
theorem fanManyGates_anywhere [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hn : ∀ j, j + 1 < K → fanTwoGatesMin c lo j ≤ C * fanTwoGatesMin c lo (j + 1) ∧ fanTwoGatesMin c lo (j + 1) ≤ C * fanTwoGatesMin c lo j)
    (hA : ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ D * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j) {η : ℝ} (hη : η * (10 ^ 34 * (C * D)) ≤ 1) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  have hC0 : 0 < C := by linarith
  have pos : ∀ j < K, 0 < fanTwoGatesMin c lo j := fun j hj => lt_min (hlo _ _ (H.side false hj)) (hlo _ _ (H.side true hj))
  refine fanManyGates_smooth H h1 h2 hlo hg he (μ := fun j => fanTwoGatesMin c lo j / C) (fun j hj => (div_pos (pos j hj) hC0).le) (fun a j i hj hi h3 h4 => ?_) (one_le_mul_of_one_le_of_one_le hC hD) ?_ hη
  · refine le_trans ?_ (fanTwoGates_min_le c lo a i)
    rw [div_le_iff₀ hC0, mul_comm]
    rcases (by omega : i = j ∨ i = j + 1 ∨ j = i + 1) with rfl | rfl | rfl
    · exact le_mul_of_one_le_left (pos i hj).le hC
    · exact (hn j hi).1
    · exact (hn i hj).2
  · rw [← Finset.sum_div]
    refine hA.trans (le_of_eq ?_)
    field_simp

end Gain

/-! ## Many gaps between the ends, any gaps outside -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- **Ladders with any number of gaps between the ends, and any gaps outside.**  `g` and `e` are the nodes of the side `false` in the columns `i ≤ k`, in either order.  In every gap between them the side `false` is the shorter one, by any factor, and its link is at most `C`
times as long as the short links of the gaps next to it that also lie between the ends.  The side `false` is together at most `100` times as long as the shorter side links of all gaps.  Nothing is asked of the rungs, the long links, the number of gaps, or the single gaps outside. -/
def FanManyGates (C : ℝ) (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (i k : ℕ), 0 < K ∧ RungsLadder G B K c ∧ i ≤ k ∧ k ≤ K ∧ (∀ j, i ≤ j → j < k → rungsSide c lo false j ≤ rungsSide c lo true j) ∧
    (∀ j, i ≤ j → j + 1 < k → rungsSide c lo false j ≤ C * rungsSide c lo false (j + 1) ∧ rungsSide c lo false (j + 1) ≤ C * rungsSide c lo false j) ∧
    ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ 100 * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ∧ ((g = c false i ∧ e = c false k) ∨ (g = c false k ∧ e = c false i))

/-- **A plan with ratio `θ - η`** for every `η ≤ 1 / (10⁴² C²)`: the gain does **not** depend on the number of gaps between the ends. -/
theorem FanManyGates.plan [Fintype V] [DecidableEq V] {C : ℝ} (hC : 1 ≤ C) (h : FanManyGates C G B lo g e) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {η : ℝ} (hη : η * (10 ^ 42 * C ^ 2) ≤ 1) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  obtain ⟨K, c, i, k, hK, H, hik, hkK, hab, hn, hA, hge⟩ := h
  have hC0 : 0 < C := by linarith
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have small : ∀ {x : ℝ}, 0 ≤ x → x ≤ 10 ^ 42 * C ^ 2 → η * x ≤ 1 := fun {x} h0 hx => by
    rcases le_total η 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h h0).trans zero_le_one
    · exact (mul_le_mul_of_nonneg_left hx h).trans hη
  have pos : ∀ a, ∀ j < K, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have hM : 0 < ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j := Finset.sum_pos (fun j hj => lt_min (pos _ _ (Finset.mem_range.1 hj)) (pos _ _ (Finset.mem_range.1 hj))) ⟨0, Finset.mem_range.2 hK⟩
  have ni := H.node false (hik.trans hkK)
  have nk := H.node false hkK
  have hgB : g ∈ B := by rcases hge with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have heB : e ∈ B := by rcases hge with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  by_cases hlight : 200 * ∑ j ∈ Finset.Ico i k, rungsSide c lo false j ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j
  · -- the gaps outside outweigh the way between the ends
    obtain ⟨l, l1, l2, l3, -⟩ := fanLadders_leg H false hik hkK
    obtain ⟨Q, q1, q2⟩ : ∃ Q, ModesTour G B g e Q ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w Q + (∑ j ∈ Finset.range K, fanTwoGatesMin c lo j) / 24 ≤ θ * walkWeight w Z := by
      rcases hge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fanTwoGates_gain H h1 h2 hlo l1 (by rw [l3]; exact hlight)
      · exact fanTwoGates_gain H h1 h2 hlo l2 (by rw [looks_reverse, l3]; exact hlight)
    exact fanThroughGates_finish H h1 h2 hlo hgB heB (D := 2400) (by norm_num) (by linarith) (modes_online_const Q) (fun _ => q1) q2 (small (by norm_num) (by linarith))
  rw [not_le] at hlight
  by_cases hk : k ≤ i + 2
  · -- at most two gaps between the ends
    refine FanThroughGates.plan (n := 2) ⟨K, c, i, k, Finset.Ico i k, hK, H, hik, hkK, subset_rfl, by rw [Nat.card_Ico]; omega, fun j hj => ?_, hA, ?_, hge⟩ h1 h2 hlo (small (by norm_num) (by linarith))
    · obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
      exact hab j j1 j2
    · rw [Finset.sdiff_self, Finset.sum_empty, mul_zero]; exact hM.le
  -- at least three gaps: all but the first and the last have both neighbours between the ends
  obtain ⟨n, rfl⟩ : ∃ n, k = i + 1 + (n + 1) + 1 := ⟨k - i - 3, by omega⟩
  set S := ∑ j ∈ Finset.Ico (i + 1) (i + 1 + (n + 1)), rungsSide c lo false j with hS
  have one : ∀ j, i + 1 ≤ j → j < i + 1 + (n + 1) → rungsSide c lo false j ≤ S := fun j j1 j2 =>
    Finset.single_le_sum (f := fun j => rungsSide c lo false j) (fun m hm => (pos false m (by have := (Finset.mem_Ico.1 hm).2; omega)).le) (Finset.mem_Ico.2 ⟨j1, j2⟩)
  have hS0 : 0 < S := (pos false (i + 1) (by omega)).trans_le (one _ le_rfl (by omega))
  have sum : ∑ j ∈ Finset.Ico i (i + 1 + (n + 1) + 1), rungsSide c lo false j ≤ 3 * C * S := by
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have e1 := (hn i le_rfl (by omega)).1.trans (mul_le_mul_of_nonneg_left (one (i + 1) le_rfl (by omega)) hC0.le)
    have e2 := (hn (i + 1 + n) (by omega) (by omega)).2.trans (mul_le_mul_of_nonneg_left (one (i + 1 + n) (by omega) (by omega)) hC0.le)
    have e3 := mul_le_mul_of_nonneg_right hC hS0.le
    rw [show i + 1 + n + 1 = i + 1 + (n + 1) by omega] at e2
    linarith
  set μ : ℕ → ℝ := fun j => if j ∈ Finset.Ico (i + 1) (i + 1 + (n + 1)) then rungsSide c lo false j / C else 0 with hμ
  have sμ : C * ∑ j ∈ Finset.range K, μ j = S := by
    have hsub : Finset.Ico (i + 1) (i + 1 + (n + 1)) ⊆ Finset.range K := fun j hj => Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hj).2; omega)
    rw [hμ, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, ← Finset.sum_div, mul_div_cancel₀ _ hC0.ne']
  refine fanManyGates_smooth H h1 h2 hlo hgB heB (μ := μ) (fun j hj => ?_) (fun a j m hj hm h3 h4 => ?_) (D := 60000 * C ^ 2) (by linarith) ?_ (small (by positivity) (by linarith))
  · simp only [hμ]
    split_ifs
    exacts [(div_pos (pos false j hj) hC0).le, le_rfl]
  · simp only [hμ]
    split_ifs with hj'
    · obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj'
      have side : rungsSide c lo false m ≤ rungsSide c lo a m := by
        cases a
        exacts [le_rfl, hab m (by omega) (by omega)]
      refine le_trans ?_ side
      rw [div_le_iff₀ hC0, mul_comm]
      rcases (by omega : m = j ∨ m = j + 1 ∨ j = m + 1) with rfl | rfl | rfl
      · exact le_mul_of_one_le_left (pos false m hj).le hC
      · exact (hn j (by omega) (by omega)).1
      · exact (hn m (by omega) (by omega)).2
    · exact (pos a m hm).le
  · have e1 : 60000 * C ^ 2 * ∑ j ∈ Finset.range K, μ j = 60000 * C * S := by rw [← sμ]; ring
    rw [e1]
    linarith

/-- **From a plan to the ratio of the rule.** -/
theorem fanManyGates_rule {I : Instance} (h2 : I.known.vartheta ≤ 2) {η : ℝ} (hη : η < 1)
    (h : ∃ W, ModesPlan I.known.G (ChordsOk I.known.G Finset.univ I.known.lo I.known.vartheta) Finset.univ I.known.s I.known.t (I.known.vartheta - η) W) : ratio (fanLaddersRule η) I ≤ min I.known.vartheta 2 - η := by
  rw [min_eq_left h2]
  obtain ⟨W, hW⟩ := h
  exact (fanLaddersRule_plan hη ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩).2

/-- **The ratio on the class**: at most `min(ϑ, 2) - 1 / (10⁴² C²)` for `5/3 ≤ ϑ ≤ 2`, whatever the number of gaps between `s` and `t` is. -/
theorem fanManyGates_ratio {C : ℝ} (hC : 1 ≤ C) {I : Instance} (h : FanManyGates C I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 42 * C ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 42 * C ^ 2) := by
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hp : 0 < 10 ^ 42 * C ^ 2 := by positivity
  refine fanManyGates_rule h2 ((div_lt_one hp).2 (by linarith)) (h.plan hC h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (le_of_eq (one_div_mul_cancel hp.ne')))

/-- **Item (2): any number of equal gaps between the ends**, with any rungs, any long links and any gaps outside, is in the class with `C = 1`. -/
theorem fanManyGates_equal (H : RungsLadder G B K c) (hK : 0 < K) {i k : ℕ} (hik : i ≤ k) (hkK : k ≤ K) {v : ℝ} (hv : ∀ j, i ≤ j → j < k → rungsSide c lo false j = v ∧ v ≤ rungsSide c lo true j)
    (hA : ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ 100 * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j) (hge : (g = c false i ∧ e = c false k) ∨ (g = c false k ∧ e = c false i)) : FanManyGates 1 G B lo g e :=
  ⟨K, c, i, k, hK, H, hik, hkK, fun j h1 h2 => (hv j h1 h2).1.le.trans (hv j h1 h2).2, fun j h1 h2 => by rw [(hv j h1 (by omega)).1, (hv (j + 1) (by omega) h2).1, one_mul]; exact ⟨le_rfl, le_rfl⟩, hA, hge⟩

/-- **Equal gaps between the ends, one algorithm, one constant**: the ratio is at most `min(ϑ, 2) - 10⁻⁴²` for every number of gaps. -/
theorem fanManyGates_ratio_one {I : Instance} (h : FanManyGates 1 I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ 42)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 42 := by
  simpa using fanManyGates_ratio le_rfl h h1 h2

end Ratio

/-! ## Example: `n` equal gaps, any rungs, any long links -/

section Example

/-- **`n ≥ 1` equal gaps, in full.**  All short links are `1`; any rungs `r > 0`, any long links `β ≥ 1`; `s` and `t` are any two different nodes, on the short or the long side.  All intervals have the factor `θ`, `5/3 ≤ θ ≤ 2`.  For every choice of true weights the ratio of
one algorithm is at most `min(θ, 2) - 10⁻⁴²`, whatever `n`, `r`, `β`, `s` and `t` are; and with `s`, `t` the two ends of the short side it is a member of `FanManyGates 1`. -/
theorem fanManyGates_example {n : ℕ} (hn : 1 ≤ n) {r β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hβ : ∀ j, 1 ≤ β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : (a, i) ≠ (b, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = 1) ∧
      I.s = c a i ∧ I.t = c b k ∧ (a = false → b = false → i = 0 → k = n → FanManyGates 1 I.G Finset.univ I.lo I.s I.t) ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 42)) J ≤ min θ 2 - 1 / 10 ^ 42 := by
  have H := rungsGraph_ladder n
  obtain ⟨φ, f1, f2, f3⟩ := fanLadders_list H r (fun _ => (1 : ℝ)) β
  have pos : ∀ a b, BranchLink (rungsGraph n) Finset.univ a b → 0 < φ s(a, b) := fanLadders_pos H (fun i hi => by rw [f1 i hi]; exact hr i) fun a i hi => by
    cases a
    · rw [f2 i hi]; norm_num
    · rw [f3 i hi]; exact zero_lt_one.trans_le (hβ i)
  have pos' : ∀ E ∈ (rungsGraph n).edgeSet, 0 < φ E := fun E hE => by
    induction E with
    | _ a b => exact pos a b ⟨hE, Finset.mem_univ _, Finset.mem_univ _⟩
  have hm : ∀ j < n, fanTwoGatesMin (rungsNode n) φ j = 1 := fun j hj => by
    rw [fanTwoGatesMin, f2 j hj, f3 j hj]; exact min_eq_left (hβ j)
  have hsum : ∑ j ∈ Finset.range n, rungsSide (rungsNode n) φ false j = ∑ j ∈ Finset.range n, fanTwoGatesMin (rungsNode n) φ j := Finset.sum_congr rfl fun j hj => by
    rw [f2 j (Finset.mem_range.1 hj), hm j (Finset.mem_range.1 hj)]
  have hs0 : 0 ≤ ∑ j ∈ Finset.range n, fanTwoGatesMin (rungsNode n) φ j := Finset.sum_nonneg fun j hj => by rw [hm j (Finset.mem_range.1 hj)]; exact zero_le_one
  obtain ⟨I, hI⟩ : ∃ I : Known, I = { n := 2 * (n + 1)
                                      G := rungsGraph n
                                      connected := rungsGraph_connected n
                                      lo := φ
                                      hi := fun E => θ * φ E
                                      lo_pos := pos'
                                      lo_le_hi := fun E hE => le_mul_of_one_le_left (pos' E hE).le (by linarith)
                                      s := rungsNode n a i
                                      t := rungsNode n b k
                                      s_ne_t := fun h => hne (by obtain ⟨h1, h2⟩ := rungsNode_inj hi hk h; rw [h1, h2]) } := ⟨_, rfl⟩
  have hv : I.vartheta = θ := by
    subst hI
    have : Nonempty (rungsGraph n).edgeSet := ⟨⟨s(_, _), (H.rung false (Nat.zero_le _)).1⟩⟩
    have e1 : ∀ E : (rungsGraph n).edgeSet, θ * φ E / φ E = θ := fun E => mul_div_cancel_right₀ θ (pos' _ E.2).ne'
    simp only [Known.vartheta, e1, ciSup_const]
  subst hI
  refine ⟨_, rungsNode n, H, hv, f1, f3, f2, rfl, rfl, fun ha hb hi0 hkn => ?_, fun J hJ => ?_⟩
  · subst ha hb hi0 hkn
    exact fanManyGates_equal H hn (Nat.zero_le _) le_rfl (fun j _ hj => ⟨f2 j hj, by rw [f3 j hj]; exact hβ j⟩) (by rw [hsum]; linarith) (Or.inl ⟨rfl, rfl⟩)
  · obtain ⟨K, w, h⟩ := J
    subst hJ
    have := fanManyGates_anywhere (θ := θ) H h1 h2 pos (g := rungsNode n a i) (e := rungsNode n b k) (Finset.mem_univ _) (Finset.mem_univ _) (C := 1) (D := 1) le_rfl le_rfl
      (fun j hj => by rw [hm j (by omega), hm (j + 1) hj]; norm_num) (by rw [hsum, one_mul]) (η := 1 / 10 ^ 42) (by norm_num)
    have q := fanManyGates_rule (I := ⟨_, w, h⟩) (η := 1 / 10 ^ 42) (hv.le.trans h2) (by norm_num) (by rw [hv]; exact this)
    rw [hv] at q
    exact q

end Example

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
