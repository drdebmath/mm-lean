module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanTwoGates

@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with gaps that matter between `s` and `t` and outside them

Hub task #7638 (continues `EstimatesFanTwoGates`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).  The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, item (1) and the case of two gaps in item (2) are proved.  For more gaps between `s` and `t` the gain proved here **falls with their number**, so
that part of item (2) is open.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  `s` and `t` are nodes of the side `false`, in the columns `i ≤ k`, in either order; the gaps `i, …, k - 1` lie between them.  `M` is the sum over
all gaps of the lower weight of the shorter side link (`fanTwoGatesMin`).

1. **The class** `FanThroughGates n`: at most `n` gaps that matter between `s` and `t`, the side `false` the shorter one there; the other links of this side between `s` and `t` have together at most `M / (400·1001ⁿ)`; the side `false` has together at most `100 M`.  Nothing
   is asked of the rungs, the long links, the quotients, `K`, or the number and size of the gaps that matter outside.
2. **The ratio** is at most `min(ϑ, 2) - 1 / (4·10³⁵·1001ⁿ)` for `5/3 ≤ ϑ ≤ 2` (`FanThroughGates.plan`, `fanThroughGates_ratio`).  For `n ≤ 2` one algorithm has ratio at most `min(ϑ, 2) - 10⁻⁴²` (`fanThroughGates_ratio_two`).
3. **Item (1), the mixed case** (`fanThroughGates_mixed`): one gap that matters between `s` and `t` and any set of them outside is in the class with `n = 1`, if the other short links together have at most `1/400400` of those that matter.
4. **Item (2), two gaps** (`fanThroughGates_two`): two gaps that matter between `s` and `t`, and any set of them outside, are in the class with `n = 2`, if the other short links together have at most `1/400800400` of those that matter.
5. **One gap that outweighs the way to it** (`fanThroughGates_dominant`): if the short links between `s` and a gap `j` before `t` have together at most `1/1000` of the short link at `j`, and the whole short side at most `D` times that link, the ratio is at most
   `θ - 1 / (10³³ D)`, for any number and size of the other gaps, between `s` and `t` or outside.  The same from the side of the start if `s` lies on the right.
6. **Example** (`fanThroughGates_example`): all short links `1`, any rungs `r > 0`, any long links `β ≥ 1`, any `K`, `s` and `t` the short ends of the columns `0` and `1`, or `0` and `2`.

## Proof

*The look at one gap* (`fanThroughGates_apart`).  This is `fanTwoGates_apart_ico`, whose proof is: follow the walk that crosses gap `j` on the long side, look at the long link there, go on if it is at most `4/3` of its lower end, and if not go down and follow the walk that crosses on
the short side.  That theorem asks that **all** other short links are light.  But its proof goes over the short side only from the start to the gap `j`.  So it is enough that the short links **between the start and `j`** are light.  The gaps behind `j` and outside do not
matter: the robot follows a fixed walk there, and pays at most `θ` times its lower weight.  The proof is in `EstimatesFanTwoGates.lean`, once for both files; `fanTwoGates_apart` applies it too.

*Which gap* (`fanThroughGates_pick`).  Go through the gaps between the ends from the start.  Either some gap of `T` has a short link of at least `1000` times all before it and at least `M / (0.4·1001ⁿ)`; there the robot looks, and gains `1/100` of this link.  Or
each gap of `T` makes the sum at most `1001` times as large, so the whole way between the ends has at most `M / 200`; then the fixed walk of `fanTwoGates_gain` gains `M / 24`.

*The known difficulty* of the task (the change back to the long side costs something) does not come up for two gaps, because the robot looks at **one** gap only and never changes back.  This is also why the gain falls with `n`: with `n` equal gaps one look
gains only about a part `1/n` of `M`.

`fanTwoGates_open`, `_cross`, `_gain` (through it `_round`, `_mix`, `_share`) and `_turned` are used.  `fanTwoGates_finish` is not, because it allows only a gain of at least `1/2400` of the short side; `fanThroughGates_finish` has any quotient `D`.

## Search (evidence only, 12 CPU-minutes, not part of any proof)

Exact value, in integers, of the finite game between the robot and an adversary who picks the true weights from `{1, 4/3, θ}` (`K = 2`) or `{1, θ}` (`K = 3`) times the lower ends.  Lower ends over up to eight orders of magnitude, random and then hill climbing, about
11000 and 4700 instances for each line.  The table has the least value found of (`θ` · offline − robot) `/ M`.  The adversary is restricted, so each value is an upper bound on the gain of its instance; the search proves nothing.

| `K`, columns of `s`, `t` | `θ = 5/3` | `θ = 9/5` | `θ = 2` |
|---|---|---|---|
| `2`; `0, 1` (item (1)) | `0.667` | `0.800` | `1.000` |
| `3`; `0, 1` and `1, 2` (item (1)) | `0.667` | `0.800` | `1.000` |
| `2`; `0, 2` (two gaps between) | `0.502` | `0.707` | `1.000` |
| `3`; `0, 2` (two gaps between, one outside) | `0.667` | `0.800` | `1.000` |
| `3`; `0, 3` (three gaps between) | `0.526` | `0.717` | `1.000` |

## Status

"Ladder data" means: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`.

| source | Lean | status |
|---|---|---|
| (none) the first gap that outweighs all before it | `fanThroughGates_pick`, `fanThroughGates_pick_right` | PROVED (hypotheses: `i ≤ k`, `ε ≥ 0`, terms `≥ 0` between) |
| (none) the gain at one gap between the ends | `fanThroughGates_apart`, `fanThroughGates_apart_right` | PROVED (hypotheses: ladder data, columns `i₀ ≤ j < k₀ ≤ K`, the short link at most as long as the long one at the gap, the short links between the start and the gap at most `10⁻³` of it together, both ends on the short side) |
| (none) from a gain to a ratio | `fanThroughGates_finish` | PROVED (hypotheses: ladder data, both ends in the ladder, `1 ≤ D`, an online plan with a gain `γ`, short side at most `D γ`, `η·10³¹·D ≤ 1`) |
| (none) one gap that outweighs the way to it | `fanThroughGates_dominant` | PROVED (hypotheses: those of the gain at one gap, `1 ≤ D`, short side at most `D` times the link at the gap, `η·10³³·D ≤ 1`) |
| (none) ratio for the class, gain depends on `n` | `FanThroughGates.plan`, `fanThroughGates_ratio` | PROVED (hypotheses: `FanThroughGates n`, `5/3 ≤ ϑ ≤ 2`, `η·4·10³⁵·1001ⁿ ≤ 1`; for the plan lower ends `> 0`) |
| (none) ratio `min(ϑ, 2) - 10⁻⁴²` for `n ≤ 2` | `fanThroughGates_ratio_two` | PROVED (hypotheses: `FanThroughGates n`, `n ≤ 2`, `5/3 ≤ ϑ ≤ 2`) |
| (none) membership from a set of gaps that matter | `fanThroughGates_set` | PROVED (hypotheses: `RungsLadder`, lower ends `> 0`, `T` a nonempty set of gaps, the side `false` the shorter one in `T`, `i ≤ k ≤ K`, at most `n` gaps of `T` between the ends, the other short links at most `1/(400·1001ⁿ)` of those in `T` together, the ends on the side `false`) |
| (none) item (1): one gap between, any number outside | `fanThroughGates_mixed` | PROVED (hypotheses: the same with `T = {j} ∪ S`, `i ≤ j < k ≤ K`, `S` outside the ends, quotient `1/400400`) |
| (none) item (2): two gaps between, any number outside | `fanThroughGates_two` | PROVED (hypotheses: the same with `T = {j₁, j₂} ∪ S`, `i ≤ j₁ < j₂ < k ≤ K`, `S` outside the ends, quotient `1/400800400`) |
| (none) example | `fanThroughGates_example` | PROVED (hypotheses: `1 ≤ k ≤ 2`, `k ≤ K`, `r > 0`, `β ≥ 1`, `θ ≥ 1`) |
| (none) item (2): any number of gaps between, a gain that does not depend on the number | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Many gaps that matter between `s` and `t` with a gain that does not depend on their number**, for example `n` equal short links.  The gain here is about `1001⁻ⁿ`.  Only if one gap holds a fixed part of the short side and outweighs the way to it
  (`fanThroughGates_dominant`) the gain is independent of the number.
* **Short links of middle weight between `s` and `t`**: they must be counted among the `n` gaps, or have together at most `M / (400·1001ⁿ)`.  In `fanThroughGates_mixed` and `fanThroughGates_two` the gaps outside that are not in `S` must be light too; in the class itself they need not be.
* **A gap between `s` and `t` whose link on the side of `s` and `t` is the longer one**, if that link is not light.
* **`s` or `t` on the long side**, or on different sides, unless `FanTwoGates` or an earlier class holds.
* **A side `false` of more than `100 M`**: the short side changes from gap to gap by large factors (`FanLaddersAny.plan` covers it only if this side is light against every walk).
* Randomised algorithms.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanThroughGates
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

/-! ## The gap at which the robot looks -/

section Pick

/-- **The first gap that outweighs everything before it.**  Either some marked place `j` holds at least `1000` times the sum before it and at least `1000 ε`, or the whole sum is at most `1001` to the number of marked places, times the unmarked part and `ε`. -/
theorem fanThroughGates_pick {a : ℕ → ℝ} (p : ℕ → Prop) [DecidablePred p] {ε : ℝ} (hε : 0 ≤ ε) {i k : ℕ} (hik : i ≤ k) (h0 : ∀ m, i ≤ m → m < k → 0 ≤ a m) :
    (∃ j, p j ∧ i ≤ j ∧ j < k ∧ 1000 * ∑ m ∈ Finset.Ico i j, a m ≤ a j ∧ 1000 * ε ≤ a j) ∨
      ∑ m ∈ Finset.Ico i k, a m ≤ (∏ m ∈ Finset.Ico i k, if p m then (1001 : ℝ) else 1) * ((∑ m ∈ Finset.Ico i k, if p m then 0 else a m) + ε) := by
  induction k, hik using Nat.le_induction with
  | base => exact Or.inr (by simpa using hε)
  | succ k hik ih =>
    rcases ih fun m h1 h2 => h0 m h1 (by omega) with ⟨j, h1, h2, h3, h4⟩ | ih
    · exact Or.inl ⟨j, h1, h2, by omega, h4⟩
    have hk := h0 k hik k.lt_succ_self
    rw [Finset.sum_Ico_succ_top hik, Finset.sum_Ico_succ_top hik, Finset.prod_Ico_succ_top hik]
    have q1 : (1 : ℝ) ≤ ∏ m ∈ Finset.Ico i k, if p m then (1001 : ℝ) else 1 := by
      refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun m _ => ?_
      split_ifs <;> norm_num
    have u0 : 0 ≤ ∑ m ∈ Finset.Ico i k, if p m then 0 else a m := Finset.sum_nonneg fun m hm => by
      rw [Finset.mem_Ico] at hm
      split_ifs
      exacts [le_rfl, h0 m hm.1 (by omega)]
    set q := ∏ m ∈ Finset.Ico i k, if p m then (1001 : ℝ) else 1
    set u := ∑ m ∈ Finset.Ico i k, if p m then 0 else a m
    by_cases hp : p k
    · rw [ite_eq_left hp, ite_eq_left hp]
      by_cases h : 1000 * ∑ m ∈ Finset.Ico i k, a m ≤ a k ∧ 1000 * ε ≤ a k
      · exact Or.inl ⟨k, hp, hik, k.lt_succ_self, h⟩
      right
      have hq := mul_le_mul_of_nonneg_right q1 (add_nonneg u0 hε)
      rcases not_and_or.1 h with h | h <;> linarith
    · rw [ite_eq_right hp, ite_eq_right hp]
      right
      have hq := mul_le_mul_of_nonneg_right q1 hk
      linarith

/-- The same, read from right to left. -/
theorem fanThroughGates_pick_right {a : ℕ → ℝ} (p : ℕ → Prop) [DecidablePred p] {ε : ℝ} (hε : 0 ≤ ε) {i k : ℕ} (hik : i ≤ k) (h0 : ∀ m, i ≤ m → m < k → 0 ≤ a m) :
    (∃ j, p j ∧ i ≤ j ∧ j < k ∧ 1000 * ∑ m ∈ Finset.Ico (j + 1) k, a m ≤ a j ∧ 1000 * ε ≤ a j) ∨
      ∑ m ∈ Finset.Ico i k, a m ≤ (∏ m ∈ Finset.Ico i k, if p m then (1001 : ℝ) else 1) * ((∑ m ∈ Finset.Ico i k, if p m then 0 else a m) + ε) := by
  rcases hik.eq_or_lt with rfl | hik'
  · exact Or.inr (by simpa using hε)
  have e1 : k - 1 + 1 - (k - i) = i := by omega
  have e2 : k - 1 + 1 - 0 = k := by omega
  have rs : ∀ (f : ℕ → ℝ) (m : ℕ), m ≤ k → ∑ x ∈ Finset.Ico 0 m, f (k - 1 - x) = ∑ x ∈ Finset.Ico (k - 1 + 1 - m) k, f x := fun f m hm => by
    have := Finset.sum_Ico_reflect f 0 (m := m) (n := k - 1) (by omega)
    rwa [e2] at this
  have rp : ∏ x ∈ Finset.Ico 0 (k - i), (if p (k - 1 - x) then (1001 : ℝ) else 1) = ∏ x ∈ Finset.Ico i k, if p x then (1001 : ℝ) else 1 := by
    have := Finset.prod_Ico_reflect (fun x => if p x then (1001 : ℝ) else 1) 0 (m := k - i) (n := k - 1) (by omega)
    rwa [e2, e1] at this
  rcases fanThroughGates_pick (a := fun x => a (k - 1 - x)) (fun x => p (k - 1 - x)) hε (Nat.zero_le (k - i)) fun m _ hm => h0 _ (by omega) (by omega) with ⟨j, h1, -, h3, h4, h5⟩ | h
  · refine Or.inl ⟨k - 1 - j, h1, by omega, by omega, ?_, h5⟩
    rw [rs a j (by omega)] at h4
    rwa [show k - 1 - j + 1 = k - 1 + 1 - j by omega]
  · right
    rw [rs a _ (by omega), rs (fun x => if p x then 0 else a x) _ (by omega), rp, e1] at h
    exact h

end Pick

/-! ## The look at one gap between the ends, whatever the other gaps are -/

section Apart

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- **The gain at one gap `j` between the ends**, if the links of the short side **between the start and `j`** are light against its link at `j`.  Nothing is asked of the gaps behind `j`, or outside the part between the ends.
The robot follows the walk that crosses `j` on the long side, looks at the long link, and goes on or goes down.  (The proof is that of `fanTwoGates_apart`, which asks for all other gaps to be light; only the way from the start to `j` is used.) -/
theorem fanThroughGates_apart [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {j i₀ k₀ : ℕ} (hj : j < K) (hi : i₀ ≤ j) (hk : j < k₀) (hkK : k₀ ≤ K)
    (hab : rungsSide c lo false j ≤ rungsSide c lo true j) (hA : 1000 * ∑ i ∈ Finset.Ico i₀ j, rungsSide c lo false i ≤ rungsSide c lo false j) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false i₀) (c false k₀) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i₀) (c false k₀) Z →
      walkWeight w (W w) + rungsSide c lo false j / 100 ≤ θ * walkWeight w Z :=
  fanTwoGates_apart_ico H h1 h2 hlo hj hi hk hkK hab hA

/-- **The same with the start on the right.** -/
theorem fanThroughGates_apart_right [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {j i₀ k₀ : ℕ} (hj : j < K) (hi : i₀ ≤ j) (hk : j < k₀) (hkK : k₀ ≤ K)
    (hab : rungsSide c lo false j ≤ rungsSide c lo true j) (hA : 1000 * ∑ i ∈ Finset.Ico (j + 1) k₀, rungsSide c lo false i ≤ rungsSide c lo false j) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false k₀) (c false i₀) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false k₀) (c false i₀) Z →
      walkWeight w (W w) + rungsSide c lo false j / 100 ≤ θ * walkWeight w Z := by
  have t := fun a {m : ℕ} (hm : m < K) => (fanTwoGates_turned c lo a hm).1
  have s1 : ∑ i ∈ Finset.Ico (K - k₀) (K - 1 - j), rungsSide (fun a i => c a (K - i)) lo false i = ∑ i ∈ Finset.Ico (j + 1) k₀, rungsSide c lo false i := by
    have := Finset.sum_Ico_reflect (fun i => rungsSide c lo false i) (K - k₀) (m := K - 1 - j) (n := K - 1) (by omega)
    rw [show K - 1 + 1 - (K - 1 - j) = j + 1 by omega, show K - 1 + 1 - (K - k₀) = k₀ by omega] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    have := t false (m := K - 1 - m) (by omega)
    rwa [show K - 1 - (K - 1 - m) = m by omega] at this
  have := fanThroughGates_apart H.turn h1 h2 hlo (j := K - 1 - j) (i₀ := K - k₀) (k₀ := K - i₀) (by omega) (by omega) (by omega) (by omega) (by rw [t false hj, t true hj]; exact hab) (by rw [s1, t false hj]; exact hA)
  simp only [show K - (K - k₀) = k₀ by omega, show K - (K - i₀) = i₀ by omega] at this
  rwa [t false hj] at this

end Apart

/-! ## The ratio -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- **From a gain to a ratio, for any quotient `D`** of the short side and the gain.  (`fanTwoGates_finish` is this for `D = 2400`; a gain at one of several gaps is smaller.) -/
theorem fanThroughGates_finish [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) {γ D : ℝ} (hD : 1 ≤ D)
    (hA : ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ D * γ) {W : (Sym2 V → ℝ) → List V} (w1 : ModesOnline W) (w2 : ∀ w, ModesTour G B g e (W w))
    (w3 : ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w (W w) + γ ≤ θ * walkWeight w Z) {η : ℝ} (hη : η * (10 ^ 31 * D) ≤ 1) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  have hD0 : 0 < D := by linarith
  have hη1 : η ≤ 1 / 10 ^ 31 := by
    rcases le_total η 0 with h | h
    · exact h.trans (by positivity)
    · rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hD h
      linarith
  have z0 : ∀ {w Z}, ChordsOk G B lo θ w → ModesTour G B g e Z → 0 ≤ walkWeight w Z := fun hw hZ => fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ.chain
  by_cases hL : ∀ Q, ModesTour G B g e Q → 10000000000000 * ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ walkWeight lo Q
  · obtain ⟨W', h⟩ := FanLaddersAny.plan ⟨K, c, Finset.range K, H, subset_rfl, fun j hj h => absurd (Finset.mem_range.2 hj) h, hL⟩ hg he h1 h2 hlo
    refine ⟨W', h.online, h.tour, fun w hw Z hZ => (h.cost w hw Z hZ).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (z0 hw hZ)
  push Not at hL
  obtain ⟨Q, hQ, hL⟩ := hL
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  have a1 := w3 w hw Z hZ
  have a2 := w3 w hw Q hQ
  have a3 : walkWeight w Q ≤ θ * walkWeight lo Q := walkWeight_le_mul (fun u v h => (hw u v h).2) Q hQ.chain
  have q0 := fanLadders_nonneg hlo hQ.chain
  have z0 := z0 hw hZ
  have hQa : walkWeight lo Q ≤ 10000000000000 * (D * γ) := by linarith
  have hγ : 0 ≤ γ := by
    by_contra h
    have := mul_neg_of_pos_of_neg hD0 (not_le.1 h)
    linarith
  rcases le_total (walkWeight w Z) (4 * walkWeight lo Q) with h | h
  · have b1 : η * walkWeight w Z ≤ γ := by
      rcases le_total η 0 with h' | h'
      · exact (mul_nonpos_of_nonpos_of_nonneg h' z0).trans hγ
      · have c1 := mul_le_mul_of_nonneg_left (show walkWeight w Z ≤ 10 ^ 31 * (D * γ) by linarith [mul_nonneg hD0.le hγ]) h'
        have c2 := mul_le_mul_of_nonneg_right hη hγ
        linarith
    linarith
  · have b3 := mul_le_mul_of_nonneg_right h1 z0
    have b4 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ θ)
    have c1 := mul_le_mul_of_nonneg_right h2 q0
    have c2 := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ θ)
    have c3 := mul_le_mul_of_nonneg_right hη1 z0
    linarith

/-- **One gap between the ends that holds a fixed part of the short side, with a light way to it from the start** (or from the end, read from right to left): ratio `θ - 1 / (10³³ D)`, for **any** number and size of the other gaps, between the ends or outside. -/
theorem fanThroughGates_dominant [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {j i k : ℕ} (hi : i ≤ j) (hk : j < k) (hkK : k ≤ K)
    (hab : rungsSide c lo false j ≤ rungsSide c lo true j) {D : ℝ} (hD : 1 ≤ D) (hA : ∑ m ∈ Finset.range K, rungsSide c lo false m ≤ D * rungsSide c lo false j) {η : ℝ} (hη : η * (10 ^ 33 * D) ≤ 1)
    (h : (g = c false i ∧ e = c false k ∧ 1000 * ∑ m ∈ Finset.Ico i j, rungsSide c lo false m ≤ rungsSide c lo false j) ∨
      (g = c false k ∧ e = c false i ∧ 1000 * ∑ m ∈ Finset.Ico (j + 1) k, rungsSide c lo false m ≤ rungsSide c lo false j)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  have hj : j < K := hk.trans_le hkK
  have ni := H.node false (hi.trans hj.le)
  have nk := H.node false hkK
  have hD' : (1 : ℝ) ≤ 100 * D := by linarith
  have hA' : ∑ m ∈ Finset.range K, rungsSide c lo false m ≤ 100 * D * (rungsSide c lo false j / 100) := by linarith
  have hη' : η * (10 ^ 31 * (100 * D)) ≤ 1 := by linarith
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · obtain ⟨W, w1, w2, w3⟩ := fanThroughGates_apart H h1 h2 hlo hj hi hk hkK hab h
    exact fanThroughGates_finish H h1 h2 hlo ni nk hD' hA' w1 w2 w3 hη'
  · obtain ⟨W, w1, w2, w3⟩ := fanThroughGates_apart_right H h1 h2 hlo hj hi hk hkK hab h
    exact fanThroughGates_finish H h1 h2 hlo nk ni hD' hA' w1 w2 w3 hη'

/-- **Ladders with at most `n` gaps that matter between the ends, and any gaps outside.**  `g` and `e` are the nodes of the side `false` in the columns `i ≤ k`, in either order.  `T` holds the gaps that matter between them, at most `n`; there the side `false` is the
shorter one, by any factor.  The other short links **between the ends** are light against the shorter side links of all gaps together.  The side `false` is together at most `100` times as long as those.  Nothing is asked of the rungs, of the long links, of the
quotients in single gaps, of the number of gaps that matter outside the part between the ends, or of the number of columns. -/
def FanThroughGates (n : ℕ) (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (i k : ℕ) (T : Finset ℕ), 0 < K ∧ RungsLadder G B K c ∧ i ≤ k ∧ k ≤ K ∧ T ⊆ Finset.Ico i k ∧ T.card ≤ n ∧ (∀ j ∈ T, rungsSide c lo false j ≤ rungsSide c lo true j) ∧
    ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ 100 * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ∧
    400 * 1001 ^ n * ∑ j ∈ Finset.Ico i k \ T, rungsSide c lo false j ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ∧ ((g = c false i ∧ e = c false k) ∨ (g = c false k ∧ e = c false i))

/-- **A plan with ratio `θ - η`** for every `η ≤ 1 / (4·10³⁵·1001ⁿ)`.  For a fixed `n` this is an absolute constant; it falls with `n`. -/
theorem FanThroughGates.plan [Fintype V] [DecidableEq V] {n : ℕ} (h : FanThroughGates n G B lo g e) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {η : ℝ} (hη : η * (4 * 10 ^ 35 * 1001 ^ n) ≤ 1) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  obtain ⟨K, c, i, k, T, hK, H, hik, hkK, hT, hn, hab, hA, hL, hge⟩ := h
  have pos : ∀ a, ∀ j < K, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have hM : 0 < ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j := Finset.sum_pos (fun j hj => lt_min (pos _ _ (Finset.mem_range.1 hj)) (pos _ _ (Finset.mem_range.1 hj))) ⟨0, Finset.mem_range.2 hK⟩
  set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j
  set N : ℝ := 1001 ^ n with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hN0 : 0 < N := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = M / (400 * N) := ⟨_, rfl⟩
  have hεM : 400 * N * ε = M := by rw [hε]; field_simp
  have hε0 : 0 < ε := by rw [hε]; positivity
  have ni := H.node false (hik.trans hkK)
  have nk := H.node false hkK
  have h0 : ∀ m, i ≤ m → m < k → 0 ≤ rungsSide c lo false m := fun m _ hm => (pos false m (hm.trans_le hkK)).le
  -- no gap to look at: the way between the ends is light
  have light : ∑ m ∈ Finset.Ico i k, rungsSide c lo false m ≤ (∏ m ∈ Finset.Ico i k, if m ∈ T then (1001 : ℝ) else 1) * ((∑ m ∈ Finset.Ico i k, if m ∈ T then 0 else rungsSide c lo false m) + ε) →
      ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := fun h => by
    have e1 : (∏ m ∈ Finset.Ico i k, if m ∈ T then (1001 : ℝ) else 1) ≤ N := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hT, Finset.prod_const]
      exact pow_le_pow_right₀ (by norm_num) hn
    have e2 : (∑ m ∈ Finset.Ico i k, if m ∈ T then 0 else rungsSide c lo false m) = ∑ m ∈ Finset.Ico i k \ T, rungsSide c lo false m := by
      rw [← Finset.sum_sdiff hT, Finset.sum_eq_zero (s := T) fun m hm => ite_eq_left hm, add_zero]
      exact Finset.sum_congr rfl fun m hm => ite_eq_right (Finset.mem_sdiff.1 hm).2
    have e3 : 0 ≤ ∑ m ∈ Finset.Ico i k \ T, rungsSide c lo false m := Finset.sum_nonneg fun m hm => by
      have := Finset.mem_Ico.1 (Finset.mem_sdiff.1 hm).1
      exact h0 m this.1 this.2
    rw [e2] at h
    have e4 := h.trans (mul_le_mul_of_nonneg_right e1 (add_nonneg e3 hε0.le))
    obtain ⟨l, l1, l2, l3, -⟩ := fanLadders_leg H false hik hkK
    have e5 : 200 * walkWeight lo l ≤ M := by rw [l3]; linarith
    have hA' : ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ 4000 * N * (M / 24) := by
      have := mul_le_mul_of_nonneg_right hN1 hM.le
      linarith
    have hη' : η * (10 ^ 31 * (4000 * N)) ≤ 1 := by linarith
    rcases hge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨Q, q1, q2⟩ := fanTwoGates_gain H h1 h2 hlo l1 e5
      exact fanThroughGates_finish H h1 h2 hlo ni nk (by linarith) hA' (modes_online_const Q) (fun _ => q1) q2 hη'
    · obtain ⟨Q, q1, q2⟩ := fanTwoGates_gain H h1 h2 hlo l2 (by rw [looks_reverse]; exact e5)
      exact fanThroughGates_finish H h1 h2 hlo nk ni (by linarith) hA' (modes_online_const Q) (fun _ => q1) q2 hη'
  -- a gap to look at
  have big : ∀ {j}, 1000 * ε ≤ rungsSide c lo false j → ∑ m ∈ Finset.range K, rungsSide c lo false m ≤ 40 * N * rungsSide c lo false j := fun {j} hj => by
    have := mul_le_mul_of_nonneg_left hj hN0.le
    linarith
  have hD : (1 : ℝ) ≤ 40 * N := by linarith
  have hη' : η * (10 ^ 33 * (40 * N)) ≤ 1 := by
    rcases le_total η 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans zero_le_one
    · linarith [mul_nonneg h hN0.le]
  rcases hge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases fanThroughGates_pick (· ∈ T) hε0.le hik h0 with ⟨j, j1, j2, j3, j4, j5⟩ | h
    · exact fanThroughGates_dominant H h1 h2 hlo j2 j3 hkK (hab j j1) hD (big j5) hη' (Or.inl ⟨rfl, rfl, j4⟩)
    · exact light h
  · rcases fanThroughGates_pick_right (· ∈ T) hε0.le hik h0 with ⟨j, j1, j2, j3, j4, j5⟩ | h
    · exact fanThroughGates_dominant H h1 h2 hlo j2 j3 hkK (hab j j1) hD (big j5) hη' (Or.inr ⟨rfl, rfl, j4⟩)
    · exact light h

/-- **The ratio on the class**, for every number `n`: at most `min(ϑ, 2) - 1 / (4·10³⁵·1001ⁿ)`. -/
theorem fanThroughGates_ratio {n : ℕ} {I : Instance} (h : FanThroughGates n I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) {η : ℝ} (hη : η * (4 * 10 ^ 35 * 1001 ^ n) ≤ 1) :
    ratio (fanLaddersRule η) I ≤ min I.known.vartheta 2 - η := by
  rw [min_eq_left h2]
  have pos : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  obtain ⟨W, hW⟩ := h.plan h1 h2 pos hη
  have hη1 : η < 1 := by
    by_contra h'
    have a1 : (1 : ℝ) ≤ 1001 ^ n := one_le_pow₀ (by norm_num)
    have a2 := mul_le_mul (not_lt.1 h') (show (2 : ℝ) ≤ 4 * 10 ^ 35 * 1001 ^ n by linarith) zero_le_two (zero_le_one.trans (not_lt.1 h'))
    linarith
  exact (fanLaddersRule_plan hη1 ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩).2

/-- **At most two gaps that matter between `s` and `t`, any number outside: one algorithm, ratio at most `min(ϑ, 2) - 10⁻⁴²`.**  Items (1) and (2, two gaps) of the task. -/
theorem fanThroughGates_ratio_two {n : ℕ} (hn : n ≤ 2) {I : Instance} (h : FanThroughGates n I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ 42)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 42 :=
  fanThroughGates_ratio h h1 h2 (by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1001 by norm_num) hn
    linarith)

/-- **Membership from a set `T` of gaps that matter**, anywhere in the ladder: the same side is short in all of them, by any factors; at most `n` of them lie between `g` and `e`; the other links of this side together have at most `1 / (400·1001ⁿ)` of the lower
weight of its links in `T`. -/
theorem fanThroughGates_set (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {T : Finset ℕ} (hT : T ⊆ Finset.range K) (hT0 : T.Nonempty) (hab : ∀ j ∈ T, rungsSide c lo false j ≤ rungsSide c lo true j) {n i k : ℕ}
    (hik : i ≤ k) (hk : k ≤ K) (hn : (T ∩ Finset.Ico i k).card ≤ n) (hA : 400 * 1001 ^ n * ∑ j ∈ Finset.range K \ T, rungsSide c lo false j ≤ ∑ j ∈ T, rungsSide c lo false j)
    (hge : (g = c false i ∧ e = c false k) ∨ (g = c false k ∧ e = c false i)) : FanThroughGates n G B lo g e := by
  have pos : ∀ a, ∀ j ∈ Finset.range K, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a (Finset.mem_range.1 hj))
  have s1 := Finset.sum_sdiff (f := fun j => rungsSide c lo false j) hT
  have s2 : ∑ j ∈ T, rungsSide c lo false j ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j :=
    (Finset.sum_le_sum fun j hj => le_min le_rfl (hab j hj)).trans (Finset.sum_le_sum_of_subset_of_nonneg hT fun j hj _ => (lt_min (pos false j hj) (pos true j hj)).le)
  have s3 : 0 ≤ ∑ j ∈ Finset.range K \ T, rungsSide c lo false j := Finset.sum_nonneg fun j hj => (pos false j (Finset.mem_sdiff.1 hj).1).le
  have s4 : ∑ j ∈ Finset.Ico i k \ (T ∩ Finset.Ico i k), rungsSide c lo false j ≤ ∑ j ∈ Finset.range K \ T, rungsSide c lo false j :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_Ico, Finset.mem_range] at hj ⊢
      exact ⟨by omega, fun h => hj.2 ⟨h, hj.1⟩⟩) fun j hj _ => (pos false j (Finset.mem_sdiff.1 hj).1).le
  have hN : (1 : ℝ) ≤ 1001 ^ n := one_le_pow₀ (by norm_num)
  have s5 := mul_le_mul_of_nonneg_right hN s3
  have s6 := mul_le_mul_of_nonneg_left s4 (show (0 : ℝ) ≤ 400 * 1001 ^ n by positivity)
  have s7 : 0 ≤ ∑ j ∈ T, rungsSide c lo false j := Finset.sum_nonneg fun j hj => (pos false j (hT hj)).le
  obtain ⟨j, hj⟩ := hT0
  exact ⟨K, c, i, k, T ∩ Finset.Ico i k, (Nat.zero_le j).trans_lt (Finset.mem_range.1 (hT hj)), H, hik, hk, Finset.inter_subset_right, hn, fun j hj => hab j (Finset.mem_inter.1 hj).1, by linarith, by linarith, hge⟩

/-- **Item (1), the mixed case**: exactly one gap `j` that matters between the ends, and any set `S` of gaps that matter outside them, of any sizes. -/
theorem fanThroughGates_mixed (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {S : Finset ℕ} {i j k : ℕ} (hi : i ≤ j) (hj : j < k) (hk : k ≤ K) (hS : ∀ m ∈ S, m < K ∧ (m < i ∨ k ≤ m))
    (hab : ∀ m ∈ insert j S, rungsSide c lo false m ≤ rungsSide c lo true m) (hA : 400400 * ∑ m ∈ Finset.range K \ insert j S, rungsSide c lo false m ≤ ∑ m ∈ insert j S, rungsSide c lo false m)
    (hge : (g = c false i ∧ e = c false k) ∨ (g = c false k ∧ e = c false i)) : FanThroughGates 1 G B lo g e := by
  refine fanThroughGates_set H hlo (T := insert j S) (fun m hm => ?_) ⟨j, Finset.mem_insert_self j S⟩ hab (hi.trans hj.le) hk ?_ (by norm_num; exact hA) hge
  · rcases Finset.mem_insert.1 hm with rfl | hm
    · exact Finset.mem_range.2 (by omega)
    · exact Finset.mem_range.2 (hS m hm).1
  · refine (Finset.card_le_card (t := {j}) fun m hm => ?_).trans (Finset.card_singleton j).le
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hm
    rw [Finset.mem_Ico] at h2
    rcases Finset.mem_insert.1 h1 with rfl | h1
    · exact Finset.mem_singleton_self _
    · have := (hS m h1).2
      omega

/-- **Item (2), two gaps**: exactly two gaps `j₁ < j₂` that matter between the ends, by any factors and of any quotient, and any set `S` of gaps that matter outside them (`S` may be empty). -/
theorem fanThroughGates_two (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {S : Finset ℕ} {i j₁ j₂ k : ℕ} (hi : i ≤ j₁) (h12 : j₁ < j₂) (hj : j₂ < k) (hk : k ≤ K) (hS : ∀ m ∈ S, m < K ∧ (m < i ∨ k ≤ m))
    (hab : ∀ m ∈ insert j₁ (insert j₂ S), rungsSide c lo false m ≤ rungsSide c lo true m)
    (hA : 400800400 * ∑ m ∈ Finset.range K \ insert j₁ (insert j₂ S), rungsSide c lo false m ≤ ∑ m ∈ insert j₁ (insert j₂ S), rungsSide c lo false m)
    (hge : (g = c false i ∧ e = c false k) ∨ (g = c false k ∧ e = c false i)) : FanThroughGates 2 G B lo g e := by
  refine fanThroughGates_set H hlo (T := insert j₁ (insert j₂ S)) (fun m hm => ?_) ⟨j₁, Finset.mem_insert_self _ _⟩ hab (by omega) hk ?_ (by norm_num; exact hA) hge
  · rcases Finset.mem_insert.1 hm with rfl | hm
    · exact Finset.mem_range.2 (by omega)
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact Finset.mem_range.2 (by omega)
    · exact Finset.mem_range.2 (hS m hm).1
  · refine (Finset.card_le_card (t := {j₁, j₂}) fun m hm => ?_).trans Finset.card_le_two
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hm
    rw [Finset.mem_Ico] at h2
    rcases Finset.mem_insert.1 h1 with rfl | h1
    · simp
    rcases Finset.mem_insert.1 h1 with rfl | h1
    · simp
    · have := (hS m h1).2
      omega

end Ratio

/-! ## Example: all short links equal, any rungs, any long links -/

section Example

/-- **All short links are `1`, so every gap matters**; any rungs `r > 0`, any long links `β ≥ 1`, any number of gaps `K`; `s` and `t` are the short ends of the columns `0` and `k`, `k = 1` or `k = 2`.  All intervals have the factor `θ`.  With `K = 2`, `k = 1`
this is the smallest example of the task for item (1); with `K = k = 2` it has two gaps between `s` and `t`.  By `fanThroughGates_ratio_two` the ratio is at most `min(θ, 2) - 10⁻⁴²` for `5/3 ≤ θ ≤ 2`. -/
theorem fanThroughGates_example {K k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) (hK : k ≤ K) {r β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hβ : ∀ j, 1 ≤ β j) {θ : ℝ} (hθ : 1 ≤ θ) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ K c ∧ I.vartheta = θ ∧ (∀ i ≤ K, rungsRung c I.lo i = r i) ∧ (∀ j < K, rungsSide c I.lo true j = β j) ∧
      (∀ j < K, rungsSide c I.lo false j = 1) ∧ I.s = c false 0 ∧ I.t = c false k ∧ FanThroughGates 2 I.G Finset.univ I.lo I.s I.t := by
  have H := rungsGraph_ladder K
  obtain ⟨φ, f1, f2, f3⟩ := fanLadders_list H r (fun _ => (1 : ℝ)) β
  have pos : ∀ a b, BranchLink (rungsGraph K) Finset.univ a b → 0 < φ s(a, b) := fanLadders_pos H (fun i hi => by rw [f1 i hi]; exact hr i) fun a i hi => by
    cases a
    · rw [f2 i hi]; norm_num
    · rw [f3 i hi]; exact zero_lt_one.trans_le (hβ i)
  have pos' : ∀ E ∈ (rungsGraph K).edgeSet, 0 < φ E := fun E hE => by
    induction E with
    | _ a b => exact pos a b ⟨hE, Finset.mem_univ _, Finset.mem_univ _⟩
  refine ⟨{ n := 2 * (K + 1)
            G := rungsGraph K
            connected := rungsGraph_connected K
            lo := φ
            hi := fun E => θ * φ E
            lo_pos := pos'
            lo_le_hi := fun E hE => le_mul_of_one_le_left (pos' E hE).le hθ
            s := rungsNode K false 0
            t := rungsNode K false k
            s_ne_t := fun h => by have := (rungsNode_inj (Nat.zero_le _) hK h).2; omega }, rungsNode K, H, ?_, f1, f3, f2, rfl, rfl, ?_⟩
  · have : Nonempty (rungsGraph K).edgeSet := ⟨⟨s(_, _), (H.rung false (Nat.zero_le _)).1⟩⟩
    have e1 : ∀ E : (rungsGraph K).edgeSet, θ * φ E / φ E = θ := fun E => mul_div_cancel_right₀ θ (pos' _ E.2).ne'
    simp only [Known.vartheta, e1, ciSup_const]
  · refine fanThroughGates_set H pos (T := Finset.range K) subset_rfl ⟨0, Finset.mem_range.2 (by omega)⟩ (fun j hj => ?_) (Nat.zero_le k) hK ?_ ?_ (Or.inl ⟨rfl, rfl⟩)
    · rw [f2 j (Finset.mem_range.1 hj), f3 j (Finset.mem_range.1 hj)]
      exact hβ j
    · refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
      rw [Nat.card_Ico]; omega
    · rw [Finset.sdiff_self, Finset.sum_empty, mul_zero]
      exact Finset.sum_nonneg fun j hj => by rw [f2 j (Finset.mem_range.1 hj)]; exact zero_le_one

end Example

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanThroughGates
