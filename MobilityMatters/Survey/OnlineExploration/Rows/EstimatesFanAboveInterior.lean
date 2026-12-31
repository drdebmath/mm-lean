module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveBetween
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ i` and a heavy gap well before `t`, `ϑ` above `13/4`

Hub task #7959 (continues `EstimatesFanAboveBetween`, #7937), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**The bound for all pairs `s`, `t` goes from `13/4 = 208/64` to `209/64`.**  This is a small step; the aim `7/2` of the task is not reached.
**Up to `53/16` it holds if the side links on the side of `t` are light in the gaps `j ≥ 3` with `x + 2 < j < y`**; the other side is free.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  Both side links of gap `j` are anything in `(0, 2 ^ j]`, each for itself; rung `i` is `2 ^ i`.  Let `x` be the column of `s` and `y` that of `t`.  A side link of gap `j` is heavy if it is above `9/16 * 2 ^ j`, and light otherwise; a gap is heavy if one of its side links is.  The rule is always `fanAboveLastRule (1999 / 1000)`.

1. `fanAboveInterior_ratio`: for `1 ≤ ϑ ≤ 209/64` and any two different nodes the ratio is at most `1999/1000`, for every completion of the instance.  `fanAboveInterior_two_ratio`: for `2 < ϑ ≤ 209/64` this is `min(ϑ, 2) - 1/1000`.  So these ladders give no lower bound `2` there.
2. `fanAboveInterior_side_ratio`: for `1 ≤ ϑ ≤ 53/16` the same, if for all `j ≥ 3` with `x + 2 < j < y` the side link of gap `j` on the side of `t` is light.  `fanAboveInterior_back_ratio`: no condition on sizes if `y ≤ x + 3` (`2 < ϑ ≤ 53/16`).
3. `fanAboveInterior_smaller`, `fanAboveInterior_strict`: for `ϑ ≤ 53/16` the new open case is contained in that of `EstimatesFanAboveBetween`, and there are ladders in the old one that are not in the new one.

## Proof

*What is used again.*  The lemmas of `EstimatesFanAboveBetween` on the gaps before the window, the tail, the test at a leaf and the price hold for any `FanAboveBetweenData` with `FanAboveBetweenOk`.  Here they are used with `fanAboveInteriorData`: `ϑ ≤ 7/2` and its own reserves.
*What is new.*  The true bound for a link, `ϑ` times its lower end, is smaller than `7/2` times it.  It enters twice at the start of a tree: as sharper bounds (`fanAboveInteriorBox`), and, where it is not a whole number of units `2 ^ h / 4`, as a linear form that is not negative (`fanAboveInteriorLess`).  Only the three lemmas from a tree to a plan are proved again, since they fix the start of the tree.
*The test in parts.*  `fanAboveInterior_parts`: a tree passes the test if each of its branches does.  So each kernel run is small.

*The cases.*  Let `M` be the first column behind the last heavy gap before `t`.  If `M ≤ x + 2` or `M ≤ 3`, use `fanAboveBetween_next_ratio`.  Otherwise take the window of the four gaps before `M`:
* `M = x + 3`: `ϑ ≤ 53/16`;
* `M ≥ x + 4`, the heavy link of gap `M - 1` on the side away from `t`: `ϑ ≤ 53/16`;
* `M ≥ x + 4`, that link on the side of `t`: `ϑ ≤ 209/64`.  This is the only case that stops the bound at `209/64`.

## By computation (no theorem rests on this)

Own search programs (C++), one thread for each run, about `23` CPU-minutes by their own clocks (added up from the output files that are left).  The six trees and their certificates were found by them; that they are right is proved in Lean by the kernel (`fanAboveInterior_good_…`), where the search plays no part.
Not found: the last case above for `ϑ = 3.27`, `3.275`, `3.28125`, `3.3125` (many seeds for the last two) and `3.34`; `s` before the window with the heavy link on the other side, and `s` in node `3` (column `M - 3`, away from `t`), at `10/3`; and, at `7/2` with other reserves, `s` before the window or in node `3`.  This proves neither that a plan exists nor that none does.

## Status

"Data" means `FanAboveBetweenData` with `FanAboveBetweenOk`, "ladder" means `RungsLadder`, "weights" means `FanAboveBetweenWeights` (with the columns `M` and `U`), "links at most `θ₀`" means `FanAboveInteriorBound θ₀`, "goal" means `FanAboveThreeGoal`; "ends in range" means that both ends are at most `U`, and `U` at most the last column; "start" means that the bounds and the forms at the start of the tree hold for all weights; "sizes" means both side links of gap `j` in `(0, 2 ^ j]` and rungs exactly `2 ^ i`.  No source has any of these; they are our own.

| Lean | content | status |
|---|---|---|
| `fanAboveInteriorFront`, `_Tail`, `_Data`, `_Box`, `_Cap`, `_Less`, `_Good`, `_Part`, `_Branch`; `FanAboveInteriorBound` | reserves, bounds and forms at the start, the test and its parts | DEFINED |
| `fanAboveInteriorTreeThird`, `_TreeSame`, `_TreeOther` | the trees | DEFINED |
| `fanAboveInterior_ok`, `_less_eq` | **the data are in order**; the forms written out | PROVED (by the kernel; no hypotheses) |
| `fanAboveInterior_parts`, `_branches` | **a tree passes if all its branches do** | PROVED (hypothesis: the branches pass) |
| `fanAboveInterior_good_third_one`, `_two`, `_three`, `_four`, `_good_third`, `_good_same`, `_good_other` | **the runs of the test** | PROVED (by the kernel; no hypotheses, but the node is `2` or `3` in `_good_third`) |
| `FanAboveInteriorBound.mono`, `fanAboveInterior_ev`, `_link`, `_unit` | small lemmas on bounds and forms | PROVED (hypotheses: links at most `θ₀`, the window in the ladder, a link of the window, as far as each needs them) |
| `fanAboveInterior_box`, `_less` | **the bounds and the forms hold at the start** | PROVED (hypotheses: links at most `θ₀`, the window in the ladder; for `_box` also weights and upper ends that are large enough; for `_less` `θ₀ = 209/64`) |
| `fanAboveInterior_run`, `_run_out`, `_run_low` | from a tree to a plan with a price | PROVED (hypotheses: data, ladder, weights, start, ends in range and their place, a passed test, goal; at most four gaps for the last two, `h = 0` for whole windows; for `_run` also the first and last legs with their prices, and the part before the window) |
| `fanAboveInterior_plan` | **`M ≥ x + 3`, `M ≥ 4`** | PROVED (hypotheses: ladder, weights, links at most `53/16`, and at most `209/64` if `M ≥ x + 4` and the heavy link is on the side of `t`; `M ≤ y`, ends in range, goal) |
| `fanAboveInterior_ratio_of` | from plans to a ratio | PROVED (hypotheses: sizes, `1 ≤ ϑ ≤ θ₀ ≤ 7/2`, `x < y`, a heavy gap before column `y`, and a plan for the column `M` behind the last one) |
| `fanAboveInterior_side_ratio` | **`1 ≤ ϑ ≤ 53/16`, one side light** | PROVED (hypotheses: sizes, `1 ≤ ϑ ≤ 53/16`, two different nodes of the ladder, for `j ≥ 3` with `x + 2 < j < y` the link on the side of `t` light) |
| `fanAboveInterior_ratio` | **`1 ≤ ϑ ≤ 209/64`, any `s`, `t`** | PROVED (hypotheses: sizes, `1 ≤ ϑ ≤ 209/64`, two different nodes of the ladder) |
| `fanAboveInterior_two_ratio` | **the same as `min(ϑ, 2) - 1/1000`** | PROVED (hypotheses: the same, with `2 < ϑ ≤ 209/64`) |
| `fanAboveInterior_back_ratio` | **`y ≤ x + 3`, as `min(ϑ, 2) - 1/1000`** | PROVED (hypotheses: sizes, `2 < ϑ ≤ 53/16`, two different nodes of the ladder, `y ≤ x + 3`) |
| `fanAboveInterior_smaller` | the open case for `ϑ ≤ 53/16` lies in the old one | PROVED (hypothesis: a gap `j ≥ 3` with `x + 2 < j < y`, heavy on the side of `t`) |
| `fanAboveInterior_strict` | and is smaller: side links `3/4 * 2 ^ j` and, on the side of `t`, `1/2 * 2 ^ j` | PROVED (hypothesis: `y ≥ x + 4`) |
| none | a gap `j ≥ 3` with `x + 2 < j < y`, heavy on the side of `t`, for `209/64 < ϑ ≤ 53/16` | OPEN |
| none | a heavy gap `j ≥ 3` with `x + 1 < j < y`, for `53/16 < ϑ < 941/251` | OPEN |
| none | [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. The two open cases of the table.  (For `ϑ ≤ 15/4` without a heavy gap `j ≥ 3`, `x + 1 < j < y`, see `fanAboveBetween_next_ratio`; for `ϑ ≥ 941/251` row E2 itself holds, by other instances: `ratio_ge_upperI`.)
2. Rungs that are not exactly `2 ^ i`, and side links of gap `j` above `2 ^ j`.
3. The bound `ϑ` of row E2 for `ϑ ≤ 1999/1000`: there `1999/1000` is not below `min(ϑ, 2)`, so the ratio proved here says nothing against that bound.
4. Growing links with a factor other than `2`; ladders with rungs `2 ^ min(j, n - j)`; graphs that are not ladders; randomised algorithms; lower bounds (no family is given); row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInterior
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanBell
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveThree
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveFour
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBoth
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBothFar
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveBetween

/-! ## The reserves for `ϑ ≤ 7/2` -/

/-- The reserves before the window for `ϑ ≤ 7/2`. -/
def fanAboveInteriorFront : ℕ → ℕ → Bool → ℤ
  | 1, 0, _ => 0
  | 1, _, false => 0
  | 1, _, true => 14000
  | 2, 0, false => 0
  | 2, 0, true => 28000
  | 2, _, _ => 6010
  | _, 0, false => 2690
  | _, 0, true => 28010
  | _, _, false => 7350
  | _, _, true => 14010

/-- The reserves of the tail for `ϑ ≤ 7/2`. -/
def fanAboveInteriorTail : Bool → ℕ → Bool → ℤ
  | _, 0, false => 0
  | _, 0, true => -31980
  | false, _, false => -8100
  | true, _, false => -40000
  | _, _, true => -15960

/-- `ϑ ≤ 7/2`. -/
def fanAboveInteriorData : FanAboveBetweenData := ⟨14, fanAboveInteriorFront, fanAboveInteriorTail⟩

theorem fanAboveInterior_ok : FanAboveBetweenOk fanAboveInteriorData :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Sharper bounds for the links -/

/-- The bounds for the links of a window of four gaps, in units of `2 ^ h / 4`, as `fanAboveBetweenBox`, but with given upper ends: `a`, `b`, `c`, `d` for the side links of its gaps, and `b`, `c`, `d`, `r` for the rungs behind them. -/
def fanAboveInteriorBox (a b c d r : ℕ) : Bool → List (ℕ × ℕ)
  | false => [(0, a), (0, a), (0, b), (0, b), (0, c), (0, c), (18, d), (0, d), (8, b), (16, c), (32, d), (64, r)]
  | true => [(0, a), (0, a), (0, b), (0, b), (0, c), (0, c), (0, d), (18, d), (8, b), (16, c), (32, d), (64, r)]

/-- The form `p · 2 ^ h / 4 - q · (link l)`, for a window of four gaps. -/
def fanAboveInteriorCap (l q p : ℕ) : List ℤ := List.replicate l 0 ++ (-(q : ℤ)) :: (List.replicate (12 - l) 0 ++ [(p : ℤ)])

/-- The forms for `ϑ ≤ 209/64`, for the links `3` and `6`, whose bounds are not whole numbers of units; written out, since the kernel uses them many times. -/
def fanAboveInteriorLess : List (List ℤ) := [[0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209], [0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 209]]

theorem fanAboveInterior_less_eq : fanAboveInteriorLess = [fanAboveInteriorCap 3 8 209, fanAboveInteriorCap 6 2 209] := by decide

/-- A tree passes the test of `EstimatesFanAboveBetween`, with the bounds `bx` and the constraints `Cs` at the start. -/
noncomputable def fanAboveInteriorGood (Δ : FanAboveBetweenData) (J : FanAboveBothJob) (bx : List (ℕ × ℕ)) (Cs : List (List ℤ)) (T : FanAboveFourTree) : Bool :=
  fanAboveBothCheck J.N J.whole (fanAboveBetweenTest Δ J) T J.start [J.start] false bx [[]] Cs

/-! ## The test, one branch at a time -/

/-- The test of `fanAboveBothCheck` along one branch: at the first splits of the tree `p` says which side is followed (`true`: the first one), and the whole test is made behind them.  A leaf that comes earlier is tested once, for the `p` that goes on with `true` only. -/
noncomputable def fanAboveInteriorPart (N : ℕ) (whole : Bool) (F : ℕ → List (ℕ × ℕ) → List (List ℤ × ℕ) → Bool) : FanAboveFourTree → List Bool → ℕ → List ℕ → Bool → List (ℕ × ℕ) → List (List ℤ) → List (List ℤ) → Bool
  | .cut l z L R, [], v, vis, low, bx, W, Cs => fanAboveBothCheck N whole F (.cut l z L R) v vis low bx W Cs
  | .cut l z L R, a :: p, v, vis, low, bx, W, Cs => fanAboveFourSeen N whole vis l &&
      cond a (fanAboveInteriorPart N whole F L p v vis low (bx.set l ((bx.getD l (0, 0)).1, z)) W Cs) (fanAboveInteriorPart N whole F R p v vis low (bx.set l (z, (bx.getD l (0, 0)).2)) W Cs)
  | .split f z L R, [], v, vis, low, bx, W, Cs => fanAboveBothCheck N whole F (.split f z L R) v vis low bx W Cs
  | .split f z L R, a :: p, v, vis, low, bx, W, Cs => fanAboveFourKnown N whole vis f [] &&
      cond a (fanAboveInteriorPart N whole F L p v vis low bx W (Cs ++ [(fanAboveFourMul (-1) (fanAboveFourAdd f (List.replicate (3 * N + 1) 0 ++ [-z])))])) (fanAboveInteriorPart N whole F R p v vis low bx W (Cs ++ [fanAboveFourAdd f (List.replicate (3 * N + 1) 0 ++ [-z])]))
  | .go ps T, p, v, vis, low, bx, W, Cs =>
      let qs := ps.map (fanAboveFourDigits 20)
      let q := qs.headD []
      let g := fanAboveFourWalk N v q
      let r := fanAboveFourWalkEnd v q
      !qs.isEmpty && qs.all (fun p => fanAboveFourWalkOk N v p && Nat.beq (fanAboveFourWalkEnd v p) r && fanAboveFourKnown N whole vis (fanAboveFourWalk N v p) g) &&
        fanAboveInteriorPart N whole F T p r ((if qs.length = 1 then q else [r]) ++ vis) (low || decide (0 < g.getD (3 * N) 0)) bx (W.flatMap fun f => qs.map fun p => fanAboveFourAdd f (fanAboveFourWalk N v p)) Cs
  | .done ps cs, p, v, vis, low, bx, W, Cs => !p.all id || fanAboveBothCheck N whole F (.done ps cs) v vis low bx W Cs

/-- **A tree passes the test if all its branches do.** -/
theorem fanAboveInterior_parts {N : ℕ} {whole : Bool} {F : ℕ → List (ℕ × ℕ) → List (List ℤ × ℕ) → Bool} (A : FanAboveFourTree) : ∀ (k v : ℕ) (vis : List ℕ) (low : Bool) (bx : List (ℕ × ℕ)) (W Cs : List (List ℤ)),
    (∀ p : List Bool, p.length = k → fanAboveInteriorPart N whole F A p v vis low bx W Cs = true) → fanAboveBothCheck N whole F A v vis low bx W Cs = true := by
  induction A with
  | cut l z L R iL iR =>
    intro k v vis low bx W Cs h
    cases k with
    | zero => simpa only [fanAboveInteriorPart] using h [] rfl
    | succ k =>
      have t := fun p (hp : p.length = k) => h (true :: p) (by simp [hp])
      have f := fun p (hp : p.length = k) => h (false :: p) (by simp [hp])
      simp only [fanAboveInteriorPart, Bool.and_eq_true, Bool.cond_true, Bool.cond_false] at t f
      simp only [fanAboveBothCheck, Bool.and_eq_true]
      exact ⟨(t (List.replicate k true) (by simp)).1, iL k _ _ _ _ _ _ fun p hp => (t p hp).2, iR k _ _ _ _ _ _ fun p hp => (f p hp).2⟩
  | split f₀ z L R iL iR =>
    intro k v vis low bx W Cs h
    cases k with
    | zero => simpa only [fanAboveInteriorPart] using h [] rfl
    | succ k =>
      have t := fun p (hp : p.length = k) => h (true :: p) (by simp [hp])
      have f := fun p (hp : p.length = k) => h (false :: p) (by simp [hp])
      simp only [fanAboveInteriorPart, Bool.and_eq_true, Bool.cond_true, Bool.cond_false] at t f
      simp only [fanAboveBothCheck, Bool.and_eq_true]
      exact ⟨(t (List.replicate k true) (by simp)).1, iL k _ _ _ _ _ _ fun p hp => (t p hp).2, iR k _ _ _ _ _ _ fun p hp => (f p hp).2⟩
  | go ps T iT =>
    intro k v vis low bx W Cs h
    unfold fanAboveInteriorPart at h
    unfold fanAboveBothCheck
    have h := fun p hp => (Bool.and_eq_true _ _).mp (h p hp)
    exact (Bool.and_eq_true _ _).mpr ⟨(h (List.replicate k true) (by simp)).1, iT k _ _ _ _ _ _ fun p hp => (h p hp).2⟩
  | done ps cs =>
    intro k v vis low bx W Cs h
    have := h (List.replicate k true) (by simp)
    simpa [fanAboveInteriorPart] using this

/-- The branch `a`, `b`, `c`, `d`, `f` of a tree passes the test. -/
noncomputable def fanAboveInteriorBranch (Δ : FanAboveBetweenData) (J : FanAboveBothJob) (bx : List (ℕ × ℕ)) (Cs : List (List ℤ)) (T : FanAboveFourTree) (a b c d f : Bool) : Bool :=
  fanAboveInteriorPart J.N J.whole (fanAboveBetweenTest Δ J) T [a, b, c, d, f] J.start [J.start] false bx [[]] Cs

theorem fanAboveInterior_branches {Δ : FanAboveBetweenData} {J : FanAboveBothJob} {bx : List (ℕ × ℕ)} {Cs : List (List ℤ)} {T : FanAboveFourTree} (h : ∀ a b c d f : Bool, fanAboveInteriorBranch Δ J bx Cs T a b c d f = true) : fanAboveInteriorGood Δ J bx Cs T = true := by
  refine fanAboveInterior_parts T 5 _ _ _ _ _ _ fun p hp => ?_
  match p, hp with
  | [a, b, c, d, f], _ => exact h a b c d f

/-! ## The trees -/

section Trees

/-- Four gaps, `ϑ ≤ 53/16`, from node `2` or `3` (column `M - 3`) to node `8`. -/
def fanAboveInteriorTreeThird : Bool → ℕ → FanAboveFourTree
  | false, 2 => .go [10] (.go [11] (.go [13] (.go [15] (.split [1] 3 (.split [1, 0, 0, 0, 0, -2] (-72) (.split [0, 0, 1, 0, 0, 0, 0, 0, 2] 55 (.go [1423, 14] (.split [0, 0, 0, 0, 1] 31 (.go [16] (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 53 (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(22, 1)], []), ([(10, 1)], [0, 1, 0, 1]), ([(11, 1)], [0, 1, 0, 0, 1]), ([(10, 1)], [0, 2, 0, 0, 2])])))) (.split [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1] (-14) (.go [17531024] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(7, 1)], [2, 0, 0, 0, 2]), ([(5, 1)], []), ([(7, 1)], [0, 1]), ([(5, 1)], [0, 1, 0, 1]), ([(7, 1)], [0, 0, 0, 2]), ([(6, 2)], [0, 1, 0, 0, 0, 2]), ([(6, 2)], [0, 1, 0, 0, 2]), ([(0, 1)], [0, 1, 1, 1])])))) (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(22, 1)], []), ([(11, 1)], [0, 1, 0, 1, 1]), ([(23, 1)], [0, 2, 0, 1, 0, 1]), ([(11, 1)], [0, 1, 0, 3, 0, 1]), ([(10, 1)], [0, 1, 0, 1]), ([(10, 1)], [0, 2, 0, 3, 0, 2])]))))))) (.go [1753102] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [0, 0, 0, 2]), ([(16, 1)], [0, 1, 0, 1]), ([(20, 2)], [0, 1]), ([(20, 2)], [0, 1, 0, 8])]))))))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 25 (.split [0, 0, 0, 0, 0, 1] 39 (.go [17] (.go [19] (.split [0, 0, 0, 1] 14 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 2]), ([(0, 1)], [2, 0, 1, 0, 2]), ([(0, 1)], [0, 1]), ([(0, 1)], [0, 0, 1, 0, 0, 2]), ([(0, 1)], [0, 0, 1])])))) (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 0, 0, 0, 2, 1]), ([(12, 1)], [0, 0, 2]), ([(12, 1)], [0, 1, 0, 0, 0, 1]), ([(12, 1)], [0, 0, 4, 1, 0, 1]), ([(12, 1)], [0, 0, 2, 1, 2, 3])]))))))) (.go [142013] (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(11, 1)], [0, 0, 1, 0, 2]), ([(9, 1)], [0, 0, 0, 0, 3]), ([(10, 1)], [0, 0, 0, 0, 2]), ([(9, 1)], [0, 0, 1, 1, 3])]))))))) (.split [0, 0, 0, 0, 0, 1] 42 (.go [17] (.go [19] (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 2, 2]), ([(0, 1)], []), ([(0, 1)], [0, 0, 1, 0, 2]), ([(0, 1)], [0, 0, 1, 2])])))))) (.go [142013] (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(11, 1)], [0, 0, 0, 0, 2]), ([(9, 1)], [0, 0, 0, 1, 3]), ([(10, 1)], [0, 0, 0, 0, 2]), ([(8, 1)], [0, 0, 0, 0, 3])]))))))))) (.go [17] (.split [0, 0, 1, 0, 0, 0, 0, -2] (-66) (.split [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1] (-49) (.go [19] (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 22 (.split [0, 0, 0, 1] 7 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 2]), ([(0, 1)], []), ([(0, 1)], [0, 0, 0, 0, 0, 2])])))) (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 1, 1, 2, 0, 1]), ([(12, 1)], [0, 0, 0, 0, 1, 1]), ([(12, 1)], [])]))))) (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [1, 1, 1, 2, 2]), ([(0, 1)], []), ([(0, 1)], [0, 0, 0, 0, 2])])))))) (.split [0, 0, 0, 1] 2 (.go [19] (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [1, 1]), ([(0, 1)], [0, 0, 0, 0, 2])]))))) (.go [19] (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 19 (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 1, 0, 0, 1]), ([(12, 1)], []), ([(12, 1)], [0, 0, 0, 0, 1, 1]), ([(12, 1)], [0, 1, 0, 0, 3, 1])])))) (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [1, 1, 0, 0, 0, 2]), ([(0, 1)], []), ([(0, 1)], [1, 1, 0, 0, 2]), ([(0, 1)], [0, 0, 0, 0, 0, 2])])))))))) (.go [19] (.split [0, 0, 0, 0, 0, 0, 0, 1] 26 (.split [2, 0, 0, 0, 0, 0, 0, 0, 0, -1] (-18) (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 2]), ([(0, 1)], []), ([(0, 1)], [1, 1])])))) (.split [0, 0, 0, 1] 8 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [1, 1]), ([(0, 1)], []), ([(0, 1)], [0, 0, 0, 0, 0, 2])])))) (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 0, 0, 0, 0, 1]), ([(12, 1)], [1, 0, 0, 0, 1, 1]), ([(0, 1)], [0, 1, 0, 0, 0, 2]), ([(12, 1)], []), ([(0, 1)], [1])])))))) (.split [0, 0, 0, 1, 0, 0, 0, 0, 0, -1] (-12) (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [1, 1]), ([(0, 1)], []), ([(0, 1)], [0, 0, 0, 0, 2])])))) (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 1, 0, 0, 1]), ([(12, 1)], [0, 0, 0, 0, 1]), ([(12, 1)], [])])))))))))) (.split [0, 0, 0, 1, 0, -2] (-55) (.split [0, 0, 1] 5 (.split [0, 0, 0, 0, 0, 1] 34 (.go [17] (.go [19] (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 1, 2]), ([(0, 1)], [0, 2, 0, 4]), ([(0, 1)], [])])))))) (.go [142013] (.split [0, 0, 0, 0, 1] 31 (.split [0, 0, 0, 0, 1] 27 (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(5, 1)], []), ([(11, 1)], [0, 1, 0, 0, 0, 1]), ([(5, 1)], [0, 0, 1, 2, 0, 1]), ([(10, 1)], [0, 0, 0, 2, 0, 1]), ([(7, 1)], []), ([(3, 1)], []), ([(0, 1)], [2, 0, 1, 2, 0, 1])]))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [0, 0, 1, 0, 0, 2]), ([(16, 1)], [0, 0, 1, 2, 0, 1]), ([(8, 1), (20, 1)], [0, 1]), ([(8, 1), (20, 1)], [0, 1, 0, 0, 0, 8]), ([(8, 1)], [0, 0, 0, 0, 0, 2]), ([(0, 1)], [2, 0, 1, 2, 0, 1])])))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [0, 0, 1, 0, 2]), ([(16, 1)], [0, 0, 1, 2, 1]), ([(8, 1), (20, 1)], [0, 1]), ([(8, 1), (20, 1)], [0, 1, 0, 0, 8])])))))))) (.go [17] (.go [19] (.split [0, 0, 0, 1] 6 (.split [0, 0, 0, 0, 0, 1] 38 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 2]), ([(0, 1)], [0, 0, 1, 2]), ([(0, 1)], [0, 1])])))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 48 (.go [167] (.go [14, 142357, 1457] (.go [186, 18976, 1897532, 1867532, 18975, 18675] (.done [1] [([(0, 1)], [1]), ([(0, 1)], [1, 0, 0, 0, 3, 1]), ([(0, 1)], [1, 0, 2, 1, 1]), ([(0, 1)], [0, 0, 2, 0, 1, 1]), ([(0, 1)], [0, 0, 2, 0, 1]), ([(0, 1)], [0, 0, 4, 0, 1])])))) (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 0, 2]), ([(0, 1)], [0, 0, 0, 0, 2]), ([(0, 1)], [0, 0, 1, 2])])))))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 60 (.go [167] (.go [14, 142357, 1457] (.go [186, 18976, 1897532, 1867532, 18975, 18675] (.done [1] [([(0, 1)], [1, 0, 0, 1]), ([(0, 1)], [1, 1, 0, 2, 1]), ([(0, 2)], [2, 1, 8, 3, 2]), ([(0, 2)], [2, 1, 4, 0, 2]), ([(0, 2)], [2, 1, 4]), ([(0, 2)], [0, 1, 4, 7]), ([(0, 2)], [0, 1, 8, 3])])))) (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [1, 0, 0, 1, 2]), ([(12, 1)], [1, 1, 0, 2]), ([(0, 1)], [1, 0, 3]), ([(12, 1)], [1, 0, 2]), ([(0, 1)], [0, 0, 1, 2, 2])]))))))))) (.go [17] (.go [19] (.split [1] 5 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 1]), ([(0, 1)], [0, 1, 2]), ([(0, 1)], []), ([(0, 1)], [2, 1]), ([(0, 1)], [2])])))) (.split [1] 8 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 1]), ([(0, 1)], [0, 1, 0, 2]), ([(0, 1)], []), ([(0, 1)], [0, 1, 2]), ([(0, 1)], [0, 0, 2])])))) (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 1, 0, 1]), ([(0, 1)], [0, 0, 0, 1]), ([(12, 1)], [0, 0, 0, 3]), ([(0, 1)], [0, 1]), ([(0, 1)], [0, 0, 0, 3])])))))))))))))
  | false, 3 => .go [15] (.split [0, 0, 0, 0, 0, 2, 0, 0, 0, -1] 18 (.go [17] (.go [19] (.split [0, 0, 0, 1] 15 (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 2]), ([(0, 1)], [1]), ([(0, 1)], [])]))))))) (.split [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] 91 (.split [0, 0, 0, 0, 0, 0, 0, 0, 1, 2] 47 (.split [0, 0, 0, 0, 0, 0, 0, 0, 1] 10 (.split [0, 0, 0, 2, 0, 0, 0, 1] 59 (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [1]), ([(2, 2)], [1, 0, 0, 0, 0, 2]), ([(0, 1)], [])]))))))) (.go [1457] (.go [12, 1235] (.go [10] (.go [11] (.go [16753, 16453, 16423, 1675423] (.go [18, 18975324, 189754, 1897] (.done [1] [([(8, 1)], [0, 0, 1, 0, 1]), ([(8, 1)], [1, 3, 0, 1]), ([(4, 2)], [2, 0, 0, 1]), ([(8, 1)], [0, 1, 0, 1]), ([(8, 1)], [0, 0, 3, 0, 1, 2])])))))))) (.split [0, 0, 0, 1] 24 (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 0, 2]), ([(0, 1)], [1, 2, 0, 1, 1]), ([(0, 1)], [])]))))))) (.go [1457] (.go [12, 1235] (.go [10] (.go [11] (.go [16420, 1675420, 1675320, 1645320] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [1, 0, 0, 1, 1, 3]), ([(0, 1)], [0, 0, 1, 0, 2]), ([(0, 1)], [0, 0, 0, 1, 2, 1]), ([(0, 1)], [0, 0, 0, 0, 0, 1])]))))))))) (.split [0, 2, 0, 3, 0, 0, 0, 0, 1, -5] 12 (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [1]), ([(0, 4)], [0, 0, 5, 1, 1]), ([(0, 1)], [])]))))))) (.split [0, 0, 0, 1] 24 (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 0, 2]), ([(0, 1)], [1]), ([(0, 1)], [])]))))))) (.go [1457] (.go [12, 1235] (.go [10] (.go [11] (.go [16420, 1675420, 1675320, 1645320] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [1, 0, 1, 1, 1]), ([(0, 2)], [0, 0, 5, 3, 1]), ([(0, 1)], [0, 0, 0, 0, 0, 1]), ([(0, 3)], [0, 0, 0, 0, 1, 1])])))))))))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 1] 10 (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 24 (.split [0, 0, 0, 1, 0, 0, 0, 1] 32 (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(3, 1)], [1, 0, 1, 0, 0, 1]), ([(2, 2)], [1, 0, 0, 0, 0, 2]), ([(0, 1)], [])]))))))) (.go [1457] (.go [12, 1235] (.go [10] (.go [11] (.go [16753, 16453, 16423, 1675423] (.go [18, 18975324, 189754, 1897] (.done [1] [([(8, 1)], [0, 0, 0, 1]), ([(8, 1)], [1, 1, 2, 1, 2]), ([(8, 1)], [0, 0, 0, 1, 0, 2]), ([(8, 1)], [0, 0, 1, 1, 1])])))))))) (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 2]), ([(0, 1)], []), ([(0, 1)], [1, 0, 2])])))))))) (.split [0, 0, 0, 0, 0, 1, 0, 0, 0, -1] (-16) (.split [0, 0, 0, 2, 0, 0, 0, 0, 0, -1] 30 (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 1, 1]), ([(0, 1)], []), ([(0, 1)], [1, 0, 2])]))))))) (.go [1457] (.go [12, 1235] (.go [10] (.go [11] (.go [16420, 1675420, 1675320, 1645320] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 1]), ([(0, 1)], [0, 0, 0, 2, 2, 1]), ([(0, 1)], [0, 0, 0, 0, 0, 1]), ([(0, 1)], [0, 0, 0, 2, 1]), ([(0, 2)], [0, 0, 0, 0, 0, 1])])))))))) (.split [0, 2, 0, 0, 0, 1, 0, 0, 0, -2, 0, -2] (-168) (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], []), ([(0, 1)], [0, 0, 0, 0, 0, 1]), ([(0, 1)], [2, 0, 2, 0, 2])]))))))) (.go [1457] (.go [12, 1235] (.go [10] (.go [11] (.go [16420, 1675420, 1675320, 1645320] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], []), ([(0, 1)], [1, 0, 1, 2]), ([(0, 1)], [2, 0, 3, 0, 1, 1]), ([(0, 1)], [0, 0, 0, 2]), ([(0, 3)], [1, 0, 3, 0, 0, 2]), ([(0, 2)], [0, 0, 2, 0, 0, 1])])))))))))))))) (.go [113] (.go [10] (.go [12] (.go [14, 1453] (.split [0, 0, 0, 0, 1] 11 (.go [16] (.split [0, 0, 0, 0, 0, 0, 0, 0, 1] 15 (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(10, 1)], [1, 1]), ([(7, 1)], []), ([(5, 1)], [0, 3]), ([(5, 1)], [1, 1]), ([(4, 1)], [1, 1, 1]), ([(10, 1)], [])])))) (.split [1] 4 (.split [0, 0, 1, 0, 0, -1] 0 (.split [0, 0, 0, 1] 12 (.go [17531024] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(2, 1)], [0, 2, 0, 0, 0, 3]), ([(3, 1)], [0, 0, 0, 0, 0, 3]), ([(1, 1)], [1, 1]), ([(1, 1)], [1, 1, 0, 0, 0, 1]), ([(2, 1)], [0, 0, 0, 0, 1, 1]), ([(1, 1)], [0, 1, 0, 0, 2, 1]), ([(2, 1)], [0, 2, 0, 0, 0, 1])])))) (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(10, 1)], [1, 1]), ([(7, 1)], []), ([(5, 1)], [0, 3]), ([(5, 1)], [1, 1]), ([(1, 1)], [1, 1, 0, 0, 0, 1]), ([(10, 1)], [0, 0, 0, 0, 0, 2])]))))) (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(10, 1)], [1, 1, 0, 0, 1]), ([(7, 1)], [1, 0, 0, 0, 1]), ([(5, 1)], [2, 1, 0, 0, 2]), ([(10, 1)], [1]), ([(5, 1)], [1, 1])]))))) (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(10, 1)], [1, 1, 0, 1]), ([(7, 1)], [0, 0, 0, 1]), ([(5, 1)], [0, 3, 0, 1]), ([(5, 1)], [1, 1, 0, 1]), ([(4, 1)], [1, 1, 0, 1]), ([(10, 1)], [0, 0, 2])]))))))) (.split [0, 0, 0, 0, 1, 0, 0, 0, 0, -1] (-10) (.split [0, 0, 0, 0, 1, -1] (-19) (.go [16] (.go [17531024] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(2, 1)], [0, 1, 2, 1]), ([(3, 1)], []), ([(1, 2)], [1, 0, 0, 2]), ([(2, 1)], []), ([(2, 1)], [0, 0, 0, 2]), ([(1, 1)], [0, 2, 1, 2]), ([(2, 1)], [0, 3, 0, 1])]))))) (.split [0, 0, 0, 1, -1] (-4) (.go [1753102] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(8, 1)], [0, 0, 2, 0, 2]), ([(8, 1)], [0, 2, 2, 1, 1]), ([(4, 1)], [0, 1, 1, 0, 3]), ([(8, 1)], [0, 1, 0, 1]), ([(4, 1)], [1, 1]), ([(0, 1)], [0, 1, 0, 0, 2]), ([(8, 1)], []), ([(4, 1)], [1, 2, 2, 0, 1]), ([(8, 1)], [0, 3, 0, 0, 1])]))))) (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(5, 1)], [0, 1]), ([(7, 1)], [0, 3, 1]), ([(11, 1)], [2, 3, 2]), ([(7, 1)], [0, 0, 1, 0, 1]), ([(4, 1)], [1, 0, 0, 0, 1]), ([(10, 1)], [0, 3, 0, 0, 2]), ([(10, 1)], [1, 0, 1]), ([(5, 1)], [1, 0, 1])]))))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(16, 1)], [0, 3]), ([(20, 1)], [0, 1, 1]), ([(16, 1)], [1, 0, 1]), ([(16, 1)], [0, 1, 2]), ([(20, 2)], [1])]))))))))))))
  | true, 2 => .go [10] (.go [11] (.go [13] (.go [15] (.split [1] 3 (.go [17] (.go [19] (.split [0, 0, 0, 0, 0, 1] 37 (.split [0, 0, 0, 1] 2 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 2]), ([(0, 1)], [0, 0, 2])])))) (.split [0, 0, 0, 1] 6 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 2]), ([(0, 1)], [0, 0, 0, 2]), ([(0, 1)], [2])])))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 1] 20 (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 2, 0, 1]), ([(0, 1)], [0, 0, 0, 0, 1]), ([(12, 1)], []), ([(0, 1)], [0, 2, 0, 2, 1])])))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 24 (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 2, 0, 1]), ([(12, 1)], [0, 0, 0, 1, 0, 1]), ([(12, 1)], []), ([(12, 1)], [0, 2, 0, 3, 0, 1])])))) (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 2, 0, 0, 0, 2]), ([(0, 1)], []), ([(0, 1)], [0, 2, 0, 2, 2]), ([(0, 1)], [0, 0, 0, 0, 0, 2])])))))))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 42 (.split [0, 0, 0, 1, 0, 2] 79 (.split [0, 1] 7 (.split [0, 0, 1] 14 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 1, 0, 1]), ([(0, 1)], [0, 4, 0, 2]), ([(0, 1)], [0, 0, 0, 1]), ([(0, 1)], [2])])))) (.go [167] (.go [14, 142357, 1457] (.go [186, 18976, 1897532, 1867532, 18975, 18675] (.done [1] [([(0, 1)], [0, 1]), ([(0, 1)], [0, 1, 1, 0, 0, 4]), ([(0, 1)], [0, 0, 0, 1, 0, 2])]))))) (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 0, 0, 1, 1]), ([(12, 1)], [0, 0, 0, 0, 1]), ([(0, 1)], [0, 0, 0, 0, 1]), ([(0, 1)], [0, 0, 0, 1, 1]), ([(0, 1)], [0, 0, 0, 1, 3])]))))) (.go [167] (.go [14, 142357, 1457] (.go [186, 18976, 1897532, 1867532, 18975, 18675] (.done [1] [([(0, 1)], []), ([(0, 1)], [0, 1]), ([(0, 2)], [0, 0, 2, 1]), ([(0, 2)], [0, 0, 0, 1])]))))) (.split [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1] 4 (.split [0, 0, 0, 0, 0, 0, 0, 0, 1] 20 (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 0, 0, 2]), ([(0, 1)], [0, 0, 0, 0, 1]), ([(12, 1)], [])])))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 21 (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 0, 0, 2]), ([(12, 1)], [0, 0, 0, 0, 0, 1])])))) (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 2, 0, 2, 0, 2]), ([(0, 1)], []), ([(0, 1)], [0, 0, 0, 0, 0, 2])])))))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 29 (.split [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1] (-19) (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 2, 0, 0, 0, 2]), ([(0, 1)], []), ([(0, 1)], [0, 0, 0, 2, 0, 2])])))) (.go [167] (.go [14, 142357, 1457] (.go [186, 18976, 1897532, 1867532, 18975, 18675] (.done [1] [([(0, 1)], [0, 0, 1]), ([(0, 1)], [0, 0, 0, 0, 0, 1]), ([(0, 1)], [0, 1, 1])]))))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 47 (.go [167] (.go [14, 142357, 1457] (.go [186, 18976, 1897532, 1867532, 18975, 18675] (.done [1] [([(0, 1)], [0, 1, 0, 0, 0, 1]), ([(0, 1)], [0, 1, 1]), ([(0, 1)], [0, 0, 1])])))) (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 2, 2]), ([(0, 1)], []), ([(0, 1)], [0, 0, 0, 0, 0, 2]), ([(0, 1)], [0, 0, 0, 0, 2])]))))))))))) (.go [17] (.go [19] (.split [1] 5 (.split [0, 0, 0, 0, 0, 1] 9 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 2]), ([(0, 1)], []), ([(0, 1)], [2])])))) (.split [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1] 22 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 2]), ([(0, 1)], []), ([(0, 1)], [0, 2, 0, 2]), ([(0, 1)], [2, 0, 0, 2]), ([(0, 1)], [2])])))) (.split [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1] 45 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 1]), ([(0, 1)], []), ([(0, 1)], [0, 2, 0, 0, 1]), ([(0, 1)], [2, 0, 0, 0, 1]), ([(0, 1)], [2])])))) (.go [167] (.go [14, 142357, 1457] (.go [186, 18976, 1897532, 1867532, 18975, 18675] (.done [1] [([(0, 1)], [1]), ([(0, 2)], [2, 0, 0, 0, 1]), ([(0, 1)], [1, 0, 0, 0, 1]), ([(0, 2)], [0, 2, 0, 0, 1])]))))))) (.split [1] 7 (.split [0, 0, 0, 0, 0, 1] 19 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 2]), ([(0, 1)], []), ([(0, 1)], [0, 2])])))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 58 (.split [0, 0, 0, 0, 0, 1] 39 (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 0, 2]), ([(0, 1)], []), ([(0, 1)], [0, 0, 2, 0, 0, 2]), ([(0, 1)], [0, 2, 0, 0, 0, 2]), ([(0, 1)], [0, 2])])))) (.go [167] (.go [14, 142357, 1457] (.go [186, 18976, 1897532, 1867532, 18975, 18675] (.done [1] [([(0, 1)], [0, 1]), ([(0, 1)], [0, 1, 0, 0, 0, 1]), ([(0, 1)], [0, 1, 0, 0, 1, 1]), ([(0, 1)], [0, 0, 1, 0, 1, 1]), ([(0, 1)], [0, 0, 1, 0, 0, 1])]))))) (.go [14201357] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 2]), ([(0, 1)], []), ([(0, 1)], [0, 2])])))))) (.split [0, 0, 0, 0, 0, 1, 0, 0, 1] 59 (.split [2, 2, -3, 1, 0, -2, 0, -2, 3, 1, 2] (-156) (.go [167] (.go [14, 142357, 1457] (.go [186, 18976, 1897532, 1867532, 18975, 18675] (.done [1] [([(0, 1)], [0, 0, 1, 1]), ([(0, 2)], [0, 0, 4, 0, 1]), ([(0, 2)], [0, 0, 0, 0, 1])])))) (.split [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1] 8 (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 0, 1, 0, 0, 2]), ([(12, 1)], [0, 0, 1]), ([(0, 1)], [0, 0, 1]), ([(0, 1)], [0, 0, 1, 0, 0, 2]), ([(0, 1)], [0, 0, 3, 1, 0, 1])])))) (.go [167] (.go [14, 142357, 1457] (.go [186, 18976, 1897532, 1867532, 18975, 18675] (.done [1] [([(0, 1)], [0, 0, 1, 1]), ([(0, 1)], [0, 0, 0, 0, 0, 1])])))))) (.split [0, 0, 0, 0, 0, 1] 34 (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 0, 1]), ([(0, 1)], [0, 0, 1]), ([(0, 1)], [0, 0, 1, 1, 3]), ([(0, 1)], [0, 0, 3, 0, 2])])))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 47 (.go [167] (.go [14, 142357, 1457] (.go [186, 18976, 1897532, 1867532, 18975, 18675] (.done [1] [([(0, 1)], [0, 0, 1]), ([(0, 1)], [0, 0, 1, 1]), ([(0, 1)], [0, 0, 1, 0, 1, 1])])))) (.go [142357, 1457] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(12, 1)], [0, 0, 1, 0, 0, 2]), ([(0, 1)], [0, 0, 1]), ([(0, 1)], [0, 0, 1, 0, 0, 2]), ([(12, 1)], [0, 0, 3]), ([(0, 1)], [0, 0, 3, 0, 0, 2])])))))))))))))))
  | true, 3 => .go [15] (.split [0, 1, 0, 0, 0, -1] (-34) (.go [113] (.go [10] (.go [12] (.go [14, 1453] (.split [0, 0, 0, 0, 1] 40 (.split [0, 0, 0, 0, 1] 3 (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(10, 1)], [2, 0, 1]), ([(5, 1)], []), ([(7, 1)], [1, 0, 2]), ([(4, 1)], [2, 0, 1])]))))) (.split [0, 0, 0, 0, 2, 0, 0, 0, -1] 38 (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(10, 1)], [2, 0, 0, 1]), ([(5, 1)], [0, 0, 1]), ([(7, 1)], [1, 0, 2]), ([(7, 1)], [1, 0, 0, 1]), ([(5, 1)], [2, 0, 0, 1]), ([(8, 1)], [3]), ([(10, 1)], [0, 0, 1]), ([(11, 2)], [4, 0, 0, 1])]))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [1]), ([(20, 1)], [0, 0, 0, 1]), ([(16, 1)], [0, 0, 0, 1]), ([(8, 1)], [3, 0, 0, 1]), ([(8, 1)], [0, 0, 0, 1]), ([(0, 1), (8, 1)], [1, 0, 0, 3])]))))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [1]), ([(20, 1)], [0, 2]), ([(16, 1)], [0, 3]), ([(8, 1)], [3, 2])])))))))))) (.split [0, 2, 0, 0, 0, 0, 0, 0, 1] 19 (.split [0, 2, 0, 1, 0, 0, 0, 0, -1, -3] (-43) (.go [17] (.go [19] (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [2, 1]), ([(0, 2)], [0, 1, 1]), ([(0, 1)], [])]))))))))) (.go [113] (.go [10] (.go [12] (.go [14, 1453] (.split [0, 0, 1, 0, 2] 27 (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(7, 1)], [0, 0, 0, 1]), ([(5, 2)], [0, 0, 0, 3]), ([(5, 2)], [0, 0, 0, 1]), ([(4, 2)], [0, 1, 2, 1]), ([(10, 1)], [0, 0, 0, 1]), ([(0, 1), (4, 1)], [0, 2, 1, 1])]))))) (.split [0, 0, 0, 0, 2, -1] (-19) (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(10, 1)], [0, 0, 0, 1, 2]), ([(7, 1)], [1, 0, 0, 1, 2]), ([(5, 1)], [0, 1, 1, 1, 2])]))))) (.split [0, 0, 0, 0, 1] 6 (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(5, 1)], [0, 0, 0, 1, 0, 5]), ([(7, 1)], [0, 0, 0, 1]), ([(7, 1)], [0, 1, 2, 1, 0, 2]), ([(5, 1)], [0, 1, 2, 1, 0, 3]), ([(5, 1)], [0, 0, 0, 0, 0, 1]), ([(5, 1)], [0, 0, 1]), ([(5, 1)], [0, 0, 1, 3, 0, 9])]))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], []), ([(16, 1)], [0, 0, 0, 1, 0, 1]), ([(20, 2)], [0, 0, 1, 2]), ([(16, 1)], []), ([(16, 1)], [0, 1, 1]), ([(20, 2)], [0, 2, 1, 2]), ([(20, 1)], [0, 0, 0, 0, 1]), ([(16, 1)], [0, 0, 1, 1]), ([(16, 1)], [0, 1, 1, 1])]))))))))))))) (.go [17] (.go [19] (.split [0, 0, 0, 1, 0, 0, 0, 0, -1] 7 (.split [0, 1] 4 (.split [0, 1, 0, 2, 0, 0, 0, 0, 1, -2] 39 (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [2, 0, 0, 1]), ([(0, 2)], [0, 0, 1, 0, 1]), ([(0, 1)], [])]))))))) (.split [0, 0, 0, 1] 24 (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 0, 2]), ([(0, 1)], [2, 0, 0, 2, 1]), ([(0, 1)], [0, 0, 0, 1, 2, 4])]))))))) (.go [1457] (.go [12, 1235] (.go [10] (.go [11] (.go [16420, 1675420, 1675320, 1645320] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], []), ([(0, 1)], [0, 0, 0, 0, 1]), ([(0, 1)], [2, 0, 0, 0, 0, 1])]))))))))) (.split [0, 0, 0, 0, 0, 2, 0, 0, -1] 78 (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 1]), ([(0, 1)], [2]), ([(0, 1)], [0, 0, 0, 0, 1]), ([(0, 1)], [0, 0, 2])]))))))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 44 (.go [167] (.go [14, 1457] (.go [123576, 12, 1235] (.go [10] (.go [11] (.go [186420, 18976420, 18975420, 18675420, 18975320, 18675320, 18645320, 1897645320] (.done [1] [([(8, 2)], [4, 0, 2, 0, 3]), ([(8, 2)], [4, 0, 0, 0, 1]), ([(8, 1)], [2, 0, 0, 0, 2, 1])]))))))) (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [2, 0, 0, 0, 0, 2]), ([(0, 1)], [4, 0, 2, 0, 2]), ([(0, 1)], [1, 0, 0, 0, 1])])))))))))) (.split [0, 0, 0, 0, 0, 0, 0, 0, 1, 2] 104 (.split [0, 1] 1 (.go [1457] (.go [12, 1235] (.go [10] (.go [11] (.go [16420, 1675420, 1675320, 1645320] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], []), ([(0, 1)], [2, 3, 1, 0, 6]), ([(0, 2)], [0, 1, 0, 1]), ([(0, 1)], [2, 3, 3, 1, 7]), ([(0, 1)], [2, 5, 3, 1, 9]), ([(0, 1)], [0, 2]), ([(0, 1)], [2, 1, 1]), ([(0, 2)], [0, 7, 2, 1, 10]), ([(0, 1)], [0, 1, 1]), ([(0, 2)], [0, 3, 2, 1])]))))))) (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 1]), ([(0, 1)], [2, 0, 2]), ([(0, 1)], [2]), ([(0, 1)], [])])))))))) (.go [11357] (.go [10] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 1, 1]), ([(0, 1)], [2, 0, 2]), ([(0, 1)], [])])))))))))))))
  | _, _ => .done [] []

/-- Four gaps, `s` in column `M - 4` or before it, the heavy link on the side of `t`, `ϑ ≤ 209/64`. -/
def fanAboveInteriorTreeSame : FanAboveFourTree := .go [13] (.split [0, 0, 0, 0, 0, 0, 0, 0, 1] 10 (.split [0, 0, 0, 1, 0, 0, 0, 0, -2] 7 (.go [15] (.split [0, 0, 0, 0, 0, 1] 29 (.go [17] (.go [19] (.go [101357] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 0, 0, 2]), ([(0, 8)], [1, 4, 0, 8]), ([(0, 1)], []), ([(0, 4)], [1, 2])])))))))) (.go [1013] (.go [12] (.go [14, 1453] (.split [0, 0, 0, 1] 21 (.split [0, 0, 0, 0, 1] 16 (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(10, 1)], [0, 0, 0, 0, 2, 2, 1]), ([(11, 1)], []), ([(7, 1)], [0, 0, 0, 0, 1, 2]), ([(5, 1)], [0, 0, 0, 0, 2, 0, 1]), ([(3, 1)], [0, 0, 0, 0, 1, 1, 2]), ([(10, 1)], [0, 0, 0, 0, 2]), ([(0, 1)], [0, 0, 0, 0, 2, 0, 1]), ([(0, 1)], [0, 0, 2, 0, 2, 0, 1])]))))) (.split [0, 0, 0, 0, 1] 19 (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(10, 1)], [0, 0, 0, 0, 2, 2, 0, 1]), ([(7, 1)], [0, 0, 0, 0, 1, 2, 2]), ([(7, 1)], [0, 0, 0, 0, 1, 2, 0, 2]), ([(5, 1)], [0, 0, 0, 0, 2, 0, 0, 1]), ([(10, 1)], [0, 0, 0, 0, 2, 0, 3]), ([(10, 1)], [0, 0, 0, 0, 0, 0, 1]), ([(0, 1)], [0, 0, 2, 0, 2, 0, 0, 1])]))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [0, 0, 0, 0, 0, 0, 0, 2]), ([(16, 1)], [0, 0, 0, 0, 0, 2, 0, 3]), ([(16, 1)], [0, 0, 0, 0, 2, 0, 0, 1]), ([(8, 1)], [0, 0, 0, 0, 0, 0, 0, 2]), ([(8, 1)], [0, 0, 0, 0, 1, 1]), ([(20, 1)], [0, 0, 0, 0, 1, 0, 0, 4]), ([(0, 1)], [0, 0, 2, 0, 0, 2, 0, 3]), ([(0, 1)], [0, 0, 0, 0, 2, 0, 0, 1])]))))))) (.split [0, 0, 0, 0, 1] 26 (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(11, 1)], []), ([(10, 1)], [0, 0, 0, 0, 2, 2, 1]), ([(7, 1)], [0, 0, 0, 0, 1, 0, 2]), ([(5, 1)], [0, 0, 0, 0, 2, 0, 1]), ([(10, 1)], [0, 0, 0, 0, 2]), ([(3, 1)], [0, 0, 1, 0, 1]), ([(8, 1)], [0, 0, 1, 0, 3, 1])]))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [0, 0, 0, 0, 0, 0, 2]), ([(16, 1)], [0, 0, 0, 1, 0, 0, 3]), ([(8, 1)], [0, 0, 0, 0, 0, 1, 2]), ([(8, 1)], [0, 0, 0, 0, 1]), ([(16, 1)], [0, 0, 0, 0, 2, 0, 1]), ([(0, 1)], [0, 0, 2, 0, 0, 0, 3]), ([(8, 1)], [0, 0, 0, 0, 3, 1, 2])])))))))))))) (.go [101] (.go [12] (.go [14] (.split [0, 0, 0, 0, 1] 17 (.go [16] (.go [15324, 154] (.go [17, 176423, 1764] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(15, 1)], [0, 0, 0, 2]), ([(2, 1)], [0, 0, 0, 1, 2]), ([(13, 1)], [0, 0, 0, 2, 1]), ([(14, 1)], [0, 0, 0, 2]), ([(12, 1)], [0, 0, 0, 3, 1])])))))) (.go [1532, 15] (.go [17] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(8, 1)], [0, 0, 0, 1]), ([(16, 1)], [0, 0, 0, 2, 1]), ([(0, 1)], [0, 0, 0, 0, 3]), ([(12, 1)], [0, 0, 0, 3, 1])]))))))))))) (.go [15] (.split [0, 0, 0, 0, 0, 1, 0, 0, -2] 22 (.split [0, 0, 0, 0, 0, 1, 0, 0, 1] 50 (.go [17] (.go [19] (.go [101357] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [0, 0, 4, 0, 2]), ([(0, 4)], [1, 2, 8]), ([(0, 1)], [0, 0, 2, 0, 2]), ([(0, 1)], []), ([(0, 4)], [1, 2])])))))))) (.split [0, 0, 0, 0, 0, 2, 0, 0, -1] 57 (.go [17] (.go [19] (.go [101357] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 3)], [0, 1, 0, 0, 4, 2]), ([(0, 1)], [0, 0, 0, 0, 0, 1]), ([(0, 1)], []), ([(0, 4)], [1, 2])])))))))) (.go [1013] (.go [12] (.go [14, 1453] (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(7, 2)], [0, 0, 0, 0, 1, 1]), ([(5, 1)], [0, 0, 0, 0, 2]), ([(10, 3)], [0, 0, 0, 0, 2, 2]), ([(5, 3)], [0, 0, 0, 0, 2, 2]), ([(11, 1)], [0, 0, 0, 0, 1, 1]), ([(8, 3)], [0, 0, 0, 0, 1, 4])])))))))))) (.go [1013] (.go [12] (.go [14, 1453] (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(11, 1)], [0, 0, 4, 2]), ([(10, 1)], [0, 0, 4, 2]), ([(9, 1)], [0, 0, 6, 3]), ([(8, 1)], [0, 0, 5, 3])])))))))))))

/-- Four gaps, `s` in column `M - 4` or before it, the heavy link on the other side, `ϑ ≤ 53/16`. -/
def fanAboveInteriorTreeOther : FanAboveFourTree := .go [13] (.split [0, 0, 0, 1] 21 (.go [15] (.split [0, 0, 0, 0, 0, 1] 20 (.go [17] (.go [19] (.go [101357] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [2]), ([(0, 1)], [0, 2]), ([(0, 1)], [])])))))))) (.split [0, 2, 0, 0, 0, 1] 39 (.go [17] (.go [19] (.go [101357] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [2]), ([(0, 1)], [0, 0, 2]), ([(0, 1)], [])])))))))) (.split [0, 0, 0, 0, 0, 1] 34 (.go [17] (.go [19] (.go [101357] (.go [12] (.go [14, 1453] (.go [16, 167532, 1675] (.go [18, 18975324, 189754, 1897] (.done [1] [([(0, 1)], [2]), ([(0, 1)], [0, 0, 0, 2]), ([(0, 1)], [])])))))))) (.go [1013] (.go [12] (.go [14, 1453] (.split [0, 0, 0, 0, 1] 31 (.go [16] (.go [175324, 1754, 17] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(0, 1)], [2]), ([(7, 1)], [0, 0, 0, 1, 2]), ([(5, 1)], [0, 0, 0, 2, 1]), ([(3, 1)], [1, 0, 0, 1, 2]), ([(10, 1)], [0, 0, 0, 2]), ([(7, 1)], [0, 0, 0, 1]), ([(0, 1)], [0, 0, 0, 2, 1]), ([(11, 1)], [0, 0, 0, 2, 1]), ([(8, 1)], [0, 0, 1, 2])]))))) (.go [17532, 175] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [2, 0, 0, 1]), ([(20, 1)], [0, 0, 0, 0, 2]), ([(16, 1)], [2, 0, 0, 0, 3]), ([(16, 1)], [0, 0, 0, 2, 1]), ([(8, 1)], [1, 0, 0, 1]), ([(0, 1)], [2, 0, 0, 0, 3])]))))))))))))) (.go [101] (.go [12] (.go [14] (.split [0, 0, 0, 0, 1] 43 (.split [0, 0, 0, 0, 1, 0, 0, 0, 1] 45 (.split [0, 0, 1] 14 (.split [1, 0, 0, 0, 2] 51 (.split [0, 0, 1, 1, 1, 0, 0, 0, 1] 67 (.go [16] (.go [15324, 154] (.go [17, 176423, 1764] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(14, 1)], [0, 0, 0, 0, 1]), ([(2, 1)], [1, 0, 0, 0, 1]), ([(13, 1)], [3, 0, 0, 0, 0, 1]), ([(3, 1)], [1, 0, 0, 0, 1]), ([(2, 1)], [1, 0, 0, 2]), ([(0, 1)], [3, 0, 0, 0, 0, 1])])))))) (.go [1532, 15] (.go [17] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [0, 0, 0, 0, 0, 1]), ([(20, 1)], [2, 0, 0, 1, 0, 2]), ([(8, 1)], [0, 0, 1, 0, 0, 1]), ([(16, 1)], [0, 0, 0, 0, 0, 3]), ([(16, 1)], [3, 0, 0, 0, 0, 1])]))))))) (.go [1532, 15] (.go [17] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], []), ([(20, 1)], [2, 0, 0, 1, 1]), ([(0, 1)], [0, 0, 1]), ([(0, 1)], [2, 0, 0, 1]), ([(0, 1)], [0, 0, 0, 0, 1]), ([(16, 1)], [2, 0, 0, 0, 1])]))))))) (.split [0, 1] 10 (.split [0, 0, 0, 0, 1] 19 (.go [16] (.go [15324, 154] (.go [17, 176423, 1764] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(14, 1)], [0, 0, 0, 1, 0, 2]), ([(2, 1)], [1, 0, 0, 2, 2, 2]), ([(15, 1)], [2, 0, 0, 3, 0, 2]), ([(13, 1)], [2, 0, 0, 0, 0, 1]), ([(13, 1)], [4, 0, 0, 1, 0, 1]), ([(14, 1)], [2])])))))) (.go [1532, 15] (.go [17] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [0, 0, 0, 1]), ([(20, 1)], [2, 0, 0, 0, 2, 2]), ([(16, 1)], [2, 0, 0, 0, 2, 1]), ([(0, 1)], [0, 0, 1, 1, 2]), ([(12, 1)], [3, 0, 0, 0, 0, 1]), ([(0, 1)], [0, 0, 0, 1, 2, 3])]))))))) (.split [0, 0, 1] 19 (.go [16] (.go [15324, 154] (.go [17, 176423, 1764] (.go [19] (.go [18642357, 186457, 1867, 18] (.done [1] [([(14, 1)], [0, 0, 2, 1]), ([(14, 1)], [2, 0, 0, 0, 0, 1]), ([(15, 1)], [0, 0, 2, 1]), ([(2, 1)], [1, 0, 2, 2]), ([(14, 1)], [4, 0, 2, 1]), ([(13, 1)], [2, 0, 1, 0, 0, 1]), ([(3, 1)], [1, 0, 2, 2]), ([(0, 1)], [0, 0, 0, 1]), ([(13, 1)], [0, 0, 1, 1]), ([(0, 1)], [2, 0, 1, 0, 0, 1]), ([(12, 1)], [3, 0, 1, 0, 2])])))))) (.go [1532, 15] (.go [17] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [0, 0, 0, 0, 0, 1]), ([(20, 1)], [2]), ([(8, 1)], [3]), ([(12, 1)], [3]), ([(0, 1)], [0, 0, 0, 0, 0, 1]), ([(16, 1)], [2, 0, 0, 0, 0, 3])]))))))))) (.go [1532, 15] (.go [17] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], []), ([(20, 1)], [2, 0, 2]), ([(0, 1)], [0, 1]), ([(16, 1)], [2, 0, 1]), ([(0, 1)], [0, 0, 3]), ([(12, 1)], [3, 0, 1])]))))))) (.go [1532, 15] (.go [17] (.go [19] (.go [1642357, 16457, 167] (.go [18, 18975324, 189754, 1897] (.done [1] [([(20, 1)], [2, 2]), ([(0, 1)], []), ([(0, 1)], [0, 3])])))))))))))

-- one theorem after the other, so that their runs do not need memory at the same time
set_option Elab.async false

/-! Each of these theorems is `32` runs of the test in the kernel, one for each branch of the tree, so that no run needs much memory. -/

set_option maxHeartbeats 4000000 in
theorem fanAboveInterior_good_third_one : fanAboveInteriorGood fanAboveInteriorData (fanAboveBothOut 4 false 2) (fanAboveInteriorBox 14 27 53 106 212 false) [] (fanAboveInteriorTreeThird false 2) = true :=
  fanAboveInterior_branches fun a b c d f => by cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem fanAboveInterior_good_third_two : fanAboveInteriorGood fanAboveInteriorData (fanAboveBothOut 4 false 3) (fanAboveInteriorBox 14 27 53 106 212 false) [] (fanAboveInteriorTreeThird false 3) = true :=
  fanAboveInterior_branches fun a b c d f => by cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem fanAboveInterior_good_third_three : fanAboveInteriorGood fanAboveInteriorData (fanAboveBothOut 4 false 2) (fanAboveInteriorBox 14 27 53 106 212 true) [] (fanAboveInteriorTreeThird true 2) = true :=
  fanAboveInterior_branches fun a b c d f => by cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem fanAboveInterior_good_third_four : fanAboveInteriorGood fanAboveInteriorData (fanAboveBothOut 4 false 3) (fanAboveInteriorBox 14 27 53 106 212 true) [] (fanAboveInteriorTreeThird true 3) = true :=
  fanAboveInterior_branches fun a b c d f => by cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> decide +kernel

theorem fanAboveInterior_good_third (g : Bool) {v : ℕ} (hv : v = 2 ∨ v = 3) : fanAboveInteriorGood fanAboveInteriorData (fanAboveBothOut 4 false v) (fanAboveInteriorBox 14 27 53 106 212 g) [] (fanAboveInteriorTreeThird g v) = true := by
  rcases hv with rfl | rfl <;> cases g
  exacts [fanAboveInterior_good_third_one, fanAboveInterior_good_third_three, fanAboveInterior_good_third_two, fanAboveInterior_good_third_four]

set_option maxHeartbeats 4000000 in
theorem fanAboveInterior_good_same : fanAboveInteriorGood fanAboveInteriorData (fanAboveBothLow 4) (fanAboveInteriorBox 14 27 53 105 209 false) fanAboveInteriorLess fanAboveInteriorTreeSame = true :=
  fanAboveInterior_branches fun a b c d f => by cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem fanAboveInterior_good_other : fanAboveInteriorGood fanAboveInteriorData (fanAboveBothLow 4) (fanAboveInteriorBox 14 27 53 106 212 true) [] fanAboveInteriorTreeOther = true :=
  fanAboveInterior_branches fun a b c d f => by cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> decide +kernel

end Trees

/-! ## The constraints hold -/

section Caps

variable {V : Type} {K h : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {e : Bool} {θ₀ θ₁ : ℝ}

/-- All links are at most `θ₀` times the largest lower end that is allowed. -/
structure FanAboveInteriorBound (θ₀ : ℝ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (K : ℕ) : Prop where
  side : ∀ a, ∀ j < K, rungsSide c w a j ≤ θ₀ * 2 ^ j
  rung : ∀ j ≤ K, rungsRung c w j ≤ θ₀ * 2 ^ j

theorem FanAboveInteriorBound.mono (H : FanAboveInteriorBound θ₀ c w K) (h : θ₀ ≤ θ₁) : FanAboveInteriorBound θ₁ c w K :=
  ⟨fun a j hj => (H.side a j hj).trans (mul_le_mul_of_nonneg_right h (by positivity)), fun j hj => (H.rung j hj).trans (mul_le_mul_of_nonneg_right h (by positivity))⟩

theorem fanAboveInterior_ev {x : ℕ → ℝ} {l : ℕ} (hl : l < 12) (q p : ℕ) : fanAboveFourEv 4 x (fanAboveInteriorCap l q p) = p * x 13 - q * x l := by
  unfold fanAboveFourEv fanAboveInteriorCap
  interval_cases l <;> simp [Finset.sum_range_succ, List.replicate] <;> ring

/-- The bound `θ₀` in units of `2 ^ h / 4`. -/
theorem fanAboveInterior_link (H : FanAboveInteriorBound θ₀ c w K) (hK : h + 4 ≤ K) {l : ℕ} (hl : l < 12) : fanAboveFourLinks c e h 4 w l ≤ 4 * θ₀ * 2 ^ (if l < 8 then l / 2 else l - 7) * (2 ^ h / 4) := by
  unfold fanAboveFourLinks
  by_cases c1 : l < 8
  · rw [ite_eq_left (by omega), ite_eq_left c1]
    have := H.side (fanAboveFourSide e l) (h + l / 2) (by omega)
    rw [pow_add] at this
    linarith
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right c1, show l - 2 * 4 + 1 = l - 7 by omega]
    have := H.rung (h + (l - 7)) (by omega)
    rw [pow_add] at this
    linarith

theorem fanAboveInterior_unit : fanAboveFourLinks c e h 4 w 13 = 2 ^ h / 4 := by
  unfold fanAboveFourLinks; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The sharper bounds hold.** -/
theorem fanAboveInterior_box {σ : Bool} {U a b c' d r : ℕ} (W : FanAboveBetweenWeights fanAboveInteriorData c w σ (h + 4) U K) (H : FanAboveInteriorBound θ₀ c w K) (hK : h + 4 ≤ K) (ha : 4 * θ₀ ≤ a) (hb : 8 * θ₀ ≤ b) (hc : 16 * θ₀ ≤ c') (hd : 32 * θ₀ ≤ d) (hr : 64 * θ₀ ≤ r) :
    FanAboveFourIn 4 false (fanAboveInteriorBox a b c' d r (σ == !e)) (fanAboveFourLinks c e h 4 w) := by
  intro l hl
  have hl' : l < 12 := by simpa using hl
  have old := (fanAboveBetween_box (e := e) (N := 4) le_rfl (whole := false) (by simp) W hK l hl).1
  have low : ∀ g, ((fanAboveInteriorBox a b c' d r g).getD l (0, 0)).1 = ((fanAboveBetweenBox fanAboveInteriorData.u 4 g).getD l (0, 0)).1 := fun g => by
    interval_cases l <;> cases g <;> rfl
  have top : ∀ g, 4 * θ₀ * 2 ^ (if l < 8 then l / 2 else l - 7) ≤ (((fanAboveInteriorBox a b c' d r g).getD l (0, 0)).2 : ℝ) := fun g => by
    interval_cases l <;> cases g <;> simp [fanAboveInteriorBox] <;> linarith
  refine ⟨by rw [low]; exact old, (fanAboveInterior_link H hK hl').trans ?_⟩
  rw [show 3 * 4 + 1 = 13 from rfl, fanAboveInterior_unit]
  exact mul_le_mul_of_nonneg_right (top _) (by positivity)

/-- **The forms are not negative.** -/
theorem fanAboveInterior_less (H : FanAboveInteriorBound (209 / 64) c w K) (hK : h + 4 ≤ K) : ∀ f ∈ fanAboveInteriorLess, 0 ≤ fanAboveFourEv 4 (fanAboveFourLinks c e h 4 w) f := by
  intro f hf
  rw [fanAboveInterior_less_eq, List.mem_cons, List.mem_singleton] at hf
  have p : (0 : ℝ) < 2 ^ h := by positivity
  rcases hf with rfl | rfl <;> rw [fanAboveInterior_ev (by norm_num), fanAboveInterior_unit]
  · have := fanAboveInterior_link (e := e) H hK (l := 3) (by norm_num)
    norm_num at this ⊢; linarith
  · have := fanAboveInterior_link (e := e) H hK (l := 6) (by norm_num)
    norm_num at this ⊢; linarith

end Caps

/-! ## From a tree to a plan -/

section Run

variable {Δ : FanAboveBetweenData} {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K U L N h x y v : ℕ} {c : Bool → ℕ → V} {σ e b b' : Bool} {J : FanAboveBothJob} {Ok : (Sym2 V → ℝ) → Prop} {T E₁ : (Sym2 V → ℝ) → ℝ} {E₂ : ℕ → (Sym2 V → ℝ) → ℝ} {D₁ : Bool → ℕ → Prop} {D₂ : ℕ → Bool → ℕ → Prop} {A : FanAboveFourTree} {bx₀ : List (ℕ × ℕ)} {Cs : List (List ℤ)}

/-- **`fanAboveBetween_run` with constraints that hold at the start.** -/
theorem fanAboveInterior_run (DO : FanAboveBetweenOk Δ) (H : RungsLadder G B K c) (hK : h + J.N + L = K) (W : ∀ w, Ok w → FanAboveBetweenWeights Δ c w σ (h + J.N) U K) (hs : J.start < 2 * J.N + 2) (hx : x ≤ K) (hy : y ≤ K) (hUK : U ≤ K) (hx' : x ≤ U) (hy' : y ≤ U) (S : FanAboveBothPlace J h e b x b' y)
    (box : ∀ w, Ok w → FanAboveFourIn J.N J.whole bx₀ (fanAboveFourLinks c e h J.N w)) (caps : ∀ w, Ok w → ∀ f ∈ Cs, 0 ≤ fanAboveFourEv J.N (fanAboveFourLinks c e h J.N w) f) (ok : fanAboveInteriorGood Δ J bx₀ Cs A = true) {p q : V} (l₁ : FanAboveThreeLeg G B c p (fanAboveFourNode c e h J.start) E₁ D₁) (l₂ : ∀ r, J.goal r = true → FanAboveThreeLeg G B c (fanAboveFourNode c e h r) q (E₂ r) (D₂ r))
    (before : J.whole = false → ∀ r k, J.goal r = true → k = 1 ∨ (k = 2 ∧ J.low = false) → ∃ o α, FanAboveBothBefore J h e b x b' y r k o α ∧ ∀ w, E₁ w + E₂ r w + k * fanAboveThreeAround c w h = fanAboveBothFront c w o α h)
    (zero : J.whole = true → ∀ r, J.goal r = true → ∀ w, E₁ w + E₂ r w = 0) (hT : FanAboveThreeGoal G B Ok (c b x) (c b' y) T) :
    FanAboveEndPlan G B Ok p q (fun v => ∃ a, ∃ j ≤ h + J.N, c a j = v) (fun w => T w - fanAboveBothBeyond c w b x b' y (h + J.N) L) := by
  obtain ⟨B', H', sub⟩ := fanAboveRungs_cut H (show h + J.N ≤ K by omega)
  have l₁ : FanAboveThreeLeg G B c p (fanAboveFourNode c e h J.start) E₁ (fun a j => a = fanAboveFourSide e J.start ∧ j = h + J.start / 2) := by
    obtain ⟨L, a1, a2, -⟩ := l₁
    refine ⟨L, a1, a2, ?_⟩
    rintro a j ⟨rfl, rfl⟩
    exact List.mem_of_getLast? a1.last
  have goal : ∀ {r bx fs}, fanAboveBetweenTest Δ J r bx fs = true → J.goal r = true := fun h => by
    unfold fanAboveBetweenTest at h
    rw [Bool.and_eq_true] at h
    exact h.1
  have go : FanAboveThreeGo G B (h + J.N) c (fun w => T w - fanAboveBothBeyond c w b x b' y (h + J.N) L) q Ok (fun _ _ => False) (fun _ => 0) p := by
    refine fanAboveThree_go l₁ fun Kn s => ?_
    refine fanAboveBoth_tree (E := E₁) (E' := E₂) (D' := D₂) H' sub S.zero (fun r bx fs h => l₂ r (goal h)) (fun w hw r bx fs o i C hC => ?_) A J.start [J.start] false _ [[]] Cs Kn _ _ ok hs s (fun r hr => ?_) (fun _ h => by simp at h) (fun w hw => box w (s w hw)) (by simp) (fun w _ f hf => ?_) (fun w hw f hf => caps w (s w hw) f hf)
    · suffices h : C + (E₁ w + E₂ r w) + fanAboveBothBeyond c w b x b' y (h + J.N) L ≤ T w by linarith
      refine hT w hw _ fun Q hQ => ?_
      have g := goal o
      unfold fanAboveBetweenTest at o
      rw [Bool.and_eq_true] at o
      cases hw' : J.whole
      · have o2 := o.2
        rw [hw', ite_eq_right (by simp), Bool.or_eq_true, Bool.and_eq_true] at o2
        obtain ⟨k, k1, k2⟩ : ∃ k, (k = 1 ∨ (k = 2 ∧ J.low = false)) ∧ fanAboveBetweenLeaf Δ J r k bx fs = true := by
          rcases o2 with o2 | ⟨o2, o3⟩
          · exact ⟨1, Or.inl rfl, o2⟩
          · exact ⟨2, Or.inr ⟨rfl, by simpa using o2⟩, o3⟩
        obtain ⟨o, α, F, f1⟩ := before hw' r k g k1
        have key := fanAboveBetween_price DO H hK (W w hw) hx hy hUK hx' hy' S k2 (fun _ => F) i hC hQ
        rw [hw', ite_eq_right (by simp), ← f1 w] at key
        linarith
      · have o2 := o.2
        rw [hw', ite_eq_left rfl] at o2
        have key := fanAboveBetween_price (o := 0) (α := fun _ _ => 0) DO H hK (W w hw) hx hy hUK hx' hy' S o2 (fun h => by simp [hw'] at h) i hC hQ
        rw [hw', ite_eq_left rfl] at key
        rw [zero hw' r g]
        exact key
    · obtain rfl := List.mem_singleton.1 hr
      exact Or.inr ⟨rfl, rfl⟩
    · rw [List.mem_singleton.1 hf, fanAboveFour_ev_nil]; linarith
  exact (go fun _ _ h => h.elim).mono (fun _ => id) (fun v ⟨a, j, hj, e⟩ => ⟨a, j, hj, e, id⟩) fun w _ => by simp

/-- **`s` is node `v` of the window.** -/
theorem fanAboveInterior_run_out (DO : FanAboveBetweenOk Δ) {whole : Bool} (hv : v < 2 * N) (hN : N ≤ 4) (h0 : whole = true → h = 0) (H : RungsLadder G B K c) (hK : h + N + L = K) (W : ∀ w, Ok w → FanAboveBetweenWeights Δ c w σ (h + N) U K) (hUK : U ≤ K) (hy : h + N ≤ y) (hy' : y ≤ K) (hU : y ≤ U)
    (box : ∀ w, Ok w → FanAboveFourIn N whole bx₀ (fanAboveFourLinks c e h N w)) (caps : ∀ w, Ok w → ∀ f ∈ Cs, 0 ≤ fanAboveFourEv N (fanAboveFourLinks c e h N w) f)
    (ok : fanAboveInteriorGood Δ (fanAboveBothOut N whole v) bx₀ Cs A = true) (hT : FanAboveThreeGoal G B Ok (c (fanAboveFourSide e v) (h + v / 2)) (c e y) T) : FanAboveEndPlan G B Ok (c (fanAboveFourSide e v) (h + v / 2)) (c e y) (· ∈ B) T := by
  have x1 : h + v / 2 < h + N := by omega
  have S : FanAboveBothPlace (fanAboveBothOut N whole v) h e (fanAboveFourSide e v) (h + v / 2) e y := fanAboveBoth_place (v := v) (by omega) (Or.inl hv) (by omega) x1 hy rfl ⟨rfl, rfl⟩ h0 fun r _ _ => fanAboveFour_same e h r v
  refine fanAboveBoth_wrap_out H hK x1 hy hy' (fanAboveInterior_run DO (J := fanAboveBothOut N whole v) (E₂ := fun _ _ => 0) (D₂ := fun _ _ _ => False) H hK W (show v < 2 * N + 2 by omega) (by omega) hy' hUK (by omega) hU S box caps ok (fanAboveThree_here H _ (by omega)) (fun r hr => ?_) (fun _ r k _ hk => ⟨k, _, fanAboveBoth_before (hk.imp id And.left) rfl (fun a j hj => ?_) ?_, fun w => ?_⟩) (fun _ _ _ _ => by simp) hT)
  · obtain rfl : r = 2 * N := Nat.eq_of_beq_eq_true hr
    rw [fanAboveBoth_node]
    obtain ⟨L, a1, a2, -⟩ := fanAboveThree_here H e (show h + N ≤ K by omega)
    exact ⟨L, a1, a2, fun _ _ h => h.elim⟩
  · unfold fanAboveRungsEnds
    rw [ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega)]
  · have := fanAboveFour_same e h 0 v
    rw [show fanAboveFourSide e 0 = e from rfl, show h + 0 / 2 = h by omega] at this
    unfold fanAboveRungsEnds fanAboveFourEnds fanAboveBothOut
    simp only [this]
    rw [ite_eq_right (show ¬ (e, h) = (e, y) by simp only [Prod.mk.injEq]; omega), ite_eq_right (show ¬ 0 = 2 * N by omega)]
  · rw [fanAboveBoth_front_const]; ring

/-- **`s` before the window.** -/
theorem fanAboveInterior_run_low (DO : FanAboveBetweenOk Δ) (h1 : 0 < N) (hN : N ≤ 4) (H : RungsLadder G B K c) (hK : h + N + L = K) (W : ∀ w, Ok w → FanAboveBetweenWeights Δ c w σ (h + N) U K) (hUK : U ≤ K) (hx : x ≤ h) (hy : h + N ≤ y) (hy' : y ≤ K) (hU : y ≤ U)
    (box : ∀ w, Ok w → FanAboveFourIn N false bx₀ (fanAboveFourLinks c e h N w)) (caps : ∀ w, Ok w → ∀ f ∈ Cs, 0 ≤ fanAboveFourEv N (fanAboveFourLinks c e h N w) f)
    (ok : fanAboveInteriorGood Δ (fanAboveBothLow N) bx₀ Cs A = true) (hT : FanAboveThreeGoal G B Ok (c b x) (c e y) T) : FanAboveEndPlan G B Ok (c b x) (c e y) (· ∈ B) T := by
  have S : FanAboveBothPlace (fanAboveBothLow N) h e b x e y := fanAboveBoth_place (v := 99) h1 (Or.inr rfl) hN (by omega) hy rfl ⟨rfl, rfl⟩ (fun h => by simp [fanAboveBothLow] at h) fun r hr h' => by
    have : 2 ≤ r := h'.resolve_left (by simp [fanAboveBothLow])
    simp only [Prod.mk.injEq]; omega
  refine fanAboveBoth_wrap_out H hK (by omega) hy hy' (fanAboveInterior_run DO (J := fanAboveBothLow N) (E₂ := fun _ _ => 0) (D₂ := fun _ _ _ => False) H hK W (show 1 < 2 * N + 2 by omega) (by omega) hy' hUK (by omega) hU S box caps ok (fanAboveBoth_climb H h1 (by omega) hx b 1 le_rfl) (fun r hr => ?_) (fun _ r k _ hk => ⟨_, _, fanAboveBoth_before_low (d := !fanAboveFourSide e 1) h1 rfl hx hy ?_, fun w => ?_⟩) (fun h => by simp [fanAboveBothLow] at h) hT)
  · obtain rfl : r = 2 * N := Nat.eq_of_beq_eq_true hr
    rw [fanAboveBoth_node]
    obtain ⟨L, a1, a2, -⟩ := fanAboveThree_here H e (show h + N ≤ K by omega)
    exact ⟨L, a1, a2, fun _ _ h => h.elim⟩
  · simp [fanAboveBothLow, fanAboveLastPass, fanAboveFourSide, show ¬ h < x by omega, show 0 < N by omega]
  · obtain rfl : k = 1 := hk.resolve_right fun h => by simp [fanAboveBothLow] at h
    push_cast; ring

end Run

/-! ## The plan -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K U M x y : ℕ} {c : Bool → ℕ → V} {σ e b : Bool} {Ok : (Sym2 V → ℝ) → Prop} {T : (Sym2 V → ℝ) → ℝ}

/-- **`s` in column `M - 3` or before it**, `M ≥ 4`, `ϑ ≤ 53/16`; but `ϑ ≤ 209/64` if `s` lies before column `M - 3` and the heavy link is on the side of `t`. -/
theorem fanAboveInterior_plan (H : RungsLadder G B K c) (W : ∀ w, Ok w → FanAboveBetweenWeights fanAboveInteriorData c w σ M U K) (R : ∀ w, Ok w → FanAboveInteriorBound (53 / 16) c w K) (R' : x + 4 ≤ M → σ = e → ∀ w, Ok w → FanAboveInteriorBound (209 / 64) c w K)
    (hM : x + 3 ≤ M) (h4 : 4 ≤ M) (hy : M ≤ y) (hy' : y ≤ K) (hU : y ≤ U) (hUK : U ≤ K) (hT : FanAboveThreeGoal G B Ok (c b x) (c e y) T) : FanAboveEndPlan G B Ok (c b x) (c e y) (· ∈ B) T := by
  obtain ⟨h, rfl⟩ : ∃ h, M = h + 4 := ⟨M - 4, by omega⟩
  have box : ∀ w, Ok w → FanAboveFourIn 4 false (fanAboveInteriorBox 14 27 53 106 212 (σ == !e)) (fanAboveFourLinks c e h 4 w) := fun w hw =>
    fanAboveInterior_box (W w hw) (R w hw) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases x1 : h + 1 ≤ x
  · obtain ⟨v, v1, v2, v3, rfl, rfl⟩ := fanAboveBoth_number e b (show h ≤ x by omega) (show x < h + 4 by omega)
    have good := fanAboveInterior_good_third (σ == !e) (show v = 2 ∨ v = 3 by omega)
    exact fanAboveInterior_run_out fanAboveInterior_ok (L := K - (h + 4)) v1 (by norm_num) (fun h => by simp at h) H (by omega) W hUK hy hy' hU box (fun _ _ _ h => by simp at h) good hT
  · by_cases s1 : σ = e
    · have g : (σ == !e) = false := by subst s1; cases σ <;> rfl
      have box : ∀ w, Ok w → FanAboveFourIn 4 false (fanAboveInteriorBox 14 27 53 105 209 false) (fanAboveFourLinks c e h 4 w) := fun w hw => by
        have := fanAboveInterior_box (e := e) (a := 14) (b := 27) (c' := 53) (d := 105) (r := 209) (W w hw) (R' (by omega) s1 w hw) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rwa [g] at this
      exact fanAboveInterior_run_low fanAboveInterior_ok (N := 4) (L := K - (h + 4)) (by norm_num) (by norm_num) H (by omega) W hUK (by omega) hy hy' hU box (fun w hw => fanAboveInterior_less (R' (by omega) s1 w hw) (by omega)) fanAboveInterior_good_same hT
    · have g : (σ == !e) = true := by cases σ <;> cases e <;> simp_all
      rw [g] at box
      exact fanAboveInterior_run_low fanAboveInterior_ok (N := 4) (L := K - (h + 4)) (by norm_num) (by norm_num) H (by omega) W hUK (by omega) hy hy' hU box (fun _ _ _ h => by simp at h) fanAboveInterior_good_other hT

end Plan

/-! ## The instances -/

section Instances

/-- **From plans to a ratio**, as `fanAboveBetween_ratio_of`; the plan may also use the bound `θ₀` for all links and the side `σ` of the heavy link. -/
theorem fanAboveInterior_ratio_of {n : ℕ} {θ θ₀ : ℝ} {α β : ℕ → ℝ} (hα : ∀ j, 0 < α j ∧ α j ≤ 2 ^ j) (hβ : ∀ j, 0 < β j ∧ β j ≤ 2 ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ θ₀) (h3 : θ₀ ≤ 7 / 2) (b b' : Bool) {x y : ℕ} (hxy : x < y) (hy : y ≤ n)
    (far : ∃ j < y, ¬ (α j ≤ 9 / 16 * 2 ^ j ∧ β j ≤ 9 / 16 * 2 ^ j))
    (plan : ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V} {σ : Bool} {M : ℕ} {Ok : (Sym2 V → ℝ) → Prop} {T : (Sym2 V → ℝ) → ℝ}, (∀ j < y, M ≤ j → α j ≤ 9 / 16 * 2 ^ j ∧ β j ≤ 9 / 16 * 2 ^ j) → (∀ j, j + 1 = M → 9 / 16 * 2 ^ j < if σ then β j else α j) →
      RungsLadder G B n c → (∀ w, Ok w → FanAboveBetweenWeights fanAboveInteriorData c w σ M y n) → (∀ w, Ok w → FanAboveInteriorBound θ₀ c w n) → M ≤ y → FanAboveThreeGoal G B Ok (c b x) (c b' y) T → FanAboveEndPlan G B Ok (c b x) (c b' y) (· ∈ B) T) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ 1999 / 1000 := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  have hx : x ≤ n := by omega
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := fun i => 2 ^ i) (α := α) (β := β) p (fun j => (hα j).1) (fun j => (hβ j).1) h1 hx hy (show (b, x) ≠ (b', y) by simp only [ne_eq, Prod.mk.injEq]; omega)
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  obtain ⟨M, m1, m2, m3⟩ := fanAboveBoth_last (fun j => ¬ (α j ≤ 9 / 16 * 2 ^ j ∧ β j ≤ 9 / 16 * 2 ^ j)) y
  obtain ⟨σ, hσ⟩ : ∃ σ : Bool, ∀ j, j + 1 = M → 9 / 16 * 2 ^ j < if σ then β j else α j := by
    cases M with
    | zero => exact ⟨true, fun j hj => by omega⟩
    | succ h =>
      rcases not_and_or.1 (m3 h rfl) with g | g
      · exact ⟨false, fun j hj => by obtain rfl : j = h := by omega
                                     simpa using not_le.1 g⟩
      · exact ⟨true, fun j hj => by obtain rfl : j = h := by omega
                                    simpa using not_le.1 g⟩
  have up₀ : ∀ {z u : ℝ}, 0 < z → z ≤ u → θ * z ≤ θ₀ * u := fun z0 hz => mul_le_mul h2 hz z0.le (by linarith)
  have B : ∀ w, ChordsOk I'.G Finset.univ I'.lo I'.vartheta w → FanAboveInteriorBound θ₀ c w n := fun w hw => by
    obtain ⟨k1, k2⟩ := H.ok pos hw
    rw [hv] at k1 k2
    refine ⟨fun a j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨q1, -, q3⟩ := k1 a j hj
      refine q3.trans (up₀ q1 ?_)
      cases a
      · rw [e3 j hj]; exact (hα j).2
      · rw [e2 j hj]; exact (hβ j).2
    · have := (k2 j hj).2.2
      rw [e1 j hj] at this
      exact this.trans (up₀ (p j) le_rfl)
  have W : ∀ w, ChordsOk I'.G Finset.univ I'.lo I'.vartheta w → FanAboveBetweenWeights fanAboveInteriorData c w σ M y n := fun w hw => by
    obtain ⟨k1, k2⟩ := H.ok pos hw
    rw [hv] at k1 k2
    have up : ∀ {z u : ℝ}, 0 < z → z ≤ u → θ * z ≤ fanAboveInteriorData.u / 4 * u := fun z0 hz => mul_le_mul (h2.trans (h3.trans (by norm_num [fanAboveInteriorData]))) hz z0.le (by positivity)
    refine ⟨fun a j hj => ?_, fun a j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun a j hj hM hj' => ?_, fun j hj => ?_⟩
    · linarith [(k1 a j hj).1, (k1 a j hj).2.1]
    · obtain ⟨q1, -, q3⟩ := k1 a j hj
      refine q3.trans (up q1 ?_)
      cases a
      · rw [e3 j hj]; exact (hα j).2
      · rw [e2 j hj]; exact (hβ j).2
    · have := (k2 j hj).2.1
      rwa [e1 j hj] at this
    · have := (k2 j hj).2.2
      rw [e1 j hj] at this
      exact this.trans (up (p j) le_rfl)
    · obtain ⟨q1, -, q3⟩ := k1 a j hj
      have l := not_not.1 (m2 j hj' hM)
      have : rungsSide c I'.lo a j ≤ 9 / 16 * 2 ^ j := by
        cases a
        · rw [e3 j hj]; exact l.1
        · rw [e2 j hj]; exact l.2
      linarith [up q1 this]
    · have q := (k1 σ j (by omega)).2.1
      have := hσ j hj
      cases σ
      · rw [e3 j (by omega)] at q; simp only [Bool.false_eq_true, ite_false] at this; linarith
      · rw [e2 j (by omega)] at q; simp only [ite_true] at this; linarith
  obtain ⟨W, hW⟩ := fanAboveBetween_goal H W hx hy (b := b) (b' := b') fun T hT => plan (fun j a1 a2 => not_not.1 (m2 j a1 a2)) hσ H W B m1 hT
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **`1 ≤ ϑ ≤ 53/16`, one side only.**  For `x + 2 < j < y`, `j ≥ 3`, the side link of gap `j` on the side of `t` is at most `9/16 · 2 ^ j`; the other one is anything in `(0, 2 ^ j]`. -/
theorem fanAboveInterior_side_ratio {n : ℕ} {θ : ℝ} {α β : ℕ → ℝ} (hα : ∀ j, 0 < α j ∧ α j ≤ 2 ^ j) (hβ : ∀ j, 0 < β j ∧ β j ≤ 2 ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ 53 / 16) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y))
    (near : ∀ j, 3 ≤ j → x + 2 < j → j < y → (if b' then β j else α j) ≤ 9 / 16 * 2 ^ j) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ 1999 / 1000 := by
  by_cases old : ∀ j, 3 ≤ j → x + 1 < j → j < y → α j ≤ 9 / 16 * 2 ^ j ∧ β j ≤ 9 / 16 * 2 ^ j
  · exact fanAboveBetween_next_ratio hα hβ h1 (by linarith) b b' hx hy hne old
  push Not at old
  obtain ⟨j, j1, j2, j3, j4⟩ := old
  have j5 : ¬ (α j ≤ 9 / 16 * 2 ^ j ∧ β j ≤ 9 / 16 * 2 ^ j) := fun h => absurd h.2 (not_le.2 (j4 h.1))
  refine fanAboveInterior_ratio_of hα hβ h1 h2 (by norm_num) b b' (by omega) hy ⟨j, j3, j5⟩ fun {V _ G B c σ M Ok T} m2 m3 H W R m1 hT => ?_
  have k1 : j < M := by
    by_contra h
    exact j5 (m2 j j3 (by omega))
  refine fanAboveInterior_plan H W R (fun g1 g2 => ?_) (by omega) (by omega) m1 hy le_rfl hy hT
  subst g2
  exact absurd (near (M - 1) (by omega) (by omega) (by omega)) (not_le.2 (m3 (M - 1) (by omega)))

/-- **Rungs `2 ^ i`, both side links of gap `j` anything in `(0, 2 ^ j]`, `1 ≤ ϑ ≤ 209/64`, any two nodes `s`, `t`, any length**: ratio at most `1999/1000`, by one rule, with no condition on the places or sizes.  (`209/64 > 13/4`.) -/
theorem fanAboveInterior_ratio {n : ℕ} {θ : ℝ} {α β : ℕ → ℝ} (hα : ∀ j, 0 < α j ∧ α j ≤ 2 ^ j) (hβ : ∀ j, 0 < β j ∧ β j ≤ 2 ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ 209 / 64) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ 1999 / 1000 := by
  by_cases old : ∀ j, 3 ≤ j → x + 1 < j → j < y → α j ≤ 9 / 16 * 2 ^ j ∧ β j ≤ 9 / 16 * 2 ^ j
  · exact fanAboveBetween_next_ratio hα hβ h1 (by linarith) b b' hx hy hne old
  push Not at old
  obtain ⟨j, j1, j2, j3, j4⟩ := old
  have j5 : ¬ (α j ≤ 9 / 16 * 2 ^ j ∧ β j ≤ 9 / 16 * 2 ^ j) := fun h => absurd h.2 (not_le.2 (j4 h.1))
  refine fanAboveInterior_ratio_of hα hβ h1 h2 (by norm_num) b b' (by omega) hy ⟨j, j3, j5⟩ fun {V _ G B c σ M Ok T} m2 m3 H W R m1 hT => ?_
  have k1 : j < M := by
    by_contra h
    exact j5 (m2 j j3 (by omega))
  exact fanAboveInterior_plan H W (fun w hw => (R w hw).mono (by norm_num)) (fun _ _ => R) (by omega) (by omega) m1 hy le_rfl hy hT

/-- **The same as `min(ϑ, 2) - 1/1000`**, for `2 < ϑ ≤ 209/64`. -/
theorem fanAboveInterior_two_ratio {n : ℕ} {θ : ℝ} {α β : ℕ → ℝ} (hα : ∀ j, 0 < α j ∧ α j ≤ 2 ^ j) (hβ : ∀ j, 0 < β j ∧ β j ≤ 2 ^ j) (h1 : 2 < θ) (h2 : θ ≤ 209 / 64) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 1000 = 1999 / 1000 by norm_num]
  exact fanAboveInterior_ratio hα hβ (by linarith) h2 b b' hx hy hne

/-- **`t` at most three columns beyond `s`**, `2 < ϑ ≤ 53/16`: no other condition, ratio at most `min(ϑ, 2) - 1/1000`. -/
theorem fanAboveInterior_back_ratio {n : ℕ} {θ : ℝ} {α β : ℕ → ℝ} (hα : ∀ j, 0 < α j ∧ α j ≤ 2 ^ j) (hβ : ∀ j, 0 < β j ∧ β j ≤ 2 ^ j) (h1 : 2 < θ) (h2 : θ ≤ 53 / 16) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) (hyx : y ≤ x + 3) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 1000 = 1999 / 1000 by norm_num]
  exact fanAboveInterior_side_ratio hα hβ (by linarith) h2 b b' hx hy hne fun j _ h3 h4 => by omega

/-- **The open case for `ϑ ≤ 53/16` lies in that of `EstimatesFanAboveBetween`.** -/
theorem fanAboveInterior_smaller {α β : ℕ → ℝ} {b' : Bool} {x y : ℕ} (h : ∃ j, 3 ≤ j ∧ x + 2 < j ∧ j < y ∧ ¬ (if b' then β j else α j) ≤ 9 / 16 * 2 ^ j) : ∃ j, 3 ≤ j ∧ x + 1 < j ∧ j < y ∧ ¬ (α j ≤ 9 / 16 * 2 ^ j ∧ β j ≤ 9 / 16 * 2 ^ j) := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  refine ⟨j, h1, by omega, h3, fun h => h4 ?_⟩
  cases b'
  exacts [h.1, h.2]

/-- **And it is strictly smaller**: side links `3/4 · 2 ^ j` on one side and `1/2 · 2 ^ j` on the side of `t`, at any distance `y ≥ x + 4`. -/
theorem fanAboveInterior_strict {x y : ℕ} (hy : x + 4 ≤ y) : (∀ j : ℕ, (0 < (3 / 4 * 2 ^ j : ℝ) ∧ (3 / 4 * 2 ^ j : ℝ) ≤ 2 ^ j) ∧ 0 < (1 / 2 * 2 ^ j : ℝ) ∧ (1 / 2 * 2 ^ j : ℝ) ≤ 2 ^ j) ∧
    ¬ (∀ j, 3 ≤ j → x + 1 < j → j < y → (3 / 4 * 2 ^ j : ℝ) ≤ 9 / 16 * 2 ^ j ∧ (1 / 2 * 2 ^ j : ℝ) ≤ 9 / 16 * 2 ^ j) ∧ ∀ j, 3 ≤ j → x + 2 < j → j < y → (1 / 2 * 2 ^ j : ℝ) ≤ 9 / 16 * 2 ^ j := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  refine ⟨fun j => ⟨⟨by linarith [p j], by linarith [p j]⟩, by linarith [p j], by linarith [p j]⟩, fun h => ?_, fun j _ _ _ => by linarith [p j]⟩
  linarith [(h (x + 3) (by omega) (by omega) (by omega)).1, p (x + 3)]

end Instances

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInterior
