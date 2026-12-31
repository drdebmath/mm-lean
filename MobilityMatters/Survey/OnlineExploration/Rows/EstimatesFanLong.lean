module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanSizes
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders whose longer side links between `s` and `t` have any sizes, with cheaper detours

Hub task #7765 (continues `EstimatesFanSizes`, #7753), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
The task asks for (a) a gain without the factor `M` of #7753 between the longer side links, or (b) a family with `M → ∞` on which the ratio of every strategy tends to `min(ϑ, 2)`.
**(a) is proved for one class**: the longer side link of each gap is dearer than its *detour*, the way over the two rungs next to the gap and the shorter side link.  **(a) for rungs of the size of the longer links is open**, and (b) is neither proved nor excluded there.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  A *change* is a column where the shorter side link moves to the other side.  `5/3 ≤ ϑ ≤ 2`.  A gap is *good* for `δ` (`FanLongGap`) if rung `j`, the shorter side link and rung `j + 1` cost together at most `(1 - δ)` times the longer side link.

1. **The ratio** (`fanLong_ratio`): if all gaps between the columns of `s` and `t` are good for `δ = 10^-m`, it is at most `min(ϑ, 2) - 10^-(m + 5097)`.
   The longer side links may differ by any factor.  Nothing is asked of the number of gaps and changes, of the sizes of the rungs against each other, or of the ladder before and behind these columns.
2. **Some gaps not good** (`fanLong_ratio_most`): it is enough that the rungs at the changes between `s` and `t` cost together at most `10^k` times the rungs that lie between two good gaps.  The exponent is then `m + k + 5097`.
3. **Longer links `q ^ j`** (`fanLong_geometric`, item (1) of the task for such rungs): one gain, `10^-5098`, for every `q > 0`, all lengths, all shorter links up to `q ^ j / 2` on any sides, and all rungs `i` up to `q ^ i / (3 (1 + q))`.
4. `fanLong_example` gives the instances.

## Proof

*Detours* (`fanLong_replace`, `fanLong_way`, `fanLong_dearer`).  In a tour each use of the longer link of a good gap is replaced by the detour.  The new walk is a tour with the same ends.  So a tour that pays `L` for these links is dearer than a tour `P` of least price by at least `δ L`; `P` itself uses none of them.

*Rungs left out* (`fanLong_unused`).  At a column strictly between the ends a tour uses the rung or one of the two longer links next to it (`fanShared_node`, `fanShared_change`).  If both gaps are good, each of these links is dearer than the rung.  So the rungs that a tour leaves out there cost together at most `2 L`.

*Following `P`* (`fanLong_follow`).  Let `R` be the rungs between two good gaps.  `P` uses all of them, and an offline tour `Z` uses all but a part of price `2 L`.  A rung that both use gains `θ - 1` times its price, and `Z` is dearer than `P` by `δ L`.  Together the gain is at least `(θ - 1) δ R`, for every `L`.  The prices of the longer links do not enter: this is where `M` disappears.

*The ratio* (`fanLong_right_gain`).  Let `T` be the least price and `ρ = 10^-4921`.  If the shorter side links between the ends cost `ρ T` together, `fanSides_gain` (#7679) is enough.  If they and the rungs at the changes cost at most `2 ρ T`, `fanSizes_near` (#7753) is.  Otherwise the rungs at the changes cost at least `ρ T`, and `fanLong_follow` gains a fixed part of `T`.

## A computation, not a proof

Before the proof, small games were solved by local programs (about 10 CPU-minutes with a search for two disjoint walks of nearly the same price; nothing of it is used here): ladders with 1 to 5 gaps and either no change or a change in every column, shorter links `0`, longer links `q ^ j` with `q = 1.3, 2, 4`, rungs up to twice a long link, `θ = 2`, true weights only at the two ends of the intervals, and a local search over the rungs.
The least gain found was between `0.56` and `1` times `T`, without a fall with the length.  This is no evidence for a family (b); it proves nothing about long ladders.

## Status

"Ladder data" means: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0` on the links, `x, y ≤ K` for the columns of the ends.  "`f` names the shorter links" is for the gaps between `x` and `y`.
"Good gaps `A`" means: a set `A` of gaps of the ladder such that for each `j` in `A` the detour over the side `f j` costs at most `(1 - δ)` times the link on the other side.  "Most rungs" means: the rungs at the changes strictly between the ends cost together at most `10^k` times those in `fanLongCols`.

| source | Lean | status |
|---|---|---|
| (none) links replaced by ways, in any graph | `fanLong_replace` | PROVED (hypotheses: for each link a way between its nodes of the given price, and a walk) |
| (none) good gaps, their longer links, the columns between two good gaps | `FanLongGap`, `fanLongPart`, `fanLongCols` | DEFINED |
| (none) the condition by sides, read from right to left | `fanLong_gap_side`, `fanLong_gap_turned` | PROVED (hypotheses: `f j` names a shorter link; `j < K`) |
| (none) prices of the longer links | `fanLong_part_nonneg`, `fanLong_part_side` | PROVED (hypotheses: lower ends `> 0` and a link; a gap in `A`) |
| (none) the detour of a link | `fanLong_way` | PROVED (hypotheses: `RungsLadder`, good gaps `A`, a link) |
| (none) **a tour pays for the longer links it uses** | `fanLong_dearer` | PROVED (hypotheses: `RungsLadder`, good gaps `A`, a tour, and `P` at most as dear as each tour) |
| (none) rungs left out | `fanLong_unused` | PROVED (hypotheses: `RungsLadder`, lower ends `> 0`, both ends in the ladder, `δ ≥ 0`, good gaps `A`, columns strictly between the ends with both gaps in `A`, a tour) |
| (none) **following the walk of least price** | `fanLong_follow` | PROVED (hypotheses: `RungsLadder`, `1 ≤ θ ≤ 2`, lower ends `> 0`, both ends in the ladder, `0 ≤ δ ≤ 1`, good gaps `A`, columns as before, `P` a tour of least price) |
| (none) **the gain** | `fanLong_right_gain` | PROVED (hypotheses: ladder data, `x < y`, `f` names the shorter links, most rungs, `P` a tour of least price) |
| (none) a sum read from right to left | `fanLong_turned_sum` | PROVED (hypotheses: the right end at most `K`, two conditions on columns that agree) |
| (none) **the plan** | `fanLong_right_plan`, `fanLong_plan` | PROVED (hypotheses: ladder data, `f` names the shorter links, most rungs; for the first `x ≤ y`) |
| (none) **the ratio, some gaps not good** | `fanLong_ratio_most` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, `f` names the shorter links, most rungs) |
| (none) **the ratio, longer side links of any sizes** (option (a) for this class) | `fanLong_ratio` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, each gap between the columns of `s` and `t` good for `10^-m`) |
| (none) the instances | `fanLong_example` | PROVED (hypotheses: all rungs and side links `> 0`, `5/3 ≤ θ ≤ 2`, two different nodes, each gap between them good for `10^-m`) |
| (none) **longer links `q ^ j`** (item (1), for these rungs) | `fanLong_geometric` | PROVED (hypotheses: `n ≥ 1`, `q > 0`, `0 < r i ≤ q ^ i / (3 (1 + q))`, `0 < σ j ≤ q ^ j / 2`, `5/3 ≤ θ ≤ 2`, `s` and `t` in the first and the last column) |
| (none) item (1) for rungs of the size of the longer links | none | NOT STATED: open, see below; partly covered by `fanGrow_geometric` and `fanGrow_scales` (`EstimatesFanGrow`) and `fanMiddle_two_scales`, `fanMiddle_scales`, `fanMiddle_scales_turned` (`EstimatesFanMiddle`, #7785) |
| (none) item (2), two scales far apart, gaps not good | none | NOT STATED: open, see below; partly covered by `fanGrow_scales` (`EstimatesFanGrow`) and `fanMiddle_two_scales`, `fanMiddle_scales`, `fanMiddle_scales_turned` (`EstimatesFanMiddle`, #7785) |
| (none) a family on which the ratio of every strategy tends to `min(ϑ, 2)` (option (b)) | none | NOT STATED: `fanLong_ratio` excludes it for each fixed `m` in this class |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Gaps that are not good**: longer side links of very different sizes between `s` and `t` where the rungs, or a rung and the shorter side link, reach the size of the longer link, and the gap is not good and not handled by `fanLong_ratio_most`.  `fanLong_ratio` covers longer links of any sizes when every gap between the columns of `s` and `t` is good.  For two scales far apart (item (2) of hub task #7765), a small ladder next to a much larger gap whose detour is not cheaper has no theorem here.  Longer links `q ^ j` with rungs of about the same size, for every fixed `q > 1`, are likewise open here.
   What was tried by hand: a cut near `t` costs about `q^-N` and `fanMany_plan` gains only `10^-(1218 N + 3700)`, so this fails for `q` below about `10^1218`; in `fanSizes_core` the term `64 U` for the ends is as large as all savings when the links grow by a fixed factor.
   With such rungs a walk of nearly the least price can share only cheap links with another one (`fanShared_apart`), so following one fixed walk is not enough, and the robot has to look at links and choose.
2. The gain falls with `m`: gaps whose detour is only slightly cheaper than the longer link have no common constant.
3. The cases of earlier files stay as they are: longer links and rungs within a factor `M` (`fanSizes_ratio`), a bounded number of changes between `s` and `t` (`fanMany_ratio`), ends near to each other (`fanEnds_ratio_near`), at most two heavy changes in the ladder and light ones (`fanApart_ratio`), and the classes of `EstimatesFanHubs` and `EstimatesFanForce`.
4. `ϑ > 2` and `ϑ < 5/3`; graphs that are not ladders (only `fanLong_replace` holds in any graph); randomised algorithms; lower bounds.

The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLong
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

/-! ## Links replaced by detours -/

section Detour

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo φ : Sym2 V → ℝ}

/-- **Every link replaced by a way.**  If each link has a way between its nodes of price at most `φ`, then a walk becomes a walk through at least the same nodes, of price at most its price for `φ`. -/
theorem fanLong_replace (h : ∀ a b, BranchLink G B a b → ∃ l, LooksWay G B a b l ∧ walkWeight lo l ≤ φ s(a, b)) :
    ∀ (l : List V) (g e : V), LooksWay G B g e l → ∃ M, LooksWay G B g e M ∧ (∀ v ∈ l, v ∈ M) ∧ walkWeight lo M ≤ walkWeight φ l
  | [], _, _, hl => by have := hl.head; simp at this
  | [a], _, _, hl => ⟨[a], hl, fun _ h => h, by simp [walkWeight]⟩
  | a :: b :: l, g, e, hl => by
    obtain rfl : a = g := by have := hl.head; simpa using this
    have hc := hl.chain
    rw [List.isChain_cons_cons] at hc
    have ht : LooksWay G B b e (b :: l) := ⟨rfl, by have := hl.last; rwa [List.getLast?_cons_cons] at this, hc.2, fun v hv => hl.sub v (List.mem_cons_of_mem _ hv)⟩
    obtain ⟨M, m1, m2, m3⟩ := fanLong_replace h (b :: l) b e ht
    obtain ⟨T, t1, t2⟩ := h a b hc.1
    obtain ⟨N, n1, n2, n3⟩ := longRungs_glue t1 m1
    refine ⟨N, n1, fun v hv => (n3 v).2 ?_, ?_⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl (List.mem_of_mem_head? t1.head)
      · exact Or.inr (m2 v hv)
    · rw [n2]
      simp only [walkWeight] at m3 ⊢
      linarith

end Detour

/-! ## Long links that are dearer than their detour -/

section Follow

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ δ : ℝ} {f : ℕ → Bool} {x y : ℕ} {b b' : Bool} {A J : Finset ℕ} {P Z Q : List V}

/-- **The detour is cheaper**: in gap `j` the two rungs next to the gap and the shorter side link cost together at most the part `1 - δ` of the longer side link. -/
def FanLongGap (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (δ : ℝ) (j : ℕ) : Prop :=
  rungsRung c lo j + min (rungsSide c lo false j) (rungsSide c lo true j) + rungsRung c lo (j + 1) ≤ (1 - δ) * max (rungsSide c lo false j) (rungsSide c lo true j)

/-- The same, if `f j` names the side of the shorter link. -/
theorem fanLong_gap_side {j : ℕ} (hs : rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j) :
    FanLongGap c lo δ j ↔ rungsRung c lo j + rungsSide c lo (f j) j + rungsRung c lo (j + 1) ≤ (1 - δ) * rungsSide c lo (!f j) j := by
  unfold FanLongGap
  revert hs
  cases f j <;> intro hs <;> simp only [Bool.not_false, Bool.not_true] at hs ⊢
  · rw [min_eq_left hs, max_eq_right hs]
  · rw [min_eq_right hs, max_eq_left hs]

open Classical in
/-- The prices of the longer side links of the gaps in `A`; all other links cost `0`. -/
noncomputable def fanLongPart (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) (A : Finset ℕ) (E : Sym2 V) : ℝ :=
  if ∃ j ∈ A, E = s(c (!f j) j, c (!f j) (j + 1)) then lo E else 0

theorem fanLong_part_nonneg (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (a b : V) (h : BranchLink G B a b) : 0 ≤ fanLongPart c lo f A s(a, b) := by
  unfold fanLongPart
  split_ifs
  · exact (hlo a b h).le
  · exact le_rfl

theorem fanLong_part_side {j : ℕ} (hj : j ∈ A) : rungsSide c (fanLongPart c lo f A) (!f j) j = rungsSide c lo (!f j) j := by
  have h : ∃ i ∈ A, s(c (!f j) j, c (!f j) (j + 1)) = s(c (!f i) i, c (!f i) (i + 1)) := ⟨j, hj, rfl⟩
  unfold rungsSide fanLongPart
  rw [ite_eq_left h]

/-- **The detour of a link**: a longer side link of `A` is replaced by the way over the two rungs, which saves the part `δ` of its price; other links stay. -/
theorem fanLong_way (H : RungsLadder G B K c) (hA : ∀ j ∈ A, j < K ∧ rungsRung c lo j + rungsSide c lo (f j) j + rungsRung c lo (j + 1) ≤ (1 - δ) * rungsSide c lo (!f j) j) (a b : V) (h : BranchLink G B a b) :
    ∃ l, LooksWay G B a b l ∧ walkWeight lo l ≤ 1 * lo s(a, b) + (-δ) * fanLongPart c lo f A s(a, b) := by
  by_cases hE : ∃ j ∈ A, s(a, b) = s(c (!f j) j, c (!f j) (j + 1))
  · have e : fanLongPart c lo f A s(a, b) = lo s(a, b) := by unfold fanLongPart; rw [ite_eq_left hE]
    rw [e]
    obtain ⟨j, hj, hab⟩ := hE
    obtain ⟨jK, hd⟩ := hA j hj
    have r1 : lo s(c (!f j) j, c (f j) j) = rungsRung c lo j := by have := rungs_rung (c := c) lo (!f j) j; rwa [Bool.not_not] at this
    have r2 : lo s(c (!f j) (j + 1), c (f j) (j + 1)) = rungsRung c lo (j + 1) := by have := rungs_rung (c := c) lo (!f j) (j + 1); rwa [Bool.not_not] at this
    have k1 : BranchLink G B (c (!f j) j) (c (f j) j) := by have := H.rung (!f j) (show j ≤ K by omega); rwa [Bool.not_not] at this
    have k2 : BranchLink G B (c (!f j) (j + 1)) (c (f j) (j + 1)) := by have := H.rung (!f j) (show j + 1 ≤ K by omega); rwa [Bool.not_not] at this
    have k3 := H.side (f j) jK
    have eL : lo s(a, b) = rungsSide c lo (!f j) j := by rw [hab]; rfl
    have eS : lo s(c (f j) j, c (f j) (j + 1)) = rungsSide c lo (f j) j := rfl
    rw [eL]
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨M, m1, m2, -⟩ := longRungs_glue (rungs_pair k1) (rungs_pair k3)
      obtain ⟨N, n1, n2, -⟩ := longRungs_glue m1 (rungs_pair (looks_symm k2))
      refine ⟨N, n1, ?_⟩
      rw [n2, m2, rungs_pair_weight, rungs_pair_weight, rungs_pair_weight, r1, eS, Sym2.eq_swap, r2]
      linarith
    · obtain ⟨M, m1, m2, -⟩ := longRungs_glue (rungs_pair k2) (rungs_pair (looks_symm k3))
      obtain ⟨N, n1, n2, -⟩ := longRungs_glue m1 (rungs_pair (looks_symm k1))
      refine ⟨N, n1, ?_⟩
      rw [n2, m2, rungs_pair_weight, rungs_pair_weight, rungs_pair_weight, r2, Sym2.eq_swap (a := c (f j) (j + 1)), eS, Sym2.eq_swap (a := c (f j) j), r1]
      linarith
  · have e : fanLongPart c lo f A s(a, b) = 0 := by unfold fanLongPart; rw [ite_eq_right hE]
    rw [e]
    exact ⟨_, rungs_pair h, by rw [rungs_pair_weight]; linarith⟩

/-- **A tour pays for the longer links it uses**: it is dearer than a tour of least price by at least `δ` times their price. -/
theorem fanLong_dearer (H : RungsLadder G B K c) (hA : ∀ j ∈ A, j < K ∧ rungsRung c lo j + rungsSide c lo (f j) j + rungsRung c lo (j + 1) ≤ (1 - δ) * rungsSide c lo (!f j) j) {g e : V}
    (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q) (hZ : ModesTour G B g e Z) : walkWeight lo P + δ * walkWeight (fanLongPart c lo f A) Z ≤ walkWeight lo Z := by
  obtain ⟨M, m1, m2, m3⟩ := fanLong_replace (φ := fun E => 1 * lo E + (-δ) * fanLongPart c lo f A E) (fanLong_way H hA) Z g e ⟨hZ.head, hZ.last, hZ.chain, fun v hv => (hZ.mem v).1 hv⟩
  have := hmin M ⟨m1.head, m1.last, m1.chain, fun v => ⟨m1.sub v, fun hv => m2 v ((hZ.mem v).2 hv)⟩⟩
  rw [fanLadders_lin] at m3
  linarith

variable [DecidableEq V]

/-- **Rungs that a tour does not use** cost together at most twice what it pays for the longer links of `A`, if both gaps next to them lie in `A`: at such a column the tour uses one of the two longer links, and each of them is dearer than the rung. -/
theorem fanLong_unused (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hx : x ≤ K) (hy : y ≤ K) (hδ : 0 ≤ δ)
    (hA : ∀ j ∈ A, j < K ∧ rungsRung c lo j + rungsSide c lo (f j) j + rungsRung c lo (j + 1) ≤ (1 - δ) * rungsSide c lo (!f j) j) (hJ : ∀ j ∈ J, (x < j ∧ j < y) ∧ j - 1 ∈ A ∧ j ∈ A) (hQ : ModesTour G B (c b x) (c b' y) Q) :
    ∑ j ∈ J.filter (fun j => longRungsUse c Q (none, j) = 0), rungsRung c lo j ≤ 2 * walkWeight (fanLongPart c lo f A) Q := by
  have rp : ∀ j ≤ K, 0 < rungsRung c lo j := fun j hj => hlo _ _ (H.rung false hj)
  have sp : ∀ a, ∀ j < K, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  let F : ℕ → ℝ := fun j => if j ∈ A then (longRungsUse c Q (some (!f j), j) : ℝ) * rungsSide c lo (!f j) j else 0
  have F0 : ∀ j, 0 ≤ F j := fun j => by
    change 0 ≤ if j ∈ A then _ else _
    split_ifs with h
    · exact mul_nonneg (Nat.cast_nonneg _) (sp _ j (hA j h).1).le
    · exact le_rfl
  have long : ∀ j ∈ A, rungsRung c lo j ≤ rungsSide c lo (!f j) j ∧ rungsRung c lo (j + 1) ≤ rungsSide c lo (!f j) j := fun j hj => by
    obtain ⟨h1, h2⟩ := hA j hj
    have := rp j h1.le
    have := rp (j + 1) h1
    have := sp (f j) j h1
    have := mul_nonneg hδ (sp (!f j) j h1).le
    constructor <;> linarith
  have FD : ∀ j ∈ A, longRungsUse c Q (some (!f j), j) ≠ 0 → rungsSide c lo (!f j) j ≤ F j := fun j hj h => by
    change _ ≤ if j ∈ A then _ else _
    rw [ite_eq_left hj]
    exact le_mul_of_one_le_left (sp _ j (hA j hj).1).le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h)
  have one : ∀ j ∈ J.filter (fun j => longRungsUse c Q (none, j) = 0), rungsRung c lo j ≤ F (j - 1) + F j := fun j hj => by
    obtain ⟨hj, h⟩ := Finset.mem_filter.1 hj
    obtain ⟨⟨j1, j2⟩, j3, j4⟩ := hJ j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel] at j3 ⊢
    have f1 := F0 i
    have f2 := F0 (i + 1)
    have or : longRungsUse c Q (some (!f i), i) ≠ 0 ∨ longRungsUse c Q (some (!f (i + 1)), i + 1) ≠ 0 := by
      by_cases hf : f i = f (i + 1)
      · have := (fanShared_node H hx hy hQ (!f (i + 1)) (j := i) (by omega) (by omega) (by omega)).2
        rw [hf]; omega
      · have := fanShared_change H hy hQ (!f (i + 1)) (j := i) j1 j2
        have e1 : (!!f (i + 1)) = !f i := by revert hf; cases f i <;> cases f (i + 1) <;> simp
        rw [e1] at this; omega
    rcases or with h | h
    · linarith [FD i j3 h, (long i j3).2]
    · linarith [FD (i + 1) j4 h, (long (i + 1) j4).1]
  have total : ∑ i ∈ Finset.range K, F i ≤ walkWeight (fanLongPart c lo f A) Q := by
    rw [longRungs_weight H _ hQ]
    have p := fanLong_part_nonneg (c := c) (f := f) (A := A) hlo
    have a1 : 0 ≤ ∑ i ∈ Finset.range (K + 1), (longRungsUse c Q (none, i) : ℝ) * rungsRung c (fanLongPart c lo f A) i := Finset.sum_nonneg fun i hi =>
      mul_nonneg (Nat.cast_nonneg _) (p _ _ (H.rung false (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) (le_add_of_nonneg_left a1)
    have q : ∀ a, 0 ≤ (longRungsUse c Q (some a, i) : ℝ) * rungsSide c (fanLongPart c lo f A) a i := fun a => mul_nonneg (Nat.cast_nonneg _) (p _ _ (H.side a (Finset.mem_range.1 hi)))
    have q1 := q false
    have q2 := q true
    by_cases hi' : i ∈ A
    · have e : F i = (longRungsUse c Q (some (!f i), i) : ℝ) * rungsSide c (fanLongPart c lo f A) (!f i) i := by
        change (if i ∈ A then _ else _) = _
        rw [ite_eq_left hi', fanLong_part_side hi']
      rw [e]
      cases f i <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
    · have e : F i = 0 := by
        change (if i ∈ A then _ else _) = _
        rw [ite_eq_right hi']
      rw [e]; linarith
  have sub : J.filter (fun j => longRungsUse c Q (none, j) = 0) ⊆ Finset.Ico (x + 1) y := fun j hj => by
    obtain ⟨⟨j1, j2⟩, -⟩ := hJ j (Finset.mem_filter.1 hj).1
    exact Finset.mem_Ico.2 ⟨j1, j2⟩
  have s1 := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib] at s1
  have s2 : ∑ j ∈ J.filter (fun j => longRungsUse c Q (none, j) = 0), F (j - 1) ≤ ∑ j ∈ Finset.Ico (x + 1) y, F (j - 1) := Finset.sum_le_sum_of_subset_of_nonneg sub fun j _ _ => F0 _
  have s3 : ∑ j ∈ J.filter (fun j => longRungsUse c Q (none, j) = 0), F j ≤ ∑ j ∈ Finset.Ico (x + 1) y, F j := Finset.sum_le_sum_of_subset_of_nonneg sub fun j _ _ => F0 _
  have s4 := fanShared_shift (x := x) (y := y) (F := F) fun j _ _ => F0 j
  have s5 : ∀ u, ∑ j ∈ Finset.Ico u y, F j ≤ ∑ j ∈ Finset.range K, F j := fun u => Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j _ _ => F0 _
  linarith [s5 x, s5 (x + 1)]

/-- **Following the walk of least price.**  In the gaps of `A` the longer side link is dearer than its detour by the part `δ`; the columns `J` lie strictly between the ends, with both gaps next to them in `A`.
The gain is `(θ - 1) δ` times the rungs of `J`.  The prices of the longer links do not enter. -/
theorem fanLong_follow (H : RungsLadder G B K c) (h1 : 1 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hx : x ≤ K) (hy : y ≤ K) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : ∀ j ∈ A, j < K ∧ rungsRung c lo j + rungsSide c lo (f j) j + rungsRung c lo (j + 1) ≤ (1 - δ) * rungsSide c lo (!f j) j) (hJ : ∀ j ∈ J, (x < j ∧ j < y) ∧ j - 1 ∈ A ∧ j ∈ A)
    (hP : ModesTour G B (c b x) (c b' y) P) (hmin : ∀ Q, ModesTour G B (c b x) (c b' y) Q → walkWeight lo P ≤ walkWeight lo Q) :
    FanChangeGain G B lo θ (c b x) (c b' y) ((θ - 1) * δ * ∑ j ∈ J, rungsRung c lo j) := by
  refine ⟨fun _ => P, modes_online_const P, fun _ => hP, fun w hw Z hZ => ?_⟩
  have uP := fanLong_unused H hlo hx hy hδ hA hJ hP
  have uZ := fanLong_unused H hlo hx hy hδ hA hJ hZ
  have dP := fanLong_dearer H hA hmin hP
  have dZ := fanLong_dearer H hA hmin hZ
  set F := J.filter fun j => ¬ longRungsUse c P (none, j) = 0 ∧ ¬ longRungsUse c Z (none, j) = 0 with hF
  have sub : F ⊆ Finset.range (K + 1) := fun j hj => Finset.mem_range.2 (by have := (hJ j (Finset.mem_filter.1 hj).1).1; omega)
  have b1 := fanSizes_used (φ := fun E => θ * lo E + (-1) * w E) H (fun a b h => by linarith [(hw a b h).2]) hP sub fun j hj => (Finset.mem_filter.1 hj).2.1
  have b2 := fanSizes_used (φ := fun E => 1 * w E + (-1) * lo E) H (fun a b h => by linarith [(hw a b h).1]) hZ sub fun j hj => (Finset.mem_filter.1 hj).2.2
  rw [fanLadders_lin] at b1 b2
  have b3 : (θ - 1) * ∑ j ∈ F, rungsRung c lo j ≤ ∑ j ∈ F, rungsRung c (fun E => θ * lo E + (-1) * w E) j + θ * ∑ j ∈ F, rungsRung c (fun E => 1 * w E + (-1) * lo E) j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have h' : rungsRung c lo j ≤ rungsRung c w j := (hw _ _ (H.rung false (Nat.lt_succ_iff.1 (Finset.mem_range.1 (sub hj))))).1
    change _ ≤ (θ * rungsRung c lo j + (-1) * rungsRung c w j) + θ * (1 * rungsRung c w j + (-1) * rungsRung c lo j)
    have := mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ θ - 1)
    linarith
  have r0 : ∀ j ∈ J, 0 < rungsRung c lo j := fun j hj => hlo _ _ (H.rung false (by have := (hJ j hj).1; omega))
  have b4 : ∑ j ∈ J, rungsRung c lo j ≤ ∑ j ∈ F, rungsRung c lo j + ∑ j ∈ J.filter (fun j => longRungsUse c P (none, j) = 0), rungsRung c lo j + ∑ j ∈ J.filter (fun j => longRungsUse c Z (none, j) = 0), rungsRung c lo j := by
    rw [hF, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have := r0 j hj
    by_cases k1 : longRungsUse c P (none, j) = 0 <;> by_cases k2 : longRungsUse c Z (none, j) = 0 <;> simp only [k1, k2, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false, ite_true, ite_false] <;> linarith
  have Λ0 : 0 ≤ ∑ j ∈ F, rungsRung c lo j := Finset.sum_nonneg fun j hj => (r0 j (Finset.mem_filter.1 hj).1).le
  set Λ := ∑ j ∈ F, rungsRung c lo j
  set R := ∑ j ∈ J, rungsRung c lo j
  set p := walkWeight (fanLongPart c lo f A) P
  set z := walkWeight (fanLongPart c lo f A) Z
  have t0 : 0 ≤ θ - 1 := by linarith
  have c1 : R ≤ Λ + 2 * p + 2 * z := by linarith
  have c2 := mul_le_mul_of_nonneg_left c1 (mul_nonneg t0 hδ)
  have c3 : (θ - 1) * (δ * Λ) ≤ (θ - 1) * Λ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left Λ0 hδ1) t0
  have c4 : (θ - 1) * (δ * p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t0 (by linarith)
  have c5 : 2 * (θ - 1) * (δ * z) ≤ 2 * (θ - 1) * (walkWeight lo Z - walkWeight lo P) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have c6 : 2 * (θ - 1) * (walkWeight lo Z - walkWeight lo P) ≤ θ * (walkWeight lo Z - walkWeight lo P) := mul_le_mul_of_nonneg_right (by linarith) (by linarith [hmin Z hZ])
  have c7 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ θ)
  linarith

end Follow

/-! ## The plan -/

section Plan

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {f : ℕ → Bool} {x y m k : ℕ} {b b' : Bool}

open Classical in
/-- The columns strictly between `x` and `y` such that in both gaps next to them the detour is cheaper. -/
noncomputable def fanLongCols (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (δ : ℝ) (x y : ℕ) : Finset ℕ :=
  (Finset.Ico (x + 1) y).filter fun j => FanLongGap c lo δ (j - 1) ∧ FanLongGap c lo δ j

/-- **The gain**: a fixed part of the least price. -/
theorem fanLong_right_gain (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x < y) (hy : y ≤ K) (hs : ∀ j, x ≤ j → j < y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    (hR : ∑ j ∈ (Finset.Ico (x + 1) y).filter (fun j => f (j - 1) ≠ f j), rungsRung c lo j ≤ 10 ^ k * ∑ j ∈ fanLongCols c lo (1 / 10 ^ m) x y, rungsRung c lo j)
    {P : List V} (hP : ModesTour G B (c b x) (c b' y) P) (hmin : ∀ Q, ModesTour G B (c b x) (c b' y) Q → walkWeight lo P ≤ walkWeight lo Q) :
    FanChangeGain G B lo θ (c b x) (c b' y) (2 / 10 ^ (m + k + 5097) * walkWeight lo P) := by
  classical
  have T0 := fanLadders_nonneg hlo hP.chain
  have ps : ∀ a, ∀ i < K, 0 < rungsSide c lo a i := fun a i hi => hlo _ _ (H.side a hi)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / 10 ^ 4921 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  set T := walkWeight lo P with hT
  have X1 : (1 : ℝ) ≤ 10 ^ m := one_le_pow₀ (by norm_num)
  have X2 : (1 : ℝ) ≤ 10 ^ k := one_le_pow₀ (by norm_num)
  have X3 : (1 : ℝ) ≤ 10 ^ m * 10 ^ k := one_le_mul_of_one_le_of_one_le X1 X2
  have eγ : (2 : ℝ) / 10 ^ (m + k + 5097) = 2 * ρ / (10 ^ m * 10 ^ k * 10 ^ 176) := by
    rw [hρ, show m + k + 5097 = m + k + 176 + 4921 by omega, pow_add, pow_add, pow_add]
    generalize (10 : ℝ) ^ 4921 = X
    generalize (10 : ℝ) ^ 176 = Y
    rw [mul_one_div, div_div, mul_comm X]
  have ρT : 0 ≤ ρ * T := mul_nonneg ρ0.le T0
  -- the constant against the three gains
  have G1 : 2 / 10 ^ (m + k + 5097) * T ≤ ρ * T / (3 * 10 ^ 175) := by
    rw [eγ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left X3 ρT
    have e : (10 : ℝ) ^ 176 = 10 * 10 ^ 175 := by norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 10 * 10 ^ 175)
    have : 0 ≤ ρ * T * 10 ^ 175 := by positivity
    linarith
  have G2 : ρ * T / (3 * 10 ^ 175) ≤ ρ * T := div_le_self ρT (by norm_num)
  set S := ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j with hS
  by_cases c1 : ρ * T ≤ S
  · -- the short links
    set S' := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hS'
    have b1 : S ≤ S' := by
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico x y) (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => le_min (ps _ j (Finset.mem_range.1 hj)).le (ps _ j (Finset.mem_range.1 hj)).le)
      have hj := Finset.mem_Ico.1 hj
      have := hs j hj.1 hj.2
      refine le_min ?_ ?_ <;> revert this <;> cases f j <;> simp
    have g : FanChangeGain G B lo θ (c b x) (c b' y) (S' / (3 * 10 ^ 175)) := fanSides_gain H h1 h2 hlo (H.node b (hxy.le.trans hy)) (H.node b' hy)
    exact g.mono (G1.trans (div_le_div_of_nonneg_right (c1.trans b1) (by positivity)))
  have c1 := (not_le.1 c1).le
  set Q := ∑ j ∈ (Finset.Ico (x + 1) y).filter (fun j => f (j - 1) ≠ f j), rungsRung c lo j with hQ
  by_cases c2 : Q ≤ ρ * T
  · -- the ends of the changes are near to each other
    refine (fanSizes_near H h1 h2 hlo hxy hy hs hP hmin hρ ?_).mono (G1.trans G2)
    rw [← Finset.sum_filter]
    linarith
  -- the rungs
  have c2 := (not_le.1 c2).le
  set R := ∑ j ∈ fanLongCols c lo (1 / 10 ^ m) x y, rungsRung c lo j with hR'
  have δ1 : (1 : ℝ) / 10 ^ m ≤ 1 := by rw [div_le_one (by positivity)]; exact X1
  have g := fanLong_follow (f := f) (A := (Finset.Ico x y).filter fun j => FanLongGap c lo (1 / 10 ^ m) j) (J := fanLongCols c lo (1 / 10 ^ m) x y) H (by linarith) h2 hlo (hxy.le.trans hy) hy (by positivity) δ1
    (fun j hj => by
      obtain ⟨hj, h⟩ := Finset.mem_filter.1 hj
      have hj := Finset.mem_Ico.1 hj
      exact ⟨by omega, (fanLong_gap_side (hs j hj.1 hj.2)).1 h⟩)
    (fun j hj => by
      obtain ⟨hj, h, h'⟩ := Finset.mem_filter.1 hj
      have hj := Finset.mem_Ico.1 hj
      exact ⟨by omega, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 (by omega), h⟩, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 (by omega), h'⟩⟩) hP hmin
  refine g.mono ?_
  have d1 : ρ * T ≤ 10 ^ k * R := c2.trans hR
  have R0 : 0 ≤ R := by
    by_contra h
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 10 ^ k) (not_le.1 h)
    linarith
  have d2 : 2 / 3 * (1 / 10 ^ m) * R ≤ (θ - 1) * (1 / 10 ^ m) * R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) R0
  refine le_trans ?_ d2
  rw [eγ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have e : 2 / 3 * (1 / 10 ^ m) * R * (10 ^ m * 10 ^ k * 10 ^ 176) = 2 / 3 * 10 ^ 176 * (10 ^ k * R) := by field_simp
  rw [e]
  have d3 := mul_le_mul_of_nonneg_left d1 (by positivity : (0 : ℝ) ≤ 2 / 3 * 10 ^ 176)
  have d4 : 2 * (ρ * T) ≤ 2 / 3 * 10 ^ 176 * (ρ * T) := mul_le_mul_of_nonneg_right (by norm_num) ρT
  linarith

/-- **The plan**, the start on the left. -/
theorem fanLong_right_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x ≤ y) (hy : y ≤ K) (hs : ∀ j, x ≤ j → j < y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    (hR : ∑ j ∈ (Finset.Ico (x + 1) y).filter (fun j => f (j - 1) ≠ f j), rungsRung c lo j ≤ 10 ^ k * ∑ j ∈ fanLongCols c lo (1 / 10 ^ m) x y, rungsRung c lo j) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ (m + k + 5097)) W := by
  rcases hxy.eq_or_lt with rfl | hxy
  · refine fanWays_mono hlo (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))) θ) (fanMany_plan H h1 h2 hlo 0 hy hy b b' f (fun j j1 j2 => ?_) ?_)
    · rw [min_self] at j1; rw [max_self] at j2; omega
    · rw [min_self, max_self, Finset.Ico_eq_empty (by omega)]; simp
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H b b' (hxy.le.trans hy) hy) hlo
  have g := fanLong_right_gain H h1 h2 hlo hxy hy hs hR hP hmin
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 10 ^ (m + k + 5097) := ⟨_, rfl⟩
  have X0 : 2 ≤ X := by
    rw [hX]
    calc (2 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← hX] at g ⊢
  have := fanWays_of_gain (C := X / 2) h2 (by linarith) hlo (by linarith) hP (γ := 2 / X * walkWeight lo P) (by
    have Xn : X ≠ 0 := (by linarith : 0 < X).ne'
    exact (show X / 2 * (2 / X * walkWeight lo P) = walkWeight lo P by field_simp).ge) g
  rwa [mul_div_cancel₀ X (by norm_num : (2 : ℝ) ≠ 0)] at this

omit [DecidableEq V] [Fintype V] in
/-- The condition on a gap in the ladder read from right to left. -/
theorem fanLong_gap_turned (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (δ : ℝ) {j : ℕ} (hj : j < K) : FanLongGap (fun a j => c a (K - j)) lo δ j ↔ FanLongGap c lo δ (K - 1 - j) := by
  unfold FanLongGap
  rw [fanApart_turned_side c lo _ hj, fanApart_turned_side c lo _ hj]
  have e1 : rungsRung (fun a j => c a (K - j)) lo j = rungsRung c lo (K - 1 - j + 1) := by simp only [rungsRung]; rw [show K - j = K - 1 - j + 1 by omega]
  have e2 : rungsRung (fun a j => c a (K - j)) lo (j + 1) = rungsRung c lo (K - 1 - j) := by simp only [rungsRung]; rw [show K - (j + 1) = K - 1 - j by omega]
  rw [e1, e2]
  constructor <;> intro h <;> linarith

omit [DecidableEq V] [Fintype V] in
/-- A sum of rungs over columns strictly between the ends, read from right to left. -/
theorem fanLong_turned_sum (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (hy : y ≤ K) {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ j, x < j → j < y → (p (K - j) ↔ q j)) :
    ∑ j ∈ (Finset.Ico (K - y + 1) (K - x)).filter p, rungsRung (fun a j => c a (K - j)) lo j = ∑ j ∈ (Finset.Ico (x + 1) y).filter q, rungsRung c lo j := by
  refine Finset.sum_bij' (fun j _ => K - j) (fun j _ => K - j) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) fun j hj => rfl
  · obtain ⟨h, h'⟩ := Finset.mem_filter.1 hj
    have h := Finset.mem_Ico.1 h
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 (by omega), (hpq _ (by omega) (by omega)).1 ?_⟩
    rwa [Nat.sub_sub_self (by omega)]
  · obtain ⟨h, h'⟩ := Finset.mem_filter.1 hj
    have h := Finset.mem_Ico.1 h
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 (by omega), (hpq _ (by omega) (by omega)).2 h'⟩
  · have h := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
    exact Nat.sub_sub_self (by omega)
  · have h := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
    exact Nat.sub_sub_self (by omega)

/-- **The plan**, for ends in any order. -/
theorem fanLong_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hx : x ≤ K) (hy : y ≤ K) (hs : ∀ j, min x y ≤ j → j < max x y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    (hR : ∑ j ∈ (Finset.Ico (min x y + 1) (max x y)).filter (fun j => f (j - 1) ≠ f j), rungsRung c lo j ≤ 10 ^ k * ∑ j ∈ fanLongCols c lo (1 / 10 ^ m) (min x y) (max x y), rungsRung c lo j) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ (m + k + 5097)) W := by
  classical
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy, max_eq_right hxy] at hs hR
    exact fanLong_right_plan H h1 h2 hlo hxy hy hs hR b b'
  · rw [min_eq_right hxy, max_eq_left hxy] at hs hR
    have s' : ∀ j, K - x ≤ j → j < K - y → rungsSide (fun a j => c a (K - j)) lo (f (K - 1 - j)) j ≤ rungsSide (fun a j => c a (K - j)) lo (!f (K - 1 - j)) j := fun j j1 j2 => by
      rw [fanApart_turned_side c lo _ (by omega), fanApart_turned_side c lo _ (by omega)]
      exact hs _ (by omega) (by omega)
    have r' : ∑ j ∈ (Finset.Ico (K - x + 1) (K - y)).filter (fun j => f (K - 1 - (j - 1)) ≠ f (K - 1 - j)), rungsRung (fun a j => c a (K - j)) lo j ≤ 10 ^ k * ∑ j ∈ fanLongCols (fun a j => c a (K - j)) lo (1 / 10 ^ m) (K - x) (K - y), rungsRung (fun a j => c a (K - j)) lo j := by
      unfold fanLongCols at hR ⊢
      rw [fanLong_turned_sum c lo hx (q := fun j => f (j - 1) ≠ f j) fun j j1 j2 => ?_, fanLong_turned_sum c lo hx (q := fun j => FanLongGap c lo (1 / 10 ^ m) (j - 1) ∧ FanLongGap c lo (1 / 10 ^ m) j) fun j j1 j2 => ?_]
      · exact hR
      · rw [fanLong_gap_turned c lo _ (by omega), fanLong_gap_turned c lo _ (by omega), show K - 1 - (K - j - 1) = j by omega, show K - 1 - (K - j) = j - 1 by omega]
        exact and_comm
      · rw [show K - 1 - (K - j - 1) = j by omega, show K - 1 - (K - j) = j - 1 by omega]
        exact ne_comm
    simpa only [Nat.sub_sub_self hx, Nat.sub_sub_self hy] using fanLong_right_plan (f := fun j => f (K - 1 - j)) H.turn h1 h2 hlo (show K - x ≤ K - y by omega) (Nat.sub_le _ _) s' r' b b'

end Plan

/-! ## The ratio -/

section Ratio

variable {I : Instance} {K : ℕ} {c : Bool → ℕ → Fin I.known.n} {x y : ℕ}

/-- **Most rungs.**  `f` names the shorter side link of each gap between the columns `x` of `s` and `y` of `t`.  A gap is good if the two rungs next to it and the shorter side link cost together at most `1 - 10^-m` times the longer side link.
If the rungs at the changes between `s` and `t` cost together at most `10^k` times the rungs between two good gaps, then the ratio is at most `min(ϑ, 2) - 10^-(m + k + 5097)`.  The gaps that are not good may have any rungs and side links. -/
theorem fanLong_ratio_most (H : RungsLadder I.known.G Finset.univ K c) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) (m k : ℕ) (f : ℕ → Bool)
    (hs : ∀ j, min x y ≤ j → j < max x y → rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!f j) j)
    (hR : ∑ j ∈ (Finset.Ico (min x y + 1) (max x y)).filter (fun j => f (j - 1) ≠ f j), rungsRung c I.known.lo j ≤ 10 ^ k * ∑ j ∈ fanLongCols c I.known.lo (1 / 10 ^ m) (min x y) (max x y), rungsRung c I.known.lo j)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ (m + k + 5097))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ (m + k + 5097) := by
  refine fanManyGates_rule h2 (fanLight_exp_lt (by omega)) ?_
  rw [hg, he]
  exact fanLong_plan H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hx hy hs hR b b'

/-- **Longer side links of any sizes, one constant.**  In each gap between the columns of `s` and `t` the two rungs next to the gap and the shorter side link cost together at most `1 - 10^-m` times the longer side link.  The ratio is at most `min(ϑ, 2) - 10^-(m + 5097)`.
The longer side links may differ by any factor, from gap to gap and over the whole ladder.  Nothing is asked of the number of gaps and changes, of the sizes of the rungs against each other, or of the ladder before and behind these columns. -/
theorem fanLong_ratio (H : RungsLadder I.known.G Finset.univ K c) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) (m : ℕ) (hd : ∀ j, min x y ≤ j → j < max x y → FanLongGap c I.known.lo (1 / 10 ^ m) j)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ (m + 5097))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ (m + 5097) := by
  classical
  have h := fanLong_ratio_most H hx hy b b' hg he m 0 (fun j => decide (rungsSide c I.known.lo true j ≤ rungsSide c I.known.lo false j)) (fun j _ _ => by
    by_cases h : rungsSide c I.known.lo true j ≤ rungsSide c I.known.lo false j
    · simp [h]
    · simpa [h] using (not_le.1 h).le) ?_ h1 h2
  · simpa only [Nat.add_zero] using h
  · rw [pow_zero, one_mul]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_
    · have hj := (Finset.mem_filter.1 hj).1
      have hj' := Finset.mem_Ico.1 hj
      exact Finset.mem_filter.2 ⟨hj, hd _ (by omega) (by omega), hd _ (by omega) (by omega)⟩
    · have hj := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
      have : max x y ≤ K := max_le hx hy
      exact (I.known.lo_pos _ (H.rung false (by omega : j ≤ K)).1).le

/-- **The instances**: `n` gaps, any rungs `r > 0` and side links `α`, `β > 0`; `s` and `t` are any two different nodes.  In each gap between their columns the detour costs at most `1 - 10^-m` times the longer side link. -/
theorem fanLong_example {n : ℕ} {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) (m : ℕ)
    (hd : ∀ j, min x y ≤ j → j < max x y → r j + min (α j) (β j) + r (j + 1) ≤ (1 - 1 / 10 ^ m) * max (α j) (β j)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧ I.s = c b x ∧ I.t = c b' y ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ (m + 5097))) J ≤ min θ 2 - 1 / 10 ^ (m + 5097) := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) hr hα hβ (by linarith : 1 ≤ θ) hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have hmax : max x y ≤ n := max_le hx hy
  have := fanLong_ratio (I := ⟨_, w, h'⟩) H hx hy b b' g1 g2 m (fun j j1 j2 => by
    change rungsRung c I'.lo j + min (rungsSide c I'.lo false j) (rungsSide c I'.lo true j) + rungsRung c I'.lo (j + 1) ≤ (1 - 1 / 10 ^ m) * max (rungsSide c I'.lo false j) (rungsSide c I'.lo true j)
    rw [e1 j (by omega), e1 (j + 1) (by omega), e2 j (by omega), e3 j (by omega)]; exact hd j j1 j2) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

/-- **Longer side links that grow geometrically** (item (1) of the task, for rungs below the long links next to them): the longer link of gap `j` costs `q ^ j`, for any `q > 0`; the shorter one is any `σ j ≤ q ^ j / 2`, on any side `f j`; the rung `i` is any `r i ≤ q ^ i / (3 (1 + q))`; `s` and `t` lie in the first and the last column.
One gain for every `q`, every number `n ≥ 1` of gaps, all rungs, all shorter links and all sides. -/
theorem fanLong_geometric {n : ℕ} (hn : 1 ≤ n) {q θ : ℝ} {r σ : ℕ → ℝ} (hq : 0 < q) (hr : ∀ i, 0 < r i ∧ r i ≤ q ^ i / (3 * (1 + q))) (hσ : ∀ j, 0 < σ j ∧ σ j ≤ q ^ j / 2) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (f : ℕ → Bool) (b b' : Bool) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else q ^ j) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then q ^ j else σ j) ∧
      I.s = c b 0 ∧ I.t = c b' n ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 5098)) J ≤ min θ 2 - 1 / 10 ^ 5098 := by
  have p : ∀ j, 0 < q ^ j := fun j => pow_pos hq j
  refine fanLong_example (fun i => (hr i).1) (fun j => by split_ifs; exacts [p j, (hσ j).1]) (fun j => by split_ifs; exacts [(hσ j).1, p j]) h1 h2 b b' (Nat.zero_le n) le_rfl (fun h => by have := (Prod.mk.inj h).2; omega) 1 fun j _ _ => ?_
  have s1 := (hσ j).2
  have s2 : σ j ≤ q ^ j := by linarith [p j]
  have e : q ^ j / (3 * (1 + q)) + q ^ (j + 1) / (3 * (1 + q)) = q ^ j / 3 := by rw [pow_succ]; field_simp
  have key : r j + σ j + r (j + 1) ≤ (1 - 1 / 10 ^ 1) * q ^ j := by
    have := (hr j).2
    have := (hr (j + 1)).2
    have := p j
    norm_num
    linarith
  cases f j
  · simp only [Bool.false_eq_true, ite_false]
    rw [min_eq_left s2, max_eq_right s2]; exact key
  · simp only [ite_true]
    rw [min_eq_right s2, max_eq_left s2]; exact key

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLong
