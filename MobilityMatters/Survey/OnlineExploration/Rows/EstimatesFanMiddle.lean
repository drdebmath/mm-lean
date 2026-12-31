module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanGrow
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with the largest links in the middle, and two large gaps at one end

Hub task #7785 (continues `EstimatesFanGrow`, #7781), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All prices in the conditions are lower ends.

1. **Two scales, the large gap in the middle** (item (1) of the task, `fanMiddle_two_scales`), `5/3 ≤ ϑ ≤ 2`: gap `m` has a small ladder on both sides.  Its longer link and the two rungs next to it may have any prices.
   The other links are at most `M D`, and the longer link of each gap is at least `D`.  The ratio is at most `min(ϑ, 2) - 10^-fanSizesExp (14 M)`: the gain depends on `M` only, not on the length, on the large link, or on `s` and `t`.
   * `fanMiddle_large_gaps`: any number of large gaps, anywhere.  This is `fanSizes_ratio` without the upper bound on the longer links.
   * `fanMiddle_metric_ratio`: the general form.  Rungs and side links may have any prices, if their two ends have distance at most `M D`.
   * `fanMiddle_replace`, in any graph: a link that is dearer than `θ` times a way between its ends may be given a lower price; a plan for the new prices gives a plan with the same ratio for the old ones.
2. **Two large gaps at one end** (item (2)), `5/3 ≤ ϑ ≤ 2`: `fanMiddle_scales` is `fanGrow_scales` without the condition on rung `0`, with gain `1 / (10¹⁸⁵ C²)`; nothing is asked of the rungs `0, …, K - 1`.  `fanMiddle_scales_turned` has the large gaps first and the small ladder after them.
3. **One long gap for all `ϑ ≤ 4`** (a part of item (3)): `fanMiddle_gap_ratio` gives the ratio `8/5` for one rule, if all side links but the long one are light against the long link and against all rungs on one side of the gap.
   This contains the range `2 < ϑ < 941/251`.  For `5/3 ≤ ϑ ≤ 2` such ladders already had a gain (`fanSides_ratio_heavy`, one heavy gap); new there is only the constant.
   It follows from `fanMiddle_groups`, for any graph whose nodes form three groups with light walks inside.

## Proof

*Item 1.*  From either side of the large gap the robot walks the detour (a rung, the short link, a rung) instead of the long link.  It never uses the long link and never needs its true weight, so the long link can be given the price `2 M D` in the plan.  `fanSizes_plan` (#7753) applies to the new prices.

*Three groups.*  The robot sees all links at its own group for a light price, takes the cheapest link to one of the other groups, and then knows the prices of all links between groups.
If the exit lies in the group of the start, it goes to the nearest group.  Otherwise it goes to the third group, unless the way there costs more than `3/2` of the way to the group of the exit.  By a count of the steps between the groups (parity) it pays at most `3/2` of each offline walk, plus light ways.

*Item 2.*  If the exit is not the last corner, or the start is near it, `fanGrow_corner` applies.  If all four last links are heavy, `fanGrow_exit_ladder` applies.  In the other cases one long gap is left, or rung `K - 1` is light; both have three light groups.

No theorem here rests on a computation; no search was run for this task.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`.

| source | Lean | status |
|---|---|---|
| (none) a walk with replaced steps | `fanMiddleSub` | DEFINED |
| (none) its nodes, beginnings, ends, price | `fanMiddle_sub_head`, `fanMiddle_sub_mem`, `fanMiddle_sub_prefix`, `fanMiddle_sub_way`, `fanMiddle_sub_weight` | PROVED (hypotheses: for the last two a way for each link; for the last also its price) |
| (none) new prices for some links | `fanMiddleCut` | DEFINED |
| (none) **dear links may be made cheaper**, any graph | `fanMiddle_replace` | PROVED (hypotheses: `1 ≤ θ`, `0 ≤ β`, positive; each link in `R` has a way with `θ` times its price at most `Λ`, and `Λ` is at most the price of the link; a plan with ratio `β` for the new prices) |
| (none) distance at most `R` | `FanMiddleNear` | DEFINED |
| (none) ways back, joined, one link | `FanMiddleNear.symm`, `FanMiddleNear.trans`, `fanMiddle_near_link` | PROVED (hypotheses: the ways; a link of price at most `R`) |
| (none) **the plan for links that are short in the metric** | `fanMiddle_metric_plan` | PROVED (hypotheses: ladder on nodes `Fin n`, `5/3 ≤ θ ≤ 2`, positive, `M ≥ 1`, `D > 0`; between the columns of the two ends: longer links at least `D`, ends of each rung and side link at distance at most `M D`) |
| (none) the ratio for it | `fanMiddle_metric_ratio` | PROVED (the same hypotheses, ladder on all nodes) |
| (none) **any number of large gaps** (item (1)) | `fanMiddle_large_gaps` | PROVED (hypotheses: ladder on all nodes, `5/3 ≤ ϑ ≤ 2`, `M ≥ 1`, `D > 0`; between the columns of `s` and `t`: longer links at least `D`, shorter links and rungs at most `M D`) |
| (none) **two scales, the large gap in the middle** (item (1)) | `fanMiddle_two_scales` | PROVED (hypotheses: ladder on all nodes, `5/3 ≤ ϑ ≤ 2`, `M ≥ 1`, `D > 0`, `1 ≤ m`, `m + 2 ≤ K`; longer links at least `D`; side links outside gap `m`, the shorter link of gap `m` and the rungs except `m`, `m + 1` at most `M D`) |
| (none) its instances | `fanMiddle_example` | PROVED (hypotheses: `1 ≤ m`, `m + 2 ≤ n`, `M ≥ 1`, `L ≥ 1`, rungs `> 0` and at most `M` except `m`, `m + 1`, shorter links in `(0, 1]`, `5/3 ≤ θ ≤ 2`, two different nodes) |
| (none) closed walks and ways in a group | `fanMiddle_closed`, `fanMiddle_route` | PROVED (hypotheses: a walk and one of its nodes; for the second positive prices, `FanMiddleSpines`, two nodes of one group) |
| (none) light groups; a walk so far | `FanMiddleSpines`, `FanMiddleAt` | DEFINED |
| (none) the walk goes on, or ends | `FanMiddleAt.step`, `FanMiddleAt.finish` | PROVED (hypotheses: positive prices, `FanMiddleSpines`, `FanMiddleAt`; a link from its group; or the exit in its group and all groups visited) |
| (none) **two looks**, any graph | `fanMiddle_two_looks`, `fanMiddle_core` | PROVED (hypotheses: positive, `lam > 0`, a tour, a first walk; choices `Φ` or `R` that exist and depend only on what is seen, and lead to a tour of the stated price; for the second also `FanMiddleSpines`) |
| (none) steps between groups | `fanMiddleCount` | DEFINED |
| (none) their links, price, parity and order | `fanMiddle_count_link`, `fanMiddle_count_price`, `fanMiddle_count_cut`, `fanMiddle_count_ge`, `fanMiddle_count_comm`, `fanMiddle_times` | PROVED (hypotheses: a walk, three different groups, least prices between them; for `fanMiddle_count_ge` a node inside and one outside) |
| (none) the cheapest link between two groups; the third group | `fanMiddle_val`, `fanMiddle_third` | PROVED (hypotheses: positive prices; two different groups) |
| (none) the exit in the group of the start, or in another one | `fanMiddle_same`, `fanMiddle_apart` | PROVED (hypotheses: positive, `lam > 0`, a tour, `FanMiddleSpines` for the upper ends, each tour at least `130 lam`, no empty group) |
| (none) **three light groups**, any graph | `fanMiddle_groups` | PROVED (hypotheses: `θ ≤ 4`, positive, a tour, `δ > 0`, a walk of price at most `δ` through each group, no empty group, each tour at least `2000 δ`) |
| (none) groups in a ladder | `fanMiddleLab` | DEFINED |
| (none) the same for ladders | `fanMiddle_lab`, `fanMiddle_ladder` | PROVED (hypotheses: ladder; for the second those of `fanMiddle_groups`, by places) |
| (none) **one long gap** | `fanMiddle_gap_plan` | PROVED (hypotheses: ladder, `m < K`, `θ ≤ 4`, positive, `δ > 0`, all links on side `a` together at most `δ`, those on the other side except gap `m` too, each tour at least `2000 δ`) |
| (none) the price of a tour | `fanMiddle_pay`, `fanMiddle_heavy`, `fanMiddle_heavy_right` | PROVED (hypotheses: positive, a walk and a link it uses; for the others a ladder, `m < K`, the long link and all rungs on the left, or on the right, at least `X`) |
| (none) a plan with ratio `8/5` as a gain | `fanMiddle_gain` | PROVED (hypotheses: `5/3 ≤ θ`, positive, each tour at least `T`, the plan) |
| (none) the exit in the corner, rung `K - 1` light | `fanMiddle_corner_plan` | PROVED (hypotheses: ladder with at least three columns, `θ ≤ 4`, positive, `δ > 0`, the named light links together at most `δ`, each tour at least `2000 δ`; it holds for any exit) |
| (none) **two large gaps at the end** (item (2)) | `fanMiddle_scales_plan`, `fanMiddle_scales` | PROVED (hypotheses: ladder, for the ratio on all nodes, `K ≥ 2`, `C ≥ 1`, `5/3 ≤ θ ≤ 2`, positive, `f` names the shorter links; the longer link of gap `K - 2` at most `C` times that of gap `K - 1`, rung `K` at least `1 / C` times it, the side links before at most `1 / (10⁶ C)` times it) |
| (none) **the turned case** (item (2)) | `fanMiddle_scales_turned` | PROVED (the same, read from right to left: gap `0` for gap `K - 1`, gap `1` for gap `K - 2`, rung `0` for rung `K`) |
| (none) the rule for the ratio `8/5` | `fanMiddleRule` | DEFINED |
| (none) its ratio | `fanMiddle_rule` | PROVED (hypothesis: a plan with ratio `8/5`) |
| (none) **one long gap, `ϑ ≤ 4`** (part of item (3)) | `fanMiddle_gap_ratio` | PROVED (hypotheses: ladder on all nodes, `m < K`, `ϑ ≤ 4`, all side links but the long one together at most `S`; the long link and all rungs on one side of the gap at least `2000 S`) |
| (none) its instances | `fanMiddle_gap_example` | PROVED (hypotheses: `m < n`, `L ≥ 1`, `ε > 0`, `4000 n ε ≤ 1`, rungs at least `1`, `1 ≤ θ ≤ 4`, two different nodes) |
| (none) a family on which the ratio of every strategy tends to `min(ϑ, 2)` (item (3)) | none | NOT STATED: not found, and not excluded outside the classes above |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Small ladders with links of very different sizes on both sides of the large gap**, each with a light rung.  Then the long link is never used, and the question is the one for the small ladders alone; item 1 answers it for longer links within a factor `M` and links with short detours.
   In particular longer links that grow to the middle and then shrink, `q ^ min(j, K - j)`, with rungs of the same size, are open.
2. The gain of item 1 falls very fast with `M` (`fanSizesExp`), and no absolute constant is known there.  Dear rungs in several columns next to each other are covered only as far as the detours stay below `M D`.
3. Item 2: a last rung below `1 / C` times the longer link before it; a gap `K - 2` more than `C` times as long as gap `K - 1`; three or more large gaps at the end that `fanGrow_ratio` does not cover; `K ≤ 1`.
4. **`ϑ > 2`**: only one long gap, with a light shorter link in it, and one of the two small ladders without a light rung.  Growing links (item (1) of #7781), several large gaps, item 1 and item 2 are open for `ϑ > 2`.
5. `ϑ < 5/3` for items 1 and 2; graphs that are not ladders, except for `fanMiddle_replace`, `fanMiddle_two_looks`, `fanMiddle_core` and `fanMiddle_groups`; randomised algorithms; lower bounds.

The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMiddle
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

/-! ## A dear link is replaced by its detour -/

section Replace

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ β : ℝ} {g e : V}

/-- Each step from `a` to `b` of a walk is replaced by a way over the nodes `m a b`. -/
def fanMiddleSub (m : V → V → List V) : List V → List V
  | a :: b :: l => a :: (m a b ++ fanMiddleSub m (b :: l))
  | [a] => [a]
  | [] => []

/-- The first node stays. -/
theorem fanMiddle_sub_head (m : V → V → List V) (a : V) (l : List V) : ∃ T, fanMiddleSub m (a :: l) = a :: T := by
  cases l <;> exact ⟨_, rfl⟩

/-- No node is lost. -/
theorem fanMiddle_sub_mem (m : V → V → List V) {v : V} : ∀ l : List V, v ∈ l → v ∈ fanMiddleSub m l
  | [], h => h
  | [_], h => h
  | a :: b :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (fanMiddle_sub_mem m (b :: l) h))

/-- A beginning stays a beginning. -/
theorem fanMiddle_sub_prefix (m : V → V → List V) : ∀ p q : List V, p <+: q → fanMiddleSub m p <+: fanMiddleSub m q
  | [], _, _ => List.nil_prefix
  | [a], q, h => by
    obtain ⟨t, rfl⟩ := h
    obtain ⟨T, hT⟩ := fanMiddle_sub_head m a t
    rw [List.singleton_append, hT]
    exact ⟨T, rfl⟩
  | a :: b :: l, q, h => by
    obtain ⟨t, rfl⟩ := h
    obtain ⟨s, hs⟩ := fanMiddle_sub_prefix m (b :: l) (b :: l ++ t) ⟨t, rfl⟩
    refine ⟨s, ?_⟩
    change a :: (m a b ++ fanMiddleSub m (b :: l)) ++ s = a :: (m a b ++ fanMiddleSub m (b :: l ++ t))
    rw [← hs, List.cons_append, List.append_assoc]

/-- The new walk has the same ends. -/
theorem fanMiddle_sub_way {m : V → V → List V} (hm : ∀ a b, BranchLink G B a b → LooksWay G B a b (a :: (m a b ++ [b]))) : ∀ (l : List V) (g e : V), LooksWay G B g e l → LooksWay G B g e (fanMiddleSub m l)
  | [], _, _, hl => by have := hl.head; simp at this
  | [_], _, _, hl => hl
  | a :: b :: l, g, e, hl => by
    obtain rfl : a = g := by have := hl.head; simpa using this
    have hc := hl.chain
    rw [List.isChain_cons_cons] at hc
    have ht : LooksWay G B b e (b :: l) := ⟨rfl, by have := hl.last; rwa [List.getLast?_cons_cons] at this, hc.2, fun v hv => hl.sub v (List.mem_cons_of_mem _ hv)⟩
    have h1 := (hm a b hc.1).glue (fanMiddle_sub_way hm (b :: l) b e ht)
    rw [← List.cons_append, List.dropLast_concat] at h1
    exact h1

/-- The price of the new walk. -/
theorem fanMiddle_sub_weight {m : V → V → List V} {w φ : Sym2 V → ℝ} (hm : ∀ a b, BranchLink G B a b → walkWeight w (a :: (m a b ++ [b])) ≤ φ s(a, b)) : ∀ l : List V, l.IsChain (BranchLink G B) → walkWeight w (fanMiddleSub m l) ≤ walkWeight φ l
  | [], _ => by simp [fanMiddleSub, walkWeight]
  | [_], _ => by simp [fanMiddleSub, walkWeight]
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := fanMiddle_sub_weight hm (b :: l) h.2
    obtain ⟨T, hT⟩ := fanMiddle_sub_head m b l
    have e1 : fanMiddleSub m (a :: b :: l) = (a :: m a b) ++ b :: T := by
      change a :: (m a b ++ fanMiddleSub m (b :: l)) = _
      rw [hT]; rfl
    have e2 : walkWeight φ (a :: b :: l) = φ s(a, b) + walkWeight φ (b :: l) := rfl
    rw [e1, modes_append_weight w (a :: m a b) T b, e2, ← hT]
    exact add_le_add (hm a b h.1) ih

open Classical in
/-- The prices with a new price `Λ` for the links in `R`. -/
noncomputable def fanMiddleCut (R : Sym2 V → Prop) (Λ w : Sym2 V → ℝ) (E : Sym2 V) : ℝ := if R E then Λ E else w E

/-- **Dear links may be made cheaper**, in any graph.  Each link in `R` has a way between its ends whose lower price, times `θ`, is at most `Λ`, and `Λ` is at most the lower price of the link.  A plan for the lower prices with `Λ` on `R` gives a plan with the same ratio for the true lower prices.
The robot replaces each step over a link in `R` by the way.  It never uses these links, and it never needs their true weights. -/
theorem fanMiddle_replace (hθ : 1 ≤ θ) (hβ : 0 ≤ β) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {R : Sym2 V → Prop} {Λ : Sym2 V → ℝ}
    (hR : ∀ a b, BranchLink G B a b → R s(a, b) → (∃ l, LooksWay G B a b l ∧ θ * walkWeight lo l ≤ Λ s(a, b)) ∧ Λ s(a, b) ≤ lo s(a, b))
    (h : ∃ W, ModesPlan G (ChordsOk G B (fanMiddleCut R Λ lo) θ) B g e β W) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e β W := by
  classical
  obtain ⟨W, w1, w2, w3⟩ := h
  have hm : ∀ a b, ∃ m : List V, BranchLink G B a b → LooksWay G B a b (a :: (m ++ [b])) ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w (a :: (m ++ [b])) ≤ fanMiddleCut R Λ w s(a, b) := fun a b => by
    by_cases hl : BranchLink G B a b
    swap
    · exact ⟨[], fun h => absurd h hl⟩
    by_cases r : R s(a, b)
    · obtain ⟨⟨l, l1, l2⟩, -⟩ := hR a b hl r
      obtain ⟨m, rfl⟩ : ∃ m, l = a :: (m ++ [b]) := by
        obtain ⟨T, hT⟩ := List.getLast?_eq_some_iff.1 l1.last
        cases T with
        | nil =>
          have := l1.head
          rw [hT] at this
          exact absurd (by simpa using this) hl.1.ne'
        | cons a' m =>
          have := l1.head
          rw [hT] at this
          obtain rfl : a' = a := by simpa using this
          exact ⟨m, hT⟩
      refine ⟨m, fun _ => ⟨l1, fun w hw => ?_⟩⟩
      rw [fanMiddleCut, ite_eq_left r]
      exact (walkWeight_le_mul (fun x y h => (hw x y h).2) _ l1.chain).trans l2
    · refine ⟨[], fun _ => ⟨rungs_pair hl, fun w _ => ?_⟩⟩
      rw [fanMiddleCut, ite_eq_right r]
      exact (rungs_pair_weight w a b).le
  choose m m1 using hm
  have way : ∀ w, LooksWay G B g e (fanMiddleSub m (W w)) := fun w => fanMiddle_sub_way (fun a b h => (m1 a b h).1) _ _ _ (looks_way (w2 w))
  refine ⟨fun w => fanMiddleSub m (W (fanMiddleCut R Λ w)), fun w w' => ?_, fun w => (way _).tour fun v hv => fanMiddle_sub_mem m _ (((w2 _).mem v).2 hv), fun w hw Z hZ => ?_⟩
  · rcases w1 (fanMiddleCut R Λ w) (fanMiddleCut R Λ w') with h | ⟨p, E, p1, p2, ⟨x, x1, x2⟩, p3⟩
    · exact Or.inl (congrArg _ h)
    · refine Or.inr ⟨fanMiddleSub m p, E, fanMiddle_sub_prefix m _ _ p1, fanMiddle_sub_prefix m _ _ p2, ⟨x, fanMiddle_sub_mem m _ x1, x2⟩, fun h => p3 ?_⟩
      unfold fanMiddleCut
      split_ifs
      · rfl
      · exact h
  · have ok : ChordsOk G B (fanMiddleCut R Λ lo) θ (fanMiddleCut R Λ w) := fun a b hl => by
      unfold fanMiddleCut
      split_ifs with r
      · obtain ⟨⟨l, l1, l2⟩, -⟩ := hR a b hl r
        have h0 : 0 ≤ Λ s(a, b) := (mul_nonneg (by linarith) (fanLadders_nonneg hlo l1.chain)).trans l2
        exact ⟨le_rfl, le_mul_of_one_le_left h0 hθ⟩
      · exact hw a b hl
    have a1 := fanMiddle_sub_weight (fun a b h => (m1 a b h).2 w hw) _ (w2 (fanMiddleCut R Λ w)).chain
    have a2 := w3 _ ok Z hZ
    have a3 := walkWeight_le_mul (f := fanMiddleCut R Λ w) (g := w) (c := 1) (fun a b hl => by
      rw [one_mul]; unfold fanMiddleCut
      split_ifs with r
      · exact (hR a b hl r).2.trans (hw a b hl).1
      · exact le_rfl) Z hZ.chain
    rw [one_mul] at a3
    exact a1.trans (a2.trans (mul_le_mul_of_nonneg_left a3 hβ))

end Replace

/-! ## Ladders whose links are short in the metric -/

section Metric

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ D : ℝ} {K M x y : ℕ}

/-- The two nodes `p` and `q` are joined by a way of lower price at most `R`. -/
def FanMiddleNear (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (R : ℝ) (p q : V) : Prop := ∃ l, LooksWay G B p q l ∧ walkWeight lo l ≤ R

/-- The way back. -/
theorem FanMiddleNear.symm {R : ℝ} {p q : V} (h : FanMiddleNear G B lo R p q) : FanMiddleNear G B lo R q p := by
  obtain ⟨l, l1, l2⟩ := h
  exact ⟨_, ladders_reverse l1, by rwa [looks_reverse]⟩

/-- Two ways after each other. -/
theorem FanMiddleNear.trans {R R' : ℝ} {p q r : V} (h : FanMiddleNear G B lo R p q) (h' : FanMiddleNear G B lo R' q r) : FanMiddleNear G B lo (R + R') p r := by
  obtain ⟨l, l1, l2⟩ := h
  obtain ⟨l', l3, l4⟩ := h'
  obtain ⟨N, n1, -, n3, -⟩ := fanGrow_glue l1 l3
  exact ⟨N, n1, by rw [n3]; exact add_le_add l2 l4⟩

/-- One link. -/
theorem fanMiddle_near_link {R : ℝ} {p q : V} (h : BranchLink G B p q) (hR : lo s(p, q) ≤ R) : FanMiddleNear G B lo R p q := ⟨_, rungs_pair h, by rwa [rungs_pair_weight]⟩

/-- **The plan**: between the columns of the two ends every longer side link is at least `D`, and the two ends of every rung and side link have distance at most `M D`.  The links themselves may have any price. -/
theorem fanMiddle_metric_plan {n : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)} {lo : Sym2 (Fin n) → ℝ} {c : Bool → ℕ → Fin n} (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hM : 1 ≤ M) (hx : x ≤ K) (hy : y ≤ K) (hD : 0 < D)
    (hl : ∀ j, min x y ≤ j → j < max x y → D ≤ max (rungsSide c lo false j) (rungsSide c lo true j) ∧ ∀ a, FanMiddleNear G B lo (M * D) (c a j) (c a (j + 1)))
    (hr : ∀ j, min x y ≤ j → j ≤ max x y → FanMiddleNear G B lo (M * D) (c false j) (c true j)) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ fanSizesExp (2 * M)) W := by
  classical
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have MD : D ≤ M * D := le_mul_of_one_le_left hD.le M1
  obtain ⟨R, hR⟩ : ∃ R : Sym2 (Fin n) → Prop, R = fun E => 2 * (M * D) < lo E ∧ ∀ p q, E = s(p, q) → FanMiddleNear G B lo (M * D) p q := ⟨_, rfl⟩
  have key : ∀ p q, FanMiddleNear G B lo (M * D) p q → fanMiddleCut R (fun _ => 2 * (M * D)) lo s(p, q) = min (lo s(p, q)) (2 * (M * D)) := fun p q h => by
    unfold fanMiddleCut
    by_cases k : 2 * (M * D) < lo s(p, q)
    · rw [ite_eq_left, min_eq_right k.le]
      rw [hR]
      refine ⟨k, fun p' q' h' => ?_⟩
      rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h, h.symm]
    · rw [ite_eq_right, min_eq_left (not_lt.1 k)]
      rw [hR]; exact fun h => k h.1
  have e0 : ((2 * M : ℕ) : ℝ) * D = 2 * (M * D) := by push_cast; ring
  have hE : (1 : ℝ) / 10 ^ fanSizesExp (2 * M) < 1 := fanLight_exp_lt (by unfold fanSizesExp; omega)
  refine fanMiddle_replace (R := R) (Λ := fun _ => 2 * (M * D)) (by linarith) (by linarith) hlo (fun p q _ hr => ?_) ?_
  · rw [hR] at hr
    obtain ⟨l, l1, l2⟩ := hr.2 p q rfl
    exact ⟨⟨l, l1, mul_le_mul h2 l2 (fanLadders_nonneg hlo l1.chain) (by norm_num)⟩, hr.1.le⟩
  · have s1 : ∀ j, min x y ≤ j → j < max x y → D ≤ max (rungsSide c (fanMiddleCut R (fun _ => 2 * (M * D)) lo) false j) (rungsSide c (fanMiddleCut R (fun _ => 2 * (M * D)) lo) true j) ∧
        max (rungsSide c (fanMiddleCut R (fun _ => 2 * (M * D)) lo) false j) (rungsSide c (fanMiddleCut R (fun _ => 2 * (M * D)) lo) true j) ≤ ((2 * M : ℕ) : ℝ) * D := fun j j1 j2 => by
      obtain ⟨d1, d2⟩ := hl j j1 j2
      rw [e0]
      simp only [rungsSide] at d1 ⊢
      rw [key _ _ (d2 false), key _ _ (d2 true)]
      refine ⟨?_, max_le (min_le_right _ _) (min_le_right _ _)⟩
      rcases le_max_iff.1 d1 with d | d
      · exact le_max_of_le_left (le_min d (by linarith))
      · exact le_max_of_le_right (le_min d (by linarith))
    have s2 : ∀ j, min x y ≤ j → j ≤ max x y → rungsRung c (fanMiddleCut R (fun _ => 2 * (M * D)) lo) j ≤ ((2 * M : ℕ) : ℝ) * D := fun j j1 j2 => by
      rw [e0]
      simp only [rungsRung]
      rw [key _ _ (hr j j1 j2)]
      exact min_le_right _ _
    have s3 := fanLight_sides s1 s2
    refine fanSizes_plan H h1 h2 (fun p q h => ?_) (by omega) hx hy hD s3 b b'
    unfold fanMiddleCut
    split_ifs
    exacts [by linarith, hlo p q h]

end Metric

/-! ## Three groups of nodes with light ways inside -/

section Groups

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo ν w : Sym2 V → ℝ} {grp : V → Fin 3} {θ β lam C : ℝ} {g e : V} {π : List V} {i j o x y : Fin 3} {S : Fin 3 → Prop}

omit [DecidableEq V] in
/-- From any node of a walk there is a closed walk through all its nodes, at twice the price. -/
theorem fanMiddle_closed {p q v : V} {s : List V} (h : LooksWay G B p q s) (hv : v ∈ s) : ∃ l, LooksWay G B v v l ∧ (∀ u ∈ s, u ∈ l) ∧ ∀ w, walkWeight w l = 2 * walkWeight w s := by
  obtain ⟨l₁, l₂, a1, a2, a3, a4⟩ := fanGrow_split h hv
  obtain ⟨M, m1, -, m3, m4⟩ := fanGrow_glue a2 (ladders_reverse a2)
  obtain ⟨N, n1, -, n3, n4⟩ := fanGrow_glue (ladders_reverse a1) a1
  obtain ⟨L, k1, -, k3, k4⟩ := fanGrow_glue m1 n1
  refine ⟨L, k1, fun u hu => ?_, fun w => ?_⟩
  · rw [k4, m4, n4]
    rcases (a4 u).1 hu with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inl h)
  · rw [k3, m3, n3, a3, looks_reverse, looks_reverse]; ring

/-- **Light groups**: for each of the three groups there is a walk through all its nodes; forth and back it costs at most `lam`. -/
def FanMiddleSpines (G : SimpleGraph V) (B : Finset V) (ν : Sym2 V → ℝ) (grp : V → Fin 3) (lam : ℝ) : Prop :=
  ∀ i, ∃ s p q, LooksWay G B p q s ∧ (∀ v ∈ B, grp v = i → v ∈ s) ∧ 2 * walkWeight ν s ≤ lam

/-- A walk from `g` that begins with `π`, ends in the group `i`, visits all nodes of the groups in `S`, and costs at most `C`. -/
def FanMiddleAt (G : SimpleGraph V) (B : Finset V) (ν : Sym2 V → ℝ) (grp : V → Fin 3) (g : V) (π : List V) (i : Fin 3) (S : Fin 3 → Prop) (C : ℝ) : Prop :=
  ∃ M u, LooksWay G B g u M ∧ π <+: M ∧ grp u = i ∧ (∀ v ∈ B, S (grp v) → v ∈ M) ∧ walkWeight ν M ≤ C

omit [DecidableEq V] in
/-- A way inside a group. -/
theorem fanMiddle_route (hν : ∀ a b, BranchLink G B a b → 0 < ν s(a, b)) (sp : FanMiddleSpines G B ν grp lam) {u v : V} (hu : u ∈ B) (hv : v ∈ B) (h : grp u = grp v) : ∃ l, LooksWay G B u v l ∧ walkWeight ν l ≤ lam := by
  obtain ⟨s, p, q, s1, s2, s3⟩ := sp (grp v)
  obtain ⟨l, l1, l2, l3⟩ := fanMiddle_closed s1 (s2 u hu h)
  obtain ⟨l₁, l₂, a1, a2, a3, -⟩ := fanGrow_split l1 (l2 v (s2 v hv rfl))
  have := a3 ν
  have := l3 ν
  have := fanLadders_nonneg hν a2.chain
  exact ⟨l₁, a1, by linarith⟩

omit [DecidableEq V] in
/-- The walk goes on over one link and through the next group. -/
theorem FanMiddleAt.step (hν : ∀ a b, BranchLink G B a b → 0 < ν s(a, b)) (sp : FanMiddleSpines G B ν grp lam) (h : FanMiddleAt G B ν grp g π i S C) {a b : V} (hl : BranchLink G B a b) (ha : grp a = i) (hb : grp b = j) {r : ℝ} (hr : ν s(a, b) = r) :
    FanMiddleAt G B ν grp g π j (fun k => S k ∨ k = j) (C + r + 2 * lam) := by
  obtain ⟨M, u, m1, m2, m3, m4, m5⟩ := h
  obtain ⟨l, l1, l2⟩ := fanMiddle_route hν sp (m1.sub u (List.mem_of_mem_getLast? m1.last)) hl.2.1 (m3.trans ha.symm)
  obtain ⟨s, p, q, s1, s2, s3⟩ := sp j
  obtain ⟨t, t1, t2, t3⟩ := fanMiddle_closed s1 (s2 b hl.2.2 hb)
  obtain ⟨N₁, a1, a2, a3, a4⟩ := fanGrow_glue m1 l1
  obtain ⟨N₂, b1, b2, b3, b4⟩ := fanGrow_glue a1 (rungs_pair hl)
  obtain ⟨N₃, c1, c2, c3, c4⟩ := fanGrow_glue b1 t1
  refine ⟨N₃, b, c1, m2.trans (a2.trans (b2.trans c2)), hb, fun v hv hS => ?_, ?_⟩
  · rw [c4, b4, a4]
    rcases hS with h | h
    · exact Or.inl (Or.inl (Or.inl (m4 v hv h)))
    · exact Or.inr (t2 v (s2 v hv h))
  · rw [c3, b3, a3, rungs_pair_weight, t3, hr]; linarith

omit [DecidableEq V] in
/-- The walk ends at the exit. -/
theorem FanMiddleAt.finish (hν : ∀ a b, BranchLink G B a b → 0 < ν s(a, b)) (sp : FanMiddleSpines G B ν grp lam) (h : FanMiddleAt G B ν grp g π (grp e) S C) (he : e ∈ B) (hS : ∀ k, S k) :
    ∃ T, ModesTour G B g e T ∧ π <+: T ∧ walkWeight ν T ≤ C + lam := by
  obtain ⟨M, u, m1, m2, m3, m4, m5⟩ := h
  obtain ⟨l, l1, l2⟩ := fanMiddle_route hν sp (m1.sub u (List.mem_of_mem_getLast? m1.last)) he m3
  obtain ⟨N, a1, a2, a3, a4⟩ := fanGrow_glue m1 l1
  exact ⟨N, a1.tour fun v hv => (a4 v).2 (Or.inl (m4 v hv (hS _))), m2.trans a2, by rw [a3]; linarith⟩

/-- **Two looks**, in any graph.  The robot follows `π₁`, chooses a longer beginning `A` from what it has seen there (`Φ`), follows it, and then takes a nearly cheapest tour that begins with `A`, where links it has not seen count with their upper ends. -/
theorem fanMiddle_two_looks (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hlam : 0 < lam) {P : List V} (hP : ModesTour G B g e P) {π₁ : List V} (hπ : ∃ u, LooksWay G B g u π₁) (Φ : (Sym2 V → ℝ) → List V → Prop)
    (h1 : ∀ w, ChordsOk G B lo θ w → ∃ A, (π₁ <+: A ∧ ∃ u, LooksWay G B g u A) ∧ Φ (chordsSeen π₁ (fun E => θ * lo E) w) A)
    (h2 : ∀ w, ChordsOk G B lo θ w → ∀ A, π₁ <+: A → Φ (chordsSeen π₁ (fun E => θ * lo E) w) A → ∀ Z, ModesTour G B g e Z → ∃ T, ModesTour G B g e T ∧ A <+: T ∧ walkWeight (chordsSeen A (fun E => θ * lo E) w) T + lam ≤ β * walkWeight w Z) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e β W := by
  classical
  have hA : ∀ ν, ∃ A, (π₁ <+: A ∧ ∃ u, LooksWay G B g u A) ∧ ((∃ A', (π₁ <+: A' ∧ ∃ u, LooksWay G B g u A') ∧ Φ ν A') → Φ ν A) := fun ν => by
    by_cases h : ∃ A', (π₁ <+: A' ∧ ∃ u, LooksWay G B g u A') ∧ Φ ν A'
    · obtain ⟨A', a1, a2⟩ := h
      exact ⟨A', a1, fun _ => a2⟩
    · exact ⟨π₁, ⟨List.prefix_rfl, hπ⟩, fun h' => absurd h' h⟩
  have hF : ∀ (A : List V) (ν : Sym2 V → ℝ), ∃ T, (∃ u, LooksWay G B g u A) → ModesTour G B g e T ∧ A <+: T ∧ ((∀ a b, BranchLink G B a b → 0 < ν s(a, b)) → ∀ T', ModesTour G B g e T' → A <+: T' → walkWeight ν T ≤ walkWeight ν T' + lam) := fun A ν => by
    by_cases hu : ∃ u, LooksWay G B g u A
    swap
    · exact ⟨[], fun h => absurd h hu⟩
    obtain ⟨u, u1⟩ := hu
    obtain ⟨l₁, l₂, a1, -, -, -⟩ := fanGrow_split (looks_way hP) ((hP.mem u).2 (u1.sub u (List.mem_of_mem_getLast? u1.last)))
    obtain ⟨N, n1, n2, -, -⟩ := fanGrow_glue u1 (ladders_reverse a1)
    obtain ⟨T, t1, t2, -, t4⟩ := fanGrow_glue n1 (looks_way hP)
    have t5 : ModesTour G B g e T := t1.tour fun v hv => (t4 v).2 (Or.inr ((hP.mem v).2 hv))
    by_cases pos : ∀ a b, BranchLink G B a b → 0 < ν s(a, b)
    swap
    · exact ⟨T, fun _ => ⟨t5, n2.trans t2, fun h => absurd h pos⟩⟩
    have bd : BddBelow {r | ∃ T, (ModesTour G B g e T ∧ A <+: T) ∧ walkWeight ν T = r} := ⟨0, by
      rintro _ ⟨T, ⟨h, -⟩, rfl⟩; exact fanLadders_nonneg pos h.chain⟩
    obtain ⟨_, ⟨T', ⟨b1, b2⟩, rfl⟩, b3⟩ := exists_lt_of_csInf_lt (s := {r | ∃ T, (ModesTour G B g e T ∧ A <+: T) ∧ walkWeight ν T = r}) ⟨_, T, ⟨t5, n2.trans t2⟩, rfl⟩ (lt_add_of_pos_right _ hlam)
    exact ⟨T', fun _ => ⟨b1, b2, fun _ T'' c1 c2 => b3.le.trans (add_le_add (csInf_le bd ⟨T'', ⟨c1, c2⟩, rfl⟩) le_rfl)⟩⟩
  choose A a1 a2 using hA
  choose F f1 using hF
  have seen : ∀ (l : List V) (w w' : Sym2 V → ℝ), (∀ E, (∃ x ∈ l, x ∈ E) → w E = w' E) → chordsSeen l (fun E => θ * lo E) w = chordsSeen l (fun E => θ * lo E) w' := fun l w w' h => by
    funext E
    unfold chordsSeen
    split_ifs with k
    · exact h E k
    · rfl
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : (Sym2 V → ℝ) → Sym2 V → ℝ, s₁ = chordsSeen π₁ (fun E => θ * lo E) := ⟨_, rfl⟩
  have pre : ∀ w, A (s₁ w) <+: F (A (s₁ w)) (chordsSeen (A (s₁ w)) (fun E => θ * lo E) w) := fun w => (f1 _ _ (a1 _).2).2.1
  refine ⟨fun w => F (A (s₁ w)) (chordsSeen (A (s₁ w)) (fun E => θ * lo E) w), fun w w' => ?_, fun w => (f1 _ _ (a1 _).2).1, fun w hw Z hZ => ?_⟩
  · by_cases k1 : ∀ E, (∃ x ∈ π₁, x ∈ E) → w E = w' E
    · have e1 : s₁ w = s₁ w' := by rw [hs₁]; exact seen _ _ _ k1
      by_cases k2 : ∀ E, (∃ x ∈ A (s₁ w), x ∈ E) → w E = w' E
      · left
        rw [← e1, seen _ _ _ k2]
      · push Not at k2
        obtain ⟨E, k3, k4⟩ := k2
        exact Or.inr ⟨A (s₁ w), E, pre w, by rw [e1]; exact pre w', k3, k4⟩
    · push Not at k1
      obtain ⟨E, k3, k4⟩ := k1
      exact Or.inr ⟨π₁, E, (a1 _).1.trans (pre w), (a1 _).1.trans (pre w'), k3, k4⟩
  · have b1 := a2 (s₁ w) (by rw [hs₁]; exact h1 w hw)
    rw [hs₁] at b1
    obtain ⟨T, t1, t2, t3⟩ := h2 w hw _ (a1 _).1 b1 Z hZ
    have up : ∀ (l : List V) a b, BranchLink G B a b → w s(a, b) ≤ chordsSeen l (fun E => θ * lo E) w s(a, b) := fun l a b hl => by
      unfold chordsSeen
      split_ifs
      exacts [le_rfl, (hw a b hl).2]
    have b2 := (f1 (A (chordsSeen π₁ (fun E => θ * lo E) w)) (chordsSeen (A (chordsSeen π₁ (fun E => θ * lo E) w)) (fun E => θ * lo E) w) (a1 _).2)
    have b3 := b2.2.2 (fun a b hl => (hlo a b hl).trans_le ((hw a b hl).1.trans (up _ a b hl))) T t1 t2
    have b4 := walkWeight_le_mul (f := w) (g := chordsSeen (A (chordsSeen π₁ (fun E => θ * lo E) w)) (fun E => θ * lo E) w) (c := 1) (fun a b hl => by rw [one_mul]; exact up _ a b hl) _ b2.1.chain
    rw [hs₁]
    linarith

/-- **The first group is seen, then the next one.**  `R w a b` is the rule by which the robot chooses the link `a b` out of the group of `g`; it depends only on links at this group. -/
theorem fanMiddle_core (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hlam : 0 < lam) (hg : g ∈ B) {P : List V} (hP : ModesTour G B g e P) (sp : FanMiddleSpines G B (fun E => θ * lo E) grp lam) (R : (Sym2 V → ℝ) → V → V → Prop)
    (r1 : ∀ w, ChordsOk G B lo θ w → ∃ a b, BranchLink G B a b ∧ grp a = grp g ∧ R w a b)
    (r2 : ∀ w w', (∀ a b, BranchLink G B a b → grp a = grp g → w s(a, b) = w' s(a, b)) → ∀ a b, BranchLink G B a b → grp a = grp g → R w a b → R w' a b)
    (r3 : ∀ w, ChordsOk G B lo θ w → ∀ a b, BranchLink G B a b → grp a = grp g → R w a b → ∀ (ν : Sym2 V → ℝ) (A : List V), (∀ a b, BranchLink G B a b → 0 < ν s(a, b)) → FanMiddleSpines G B ν grp lam →
      (∀ a' b', BranchLink G B a' b' → grp a' = grp g ∨ grp a' = grp b → ν s(a', b') = w s(a', b')) → FanMiddleAt G B ν grp g A (grp b) (fun k => k = grp g ∨ k = grp b) (w s(a, b) + 3 * lam) →
      ∀ Z, ModesTour G B g e Z → ∃ T, ModesTour G B g e T ∧ A <+: T ∧ walkWeight ν T + lam ≤ β * walkWeight w Z) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e β W := by
  obtain ⟨s, p, q, s1, s2, s3⟩ := sp (grp g)
  obtain ⟨π₁, p1, p2, p3⟩ := fanMiddle_closed s1 (s2 g hg rfl)
  have low : ∀ (w : Sym2 V → ℝ), ChordsOk G B lo θ w → ∀ (l : List V) a b, BranchLink G B a b → w s(a, b) ≤ chordsSeen l (fun E => θ * lo E) w s(a, b) ∧ chordsSeen l (fun E => θ * lo E) w s(a, b) ≤ θ * lo s(a, b) := fun w hw l a b hl => by
    have := hw a b hl
    unfold chordsSeen
    split_ifs
    exacts [⟨le_rfl, this.2⟩, ⟨this.2, le_rfl⟩]
  have pos : ∀ (w : Sym2 V → ℝ), ChordsOk G B lo θ w → ∀ (l : List V) a b, BranchLink G B a b → 0 < chordsSeen l (fun E => θ * lo E) w s(a, b) := fun w hw l a b hl => (hlo a b hl).trans_le ((hw a b hl).1.trans (low w hw l a b hl).1)
  have sp' : ∀ (w : Sym2 V → ℝ), ChordsOk G B lo θ w → ∀ l : List V, FanMiddleSpines G B (chordsSeen l (fun E => θ * lo E) w) grp lam := fun w hw l i => by
    obtain ⟨s, p, q, s1, s2, s3⟩ := sp i
    have := walkWeight_le_mul (f := chordsSeen l (fun E => θ * lo E) w) (g := fun E => θ * lo E) (c := 1) (fun a b hl => by rw [one_mul]; exact (low w hw l a b hl).2) s s1.chain
    exact ⟨s, p, q, s1, s2, by linarith⟩
  have at1 : ∀ (w : Sym2 V → ℝ) (l : List V) a b, (∀ v ∈ B, grp v = grp a → v ∈ l) → BranchLink G B a b → chordsSeen l (fun E => θ * lo E) w s(a, b) = w s(a, b) := fun w l a b h hl => by
    unfold chordsSeen
    exact ite_eq_left ⟨a, h a hl.2.1 rfl, by simp⟩
  refine fanMiddle_two_looks hlo hlam hP ⟨g, p1⟩ (fun ν A => ∃ a b, BranchLink G B a b ∧ grp a = grp g ∧ R ν a b ∧ FanMiddleAt G B ν grp g A (grp b) (fun k => k = grp g ∨ k = grp b) (ν s(a, b) + 3 * lam) ∧
    ∃ u, LooksWay G B g u A ∧ grp u = grp b ∧ (∀ v ∈ B, grp v = grp g ∨ grp v = grp b → v ∈ A) ∧ walkWeight ν A ≤ ν s(a, b) + 3 * lam) (fun w hw => ?_) fun w hw A hA hΦ Z hZ => ?_
  · obtain ⟨a, b, hl, ha, hR⟩ := r1 w hw
    have st : FanMiddleAt G B (chordsSeen π₁ (fun E => θ * lo E) w) grp g π₁ (grp g) (fun k => k = grp g) lam := by
      refine ⟨π₁, g, p1, List.prefix_rfl, rfl, fun v hv h => p2 v (s2 v hv h), ?_⟩
      have := walkWeight_le_mul (f := chordsSeen π₁ (fun E => θ * lo E) w) (g := fun E => θ * lo E) (c := 1) (fun a b hl => by rw [one_mul]; exact (low w hw π₁ a b hl).2) π₁ p1.chain
      have := p3 (fun E => θ * lo E)
      linarith
    obtain ⟨A, u, m1, m2, m3, m4, m5⟩ := st.step (pos w hw _) (sp' w hw _) hl ha rfl rfl
    have m5' : walkWeight (chordsSeen π₁ (fun E => θ * lo E) w) A ≤ chordsSeen π₁ (fun E => θ * lo E) w s(a, b) + 3 * lam := by linarith
    refine ⟨A, ⟨m2, u, m1⟩, a, b, hl, ha, r2 w _ (fun a' b' hl' ha' => ?_) a b hl ha hR, ⟨A, u, m1, List.prefix_rfl, m3, m4, m5'⟩, u, m1, m3, m4, m5'⟩
    exact (at1 w π₁ a' b' (fun v hv h => p2 v (s2 v hv (h.trans ha'))) hl').symm
  · obtain ⟨a, b, hl, ha, hR, -, u, m1, m3, m4, m5⟩ := hΦ
    have in1 : ∀ v ∈ B, grp v = grp g → v ∈ π₁ := fun v hv h => p2 v (s2 v hv h)
    have eab : chordsSeen π₁ (fun E => θ * lo E) w s(a, b) = w s(a, b) := at1 w π₁ a b (fun v hv h => in1 v hv (h.trans ha)) hl
    rw [eab] at m5
    refine r3 w hw a b hl ha (r2 _ w (fun a' b' hl' ha' => at1 w π₁ a' b' (fun v hv h => in1 v hv (h.trans ha')) hl') a b hl ha hR) _ A (pos w hw A) (sp' w hw A) (fun a' b' hl' h' => at1 w A a' b' (fun v hv h => m4 v hv (by rwa [h])) hl') ⟨A, u, m1, List.prefix_rfl, m3, m4, ?_⟩ Z hZ
    have := walkWeight_le_mul (f := chordsSeen A (fun E => θ * lo E) w) (g := chordsSeen π₁ (fun E => θ * lo E) w) (c := 1) (fun x y hl => by
      rw [one_mul]
      by_cases k : ∃ v ∈ π₁, v ∈ s(x, y)
      · obtain ⟨v, v1, v2⟩ := k
        have e1 : chordsSeen A (fun E => θ * lo E) w s(x, y) = w s(x, y) := ite_eq_left ⟨v, hA.subset v1, v2⟩
        rw [e1]; exact (low w hw π₁ x y hl).1
      · have e1 : chordsSeen π₁ (fun E => θ * lo E) w s(x, y) = θ * lo s(x, y) := ite_eq_right k
        rw [e1]; exact (low w hw A x y hl).2) A m1.chain
    linarith

/-- How often a walk goes between the groups `i` and `j`. -/
def fanMiddleCount (grp : V → Fin 3) (i j : Fin 3) : List V → ℕ
  | a :: b :: l => (if (grp a = i ∧ grp b = j) ∨ (grp a = j ∧ grp b = i) then 1 else 0) + fanMiddleCount grp i j (b :: l)
  | _ => 0

omit [DecidableEq V] in
/-- A counted step is a link between the groups. -/
theorem fanMiddle_count_link : ∀ l : List V, l.IsChain (BranchLink G B) → fanMiddleCount grp i j l ≠ 0 → ∃ a b, BranchLink G B a b ∧ grp a = i ∧ grp b = j
  | [], _, h => absurd rfl h
  | [_], _, h => absurd rfl h
  | a :: b :: l, hc, h => by
    rw [List.isChain_cons_cons] at hc
    by_cases k : (grp a = i ∧ grp b = j) ∨ (grp a = j ∧ grp b = i)
    · rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩
      exacts [⟨a, b, hc.1, k1, k2⟩, ⟨b, a, looks_symm hc.1, k2, k1⟩]
    · refine fanMiddle_count_link (b :: l) hc.2 ?_
      rw [fanMiddleCount, ite_eq_right k, zero_add] at h
      exact h

omit [DecidableEq V] in
/-- The price of a walk against its steps between the groups. -/
theorem fanMiddle_count_price (hw : ∀ a b, BranchLink G B a b → 0 < w s(a, b)) (ox : o ≠ x) (oy : o ≠ y) (xy : x ≠ y) {p q r : ℝ} (hp : ∀ a b, BranchLink G B a b → grp a = o → grp b = x → p ≤ w s(a, b)) (hq : ∀ a b, BranchLink G B a b → grp a = o → grp b = y → q ≤ w s(a, b))
    (hr : ∀ a b, BranchLink G B a b → grp a = x → grp b = y → r ≤ w s(a, b)) : ∀ l : List V, l.IsChain (BranchLink G B) → fanMiddleCount grp o x l * p + fanMiddleCount grp o y l * q + fanMiddleCount grp x y l * r ≤ walkWeight w l
  | [], _ => by simp [fanMiddleCount, walkWeight]
  | [_], _ => by simp [fanMiddleCount, walkWeight]
  | a :: b :: l, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := fanMiddle_count_price hw ox oy xy hp hq hr (b :: l) hc.2
    have e : walkWeight w (a :: b :: l) = w s(a, b) + walkWeight w (b :: l) := rfl
    rw [e]
    simp only [fanMiddleCount]
    push_cast
    have s0 := hw a b hc.1
    have sw : w s(b, a) = w s(a, b) := by rw [Sym2.eq_swap]
    by_cases k1 : (grp a = o ∧ grp b = x) ∨ (grp a = x ∧ grp b = o)
    · have b1 : p ≤ w s(a, b) := by
        rcases k1 with ⟨h, h'⟩ | ⟨h, h'⟩
        exacts [hp a b hc.1 h h', sw ▸ hp b a (looks_symm hc.1) h' h]
      have k2 : ¬ ((grp a = o ∧ grp b = y) ∨ (grp a = y ∧ grp b = o)) := by
        rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> rcases k1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      have k3 : ¬ ((grp a = x ∧ grp b = y) ∨ (grp a = y ∧ grp b = x)) := by
        rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> rcases k1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      rw [ite_eq_left k1, ite_eq_right k2, ite_eq_right k3]; linarith
    by_cases k2 : (grp a = o ∧ grp b = y) ∨ (grp a = y ∧ grp b = o)
    · have b1 : q ≤ w s(a, b) := by
        rcases k2 with ⟨h, h'⟩ | ⟨h, h'⟩
        exacts [hq a b hc.1 h h', sw ▸ hq b a (looks_symm hc.1) h' h]
      have k3 : ¬ ((grp a = x ∧ grp b = y) ∨ (grp a = y ∧ grp b = x)) := by
        rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> rcases k2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      rw [ite_eq_right k1, ite_eq_left k2, ite_eq_right k3]; linarith
    by_cases k3 : (grp a = x ∧ grp b = y) ∨ (grp a = y ∧ grp b = x)
    · have b1 : r ≤ w s(a, b) := by
        rcases k3 with ⟨h, h'⟩ | ⟨h, h'⟩
        exacts [hr a b hc.1 h h', sw ▸ hr b a (looks_symm hc.1) h' h]
      rw [ite_eq_right k1, ite_eq_right k2, ite_eq_left k3]; linarith
    · rw [ite_eq_right k1, ite_eq_right k2, ite_eq_right k3]; linarith

omit [DecidableEq V] in
/-- The steps into and out of the group `i`: their number is even if both ends of the walk lie in it or both do not; if there is none, the walk stays inside or outside. -/
theorem fanMiddle_count_cut (ij : i ≠ j) (ik : i ≠ o) (jk : j ≠ o) : ∀ (l : List V) (a : V), (a :: l).getLast? = some e →
    ((fanMiddleCount grp i j (a :: l) + fanMiddleCount grp i o (a :: l)) % 2 = 0 ↔ (grp a = i ↔ grp e = i)) ∧ (fanMiddleCount grp i j (a :: l) + fanMiddleCount grp i o (a :: l) = 0 → ∀ v ∈ a :: l, (grp v = i ↔ grp a = i))
  | [], a, h => by
    obtain rfl : a = e := by simpa using h
    simp [fanMiddleCount]
  | b :: l, a, h => by
    rw [List.getLast?_cons_cons] at h
    obtain ⟨h1, h2⟩ := fanMiddle_count_cut ij ik jk l b h
    have all : ∀ i j o : Fin 3, i ≠ j → i ≠ o → j ≠ o → ∀ s t : Fin 3, (if (s = i ∧ t = j) ∨ (s = j ∧ t = i) then 1 else 0) + (if (s = i ∧ t = o) ∨ (s = o ∧ t = i) then 1 else 0) = if (s = i ↔ t = i) then 0 else 1 := by decide
    have hd := all i j o ij ik jk (grp a) (grp b)
    have e1 : fanMiddleCount grp i j (a :: b :: l) + fanMiddleCount grp i o (a :: b :: l) = (if (grp a = i ↔ grp b = i) then 0 else 1) + (fanMiddleCount grp i j (b :: l) + fanMiddleCount grp i o (b :: l)) := by
      rw [← hd]; simp only [fanMiddleCount]; omega
    rw [e1]
    by_cases k : (grp a = i ↔ grp b = i)
    · rw [ite_eq_left k, zero_add]
      refine ⟨h1.trans (by rw [k]), fun h0 v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · rfl
      · exact (h2 h0 v hv).trans k.symm
    · rw [ite_eq_right k]
      refine ⟨?_, fun h0 => by omega⟩
      have : (1 + (fanMiddleCount grp i j (b :: l) + fanMiddleCount grp i o (b :: l))) % 2 = 0 ↔ ¬ (fanMiddleCount grp i j (b :: l) + fanMiddleCount grp i o (b :: l)) % 2 = 0 := by omega
      rw [this, h1]
      tauto

omit [DecidableEq V] in
/-- The two uses of the last lemma: `≥ 1` between a node inside and one outside; `≥ 2` if the two ends lie on one side and some node on the other. -/
theorem fanMiddle_count_ge (ij : i ≠ j) (ik : i ≠ o) (jk : j ≠ o) {Z : List V} (hZ : LooksWay G B g e Z) {u v : V} (hu : u ∈ Z) (hv : v ∈ Z) (h1 : grp u = i) (h2 : grp v ≠ i) :
    1 ≤ fanMiddleCount grp i j Z + fanMiddleCount grp i o Z ∧ ((grp g = i ↔ grp e = i) → 2 ≤ fanMiddleCount grp i j Z + fanMiddleCount grp i o Z) := by
  cases Z with
  | nil => simp at hu
  | cons a l =>
    obtain rfl : a = g := by have := hZ.head; simpa using this
    obtain ⟨c1, c2⟩ := fanMiddle_count_cut (grp := grp) ij ik jk l a hZ.last
    have c3 : fanMiddleCount grp i j (a :: l) + fanMiddleCount grp i o (a :: l) ≠ 0 := fun h => h2 ((c2 h v hv).2 ((c2 h u hu).1 h1))
    exact ⟨by omega, fun h => by have := c1.2 h; omega⟩

omit [DecidableEq V] in
/-- The cheapest link between two groups; `0` if there is none. -/
theorem fanMiddle_val [Fintype V] (hw : ∀ a b, BranchLink G B a b → 0 < w s(a, b)) (i j : Fin 3) : ∃ r : ℝ, 0 ≤ r ∧ (∀ a b, BranchLink G B a b → grp a = i → grp b = j → r ≤ w s(a, b)) ∧
    ((∃ a b, BranchLink G B a b ∧ grp a = i ∧ grp b = j) → ∃ a b, BranchLink G B a b ∧ grp a = i ∧ grp b = j ∧ w s(a, b) = r) := by
  classical
  by_cases h : ∃ a b, BranchLink G B a b ∧ grp a = i ∧ grp b = j
  · obtain ⟨a, b, h⟩ := h
    obtain ⟨⟨a', b'⟩, h1, h2⟩ := Finset.exists_min_image (Finset.univ.filter fun p : V × V => BranchLink G B p.1 p.2 ∧ grp p.1 = i ∧ grp p.2 = j) (fun p => w s(p.1, p.2)) ⟨(a, b), by simpa using h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact ⟨w s(a', b'), (hw _ _ h1.1).le, fun a b h3 h4 h5 => h2 (a, b) ⟨h3, h4, h5⟩, fun _ => ⟨a', b', h1.1, h1.2.1, h1.2.2, rfl⟩⟩
  · exact ⟨0, le_rfl, fun a b _ _ _ => (hw a b (by assumption)).le, fun h' => absurd h' h⟩

omit [DecidableEq V] in
/-- The order of the two groups does not matter. -/
theorem fanMiddle_count_comm (i j : Fin 3) : ∀ l : List V, fanMiddleCount grp i j l = fanMiddleCount grp j i l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [fanMiddleCount]
    rw [fanMiddle_count_comm i j (b :: l)]
    congr 1
    exact if_congr or_comm rfl rfl

omit [DecidableEq V] in
/-- `n` steps cost at least `k` times the least price, for `k ≤ n`. -/
theorem fanMiddle_times {k n : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : k ≤ n) : (k : ℝ) * r ≤ n * r := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hr

/-- The third group. -/
theorem fanMiddle_third : ∀ o x : Fin 3, x ≠ o → ∃ y, o ≠ y ∧ x ≠ y ∧ ∀ k, k = o ∨ k = x ∨ k = y := by decide

/-- **Three light groups, the exit in the group of the start**: ratio `8/5`.  The robot goes to the nearest group; then it knows all prices that matter. -/
theorem fanMiddle_same [Fintype V] (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hlam : 0 < lam) (hg : g ∈ B) {P : List V} (hP : ModesTour G B g e P) (sp : FanMiddleSpines G B (fun E => θ * lo E) grp lam) (hT : ∀ Q, ModesTour G B g e Q → 130 * lam ≤ walkWeight lo Q)
    (ne : ∀ i, ∃ v ∈ B, grp v = i) (hge : grp e = grp g) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (8 / 5) W := by
  have he : e ∈ B := (hP.mem e).1 (List.mem_of_mem_getLast? hP.last)
  refine fanMiddle_core hlo hlam hg hP sp (fun w a b => grp b ≠ grp g ∧ ∀ a' b', BranchLink G B a' b' → grp a' = grp g → grp b' ≠ grp g → w s(a, b) ≤ w s(a', b')) (fun w hw => ?_) ?_ ?_
  · classical
    obtain ⟨z, z1, z2⟩ : ∃ z ∈ B, grp z ≠ grp g := by
      obtain ⟨z, z1, z2⟩ := ne (grp g + 1)
      exact ⟨z, z1, by rw [z2]; generalize grp g = k; revert k; decide⟩
    obtain ⟨a, b, h1, h2, h3⟩ := looks_exit (S := fun v => grp v = grp g) ((hP.mem g).2 hg) ((hP.mem z).2 z1) rfl z2
    have hl := fanTwoGates_link P hP.chain (fanShared_use P hP.chain h3).2
    obtain ⟨⟨a', b'⟩, k1, k2⟩ := Finset.exists_min_image (Finset.univ.filter fun p : V × V => BranchLink G B p.1 p.2 ∧ grp p.1 = grp g ∧ grp p.2 ≠ grp g) (fun p => w s(p.1, p.2)) ⟨(a, b), by simpa using ⟨hl, h1, h2⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at k1 k2
    exact ⟨a', b', k1.1, k1.2.1, k1.2.2, fun a b h3 h4 h5 => k2 (a, b) ⟨h3, h4, h5⟩⟩
  · rintro w w' h a b hl ha ⟨h1, h2⟩
    exact ⟨h1, fun a' b' h3 h4 h5 => by rw [← h a b hl ha, ← h a' b' h3 h4]; exact h2 a' b' h3 h4 h5⟩
  · rintro w hw a b hl ha ⟨hb, hR⟩ ν A hν sp' kn st Z hZ
    have hwp : ∀ a b, BranchLink G B a b → 0 < w s(a, b) := fun a b h => (hlo a b h).trans_le (hw a b h).1
    obtain ⟨o, ho⟩ : ∃ o, o = grp g := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x = grp b := ⟨_, rfl⟩
    rw [← ho] at ha hb hR kn st hge
    rw [← hx] at hb kn st
    obtain ⟨y, y1, y2, cov⟩ : ∃ y, o ≠ y ∧ x ≠ y ∧ ∀ k, k = o ∨ k = x ∨ k = y := fanMiddle_third o x hb
    obtain ⟨p, hp⟩ : ∃ p, p = w s(a, b) := ⟨_, rfl⟩
    rw [← hp] at st hR
    have p0 : 0 ≤ p := hp ▸ (hwp a b hl).le
    obtain ⟨q, q0, q1, q2⟩ := fanMiddle_val (grp := grp) hwp o y
    obtain ⟨r, r0, r1, r2⟩ := fanMiddle_val (grp := grp) hwp x y
    have cp := fanMiddle_count_price hwp hb.symm y1 y2 (fun a' b' h h' h'' => hR a' b' h h' (h''.trans_ne hb)) q1 r1 Z hZ.chain
    have cy := (fanMiddle_count_comm (grp := grp) y o Z)
    have cy' := (fanMiddle_count_comm (grp := grp) y x Z)
    have cx := (fanMiddle_count_comm (grp := grp) x o Z)
    obtain ⟨v, v1, v2⟩ := ne y
    have gZ := (hZ.mem g).2 hg
    have n1 := (fanMiddle_count_ge (grp := grp) y1.symm y2.symm hb.symm (looks_way hZ) ((hZ.mem v).2 v1) gZ v2 (ho ▸ y1)).2 (by rw [← ho, hge])
    have n2 := (fanMiddle_count_ge (grp := grp) hb y2 y1 (looks_way hZ) ((hZ.mem b).2 hl.2.2) gZ hx.symm (ho ▸ hb.symm)).2 (by rw [← ho, hge])
    have n3 := (fanMiddle_count_ge (grp := grp) hb.symm y1 y2 (looks_way hZ) gZ ((hZ.mem b).2 hl.2.2) ho.symm (hx ▸ hb)).2 (by rw [← ho, hge])
    rw [cy, cy'] at n1
    rw [cx] at n2
    have low : 130 * lam ≤ walkWeight w Z := by
      have := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
      linarith [hT Z hZ]
    have eb : ν s(b, a) = p := by rw [kn b a (looks_symm hl) (Or.inr hx.symm), Sym2.eq_swap, hp]
    have optA : fanMiddleCount grp o y Z ≠ 0 → ∃ T, ModesTour G B g e T ∧ A <+: T ∧ walkWeight ν T ≤ 2 * p + 2 * q + 10 * lam := fun h => by
      obtain ⟨a₂, b₂, l2, l3, l4, l5⟩ := q2 (fanMiddle_count_link Z hZ.chain h)
      have e2 : ν s(a₂, b₂) = q := by rw [kn _ _ l2 (Or.inl l3), l5]
      have := (((st.step hν sp' (looks_symm hl) hx.symm ha eb).step hν sp' l2 l3 l4 e2).step hν sp' (looks_symm l2) l4 l3 ((congrArg ν Sym2.eq_swap).trans e2))
      rw [← hge] at this
      obtain ⟨T, t1, t2, t3⟩ := this.finish hν sp' he fun k => by rcases cov k with h | h | h <;> simp [h, hge]
      exact ⟨T, t1, t2, by linarith⟩
    have optB : fanMiddleCount grp o y Z ≠ 0 → fanMiddleCount grp x y Z ≠ 0 → ∃ T, ModesTour G B g e T ∧ A <+: T ∧ walkWeight ν T ≤ p + q + r + 8 * lam := fun h h' => by
      obtain ⟨a₂, b₂, l2, l3, l4, l5⟩ := q2 (fanMiddle_count_link Z hZ.chain h)
      obtain ⟨a₃, b₃, m2, m3, m4, m5⟩ := r2 (fanMiddle_count_link Z hZ.chain h')
      have e2 : ν s(a₂, b₂) = q := by rw [kn _ _ l2 (Or.inl l3), l5]
      have e3 : ν s(a₃, b₃) = r := by rw [kn _ _ m2 (Or.inr m3), m5]
      have := (st.step hν sp' m2 m3 m4 e3).step hν sp' (looks_symm l2) l4 l3 ((congrArg ν Sym2.eq_swap).trans e2)
      rw [← hge] at this
      obtain ⟨T, t1, t2, t3⟩ := this.finish hν sp' he fun k => by rcases cov k with h | h | h <;> simp [h, hge]
      exact ⟨T, t1, t2, by linarith⟩
    have optC : fanMiddleCount grp x y Z ≠ 0 → ∃ T, ModesTour G B g e T ∧ A <+: T ∧ walkWeight ν T ≤ 2 * p + 2 * r + 10 * lam := fun h' => by
      obtain ⟨a₃, b₃, m2, m3, m4, m5⟩ := r2 (fanMiddle_count_link Z hZ.chain h')
      have e3 : ν s(a₃, b₃) = r := by rw [kn _ _ m2 (Or.inr m3), m5]
      have := (((st.step hν sp' m2 m3 m4 e3).step hν sp' (looks_symm m2) m4 m3 ((congrArg ν Sym2.eq_swap).trans e3)).step hν sp' (looks_symm hl) hx.symm ha eb)
      rw [← hge] at this
      obtain ⟨T, t1, t2, t3⟩ := this.finish hν sp' he fun k => by rcases cov k with h | h | h <;> simp [h, hge]
      exact ⟨T, t1, t2, by linarith⟩
    have pq : fanMiddleCount grp o y Z ≠ 0 → p ≤ q := fun h => by
      obtain ⟨a₂, b₂, l2, l3, l4, l5⟩ := q2 (fanMiddle_count_link Z hZ.chain h)
      rw [← l5]; exact hR _ _ l2 l3 (l4.trans_ne y1.symm)
    generalize fanMiddleCount grp o x Z = nP at *
    generalize fanMiddleCount grp o y Z = nQ at *
    generalize fanMiddleCount grp x y Z = nR at *
    have pP := fun k (h : k ≤ nP) => fanMiddle_times p0 h
    have pQ := fun k (h : k ≤ nQ) => fanMiddle_times q0 h
    have pR := fun k (h : k ≤ nR) => fanMiddle_times r0 h
    by_cases kR : nR = 0
    · obtain ⟨T, t1, t2, t3⟩ := optA (by omega)
      have h1 := pP 2 (by omega); have h2 := pQ 2 (by omega); have h3 := pR 0 (by omega)
      push_cast at h1 h2 h3
      exact ⟨T, t1, t2, by linarith⟩
    by_cases kQ : nQ = 0
    · obtain ⟨T, t1, t2, t3⟩ := optC kR
      have h1 := pP 2 (by omega); have h2 := pQ 0 (by omega); have h3 := pR 2 (by omega)
      push_cast at h1 h2 h3
      exact ⟨T, t1, t2, by linarith⟩
    obtain ⟨T, t1, t2, t3⟩ := optB kQ kR
    refine ⟨T, t1, t2, ?_⟩
    have pq := pq kQ
    by_cases kP : nP = 0
    · have h1 := pP 0 (by omega); have h2 := pQ 2 (by omega); have h3 := pR 2 (by omega)
      push_cast at h1 h2 h3
      linarith
    · have h1 := pP 1 (by omega); have h2 := pQ 1 (by omega); have h3 := pR 1 (by omega)
      push_cast at h1 h2 h3
      linarith

/-- **Three light groups, the exit in another group**: ratio `8/5`.  `p`, `q` are the least prices from the group of the start to the group of the exit and to the third group.  The robot goes to the third group, unless `q > 3/2 p`; then it goes to the group of the exit. -/
theorem fanMiddle_apart [Fintype V] (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hlam : 0 < lam) (hg : g ∈ B) {P : List V} (hP : ModesTour G B g e P) (sp : FanMiddleSpines G B (fun E => θ * lo E) grp lam) (hT : ∀ Q, ModesTour G B g e Q → 130 * lam ≤ walkWeight lo Q)
    (ne : ∀ i, ∃ v ∈ B, grp v = i) (hge : grp e ≠ grp g) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (8 / 5) W := by
  have he : e ∈ B := (hP.mem e).1 (List.mem_of_mem_getLast? hP.last)
  refine fanMiddle_core hlo hlam hg hP sp (fun w a b => grp b ≠ grp g ∧ (∀ a' b', BranchLink G B a' b' → grp a' = grp g → grp b' = grp b → w s(a, b) ≤ w s(a', b')) ∧
    (∀ a' b', BranchLink G B a' b' → grp a' = grp g → grp b' ≠ grp g → grp b' ≠ grp b → (grp b = grp e → 3 / 2 * w s(a, b) ≤ w s(a', b')) ∧ (grp b ≠ grp e → w s(a, b) ≤ 3 / 2 * w s(a', b')))) (fun w hw => ?_) ?_ ?_
  · have hwp : ∀ a b, BranchLink G B a b → 0 < w s(a, b) := fun a b h => (hlo a b h).trans_le (hw a b h).1
    obtain ⟨a, b, h1, h2, h3⟩ := looks_exit (S := fun v => grp v = grp g) ((hP.mem g).2 hg) ((hP.mem e).2 he) rfl hge
    have hl := fanTwoGates_link P hP.chain (fanShared_use P hP.chain h3).2
    by_cases k : ∃ a₁ b₁, BranchLink G B a₁ b₁ ∧ grp a₁ = grp g ∧ grp b₁ = grp e ∧ ∀ a' b', BranchLink G B a' b' → grp a' = grp g → grp b' ≠ grp g → grp b' ≠ grp e → 3 / 2 * w s(a₁, b₁) ≤ w s(a', b')
    · obtain ⟨a₁, b₁, k1, k2, k3, k4⟩ := k
      obtain ⟨p, -, p1, p2⟩ := fanMiddle_val (grp := grp) hwp (grp g) (grp e)
      obtain ⟨a₂, b₂, l1, l2, l3, l4⟩ := p2 ⟨a₁, b₁, k1, k2, k3⟩
      refine ⟨a₂, b₂, l1, l2, l3.trans_ne hge, fun a' b' m1 m2 m3 => by rw [l4]; exact p1 a' b' m1 m2 (m3.trans l3), fun a' b' m1 m2 m3 m4 => ⟨fun _ => ?_, fun h => absurd l3 h⟩⟩
      have := p1 a₁ b₁ k1 k2 k3
      have := k4 a' b' m1 m2 m3 (l3 ▸ m4)
      rw [l4]; linarith
    · push Not at k
      obtain ⟨a₀, b₀, n1, n2, n3, n4⟩ : ∃ a₀ b₀, BranchLink G B a₀ b₀ ∧ grp a₀ = grp g ∧ grp b₀ ≠ grp g ∧ grp b₀ ≠ grp e := by
        by_cases h : grp b = grp e
        · obtain ⟨a', b', m1, m2, m3, m4, -⟩ := k a b hl h1 h
          exact ⟨a', b', m1, m2, m3, m4⟩
        · exact ⟨a, b, hl, h1, h2, h⟩
      have third : ∀ s t u v : Fin 3, s ≠ t → u ≠ s → u ≠ t → v ≠ s → v ≠ t → v = u := by decide
      obtain ⟨q, -, q1, q2⟩ := fanMiddle_val (grp := grp) hwp (grp g) (grp b₀)
      obtain ⟨a₂, b₂, l1, l2, l3, l4⟩ := q2 ⟨a₀, b₀, n1, n2, rfl⟩
      refine ⟨a₂, b₂, l1, l2, l3.trans_ne n3, fun a' b' m1 m2 m3 => by rw [l4]; exact q1 a' b' m1 m2 (m3.trans l3), fun a' b' m1 m2 m3 m4 => ⟨fun h => absurd (l3.symm.trans h) n4, fun _ => ?_⟩⟩
      have b'e : grp b' = grp e := by
        by_contra h
        exact m4 ((third _ _ _ _ hge.symm n3 n4 m3 h).trans l3.symm)
      obtain ⟨a₃, b₃, o1, o2, o3, o4, o5⟩ := k a' b' m1 m2 b'e
      have := q1 a₃ b₃ o1 o2 (third _ _ _ _ hge.symm n3 n4 o3 o4)
      rw [l4]; linarith
  · rintro w w' h a b hl ha ⟨h1, h2, h3⟩
    refine ⟨h1, fun a' b' m1 m2 m3 => ?_, fun a' b' m1 m2 m3 m4 => ?_⟩
    · rw [← h a b hl ha, ← h a' b' m1 m2]; exact h2 a' b' m1 m2 m3
    · rw [← h a b hl ha, ← h a' b' m1 m2]; exact h3 a' b' m1 m2 m3 m4
  · rintro w hw a b hl ha ⟨hb, hR, hR'⟩ ν A hν sp' kn st Z hZ
    have hwp : ∀ a b, BranchLink G B a b → 0 < w s(a, b) := fun a b h => (hlo a b h).trans_le (hw a b h).1
    have low : 130 * lam ≤ walkWeight w Z := by
      have := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
      linarith [hT Z hZ]
    obtain ⟨o, ho⟩ : ∃ o, o = grp g := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x = grp e := ⟨_, rfl⟩
    rw [← ho] at ha hb hR hR' kn st hge
    rw [← hx] at hR' hge
    obtain ⟨y, y1, y2, cov⟩ : ∃ y, o ≠ y ∧ x ≠ y ∧ ∀ k, k = o ∨ k = x ∨ k = y := fanMiddle_third o x hge
    obtain ⟨p, p0, p1, p2⟩ := fanMiddle_val (grp := grp) hwp o x
    obtain ⟨q, q0, q1, q2⟩ := fanMiddle_val (grp := grp) hwp o y
    obtain ⟨r, r0, r1, r2⟩ := fanMiddle_val (grp := grp) hwp x y
    have cp := fanMiddle_count_price hwp hge.symm y1 y2 p1 q1 r1 Z hZ.chain
    have cy := (fanMiddle_count_comm (grp := grp) y o Z)
    have cy' := (fanMiddle_count_comm (grp := grp) y x Z)
    have cx := (fanMiddle_count_comm (grp := grp) x o Z)
    obtain ⟨v, v1, v2⟩ := ne y
    have gZ := (hZ.mem g).2 hg
    have eZ := (hZ.mem e).2 he
    have n1 := (fanMiddle_count_ge (grp := grp) y1.symm y2.symm hge.symm (looks_way hZ) ((hZ.mem v).2 v1) gZ v2 (ho ▸ y1)).2 (by rw [← ho, ← hx]; simp [y1, y2])
    have n2 := (fanMiddle_count_ge (grp := grp) hge y2 y1 (looks_way hZ) eZ gZ hx.symm (ho ▸ hge.symm)).1
    have n3 := (fanMiddle_count_ge (grp := grp) hge.symm y1 y2 (looks_way hZ) gZ eZ ho.symm (hx ▸ hge)).1
    rw [cy, cy'] at n1
    rw [cx] at n2
    have lp := fun h => p2 (fanMiddle_count_link Z hZ.chain h)
    have lq := fun h => q2 (fanMiddle_count_link Z hZ.chain h)
    have lr := fun h => r2 (fanMiddle_count_link Z hZ.chain h)
    have pP := fun k (h : k ≤ fanMiddleCount grp o x Z) => fanMiddle_times p0 h
    have pQ := fun k (h : k ≤ fanMiddleCount grp o y Z) => fanMiddle_times q0 h
    have pR := fun k (h : k ≤ fanMiddleCount grp x y Z) => fanMiddle_times r0 h
    by_cases kx : grp b = x
    · rw [kx] at hR hR' kn st
      have ep : w s(a, b) = p := by
        obtain ⟨a₂, b₂, l2, l3, l4, l5⟩ := p2 ⟨a, b, hl, ha, kx⟩
        exact le_antisymm (l5 ▸ hR a₂ b₂ l2 l3 l4) (p1 a b hl ha kx)
      rw [ep] at st
      have e1 : ν s(a, b) = p := by rw [kn a b hl (Or.inl ha), ep]
      have opt1 : fanMiddleCount grp x y Z ≠ 0 → ∃ T, ModesTour G B g e T ∧ A <+: T ∧ walkWeight ν T ≤ p + 2 * r + 8 * lam := fun h' => by
        obtain ⟨a₃, b₃, m2, m3, m4, m5⟩ := lr h'
        have e3 : ν s(a₃, b₃) = r := by rw [kn _ _ m2 (Or.inr m3), m5]
        have := (st.step hν sp' m2 m3 m4 e3).step hν sp' (looks_symm m2) m4 m3 ((congrArg ν Sym2.eq_swap).trans e3)
        rw [hx] at this
        obtain ⟨T, t1, t2, t3⟩ := this.finish hν sp' he fun k => by rcases cov k with h | h | h <;> simp [h, hx]
        exact ⟨T, t1, t2, by linarith⟩
      have opt2 : fanMiddleCount grp o y Z ≠ 0 → 3 / 2 * p ≤ q ∧ ∃ T, ModesTour G B g e T ∧ A <+: T ∧ walkWeight ν T ≤ 3 * p + 2 * q + 12 * lam := fun h => by
        obtain ⟨a₂, b₂, l2, l3, l4, l5⟩ := lq h
        have e2 : ν s(a₂, b₂) = q := by rw [kn _ _ l2 (Or.inl l3), l5]
        refine ⟨by have := (hR' a₂ b₂ l2 l3 (l4.trans_ne y1.symm) (l4.trans_ne y2.symm)).1 rfl; rwa [l5, ep] at this, ?_⟩
        have := (((st.step hν sp' (looks_symm hl) kx ha ((congrArg ν Sym2.eq_swap).trans e1)).step hν sp' l2 l3 l4 e2).step hν sp' (looks_symm l2) l4 l3 ((congrArg ν Sym2.eq_swap).trans e2)).step hν sp' hl ha kx e1
        rw [hx] at this
        obtain ⟨T, t1, t2, t3⟩ := this.finish hν sp' he fun k => by rcases cov k with h | h | h <;> simp [h, hx]
        exact ⟨T, t1, t2, by linarith⟩
      by_cases kR : fanMiddleCount grp x y Z = 0
      · obtain ⟨t0, T, t1, t2, t3⟩ := opt2 (by omega)
        have h1 := pP 1 (by omega); have h2 := pQ 2 (by omega); have h3 := pR 0 (by omega)
        push_cast at h1 h2 h3
        exact ⟨T, t1, t2, by linarith⟩
      by_cases kQ : fanMiddleCount grp o y Z = 0
      · obtain ⟨T, t1, t2, t3⟩ := opt1 kR
        have h1 := pP 1 (by omega); have h2 := pQ 0 (by omega); have h3 := pR 2 (by omega)
        push_cast at h1 h2 h3
        exact ⟨T, t1, t2, by linarith⟩
      have h1 := pP 0 (by omega); have h2 := pQ 1 (by omega); have h3 := pR 1 (by omega)
      push_cast at h1 h2 h3
      obtain ⟨t0, T', t1', t2', t3'⟩ := opt2 kQ
      obtain ⟨T, t1, t2, t3⟩ := opt1 kR
      rcases le_total (p + 2 * r) (3 / 2 * (q + r)) with k | k
      · exact ⟨T, t1, t2, by linarith⟩
      · exact ⟨T', t1', t2', by linarith⟩
    · have ky : grp b = y := by rcases cov (grp b) with h | h | h; exacts [absurd h hb, absurd h kx, h]
      rw [ky] at hR hR' kn st
      have eq : w s(a, b) = q := by
        obtain ⟨a₂, b₂, l2, l3, l4, l5⟩ := q2 ⟨a, b, hl, ha, ky⟩
        exact le_antisymm (l5 ▸ hR a₂ b₂ l2 l3 l4) (q1 a b hl ha ky)
      rw [eq] at st
      have e1 : ν s(a, b) = q := by rw [kn a b hl (Or.inl ha), eq]
      have opt1 : fanMiddleCount grp x y Z ≠ 0 → ∃ T, ModesTour G B g e T ∧ A <+: T ∧ walkWeight ν T ≤ q + r + 6 * lam := fun h' => by
        obtain ⟨a₃, b₃, m2, m3, m4, m5⟩ := lr h'
        have e3 : ν s(b₃, a₃) = r := by rw [kn _ _ (looks_symm m2) (Or.inr m4), Sym2.eq_swap, m5]
        have := st.step hν sp' (looks_symm m2) m4 m3 e3
        rw [hx] at this
        obtain ⟨T, t1, t2, t3⟩ := this.finish hν sp' he fun k => by rcases cov k with h | h | h <;> simp [h, hx]
        exact ⟨T, t1, t2, by linarith⟩
      have opt2 : fanMiddleCount grp o x Z ≠ 0 → q ≤ 3 / 2 * p ∧ ∃ T, ModesTour G B g e T ∧ A <+: T ∧ walkWeight ν T ≤ p + 2 * q + 8 * lam := fun h => by
        obtain ⟨a₂, b₂, l2, l3, l4, l5⟩ := lp h
        have e2 : ν s(a₂, b₂) = p := by rw [kn _ _ l2 (Or.inl l3), l5]
        refine ⟨by have := (hR' a₂ b₂ l2 l3 (l4.trans_ne hge) (l4.trans_ne y2)).2 y2.symm; rwa [l5, eq] at this, ?_⟩
        have := (st.step hν sp' (looks_symm hl) ky ha ((congrArg ν Sym2.eq_swap).trans e1)).step hν sp' l2 l3 l4 e2
        rw [hx] at this
        obtain ⟨T, t1, t2, t3⟩ := this.finish hν sp' he fun k => by rcases cov k with h | h | h <;> simp [h, hx]
        exact ⟨T, t1, t2, by linarith⟩
      by_cases kR : fanMiddleCount grp x y Z = 0
      · obtain ⟨t0, T, t1, t2, t3⟩ := opt2 (by omega)
        have h1 := pP 1 (by omega); have h2 := pQ 2 (by omega); have h3 := pR 0 (by omega)
        push_cast at h1 h2 h3
        exact ⟨T, t1, t2, by linarith⟩
      obtain ⟨T, t1, t2, t3⟩ := opt1 kR
      by_cases kQ : fanMiddleCount grp o y Z = 0
      · have t0 := (opt2 (by omega)).1
        have h1 := pP 1 (by omega); have h2 := pQ 0 (by omega); have h3 := pR 2 (by omega)
        push_cast at h1 h2 h3
        exact ⟨T, t1, t2, by linarith⟩
      have h1 := pP 0 (by omega); have h2 := pQ 1 (by omega); have h3 := pR 1 (by omega)
      push_cast at h1 h2 h3
      exact ⟨T, t1, t2, by linarith⟩

/-- **Three light groups**, in any graph and for `θ ≤ 4`: each group has a walk through its nodes of price at most `δ`, and each tour costs at least `2000 δ`.  Then there is a plan with ratio `8/5`.  Nothing is asked of the links between the groups. -/
theorem fanMiddle_groups [Fintype V] (h2 : θ ≤ 4) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) {P : List V} (hP : ModesTour G B g e P) {δ : ℝ} (hδ : 0 < δ)
    (sp : ∀ i, ∃ s p q, LooksWay G B p q s ∧ (∀ v ∈ B, grp v = i → v ∈ s) ∧ walkWeight lo s ≤ δ) (ne : ∀ i, ∃ v ∈ B, grp v = i) (hT : ∀ Q, ModesTour G B g e Q → 2000 * δ ≤ walkWeight lo Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (8 / 5) W := by
  have sp' : FanMiddleSpines G B (fun E => θ * lo E) grp (8 * δ) := fun i => by
    obtain ⟨s, p, q, s1, s2, s3⟩ := sp i
    have a1 := walkWeight_le_mul (f := fun E => θ * lo E) (g := lo) (c := θ) (fun a b _ => le_rfl) s s1.chain
    have a2 := mul_le_mul h2 s3 (fanLadders_nonneg hlo s1.chain) (by norm_num)
    exact ⟨s, p, q, s1, s2, by linarith⟩
  have hT' : ∀ Q, ModesTour G B g e Q → 130 * (8 * δ) ≤ walkWeight lo Q := fun Q hQ => by linarith [hT Q hQ]
  by_cases h : grp e = grp g
  · exact fanMiddle_same hlo (by linarith) hg hP sp' hT' ne h
  · exact fanMiddle_apart hlo (by linarith) hg hP sp' hT' ne h

end Groups

/-! ## Ladders with one long gap -/

section Ladder

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ δ C : ℝ} {g e : V} {c : Bool → ℕ → V} {K m : ℕ} {f : ℕ → Bool}

open Classical in
/-- The group of a node of a ladder, by its place. -/
noncomputable def fanMiddleLab (c : Bool → ℕ → V) (K : ℕ) (lab : Bool → ℕ → Fin 3) (v : V) : Fin 3 :=
  if h : ∃ p : Bool × ℕ, p.2 ≤ K ∧ c p.1 p.2 = v then lab h.choose.1 h.choose.2 else 0

omit [DecidableEq V] in
/-- The group of the node in column `j` on the side `a`. -/
theorem fanMiddle_lab (H : RungsLadder G B K c) (lab : Bool → ℕ → Fin 3) (a : Bool) {j : ℕ} (hj : j ≤ K) : fanMiddleLab c K lab (c a j) = lab a j := by
  have h : ∃ p : Bool × ℕ, p.2 ≤ K ∧ c p.1 p.2 = c a j := ⟨(a, j), hj, rfl⟩
  obtain ⟨h1, h2⟩ := H.inj _ _ _ _ h.choose_spec.1 hj h.choose_spec.2
  unfold fanMiddleLab
  rw [dite_eq_left h, h1, h2]

/-- Three light groups in a ladder. -/
theorem fanMiddle_ladder [Fintype V] (H : RungsLadder G B K c) (h2 : θ ≤ 4) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (hδ : 0 < δ) (lab : Bool → ℕ → Fin 3)
    (sp : ∀ i, ∃ s p q, LooksWay G B p q s ∧ (∀ a, ∀ j ≤ K, lab a j = i → c a j ∈ s) ∧ walkWeight lo s ≤ δ) (ne : ∀ i, ∃ a, ∃ j ≤ K, lab a j = i) (hT : ∀ Q, ModesTour G B g e Q → 2000 * δ ≤ walkWeight lo Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (8 / 5) W := by
  obtain ⟨P, hP, -⟩ := fanGrow_round H hlo hg he
  refine fanMiddle_groups (grp := fanMiddleLab c K lab) h2 hlo hg hP hδ (fun i => ?_) (fun i => ?_) hT
  · obtain ⟨s, p, q, s1, s2, s3⟩ := sp i
    refine ⟨s, p, q, s1, fun v hv h => ?_, s3⟩
    obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    exact s2 a j hj (by rwa [fanMiddle_lab H lab a hj] at h)
  · obtain ⟨a, j, hj, h⟩ := ne i
    exact ⟨c a j, H.node a hj, by rw [fanMiddle_lab H lab a hj, h]⟩

/-- **One long gap, the other side links light** against every tour: a plan with ratio `8/5`, for `θ ≤ 4`.  Nothing is asked of the rungs and of the long link. -/
theorem fanMiddle_gap_plan [Fintype V] (H : RungsLadder G B K c) (hm : m < K) (a : Bool) (h2 : θ ≤ 4) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (hδ : 0 < δ)
    (s1 : ∑ j ∈ Finset.range K, rungsSide c lo a j ≤ δ) (s2 : ∑ j ∈ (Finset.range K).erase m, rungsSide c lo (!a) j ≤ δ) (hT : ∀ Q, ModesTour G B g e Q → 2000 * δ ≤ walkWeight lo Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (8 / 5) W := by
  have ps : ∀ a, ∀ j < K, 0 ≤ rungsSide c lo a j := fun a j hj => (hlo _ _ (H.side a hj)).le
  have ha : ∀ b, b ≠ a → b = !a := fun b hb => by cases a <;> cases b <;> simp_all
  refine fanMiddle_ladder H h2 hlo hg he hδ (fun b j => if b = a then 0 else if j ≤ m then 1 else 2) (fun i => ?_) (fun i => ?_) hT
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

/-- A walk pays for each link it uses. -/
theorem fanMiddle_pay (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {Z : List V} (hZ : Z.IsChain (BranchLink G B)) {E : Sym2 V} (hE : modesUse E Z ≠ 0) : lo E ≤ walkWeight lo Z := by
  have a1 := fanGate_uses (fun a b h => (hlo a b h).le) E Z hZ
  have a2 : (1 : ℝ) ≤ modesUse E Z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hE
  have a3 : 0 ≤ lo E := by
    induction E with
    | _ x y => exact (hlo x y (fanTwoGates_link Z hZ hE)).le
  exact (le_mul_of_one_le_left a3 a2).trans a1

/-- **All rungs on the left of the long gap are heavy**: then every tour is heavy. -/
theorem fanMiddle_heavy (H : RungsLadder G B K c) (hm : m < K) (a : Bool) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {X : ℝ} (hL : X ≤ rungsSide c lo (!a) m) (hr : ∀ i ≤ m, X ≤ rungsRung c lo i) {Q : List V} (hQ : ModesTour G B g e Q) : X ≤ walkWeight lo Q := by
  have na : a ≠ !a := by cases a <;> simp
  obtain ⟨p, q, ⟨j, hj, rfl⟩, h2, h3⟩ := looks_exit (S := fun v => ∃ j ≤ m, v = c (!a) j) ((hQ.mem _).2 (H.node (!a) (Nat.zero_le K))) ((hQ.mem _).2 (H.node a (Nat.zero_le K))) ⟨0, Nat.zero_le _, rfl⟩ (by
    rintro ⟨j, hj, h⟩
    exact na (H.inj _ _ _ _ (Nat.zero_le _) (by omega) h).1)
  have hu := (fanShared_use Q hQ.chain h3).2
  refine le_trans ?_ (fanMiddle_pay hlo hQ.chain hu)
  rcases fanGrow_nbr H (by omega) (fanTwoGates_link Q hQ.chain hu) with rfl | ⟨-, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [rungs_rung lo]; exact hr j hj
  · obtain rfl : j = m := by
      by_contra h
      exact h2 ⟨j + 1, by omega, rfl⟩
    exact hL
  · exact absurd ⟨i, by omega, rfl⟩ h2

/-- The same with the heavy rungs on the right. -/
theorem fanMiddle_heavy_right (H : RungsLadder G B K c) (hm : m < K) (a : Bool) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {X : ℝ} (hL : X ≤ rungsSide c lo (!a) m) (hr : ∀ i, m < i → i ≤ K → X ≤ rungsRung c lo i) {Q : List V} (hQ : ModesTour G B g e Q) : X ≤ walkWeight lo Q := by
  refine fanMiddle_heavy (m := K - 1 - m) H.turn (by omega) a hlo ?_ (fun i hi => hr (K - i) (by omega) (by omega)) hQ
  rw [fanApart_turned_side c lo (!a) (by omega), show K - 1 - (K - 1 - m) = m by omega]
  exact hL

omit [DecidableEq V] in
/-- A plan with ratio `8/5` as a gain. -/
theorem fanMiddle_gain {T : ℝ} (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hmin : ∀ Q, ModesTour G B g e Q → T ≤ walkWeight lo Q) (h : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (8 / 5) W) : FanChangeGain G B lo θ g e (T / 15) := by
  obtain ⟨W, hW⟩ := h
  refine ⟨W, hW.online, hW.tour, fun w hw Z hZ => ?_⟩
  have a1 := hW.cost w hw Z hZ
  have a2 := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
  have a3 := hmin Z hZ
  have a4 := fanLadders_nonneg hlo hZ.chain
  have := mul_le_mul_of_nonneg_right (by linarith : 1 / 15 ≤ θ - 8 / 5) (by linarith : 0 ≤ walkWeight w Z)
  linarith

/-! ## Two large gaps at the end, any rungs before them -/

/-- The exit lies in the last corner, rung `K - 1` is light: three light groups, the long side of the first columns, the corner, and all other nodes. -/
theorem fanMiddle_corner_plan [Fintype V] {k : ℕ} (H : RungsLadder G B (k + 2) c) (a a' : Bool) (h2 : θ ≤ 4) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (hδ : 0 < δ)
    (s1 : ∑ j ∈ Finset.range k, (rungsSide c lo false j + rungsSide c lo true j) + rungsSide c lo a' k + 2 * rungsRung c lo (k + 1) + rungsSide c lo a (k + 1) ≤ δ) (hT : ∀ Q, ModesTour G B g e Q → 2000 * δ ≤ walkWeight lo Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (8 / 5) W := by
  have ps : ∀ a, ∀ j < k + 2, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have r0 : 0 < rungsRung c lo (k + 1) := hlo _ _ (H.rung false (by omega))
  have p1 := ps a' k (by omega)
  have p2 := ps a (k + 1) (by omega)
  have side : ∀ b, ∑ j ∈ Finset.range k, rungsSide c lo b j ≤ ∑ j ∈ Finset.range k, (rungsSide c lo false j + rungsSide c lo true j) := fun b => Finset.sum_le_sum fun j hj => by
    have hj := Finset.mem_range.1 hj
    have := ps false j (by omega); have := ps true j (by omega)
    cases b <;> linarith
  have two : ∀ b d : Bool, b = d ∨ b = !d := fun b d => by cases b <;> cases d <;> simp
  refine fanMiddle_ladder H h2 hlo hg he hδ (fun b j => if b = (!a') ∧ j ≤ k then 1 else if b = (!a) ∧ j = k + 2 then 2 else 0) (fun i => ?_) (fun i => ?_) hT
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl | rfl | rfl
    · obtain ⟨l, a1, a2, a3⟩ := longRungs_along H a' 0 (k + 1) (by omega)
      rw [Nat.zero_add] at a1
      simp only [Nat.zero_add] at a2 a3
      have a4 := a2 lo
      rw [Finset.sum_range_succ] at a4
      obtain ⟨d1, d2⟩ := fanGrow_back (H.rung a' (show k + 1 ≤ k + 2 by omega))
      obtain ⟨M, m1, -, m3, m4⟩ := fanGrow_glue a1 d1
      have e1 := d2 lo
      rw [rungs_rung lo a'] at e1
      have e2 : lo s(c a (k + 1), c a (k + 2)) = rungsSide c lo a (k + 1) := rfl
      have mem : ∀ b, c b (k + 1) ∈ M := fun b => (m4 _).2 (Or.inr (by rcases two b a' with rfl | rfl <;> simp))
      -- the end: from column `k + 1` to the node beside the corner
      obtain ⟨N, u, n1, n2, n3⟩ : ∃ N u, LooksWay G B (c a' 0) u N ∧ (∀ v, v ∈ M ∨ v = c a (k + 2) → v ∈ N) ∧ walkWeight lo N ≤ walkWeight lo M + rungsSide c lo a (k + 1) := by
        rcases two a a' with rfl | rfl
        · obtain ⟨N, n1, -, n3, n4⟩ := fanGrow_glue m1 (rungs_pair (H.side a (show k + 1 < k + 2 by omega)))
          refine ⟨N, _, n1, fun v hv => (n4 v).2 (hv.imp id fun h => by simp [h]), ?_⟩
          rw [n3, rungs_pair_weight, e2]
        · obtain ⟨M', b1, -, b3, b4⟩ := fanGrow_glue a1 (rungs_pair (H.rung a' (show k + 1 ≤ k + 2 by omega)))
          obtain ⟨N, n1, -, n3, n4⟩ := fanGrow_glue b1 (rungs_pair (H.side (!a') (show k + 1 < k + 2 by omega)))
          refine ⟨N, _, n1, fun v hv => (n4 v).2 ?_, ?_⟩
          · rcases hv with h | h
            · refine Or.inl ((b4 v).2 (((m4 v).1 h).imp id fun h => ?_))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
              tauto
            · exact Or.inr (by simp [h])
          · rw [n3, b3, rungs_pair_weight, rungs_pair_weight, e2, rungs_rung lo a', m3, e1]; linarith
      refine ⟨N, _, _, n1, fun b j hj h => n2 _ ?_, ?_⟩
      · by_cases k1 : b = (!a') ∧ j ≤ k
        · rw [ite_eq_left k1] at h; exact absurd h (by decide)
        rw [ite_eq_right k1] at h
        by_cases k2 : b = (!a) ∧ j = k + 2
        · rw [ite_eq_left k2] at h; exact absurd h (by decide)
        by_cases k3 : j ≤ k
        · have : b = a' := (two b a').resolve_right fun h => k1 ⟨h, k3⟩
          exact Or.inl ((m4 _).2 (Or.inl (this ▸ a3 j (by omega))))
        by_cases k4 : j = k + 1
        · exact Or.inl (k4 ▸ mem b)
        · obtain rfl : j = k + 2 := by omega
          have : b = a := (two b a).resolve_right fun h => k2 ⟨h, rfl⟩
          exact Or.inr (this ▸ rfl)
      · have := m3 lo; have := side a'
        linarith
    · obtain ⟨l, a1, a2, a3⟩ := longRungs_along H (!a') 0 k (by omega)
      simp only [Nat.zero_add] at a2 a3
      refine ⟨l, _, _, a1, fun b j hj h => ?_, ?_⟩
      · by_cases k1 : b = (!a') ∧ j ≤ k
        · exact k1.1 ▸ a3 j k1.2
        · rw [ite_eq_right k1] at h
          split_ifs at h <;> exact absurd h (by decide)
      · have := a2 lo; have := side (!a')
        linarith
    · refine ⟨[c (!a) (k + 2)], _, _, ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ le_rfl⟩, fun b j hj h => ?_, by simp only [walkWeight]; exact hδ.le⟩
      by_cases k1 : b = (!a') ∧ j ≤ k
      · rw [ite_eq_left k1] at h; exact absurd h (by decide)
      rw [ite_eq_right k1] at h
      by_cases k2 : b = (!a) ∧ j = k + 2
      · rw [k2.1, k2.2]; simp
      · rw [ite_eq_right k2] at h; exact absurd h (by decide)
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl | rfl | rfl
    · exact ⟨a', k + 1, by omega, by simp⟩
    · exact ⟨!a', 0, by omega, by simp⟩
    · exact ⟨!a, k + 2, le_rfl, by simp⟩

/-- **Two scales, without a condition on the rungs of the small ladder.**  The side links before the last two gaps cost together at most `1 / (10⁶ C)` times the longer link of the last gap, that of the last gap but one at most `C` times, and the last rung is at least `1 / C` times this link. -/
theorem fanMiddle_scales_plan [Fintype V] (H : RungsLadder G B K c) (hK : 2 ≤ K) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (hC : 1 ≤ C) (hs : ∀ j < K, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    (hb : rungsSide c lo (!f (K - 2)) (K - 2) ≤ C * rungsSide c lo (!f (K - 1)) (K - 1)) (hr : rungsSide c lo (!f (K - 1)) (K - 1) ≤ C * rungsRung c lo K)
    (hS : 10 ^ 6 * C * ∑ j ∈ Finset.range (K - 2), (rungsSide c lo false j + rungsSide c lo true j) ≤ rungsSide c lo (!f (K - 1)) (K - 1)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / (10 ^ 185 * C ^ 2)) W := by
  obtain ⟨Q, q1, -⟩ := fanGrow_round H hlo hg he
  obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨Q, q1⟩ hlo
  obtain ⟨T, hT⟩ : ∃ T, walkWeight lo P = T := ⟨_, rfl⟩
  rw [hT] at hmin
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega] at hb hr hS
  rw [Nat.add_sub_cancel] at hb hS
  have ps : ∀ a, ∀ j < k + 2, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have s0 : 0 ≤ ∑ j ∈ Finset.range k, (rungsSide c lo false j + rungsSide c lo true j) := Finset.sum_nonneg fun j hj => by
    have hj := Finset.mem_range.1 hj
    exact add_nonneg (ps _ j (by omega)).le (ps _ j (by omega)).le
  have L0 := ps (!f (k + 1)) (k + 1) (by omega)
  have J0 := ps (!f k) k (by omega)
  have m0 := hs k (by omega)
  have m1 := hs (k + 1) (by omega)
  have t0 := ps (f k) k (by omega)
  have t1 := ps (f (k + 1)) (k + 1) (by omega)
  have ρ0 : 0 < rungsRung c lo (k + 1) := hlo _ _ (H.rung false (by omega))
  -- the sum of one side
  have side : ∀ b, ∑ j ∈ Finset.range k, rungsSide c lo b j ≤ ∑ j ∈ Finset.range k, (rungsSide c lo false j + rungsSide c lo true j) := fun b => Finset.sum_le_sum fun j hj => by
    have hj := Finset.mem_range.1 hj
    have := ps false j (by omega); have := ps true j (by omega)
    cases b <;> linarith
  have le_long : ∀ b, rungsSide c lo b k ≤ rungsSide c lo (!f k) k := fun b => by
    have : b = f k ∨ b = !f k := by cases b <;> cases f k <;> simp
    rcases this with h | h <;> rw [h]
    exact m0
  have gap : ∀ δ, 0 < δ → 2000 * δ ≤ T → ∑ j ∈ Finset.range k, (rungsSide c lo false j + rungsSide c lo true j) + rungsSide c lo (!f k) k + rungsSide c lo (f (k + 1)) (k + 1) ≤ δ → FanChangeGain G B lo θ g e (T / 15) := fun δ d0 d1 d2 => by
    refine fanMiddle_gain h1 hlo hmin (fanMiddle_gap_plan (m := k + 1) (δ := δ) H (by omega) (f (k + 1)) (by linarith) hlo hg he d0 ?_ ?_ fun Q hQ => d1.trans (hmin Q hQ))
    · rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [side (f (k + 1)), le_long (f (k + 1))]
    · rw [show k + 2 = k + 1 + 1 by rfl, Finset.range_add_one (n := k + 1), Finset.erase_insert (by simp), Finset.sum_range_succ]
      linarith [side (!f (k + 1)), le_long (!f (k + 1))]
  set S := ∑ j ∈ Finset.range k, (rungsSide c lo false j + rungsSide c lo true j)
  set L := rungsSide c lo (!f (k + 1)) (k + 1) with hL
  set J := rungsSide c lo (!f k) k
  set ρ := rungsRung c lo (k + 1)
  have C0 : 0 < C := by linarith
  have LT : L ≤ C * T := by
    have T0 : 0 ≤ T := hT ▸ fanLadders_nonneg hlo hP.chain
    rcases (fanGrow_corner_use (k := k + 1) H (f (k + 1))).2 P hP with h | h
    · have := fanMiddle_pay hlo hP.chain h
      rw [rungs_rung lo, hT] at this
      exact hr.trans (mul_le_mul_of_nonneg_left this C0.le)
    · have := fanMiddle_pay hlo hP.chain h
      rw [hT] at this
      exact this.trans (le_mul_of_one_le_left T0 hC)
  have T0 : 0 < T := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos C0.le (not_lt.1 h)
    linarith
  have ST : S ≤ T / 10 ^ 6 := by
    have : C * (10 ^ 6 * S) ≤ C * T := by linarith
    have := le_of_mul_le_mul_left this C0
    rw [le_div_iff₀ (by norm_num)]; linarith
  have C2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have CC : C ≤ C ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left C0.le hC
  have g : FanChangeGain G B lo θ g e (T / (10 ^ 180 * (10 ^ 4 * C ^ 2))) := by
    have big : ∀ {r : ℝ}, 0 < r → r ≤ 10 ^ 180 * (10 ^ 4 * C ^ 2) → T / (10 ^ 180 * (10 ^ 4 * C ^ 2)) ≤ T / r := fun h0 h => div_le_div_of_nonneg_left T0.le h0 h
    have b15 : (15 : ℝ) ≤ 10 ^ 180 * (10 ^ 4 * C ^ 2) := by
      have := mul_le_mul_of_nonneg_left C2 (by norm_num : (0 : ℝ) ≤ 10 ^ 184)
      linarith
    by_cases kA : 10 ^ 5 * C * L ≤ T
    · have a1 : L ≤ C * L := le_mul_of_one_le_left L0.le hC
      exact (gap (T / 2000) (by positivity) (by linarith) (by linarith)).mono (big (by norm_num) b15)
    push Not at kA
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = T / (10 ^ 5 * C ^ 2) := ⟨_, rfl⟩
    have μ0 : 0 < μ := hμ ▸ by positivity
    have μT : μ ≤ T / 10 ^ 5 := hμ ▸ div_le_div_of_nonneg_left T0.le (by norm_num) (by linarith)
    have r2 : μ ≤ L := by
      rw [hμ, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right CC (by positivity : 0 ≤ 10 ^ 5 * L)
      linarith
    have r1 : μ ≤ rungsRung c lo (k + 2) := by
      rw [hμ, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 10 ^ 5 * C)
      linarith [show 10 ^ 5 * C * (C * rungsRung c lo (k + 2)) = rungsRung c lo (k + 2) * (10 ^ 5 * C ^ 2) by ring]
    have fin : ∀ {r : ℝ}, 0 < r → r ≤ 10 ^ 179 → T / (10 ^ 180 * (10 ^ 4 * C ^ 2)) ≤ μ / r := fun {r} h0 h => by
      rw [hμ, div_div]
      refine big (by positivity) ?_
      have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 10 ^ 5 * C ^ 2)
      linarith
    by_cases k1 : μ / 1536 ≤ ∑ j ∈ Finset.range (k + 2), fanTwoGatesMin c lo j
    · have g : FanChangeGain G B lo θ g e (_ / (3 * 10 ^ 175)) := fanSides_gain H h1 h2 hlo hg he
      refine g.mono ((fin (r := 1536 * (3 * 10 ^ 175)) (by norm_num) (by norm_num)).trans ?_)
      rw [← div_div]
      exact div_le_div_of_nonneg_right k1 (by positivity)
    have light : ∀ j < k + 2, rungsSide c lo (f j) j ≤ μ / 1536 := fun j hj => by
      have b1 : rungsSide c lo (f j) j ≤ fanTwoGatesMin c lo j := by
        have := hs j hj
        refine le_min ?_ ?_ <;> revert this <;> cases f j <;> simp
      exact (b1.trans (Finset.single_le_sum (f := fun j => fanTwoGatesMin c lo j) (fun j hj => le_min (ps _ j (Finset.mem_range.1 hj)).le (ps _ j (Finset.mem_range.1 hj)).le) (Finset.mem_range.2 hj))).trans (not_le.1 k1).le
    have l0 := light k (by omega)
    have l1 := light (k + 1) (by omega)
    by_cases k2 : (∃ b, g = c b (k + 1) ∨ g = c b (k + 2)) ∨ e ≠ c (!f (k + 1)) (k + 2)
    · exact (fanGrow_corner (α := μ / 24) (k := k + 1) H (f (k + 1)) h1 h2 (by linarith) (by linarith) hP hT hmin r1 r2 (by linarith) k2).mono (by have := fin (r := 192) (by norm_num) (by norm_num); linarith)
    by_cases k3 : J ≤ T / 10 ^ 4
    · exact (gap (T / 2000) (by positivity) (by linarith) (by linarith)).mono (big (by norm_num) b15)
    by_cases k4 : ρ ≤ T / 10 ^ 4
    · refine (fanMiddle_gain h1 hlo hmin (fanMiddle_corner_plan (δ := T / 2000) H (f (k + 1)) (f k) (by linarith) hlo hg he (by positivity) ?_ fun Q hQ => by linarith [hmin Q hQ])).mono (big (by norm_num) b15)
      linarith
    push Not at k2 k3 k4
    obtain ⟨k5, rfl⟩ := k2
    obtain ⟨b, x, hx, rfl⟩ := (H.mem g).1 hg
    have hx' : x ≤ k := by
      have h1 : x ≠ k + 1 := fun h => (k5 b).1 (h ▸ rfl)
      have h2 : x ≠ k + 2 := fun h => (k5 b).2 (h ▸ rfl)
      omega
    exact (fanGrow_exit_ladder (α := μ / 24) H (f (k + 1)) (f k) b hx' h1 h2 (by linarith) (by linarith) hlo hP hT hmin r1 r2 (by linarith) (by linarith) (by linarith) (by linarith)).mono (by have := fin (r := 768) (by norm_num) (by norm_num); linarith)
  refine fanGrow_of_gain h1 h2 hlo hP hT (by linarith) ?_ g
  linarith

end Ladder

/-! ## The ratio -/

section Ratio

variable {I : Instance} {K M m x y : ℕ} {c : Bool → ℕ → Fin I.known.n} {f : ℕ → Bool} {C D : ℝ}

open Classical in
/-- **The rule for three light groups**: it follows a plan with ratio `8/5` if there is one. -/
noncomputable def fanMiddleRule : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K (8 / 5) W then modesFollow K (Classical.choose h) v else oppositeRule.next K v

/-- With such a plan the rule has ratio at most `8/5`. -/
theorem fanMiddle_rule (h : ∃ W, ModesPlan I.known.G (ChordsOk I.known.G Finset.univ I.known.lo I.known.vartheta) Finset.univ I.known.s I.known.t (8 / 5) W) : Solves fanMiddleRule I ∧ ratio fanMiddleRule I ≤ 8 / 5 := by
  obtain ⟨W, hW⟩ := h
  have hex : ∃ W, ModesGlobal I.known (8 / 5) W := ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩
  have hW := Classical.choose_spec hex
  obtain ⟨h1, h2⟩ := modes_follow (A := fanMiddleRule) hW.online (hW.tour I.w) fun v => by
    simp only [fanMiddleRule]; exact dite_eq_left hex
  exact ⟨h1, lowTheta_ratio_of_tours (by norm_num) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **One long gap between two small ladders, for `ϑ ≤ 4`** (part of item (3)): the ratio is at most `8/5`.  All side links but the long one cost together at most `S`; the long link and all rungs of one of the two small ladders are at least `2000 S`. -/
theorem fanMiddle_gap_ratio (H : RungsLadder I.known.G Finset.univ K c) (hm : m < K) (a : Bool) {S : ℝ} (hS : ∑ j ∈ Finset.range K, rungsSide c I.known.lo a j + ∑ j ∈ (Finset.range K).erase m, rungsSide c I.known.lo (!a) j ≤ S)
    (hL : 2000 * S ≤ rungsSide c I.known.lo (!a) m) (hr : (∀ i ≤ m, 2000 * S ≤ rungsRung c I.known.lo i) ∨ ∀ i, m < i → i ≤ K → 2000 * S ≤ rungsRung c I.known.lo i) (h2 : I.known.vartheta ≤ 4) :
    Solves fanMiddleRule I ∧ ratio fanMiddleRule I ≤ 8 / 5 := by
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  have ps : ∀ a, ∀ j < K, 0 < rungsSide c I.known.lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have a1 : 0 < ∑ j ∈ Finset.range K, rungsSide c I.known.lo a j := Finset.sum_pos (fun j hj => ps a j (Finset.mem_range.1 hj)) ⟨m, Finset.mem_range.2 hm⟩
  have a2 : 0 ≤ ∑ j ∈ (Finset.range K).erase m, rungsSide c I.known.lo (!a) j := Finset.sum_nonneg fun j hj => (ps _ j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))).le
  refine fanMiddle_rule (fanMiddle_gap_plan (δ := S) H hm a h2 hlo (Finset.mem_univ _) (Finset.mem_univ _) (by linarith) (by linarith) (by linarith) fun Q hQ => ?_)
  rcases hr with hr | hr
  · exact fanMiddle_heavy H hm a hlo hL hr hQ
  · exact fanMiddle_heavy_right H hm a hlo hL hr hQ

/-- **Two large gaps at the end, any rungs before them** (item (2)): see `fanMiddle_scales_plan`. -/
theorem fanMiddle_scales (H : RungsLadder I.known.G Finset.univ K c) (hK : 2 ≤ K) (hC : 1 ≤ C) (hs : ∀ j < K, rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!f j) j)
    (hb : rungsSide c I.known.lo (!f (K - 2)) (K - 2) ≤ C * rungsSide c I.known.lo (!f (K - 1)) (K - 1)) (hr : rungsSide c I.known.lo (!f (K - 1)) (K - 1) ≤ C * rungsRung c I.known.lo K)
    (hS : 10 ^ 6 * C * ∑ j ∈ Finset.range (K - 2), (rungsSide c I.known.lo false j + rungsSide c I.known.lo true j) ≤ rungsSide c I.known.lo (!f (K - 1)) (K - 1)) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 185 * C ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 185 * C ^ 2) :=
  fanManyGates_rule h2 (fanGrow_lt (by omega) (one_le_pow₀ hC)) (fanMiddle_scales_plan H hK h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (Finset.mem_univ _) (Finset.mem_univ _) hC hs hb hr hS)

/-- **The turned case** (item (2)): the large gaps `0` and `1` first, the small ladder after them. -/
theorem fanMiddle_scales_turned (H : RungsLadder I.known.G Finset.univ K c) (hK : 2 ≤ K) (hC : 1 ≤ C) (hs : ∀ j < K, rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!f j) j)
    (hb : rungsSide c I.known.lo (!f 1) 1 ≤ C * rungsSide c I.known.lo (!f 0) 0) (hr : rungsSide c I.known.lo (!f 0) 0 ≤ C * rungsRung c I.known.lo 0)
    (hS : 10 ^ 6 * C * ∑ j ∈ Finset.Ico 2 K, (rungsSide c I.known.lo false j + rungsSide c I.known.lo true j) ≤ rungsSide c I.known.lo (!f 0) 0) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 185 * C ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 185 * C ^ 2) := by
  have t : ∀ b, ∀ j < K, rungsSide (fun a j => c a (K - j)) I.known.lo b j = rungsSide c I.known.lo b (K - 1 - j) := fun b j hj => fanApart_turned_side c I.known.lo b hj
  have e1 : K - 1 - (K - 1) = 0 := by omega
  have e2 : K - 1 - (K - 2) = 1 := by omega
  have e3 : rungsRung (fun a j => c a (K - j)) I.known.lo K = rungsRung c I.known.lo 0 := by simp only [rungsRung, Nat.sub_self]
  refine fanMiddle_scales (f := fun j => f (K - 1 - j)) H.turn hK hC (fun j hj => ?_) ?_ ?_ ?_ h1 h2
  · rw [t _ j hj, t _ j hj]; exact hs _ (by omega)
  · rw [t _ _ (by omega), t _ _ (by omega), e1, e2]; exact hb
  · rw [t _ _ (by omega), e1, e3]; exact hr
  · rw [t _ _ (by omega), e1]
    refine le_trans (le_of_eq ?_) hS
    congr 1
    refine Finset.sum_bij' (fun j _ => K - 1 - j) (fun j _ => K - 1 - j) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_
    · have := Finset.mem_range.1 hj; exact Finset.mem_Ico.2 (by omega)
    · have := Finset.mem_Ico.1 hj; exact Finset.mem_range.2 (by omega)
    · have := Finset.mem_range.1 hj; omega
    · have := Finset.mem_Ico.1 hj; omega
    · have := Finset.mem_range.1 hj
      rw [t _ _ (by omega), t _ _ (by omega)]

end Ratio

section Scales

variable {I : Instance} {K M m x y : ℕ} {c : Bool → ℕ → Fin I.known.n} {D : ℝ}

/-- **Links that are short in the metric**: between the columns of `s` and `t` every longer side link is at least `D`, and the two ends of every rung and side link have distance at most `M D`.  The gain depends on `M` only; the links may have any prices. -/
theorem fanMiddle_metric_ratio (H : RungsLadder I.known.G Finset.univ K c) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) (hD : 0 < D) (hM : 1 ≤ M)
    (hl : ∀ j, min x y ≤ j → j < max x y → D ≤ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ∧ ∀ a, FanMiddleNear I.known.G Finset.univ I.known.lo (M * D) (c a j) (c a (j + 1)))
    (hr : ∀ j, min x y ≤ j → j ≤ max x y → FanMiddleNear I.known.G Finset.univ I.known.lo (M * D) (c false j) (c true j)) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ fanSizesExp (2 * M))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ fanSizesExp (2 * M) := by
  refine fanManyGates_rule h2 (fanLight_exp_lt (by unfold fanSizesExp; omega)) ?_
  rw [hg, he]
  exact fanMiddle_metric_plan H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hM hx hy hD hl hr b b'

/-- **Any number of large gaps, anywhere** (item (1)): between the columns of `s` and `t` the longer side links are at least `D`, without an upper bound; the shorter side links and the rungs are at most `M D`. -/
theorem fanMiddle_large_gaps (H : RungsLadder I.known.G Finset.univ K c) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) (hD : 0 < D) (hM : 1 ≤ M)
    (hl : ∀ j, min x y ≤ j → j < max x y → D ≤ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ∧ min (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ≤ M * D)
    (hr : ∀ j, min x y ≤ j → j ≤ max x y → rungsRung c I.known.lo j ≤ M * D) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ fanSizesExp (2 * (3 * M)))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ fanSizesExp (2 * (3 * M)) := by
  have hmax : max x y ≤ K := max_le hx hy
  have MD : 0 < M * D := mul_pos (by exact_mod_cast hM) hD
  have e0 : ((3 * M : ℕ) : ℝ) * D = M * D + M * D + M * D := by push_cast; ring
  have mono : ∀ {R R' : ℝ} {p q}, R ≤ R' → FanMiddleNear I.known.G Finset.univ I.known.lo R p q → FanMiddleNear I.known.G Finset.univ I.known.lo R' p q := fun h ⟨l, l1, l2⟩ => ⟨l, l1, l2.trans h⟩
  have rg : ∀ a, ∀ j, min x y ≤ j → j ≤ max x y → FanMiddleNear I.known.G Finset.univ I.known.lo (M * D) (c a j) (c (!a) j) := fun a j j1 j2 =>
    fanMiddle_near_link (H.rung a (j2.trans hmax)) (by rw [rungs_rung I.known.lo a]; exact hr j j1 j2)
  refine fanMiddle_metric_ratio H hx hy b b' hg he hD (by omega) (fun j j1 j2 => ⟨(hl j j1 j2).1, fun a => ?_⟩) (fun j j1 j2 => mono (by rw [e0]; linarith) (rg false j j1 j2)) h1 h2
  have near : ∀ a, rungsSide c I.known.lo a j ≤ M * D → FanMiddleNear I.known.G Finset.univ I.known.lo (M * D) (c a j) (c a (j + 1)) := fun a h => fanMiddle_near_link (H.side a (by omega)) h
  rw [e0]
  have : rungsSide c I.known.lo a j ≤ M * D ∨ rungsSide c I.known.lo (!a) j ≤ M * D := by
    rcases min_le_iff.1 (hl j j1 j2).2 with h | h <;> cases a <;> simp [h]
  rcases this with h | h
  · exact mono (by linarith) (near a h)
  · exact ((rg a j j1 j2.le).trans (near _ h)).trans (rg a (j + 1) (by omega) (by omega)).symm

/-- **Two scales, the large gap in the middle** (item (1)): gap `m` has a small ladder on both sides.  Its longer link and the two rungs next to it may have any prices.  All other side links and rungs are at most `M D`, the shorter link of gap `m` too, and the longer link of each gap is at least `D`.  `s` and `t` are any two nodes. -/
theorem fanMiddle_two_scales (H : RungsLadder I.known.G Finset.univ K c) (m1 : 1 ≤ m) (m2 : m + 2 ≤ K) (hD : 0 < D) (hM : 1 ≤ M) (hl : ∀ j < K, D ≤ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j))
    (hs : ∀ j < K, j ≠ m → ∀ a, rungsSide c I.known.lo a j ≤ M * D) (hm : min (rungsSide c I.known.lo false m) (rungsSide c I.known.lo true m) ≤ M * D) (hr : ∀ i ≤ K, i ≠ m → i ≠ m + 1 → rungsRung c I.known.lo i ≤ M * D)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ fanSizesExp (2 * (7 * M)))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ fanSizesExp (2 * (7 * M)) := by
  obtain ⟨b, x, hx, hg⟩ := (H.mem I.known.s).1 (Finset.mem_univ _)
  obtain ⟨b', y, hy, he⟩ := (H.mem I.known.t).1 (Finset.mem_univ _)
  have hmax : max x y ≤ K := max_le hx hy
  have MD : 0 < M * D := mul_pos (by exact_mod_cast hM) hD
  have e0 : ((7 * M : ℕ) : ℝ) * D = (M * D + M * D + M * D) + M * D + (M * D + M * D + M * D) := by push_cast; ring
  have mono : ∀ {R R' : ℝ} {p q}, R ≤ R' → FanMiddleNear I.known.G Finset.univ I.known.lo R p q → FanMiddleNear I.known.G Finset.univ I.known.lo R' p q := fun h ⟨l, l1, l2⟩ => ⟨l, l1, l2.trans h⟩
  have sd : ∀ a, ∀ j < K, rungsSide c I.known.lo a j ≤ M * D → FanMiddleNear I.known.G Finset.univ I.known.lo (M * D) (c a j) (c a (j + 1)) := fun a j hj h => fanMiddle_near_link (H.side a hj) h
  have rs : ∀ a, ∀ j ≤ K, j ≠ m → j ≠ m + 1 → FanMiddleNear I.known.G Finset.univ I.known.lo (M * D) (c a j) (c (!a) j) := fun a j hj h h' =>
    fanMiddle_near_link (H.rung a hj) (by rw [rungs_rung I.known.lo a]; exact hr j hj h h')
  -- the two rungs next to the gap have a way over the next column
  have rm : ∀ a, FanMiddleNear I.known.G Finset.univ I.known.lo (M * D + M * D + M * D) (c a m) (c (!a) m) := fun a => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have s := fun a => sd a k (by omega) (hs k (by omega) (by omega) a)
    exact ((s a).symm.trans (rs a k (by omega) (by omega) (by omega))).trans (s (!a))
  have rm' : ∀ a, FanMiddleNear I.known.G Finset.univ I.known.lo (M * D + M * D + M * D) (c a (m + 1)) (c (!a) (m + 1)) := fun a => by
    have s := fun a => sd a (m + 1) (by omega) (hs (m + 1) (by omega) (by omega) a)
    exact ((s a).trans (rs a (m + 2) (by omega) (by omega) (by omega))).trans (s (!a)).symm
  refine fanMiddle_metric_ratio H hx hy b b' hg.symm he.symm hD (by omega) (fun j j1 j2 => ⟨hl j (by omega), fun a => ?_⟩) (fun j j1 j2 => ?_) h1 h2
  · rw [e0]
    by_cases k : j = m
    · subst k
      have : rungsSide c I.known.lo a j ≤ M * D ∨ rungsSide c I.known.lo (!a) j ≤ M * D := by
        rcases min_le_iff.1 hm with h | h <;> cases a <;> simp [h]
      rcases this with h | h
      · exact mono (by linarith) (sd a j (by omega) h)
      · exact ((rm a).trans (sd _ j (by omega) h)).trans (rm' a).symm
    · exact mono (by linarith) (sd a j (by omega) (hs j (by omega) k a))
  · rw [e0]
    by_cases k : j = m
    · subst k; exact mono (by linarith) (rm false)
    by_cases k' : j = m + 1
    · subst k'; exact mono (by linarith) (rm' false)
    · exact mono (by linarith) (rs false j (by omega) k k')

/-- **The instances of `fanMiddle_two_scales`**: `n` gaps, the large gap `m` with a small ladder on both sides.  The longer link `L ≥ 1` of gap `m` and the rungs `m`, `m + 1` are any numbers; every other longer link is `1`, every shorter link is any `σ j ≤ 1` on any side, and every other rung is at most `M`.  One gain for all lengths and all `L`. -/
theorem fanMiddle_example {n m : ℕ} (m1 : 1 ≤ m) (m2 : m + 2 ≤ n) {M : ℕ} (hM : 1 ≤ M) {L θ : ℝ} (hL : 1 ≤ L) {r σ : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr' : ∀ i ≤ n, i ≠ m → i ≠ m + 1 → r i ≤ M) (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 1) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ}
    (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else if j = m then L else 1) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then (if j = m then L else 1) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ fanSizesExp (2 * (7 * M)))) J ≤ min θ 2 - 1 / 10 ^ fanSizesExp (2 * (7 * M)) := by
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have l1 : ∀ j, (1 : ℝ) ≤ if j = m then L else 1 := fun j => by split_ifs; exacts [hL, le_rfl]
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := r) (α := fun j => if f j then (if j = m then L else 1) else σ j) (β := fun j => if f j then σ j else if j = m then L else 1) hr
    (fun j => by have := l1 j; have := (hσ j).1; cases f j <;> simp <;> linarith) (fun j => by have := l1 j; have := (hσ j).1; cases f j <;> simp <;> linarith) (by linarith : 1 ≤ θ) hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanMiddle_two_scales (I := ⟨_, w, h'⟩) (D := 1) H m1 m2 one_pos hM (fun j hj => ?_) (fun j hj hjm a => ?_) ?_ (fun i hi k k' => ?_) (h1.trans hv.ge) (hv.le.trans h2)
  · rwa [hv] at this
  · change 1 ≤ max (rungsSide c I'.lo false j) (rungsSide c I'.lo true j)
    rw [e2 j hj, e3 j hj]
    cases f j
    · exact le_max_of_le_right (by simpa using l1 j)
    · exact le_max_of_le_left (by simpa using l1 j)
  · change rungsSide c I'.lo a j ≤ M * 1
    have := (hσ j).2
    cases a
    · rw [e3 j hj]; cases f j <;> simp [hjm] <;> linarith
    · rw [e2 j hj]; cases f j <;> simp [hjm] <;> linarith
  · change min (rungsSide c I'.lo false m) (rungsSide c I'.lo true m) ≤ M * 1
    have := (hσ m).2
    rw [e2 m (by omega), e3 m (by omega)]
    cases f m
    · exact min_le_of_left_le (by simp; linarith)
    · exact min_le_of_right_le (by simp; linarith)
  · change rungsRung c I'.lo i ≤ M * 1
    rw [e1 i hi, mul_one]; exact hr' i hi k k'

end Scales

section Example

/-- **Instances of `fanMiddle_gap_ratio`, also for `ϑ > 2`**: `n` gaps, gap `m` has the long link `L ≥ 1`, all rungs are any numbers from `1` on, and all other side links are `ε` with `4000 n ε ≤ 1`.  `s` and `t` are any two nodes. -/
theorem fanMiddle_gap_example {n m : ℕ} (hm : m < n) {L ε θ : ℝ} (hL : 1 ≤ L) (h0 : 0 < ε) (hε : 4000 * (n * ε) ≤ 1) {r : ℕ → ℝ} (hr : ∀ i, 1 ≤ r i) (h1 : 1 ≤ θ) (h2 : θ ≤ 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = if j = m then L else ε) ∧ (∀ j < n, rungsSide c I.lo false j = ε) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves fanMiddleRule J ∧ ratio fanMiddleRule J ≤ 8 / 5 := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := r) (α := fun _ => ε) (β := fun j => if j = m then L else ε) (fun i => by linarith [hr i]) (fun _ => h0) (fun j => by split_ifs <;> linarith) h1 hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  refine fanMiddle_gap_ratio (I := ⟨_, w, h'⟩) (S := 2 * (n * ε)) H hm false ?_ ?_ (Or.inl fun i hi => ?_) (hv.le.trans h2)
  · have a1 : ∑ j ∈ Finset.range n, rungsSide c I'.lo false j = n * ε := by
      rw [Finset.sum_congr rfl fun j hj => e3 j (Finset.mem_range.1 hj)]; simp
    have a2 : ∑ j ∈ (Finset.range n).erase m, rungsSide c I'.lo true j ≤ n * ε := by
      have : ∑ j ∈ (Finset.range n).erase m, rungsSide c I'.lo true j = ∑ j ∈ (Finset.range n).erase m, ε := Finset.sum_congr rfl fun j hj => by
        rw [e2 j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj)), ite_eq_right (Finset.ne_of_mem_erase hj)]
      rw [this]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => h0.le).trans (le_of_eq (by simp))
    change ∑ j ∈ Finset.range n, rungsSide c I'.lo false j + ∑ j ∈ (Finset.range n).erase m, rungsSide c I'.lo true j ≤ 2 * (n * ε)
    linarith
  · change 2000 * (2 * (n * ε)) ≤ rungsSide c I'.lo true m
    rw [e2 m hm, ite_eq_left rfl]; linarith
  · change 2000 * (2 * (n * ε)) ≤ rungsRung c I'.lo i
    rw [e1 i (by omega)]; linarith [hr i]

end Example

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMiddle
