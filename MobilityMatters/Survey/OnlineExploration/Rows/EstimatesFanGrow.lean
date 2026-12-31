module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanLong
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders whose longer side links grow, with rungs of the same size

Hub task #7781 (continues `EstimatesFanLong`, #7765), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
The task asks for (a) a gain that does not depend on the length, or (b) a family on which the ratio of every strategy tends to `min(ϑ, 2)`, for rungs of about the size of the longer side links.  **(a) is proved** for longer side links that grow by a fixed factor or faster, items (1) and (2) of the task; so (b) is excluded for these ladders.  Item (3), two scales, is proved for a small ladder before one large gap.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  `5/3 ≤ ϑ ≤ 2`; `s` and `t` are any two nodes.

1. **The ratio** (`fanGrow_ratio`) is at most `min(ϑ, 2) - 1 / (10¹⁸⁶ C⁴ D²)` under `FanGrowSides`: the longer side links up to the last gap cost together at most `D` times the last one, and the same holds up to the last gap but one; rung `0` is at most `C` times the longer link of gap `0`; rung `K` is at least `1 / C` times that of gap `K - 1`, and rung `K - 1` at least `1 / C` times that of gap `K - 2`.
   Nothing is asked of the number of gaps, of the other rungs, and of the sides and sizes of the shorter links.  `fanGrow_ratio_turned` is the same for links that shrink.
2. **Links `2 ^ j`** (`fanGrow_double`, item (1)): rungs `i` between `2 ^ i / C` and `C 2 ^ i`; the gain `1 / (4 · 10¹⁸⁶ C⁴)` depends on `C` only.
3. **Links `q ^ j`** (`fanGrow_geometric`, item (2)), for each `q > 1`, with `D = q / (q - 1)`.  `fanGrow_example` allows any growth by at least the factor `q`, so very different scales may follow each other.
4. **Two scales** (`fanGrow_scales`, item (3) in part): the side links before the last two gaps and rung `0` cost together at most `1 / (10⁵ C³)` times the longer link of the last gap.  The small ladder may have any shape.
5. **A node with two heavy links** (`fanGrow_two`), in any graph: if a node other than `s` and `t` has only two links and both cost at least a fixed part of the least price, there is a gain.

## Proof

Only the last two columns matter.  Let `T` be the least price; a link is *heavy* if it costs a fixed part of `T`, a tour is *nearly best* if it costs at most a little more than `T`.  The shorter side links are light, otherwise `fanSides_gain` (#7679) is enough.

*One look* (`fanGrow_look`, any graph).  Let `S` and `Q` be nearly best tours with a common beginning on which the robot sees the heavy link `E`; `Q` uses `E`, and each nearly best tour uses `E` or shares a heavy link with `S`.  If `E` is cheap the robot goes on with `Q`, otherwise with `S`.
The gain is a fixed part of `T`: a cheap `E` is a saving for the robot; a dear `E` is a loss for an offline tour that uses it; on a shared link both pay the same; and other tours are not nearly best.

Let `d` be the node of the last column on the side of the longer link.  It has two links, both heavy, and each tour uses one of them.

* `s` lies in the last two columns, or everything before column `K - 1` is light (`fanGrow_start`): the robot sees one of the two links at little cost.
* `d` is neither `s` nor `t` (`fanGrow_two`): a cheap walk through all other nodes meets one neighbour of `d` before the other.  The robot looks there, and serves `d` from this neighbour or from the other one.
* `d = t` and `s` lies before column `K - 1` (`fanGrow_exit`).  The shorter side links join the last two columns to two groups, `M` with a light link to the columns before and `N` with a heavy one.  A nearly best tour that uses both links of `t` can be followed (`fanGrow_fixed`).  If all nearly best tours use the same heavy link, so can any of them (`fanGrow_all`).
  Otherwise the walk `W`, then `M`, rung `K - 1`, `N`, `t` is nearly best, where `W` is a cheapest walk through the columns before (`fanGrow_core`, `fanGrow_price`).  A nearly best tour that shares no heavy link with it visits `N` over the heavy link behind it, forth and back; the robot sees this link on `W` and can use it at once.

## A computation, not a proof

Before the proof small games were solved exactly by a local program (8 CPU-minutes; nothing of it is used here): shorter links `0`, longer links `q ^ j`, rungs up to three times a longer link, `θ = 2`, true weights only at the two ends of the intervals, a local search over the rungs.
Least gain found, as a part of `T`, for 3, 4, 5, 6 columns: `0.64, 0.57, 0.58, 0.72` for `q = 1.3` and `0.60, 0.55, 0.62, 0.83` for `q = 2`.  The searches for 5 and 6 columns had few steps.

## Status

"Bounds" means: `5/3 ≤ θ ≤ 2`, `0 ≤ α`, `24 α ≤ μ`, and each tour costs at least `T` (a tour is a walk through all nodes from the start to the exit).  "Heavy" means a price of at least `μ`.  "`P`" means: a tour of price `T`.

| source | Lean | status |
|---|---|---|
| (none) walks joined, cut, forth and back | `fanGrow_glue`, `fanGrow_split`, `fanGrow_back`, `fanGrow_there` | PROVED (hypotheses: walks with a common end; a node of the walk; a link; a walk) |
| (none) nodes of a walk moved by a map | `fanGrow_collapse` | PROVED (hypotheses: a walk; each used link is moved to a node or to a link of at most its new price) |
| (none) uses of a link | `fanGrow_use_add`, `fanGrow_once`, `fanGrow_twice`, `fanGrow_ends` | PROVED (hypotheses: prices add up; a walk between two sides joined by one used link; the same with both ends on one side; a node with links to two nodes only, and another node on the walk) |
| (none) a shared heavy link; a tour that is not nearly best | `fanGrow_share`, `fanGrow_dear` | PROVED (hypotheses: `5/3 ≤ θ`, `0 ≤ α`, true weights in the intervals, two tours and their prices; for the first also `θ ≤ 2`, `24 α ≤ μ`) |
| (none) a fixed tour | `fanGrow_fixed` | PROVED (hypotheses: bounds, a tour of price at most `T + α / 2` that shares a heavy link with each tour up to `T + α`) |
| (none) **one look** | `fanGrow_look` | PROVED (hypotheses: bounds, two tours up to `T + α / 2` and `T + μ / 12` with a common beginning that sees a heavy link of the second; each tour up to `T + α` uses it or shares a heavy link with the first) |
| (none) one link for all nearly best tours | `fanGrow_all` | PROVED (hypotheses: bounds, `P`, a heavy link that each tour up to `T + α` uses) |
| (none) a look near the start | `fanGrow_start` | PROVED (hypotheses: bounds, `P`, a closed walk up to `α / 4` that sees one of two heavy links, each tour uses one of the two) |
| (none) **a node with two heavy links**, any graph | `fanGrow_two_order`, `fanGrow_two` | PROVED (hypotheses: bounds, a node with links to two nodes only, both heavy; it is not the start; for the first also a walk through the other nodes and its price; for the second `P` and it is not the exit) |
| (none) the end of a graph, the nodes and links before it | `FanGrowEnd`, `fanGrowCore`, `fanGrowPart` | DEFINED |
| (none) the part of a tour before the end, its price | `fanGrow_core`, `fanGrow_price` | PROVED (hypotheses: lower ends `> 0`; for the first `FanGrowEnd`, the start before the end, a tour without the link `q n₀` or without the two links `m₁ n₁`, `n₂ t`; for the second a walk and two different links with a node in the end) |
| (none) **the exit behind two groups**, any graph | `fanGrow_exit` | PROVED (hypotheses: bounds, lower ends `> 0`, `P`, `FanGrowEnd`, the start before the end, four heavy links, four ways inside the end of the given prices) |
| (none) nodes of a ladder | `fanGrow_nbr`, `fanGrow_ne`, `fanGrow_way`, `fanGrow_core_mem`, `fanGrow_corner_use` | PROVED (hypotheses: `RungsLadder` and columns in the ladder; `fanGrow_way`: a chain of links) |
| (none) the last two columns are such an end | `fanGrow_end_same`, `fanGrow_end_change` | PROVED (hypotheses: `RungsLadder` with at least three columns) |
| (none) the three cases in a ladder | `fanGrow_corner`, `fanGrow_exit_ladder`, `fanGrow_light` | PROVED (hypotheses: `RungsLadder`, bounds, `P`; the last rung and longer link heavy, the shorter link light; then: the start in the last two columns or the exit not in the corner; or the start before and the exit in the corner, the same for the rung and the links before, lower ends `> 0`; or a light way to column `K - 2`) |
| (none) **the gain from the last two columns** | `fanGrow_tail` | PROVED (hypotheses: `RungsLadder`, `K ≥ 1`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, `f` names the shorter links, `P` of least price, `1 ≤ C₁ ≤ C`, prices of the last links against `T`, and one of two conditions on the columns before) |
| (none) a tour and a way over the rung `0` | `fanGrow_round`, `fanGrow_first` | PROVED (hypotheses: `RungsLadder`, lower ends `> 0`, nodes of the ladder) |
| (none) growing longer links | `FanGrowSides` | DEFINED |
| (none) from a gain to a plan | `fanGrow_of_gain`, `fanGrow_lt` | PROVED (hypotheses: `5/3 ≤ θ ≤ 2`, lower ends `> 0`, `P`, the gain, constants; `n ≥ 1` and `X ≥ 1`) |
| (none) **the plans** | `fanGrow_plan`, `fanGrow_scales_plan` | PROVED (hypotheses: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, `C ≥ 1`; for the first `K ≥ 1`, `D ≥ 1`, `FanGrowSides`; for the second `K ≥ 2` and the conditions of `fanGrow_scales`) |
| (none) **the ratio, growing or shrinking longer links** (option (a)) | `fanGrow_ratio`, `fanGrow_ratio_turned` | PROVED (hypotheses: `RungsLadder` on all nodes, `K ≥ 1`, `C ≥ 1`, `D ≥ 1`, `5/3 ≤ ϑ ≤ 2`, `FanGrowSides` for the ladder, or for the ladder read from right to left) |
| (none) **two scales** (item (3) in part) | `fanGrow_scales` | PROVED (hypotheses: `RungsLadder` on all nodes, `K ≥ 2`, `C ≥ 1`, `5/3 ≤ ϑ ≤ 2`, `f` names the shorter links; the longer link of gap `K - 2` at most `C` times that of gap `K - 1`, rung `K` at least `1 / C` times it, the price before at most `1 / (10⁵ C³)` times it) |
| (none) sums of growing numbers | `fanGrow_sum` | PROVED (hypotheses: `q > 1`, positive numbers, each at least `q` times the one before) |
| (none) the instances | `fanGrow_example` | PROVED (hypotheses: `n ≥ 1`, `q > 1`, `C ≥ 1`, rungs and links `> 0`, `q l j ≤ l (j + 1)`, `σ j ≤ l j`, `r 0 ≤ C l 0`, `l i ≤ C r (i + 1)` for the last two `i < n`, `5/3 ≤ θ ≤ 2`, two different nodes) |
| (none) **links `q ^ j`** (item (2)) | `fanGrow_geometric` | PROVED (hypotheses: `n ≥ 1`, `q > 1`, `C ≥ 1`, `q ^ i / C ≤ r i ≤ C q ^ i`, `0 < σ j ≤ q ^ j`, `5/3 ≤ θ ≤ 2`, two different nodes) |
| (none) **links `2 ^ j`** (item (1)) | `fanGrow_double` | PROVED (the same with `q = 2`) |
| (none) a family on which the ratio of every strategy tends to `min(ϑ, 2)` (option (b)) | none | NOT STATED: `fanGrow_ratio` excludes it for fixed `C` and `D` in this class |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. `fanGrow_scales` has no turned version (large gap first), and it needs rung `0` light: the small ladder before the last two gaps is bounded against the longer link of the last gap, with rung `0` part of that bound.  `fanMiddle_scales_turned` and `fanMiddle_scales` (`EstimatesFanMiddle`, #7785) cover parts of this item: the turned case and the rung-`0` bound.
2. **The largest links in the middle of the ladder**: longer links that first grow and then shrink, or several large gaps with small ones between them and behind them, unless an earlier file applies.  Then neither end of the ladder carries a fixed part of the least price.  This is the open part of item (3).
3. **A cheap rung at the heavy end**: rung `K` below `1 / C` times the longer link of gap `K - 1`, or rung `K - 1` below `1 / C` times that of gap `K - 2` (unless `fanGrow_scales` applies).  `fanLong_ratio` covers gaps where the way over both rungs and the shorter link is cheaper than the longer link by a fixed part; ladders with both kinds of gaps are open.  Also a rung `0` above `C` times the longer link of gap `0`.
4. The gain falls as `(q - 1)²` for `q → 1` and as `C⁻⁴`.  Longer links that grow slowly or stay within a factor `M` are covered only by `fanSizes_ratio`, whose gain falls with `M`.
5. `ϑ > 2` and `ϑ < 5/3`; the ladder with one column; graphs that are not ladders, except for `fanGrow_two` and `fanGrow_exit`; randomised algorithms; lower bounds.

The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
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

/-! ## Walks: joining, cutting, counting -/

section Walks

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {g e p q r x y : V} {l T : List V}

/-- Two walks are joined; the first one is a beginning of the new walk. -/
theorem fanGrow_glue (h1 : LooksWay G B x y l) (h2 : LooksWay G B y r T) :
    ∃ M, LooksWay G B x r M ∧ l <+: M ∧ (∀ w, walkWeight w M = walkWeight w l + walkWeight w T) ∧ ∀ v, v ∈ M ↔ v ∈ l ∨ v ∈ T := by
  refine ⟨_, h1.glue h2, ?_, fun w => looks_glue_weight w h1.last h2.head, looks_glue_mem h1.last h2.head⟩
  obtain ⟨A, T', e1, e2, e3⟩ := looks_glue h1.last h2.head
  rw [e3, e1]
  exact ⟨T', by simp⟩

/-- A walk is cut at one of its nodes: prices and nodes. -/
theorem fanGrow_split (h : LooksWay G B p q l) (hr : r ∈ l) :
    ∃ l₁ l₂, LooksWay G B p r l₁ ∧ LooksWay G B r q l₂ ∧ (∀ w, walkWeight w l = walkWeight w l₁ + walkWeight w l₂) ∧ ∀ v, v ∈ l ↔ v ∈ l₁ ∨ v ∈ l₂ := by
  obtain ⟨A, T, rfl⟩ := List.append_of_mem hr
  obtain ⟨h1, h2⟩ := fanGate_cut h
  exact ⟨A ++ [r], r :: T, h1, h2, fun w => modes_append_weight w A T r, fun v => by simp; tauto⟩

/-- Forth and back over one link. -/
theorem fanGrow_back (h : BranchLink G B x y) : LooksWay G B x x [x, y, x] ∧ ∀ w : Sym2 V → ℝ, walkWeight w [x, y, x] = 2 * w s(x, y) := by
  refine ⟨⟨rfl, rfl, ?_, fun v hv => ?_⟩, fun w => ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h, looks_symm h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [h.2.1, h.2.2, h.2.1]
  · simp only [walkWeight]
    rw [Sym2.eq_swap (a := y)]; ring

/-- A way forth and back. -/
theorem fanGrow_there (h : LooksWay G B x y l) : ∃ M, LooksWay G B x x M ∧ y ∈ M ∧ ∀ w, walkWeight w M = 2 * walkWeight w l := by
  obtain ⟨M, m1, -, m3, m4⟩ := fanGrow_glue h (ladders_reverse h)
  exact ⟨M, m1, (m4 y).2 (Or.inl (List.mem_of_mem_getLast? h.last)), fun w => by rw [m3, looks_reverse]; ring⟩

/-- **A walk is collapsed**: nodes are moved by `φ`.  If every used link is moved to a link of `B'` or to a single node, a walk in `B'` results, through all moved nodes. -/
theorem fanGrow_collapse [DecidableEq V] {B' : Finset V} {lo ψ : Sym2 V → ℝ} (φ : V → V) (hφ : ∀ v ∈ B, φ v ∈ B') : ∀ (l : List V) (g e : V), LooksWay G B g e l →
    (∀ x y, BranchLink G B x y → modesUse s(x, y) l ≠ 0 → (φ x = φ y ∧ 0 ≤ ψ s(x, y)) ∨ (BranchLink G B' (φ x) (φ y) ∧ lo s(φ x, φ y) ≤ ψ s(x, y))) →
    ∃ M, LooksWay G B' (φ g) (φ e) M ∧ (∀ v ∈ l, φ v ∈ M) ∧ walkWeight lo M ≤ walkWeight ψ l
  | [], _, _, hl, _ => by have := hl.head; simp at this
  | [a], g, e, hl, _ => by
    obtain rfl : a = g := by have := hl.head; simpa using this
    obtain rfl : a = e := by have := hl.last; simpa using this
    exact ⟨[φ a], ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact hφ _ (hl.sub _ (by simp))⟩, fun v hv => by rw [List.mem_singleton.1 hv]; simp, by simp [walkWeight]⟩
  | a :: b :: l, g, e, hl, h => by
    obtain rfl : a = g := by have := hl.head; simpa using this
    have hc := hl.chain
    rw [List.isChain_cons_cons] at hc
    have ht : LooksWay G B b e (b :: l) := ⟨rfl, by have := hl.last; rwa [List.getLast?_cons_cons] at this, hc.2, fun v hv => hl.sub v (List.mem_cons_of_mem _ hv)⟩
    obtain ⟨M, m1, m2, m3⟩ := fanGrow_collapse φ hφ (b :: l) b e ht fun x y hxy hu => h x y hxy (by rw [shortSides_use]; omega)
    have e1 : walkWeight ψ (a :: b :: l) = ψ s(a, b) + walkWeight ψ (b :: l) := rfl
    rcases h a b hc.1 (by rw [shortSides_use, ite_eq_left rfl]; omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨M, h1 ▸ m1, fun v hv => ?_, by linarith⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [h1]; exact m2 b (by simp)
      · exact m2 v hv
    · obtain ⟨N, n1, -, n3, n4⟩ := fanGrow_glue (rungs_pair h1) m1
      refine ⟨N, n1, fun v hv => (n4 _).2 ?_, ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inl (by simp)
        · exact Or.inr (m2 v hv)
      · rw [n3, rungs_pair_weight, e1]; linarith

variable [DecidableEq V]

/-- Uses add up as prices do. -/
theorem fanGrow_use_add {l₁ l₂ : List V} (h : ∀ w : Sym2 V → ℝ, walkWeight w l = walkWeight w l₁ + walkWeight w l₂) (E : Sym2 V) : modesUse E l = modesUse E l₁ + modesUse E l₂ := by
  have := h (fanTwoGatesMark E)
  simp only [fanTwoGates_use] at this
  exact_mod_cast this

/-- A walk from `S` to its outside uses the only link between them. -/
theorem fanGrow_once {S : V → Prop} {E : Sym2 V} {a b : V} (h : LooksWay G B g e l) (ha : a ∈ l) (hb : b ∈ l) (h1 : S a) (h2 : ¬ S b)
    (hE : ∀ c d, BranchLink G B c d → modesUse s(c, d) l ≠ 0 → S c → ¬ S d → s(c, d) = E) : modesUse E l ≠ 0 := by
  obtain ⟨c, d, h3, h4, h5⟩ := looks_exit ha hb h1 h2
  obtain ⟨-, h6⟩ := fanShared_use l h.chain h5
  exact hE c d (fanTwoGates_link l h.chain h6) h6 h3 h4 ▸ h6

/-- A walk that visits `S` and has both ends outside uses the only link between them twice. -/
theorem fanGrow_twice {S : V → Prop} {E : Sym2 V} {a : V} (h : LooksWay G B g e l) (ha : a ∈ l) (h1 : S a) (h2 : ¬ S g) (h3 : ¬ S e)
    (hE : ∀ c d, BranchLink G B c d → modesUse s(c, d) l ≠ 0 → S c → ¬ S d → s(c, d) = E) : 2 ≤ modesUse E l := by
  obtain ⟨l₁, l₂, a1, a2, a3, -⟩ := fanGrow_split h ha
  have ad := fanGrow_use_add a3
  have b1 := fanGrow_once (E := E) a1 (List.mem_of_mem_getLast? a1.last) (List.mem_of_mem_head? a1.head) h1 h2 fun c d hl hu => hE c d hl (by rw [ad]; omega)
  have b2 := fanGrow_once (E := E) a2 (List.mem_of_mem_head? a2.head) (List.mem_of_mem_getLast? a2.last) h1 h3 fun c d hl hu => hE c d hl (by rw [ad]; omega)
  rw [ad]; omega

/-- The node `v` has only links to `x` and `y`: a walk through `v` and another node uses one of them. -/
theorem fanGrow_ends {v : V} (h : LooksWay G B g e l) (hv : ∀ z, BranchLink G B v z → z = x ∨ z = y) (h1 : v ∈ l) (h2 : ∃ z ∈ l, z ≠ v) : modesUse s(x, v) l ≠ 0 ∨ modesUse s(y, v) l ≠ 0 := by
  obtain ⟨z, h2, h3⟩ := h2
  by_contra hc
  push Not at hc
  refine fanGrow_once (S := fun z => z = v) (E := s(x, v)) h h1 h2 rfl h3 (fun c d hl hu hc' _ => ?_) hc.1
  subst hc'
  rcases hv d hl with rfl | rfl
  · exact Sym2.eq_swap
  · exact absurd (Sym2.eq_swap ▸ hc.2) hu

end Walks

/-! ## One look -/

section Look

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ T μ α : ℝ} {g e : V}

/-- What a walk saves on a link that an offline walk uses too. -/
theorem fanGrow_share (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hα : 0 ≤ α) (hμ : 24 * α ≤ μ) {w : Sym2 V → ℝ} (hw : ChordsOk G B lo θ w) {S X : List V} (hS : ModesTour G B g e S) (hX : ModesTour G B g e X) (s1 : walkWeight lo S ≤ T + α / 2) (x1 : T ≤ walkWeight lo X)
    (h : ∃ F, μ ≤ lo F ∧ modesUse F S ≠ 0 ∧ modesUse F X ≠ 0) : walkWeight w S + α / 2 ≤ θ * walkWeight w X := by
  obtain ⟨F, f1, f2, f3⟩ := h
  have a1 := (fanChange_used hw hS.chain f2).1
  have a2 := (fanChange_used hw hX.chain f3).2
  have a3 : lo F ≤ w F := by
    induction F with
    | _ x y => exact (hw x y (fanTwoGates_link S hS.chain f2)).1
  have b1 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ θ)
  have b2 := mul_le_mul_of_nonneg_left s1 (by linarith : 0 ≤ θ)
  have b3 := mul_le_mul_of_nonneg_left x1 (by linarith : 0 ≤ θ)
  have b4 : 2 / 3 * w F ≤ (θ - 1) * w F := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have b5 := mul_le_mul_of_nonneg_right h2 hα
  linarith

omit [DecidableEq V] in
/-- A tour that is not nearly best. -/
theorem fanGrow_dear (h1 : 5 / 3 ≤ θ) (hα : 0 ≤ α) {w : Sym2 V → ℝ} (hw : ChordsOk G B lo θ w) {S X : List V} (hS : ModesTour G B g e S) (hX : ModesTour G B g e X) (s1 : walkWeight lo S ≤ T + α / 2) (x1 : T + α ≤ walkWeight lo X) :
    walkWeight w S + α / 2 ≤ θ * walkWeight w X := by
  have a1 := walkWeight_le_mul (fun a b h => (hw a b h).2) S hS.chain
  have a2 := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) X hX.chain
  have b2 := mul_le_mul_of_nonneg_left s1 (by linarith : 0 ≤ θ)
  have b3 := mul_le_mul_of_nonneg_left (x1.trans (by linarith : walkWeight lo X ≤ walkWeight w X)) (by linarith : 0 ≤ θ)
  have b4 := mul_le_mul_of_nonneg_right h1 hα
  linarith

/-- **A fixed tour**: every nearly best tour shares a heavy link with the tour `S`. -/
theorem fanGrow_fixed (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hα : 0 ≤ α) (hμ : 24 * α ≤ μ) (hmin : ∀ Q, ModesTour G B g e Q → T ≤ walkWeight lo Q) {S : List V} (hS : ModesTour G B g e S) (s1 : walkWeight lo S ≤ T + α / 2)
    (h : ∀ X, ModesTour G B g e X → walkWeight lo X ≤ T + α → ∃ F, μ ≤ lo F ∧ modesUse F S ≠ 0 ∧ modesUse F X ≠ 0) : FanChangeGain G B lo θ g e (α / 2) := by
  refine ⟨fun _ => S, modes_online_const S, fun _ => hS, fun w hw X hX => ?_⟩
  rcases le_total (walkWeight lo X) (T + α) with c | c
  · exact fanGrow_share h1 h2 hα hμ hw hS hX s1 (hmin X hX) (h X hX c)
  · exact fanGrow_dear h1 hα hw hS hX s1 c

/-- **One look.**  `S` and `Q` are nearly best tours with the common beginning `π`; the heavy link `E` is seen on `π`, and `Q` uses it.  Every nearly best tour uses `E` or shares a heavy link with `S`.
The robot follows `π`; it goes on with `Q` if `E` is cheap, and with `S` otherwise. -/
theorem fanGrow_look (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hα : 0 ≤ α) (hμ : 24 * α ≤ μ) (hmin : ∀ Q, ModesTour G B g e Q → T ≤ walkWeight lo Q) {S Q π : List V} (hS : ModesTour G B g e S) (s1 : walkWeight lo S ≤ T + α / 2)
    (hQ : ModesTour G B g e Q) (q1 : walkWeight lo Q ≤ T + μ / 12) (pS : π <+: S) (pQ : π <+: Q) {E : Sym2 V} (hE : ∃ x ∈ π, x ∈ E) (e1 : μ ≤ lo E) (q2 : modesUse E Q ≠ 0)
    (h : ∀ X, ModesTour G B g e X → walkWeight lo X ≤ T + α → modesUse E X ≠ 0 ∨ ∃ F, μ ≤ lo F ∧ modesUse F S ≠ 0 ∧ modesUse F X ≠ 0) : FanChangeGain G B lo θ g e (α / 2) := by
  classical
  refine ⟨fun w => if w E ≤ 4 / 3 * lo E then Q else S, modes_online_ite _ pQ pS fun w w' hw hD => by rwa [← hw E hE], fun w => by dsimp only; split_ifs <;> assumption, fun w hw X hX => ?_⟩
  have x1 := hmin X hX
  have x2 := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) X hX.chain
  have t0 : 0 ≤ θ := by linarith
  dsimp only
  split_ifs with c
  · have a1 := (fanChange_used hw hQ.chain q2).1
    have b1 := mul_le_mul_of_nonneg_left q1 t0
    have b2 := mul_le_mul_of_nonneg_left (x1.trans (by linarith : walkWeight lo X ≤ walkWeight w X)) t0
    have b3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ μ)
    have b4 : 1 / 3 * lo E ≤ (θ - 4 / 3) * lo E := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · rcases le_total (walkWeight lo X) (T + α) with d | d
    · rcases h X hX d with h | h
      · have a1 := (fanChange_used hw hX.chain h).2
        have a2 := walkWeight_le_mul (fun a b h => (hw a b h).2) S hS.chain
        have b1 := mul_le_mul_of_nonneg_left s1 t0
        have b2 : θ * (T + μ / 3) ≤ θ * walkWeight w X := mul_le_mul_of_nonneg_left (by linarith) t0
        have b3 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ μ)
        have b4 := mul_le_mul_of_nonneg_right h2 hα
        linarith
      · exact fanGrow_share h1 h2 hα hμ hw hS hX s1 x1 h
    · exact fanGrow_dear h1 hα hw hS hX s1 d

/-- All nearly best tours use one heavy link. -/
theorem fanGrow_all [Fintype V] (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hα : 0 ≤ α) (hμ : 24 * α ≤ μ) {P : List V} (hP : ModesTour G B g e P) (hT : walkWeight lo P = T) (hmin : ∀ Q, ModesTour G B g e Q → T ≤ walkWeight lo Q) {E : Sym2 V} (e1 : μ ≤ lo E)
    (h : ∀ X, ModesTour G B g e X → walkWeight lo X ≤ T + α → modesUse E X ≠ 0) : FanChangeGain G B lo θ g e (α / 2) :=
  fanGrow_fixed h1 h2 hα hμ hmin hP (by linarith) fun X hX x1 => ⟨E, e1, h P hP (by linarith), h X hX x1⟩

/-- **A look near the start.**  A cheap closed walk `l` from the start sees the heavy link `E`, and every tour uses `E` or the heavy link `F`. -/
theorem fanGrow_start [Fintype V] (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hα : 0 ≤ α) (hμ : 24 * α ≤ μ) {P : List V} (hP : ModesTour G B g e P) (hT : walkWeight lo P = T) (hmin : ∀ Q, ModesTour G B g e Q → T ≤ walkWeight lo Q)
    {l : List V} (hl : LooksWay G B g g l) (l1 : walkWeight lo l ≤ α / 4) {E F : Sym2 V} (hE : ∃ x ∈ l, x ∈ E) (e1 : μ ≤ lo E) (f1 : μ ≤ lo F) (h : ∀ X, ModesTour G B g e X → modesUse E X ≠ 0 ∨ modesUse F X ≠ 0) : FanChangeGain G B lo θ g e (α / 8) := by
  by_cases c1 : ∀ X, ModesTour G B g e X → walkWeight lo X ≤ T + α / 4 → modesUse E X ≠ 0
  · refine (fanGrow_all (α := α / 4) h1 h2 (by linarith) (by linarith) hP hT hmin e1 c1).mono (by linarith)
  push Not at c1
  obtain ⟨Z, z1, z2, z3⟩ := c1
  have z4 := (h Z z1).resolve_left (by omega)
  have ext : ∀ X, ModesTour G B g e X → ∃ M, ModesTour G B g e M ∧ l <+: M ∧ (∀ w, walkWeight w M = walkWeight w l + walkWeight w X) := fun X hX => by
    obtain ⟨M, m1, m2, m3, m4⟩ := fanGrow_glue hl (looks_way hX)
    exact ⟨M, m1.tour fun v hv => (m4 v).2 (Or.inr ((hX.mem v).2 hv)), m2, m3⟩
  obtain ⟨S, s1, s2, s3⟩ := ext Z z1
  by_cases c2 : ∃ X, ModesTour G B g e X ∧ walkWeight lo X ≤ T + α ∧ modesUse E X ≠ 0
  · obtain ⟨X, x1, x2, x3⟩ := c2
    obtain ⟨Q, q1, q2, q3⟩ := ext X x1
    refine (fanGrow_look h1 h2 hα hμ hmin s1 (by rw [s3]; linarith) q1 (by rw [q3]; linarith) s2 q2 hE e1 (by rw [fanGrow_use_add q3]; omega) fun Y hY _ => ?_).mono (by linarith)
    exact (h Y hY).imp id fun hF => ⟨F, f1, by rw [fanGrow_use_add s3]; omega, hF⟩
  · refine (fanGrow_fixed h1 h2 hα hμ hmin s1 (by rw [s3]; linarith) fun Y hY y1 => ?_).mono (by linarith)
    exact ⟨F, f1, by rw [fanGrow_use_add s3]; omega, (h Y hY).resolve_left fun hE => c2 ⟨Y, hY, y1, hE⟩⟩

end Look

/-! ## A node with two heavy links -/

section Two

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ T μ α : ℝ} {g e v x y : V}

/-- The two plans: a walk through all nodes but `v` that comes to `x`, then to `y`. -/
theorem fanGrow_two_order (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hα : 0 ≤ α) (hμ : 24 * α ≤ μ) (hmin : ∀ Q, ModesTour G B g e Q → T ≤ walkWeight lo Q) (hv : ∀ z, BranchLink G B v z → z = x ∨ z = y) (hx : BranchLink G B x v) (hy : BranchLink G B y v) (x1 : μ ≤ lo s(x, v)) (y1 : μ ≤ lo s(y, v)) (hg : g ≠ v)
    {l₁ l₂ l₃ : List V} (a1 : LooksWay G B g x l₁) (a2 : LooksWay G B x y l₂) (a3 : LooksWay G B y e l₃) (hc : ∀ z ∈ B, z ≠ v → z ∈ l₁ ∨ z ∈ l₂ ∨ z ∈ l₃)
    (b1 : walkWeight lo l₁ + walkWeight lo l₂ + walkWeight lo l₃ + 2 * lo s(x, v) ≤ T + α / 2) (b2 : walkWeight lo l₁ + walkWeight lo l₂ + walkWeight lo l₃ + 2 * lo s(y, v) ≤ T + α / 2) : FanChangeGain G B lo θ g e (α / 2) := by
  obtain ⟨d1, d2⟩ := fanGrow_back hx
  obtain ⟨d3, d4⟩ := fanGrow_back hy
  obtain ⟨M, m1, -, m3, m4⟩ := fanGrow_glue d3 a3
  obtain ⟨N, n1, -, n3, n4⟩ := fanGrow_glue a2 m1
  obtain ⟨S, s1, s2, s3, s4⟩ := fanGrow_glue a1 n1
  obtain ⟨M', m1', -, m3', m4'⟩ := fanGrow_glue a2 a3
  obtain ⟨N', n1', -, n3', n4'⟩ := fanGrow_glue d1 m1'
  obtain ⟨Q, q1, q2, q3, q4⟩ := fanGrow_glue a1 n1'
  have hS : ModesTour G B g e S := s1.tour fun z hz => by
    rw [s4, n4, m4]
    by_cases c : z = v
    · subst c; simp
    · rcases hc z hz c with h | h | h <;> tauto
  have hQ : ModesTour G B g e Q := q1.tour fun z hz => by
    rw [q4, n4', m4']
    by_cases c : z = v
    · subst c; simp
    · rcases hc z hz c with h | h | h <;> tauto
  have uS : modesUse s(y, v) S ≠ 0 := by
    rw [fanGrow_use_add s3, fanGrow_use_add n3, fanGrow_use_add m3]; simp [modesUse]
  have uQ : modesUse s(x, v) Q ≠ 0 := by
    rw [fanGrow_use_add q3, fanGrow_use_add n3']; simp [modesUse]
  refine fanGrow_look h1 h2 hα hμ hmin hS (by rw [s3, n3, m3, d4]; linarith) hQ (by rw [q3, n3', m3', d2]; linarith) s2 q2 ⟨x, List.mem_of_mem_getLast? a1.last, by simp⟩ x1 uQ fun X hX _ => ?_
  exact (fanGrow_ends (looks_way hX) hv ((hX.mem v).2 hx.2.2) ⟨g, List.mem_of_mem_head? hX.head, hg⟩).imp id fun h => ⟨_, y1, uS, h⟩

/-- **A node with two heavy links**, neither the start nor the exit, in any graph. -/
theorem fanGrow_two [Fintype V] (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hα : 0 ≤ α) (hμ : 24 * α ≤ μ) {P : List V} (hP : ModesTour G B g e P) (hT : walkWeight lo P = T) (hmin : ∀ Q, ModesTour G B g e Q → T ≤ walkWeight lo Q)
    (hv : ∀ z, BranchLink G B v z → z = x ∨ z = y) (hx : BranchLink G B x v) (hy : BranchLink G B y v) (x1 : μ ≤ lo s(x, v)) (y1 : μ ≤ lo s(y, v)) (hg : g ≠ v) (he : e ≠ v) : FanChangeGain G B lo θ g e (α / 4) := by
  -- a tour that does not use the link to `x'` is cut at `v`
  have cut : ∀ x' y', (∀ z, BranchLink G B v z → z = x' ∨ z = y') → μ ≤ lo s(y', v) → ∀ Z, ModesTour G B g e Z → walkWeight lo Z ≤ T + α / 2 → modesUse s(x', v) Z = 0 →
      ∃ W, LooksWay G B g e W ∧ (∀ z ∈ B, z ≠ v → z ∈ W) ∧ walkWeight lo W + 2 * lo s(y', v) ≤ T + α / 2 := fun x' y' hv' hy' Z hZ z1 z2 => by
    obtain ⟨W, w1, w2, m, w3, w4⟩ := fanTwoGates_out (z := y') (looks_way hZ) hg he fun z hz => by
      rcases hv' z (fanTwoGates_link Z hZ.chain hz) with rfl | rfl
      · rw [Sym2.eq_swap] at hz; exact absurd z2 hz
      · rfl
    refine ⟨W, w1, fun z hz h => (w2 z).2 ⟨(hZ.mem z).2 hz, h⟩, ?_⟩
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast w3 ((hZ.mem v).2 hx.2.2)
    have := w4 lo
    rw [Sym2.eq_swap] at this
    have := mul_le_mul_of_nonneg_right m1 (by linarith : 0 ≤ lo s(y', v))
    linarith
  by_cases c1 : ∀ X, ModesTour G B g e X → walkWeight lo X ≤ T + α / 2 → modesUse s(x, v) X ≠ 0
  · exact (fanGrow_all (α := α / 2) h1 h2 (by linarith) (by linarith) hP hT hmin x1 c1).mono (by linarith)
  by_cases c2 : ∀ X, ModesTour G B g e X → walkWeight lo X ≤ T + α / 2 → modesUse s(y, v) X ≠ 0
  · exact (fanGrow_all (α := α / 2) h1 h2 (by linarith) (by linarith) hP hT hmin y1 c2).mono (by linarith)
  push Not at c1 c2
  obtain ⟨Z₁, z1, z2, z3⟩ := c1
  obtain ⟨Z₂, z4, z5, z6⟩ := c2
  obtain ⟨W₁, w1, w2, w3⟩ := cut x y hv y1 Z₁ z1 z2 z3
  obtain ⟨W₂, w4, w5, w6⟩ := cut y x (fun z hz => (hv z hz).symm) x1 Z₂ z4 z5 z6
  obtain ⟨W, a1, a2, a3, a4⟩ : ∃ W, LooksWay G B g e W ∧ (∀ z ∈ B, z ≠ v → z ∈ W) ∧ walkWeight lo W + 2 * lo s(x, v) ≤ T + α / 2 ∧ walkWeight lo W + 2 * lo s(y, v) ≤ T + α / 2 := by
    rcases le_total (walkWeight lo W₁) (walkWeight lo W₂) with h | h
    · exact ⟨W₁, w1, w2, by linarith, w3⟩
    · exact ⟨W₂, w4, w5, w6, by linarith⟩
  obtain ⟨l₁, l₂, b1, b2, b3, b4⟩ := fanGrow_split a1 (a2 x hx.2.1 hx.1.ne)
  rcases (b4 y).1 (a2 y hy.2.1 hy.1.ne) with h | h
  · obtain ⟨l₃, l₄, c1, c2, c3, c4⟩ := fanGrow_split b1 h
    have := b3 lo; have := c3 lo
    exact (fanGrow_two_order h1 h2 hα hμ hmin (fun z hz => (hv z hz).symm) hy hx y1 x1 hg c1 c2 b2 (fun z hz h => by have := (b4 z).1 (a2 z hz h); rw [c4] at this; tauto) (by linarith) (by linarith)).mono (by linarith)
  · obtain ⟨l₃, l₄, c1, c2, c3, c4⟩ := fanGrow_split b2 h
    have := b3 lo; have := c3 lo
    exact (fanGrow_two_order h1 h2 hα hμ hmin hv hx hy x1 y1 hg b1 c1 c2 (fun z hz h => by have := (b4 z).1 (a2 z hz h); rw [c4] at this; tauto) (by linarith) (by linarith)).mono (by linarith)

end Two

/-! ## The exit behind two groups of nodes -/

section Exit

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B M N : Finset V} {lo : Sym2 V → ℝ} {θ T μ α : ℝ} {g p q n₀ m₁ n₁ m₂ n₂ t : V}

/-- **The end of a graph**: two groups of nodes `M`, `N` and the node `t`.  The rest of the graph is linked to `M` at its node `p` only, and to `N` only by the link from `q` to `n₀`.  One link `m₁ n₁` joins `M` and `N`; `t` has one link `m₂ t` to `M` and one link `n₂ t` to `N`. -/
structure FanGrowEnd (G : SimpleGraph V) (B M N : Finset V) (p q n₀ m₁ n₁ m₂ n₂ t : V) : Prop where
  disj : ∀ v ∈ M, v ∉ N
  tM : t ∉ M
  tN : t ∉ N
  hp : p ∈ B ∧ p ∉ M ∧ p ∉ N ∧ p ≠ t
  hq : q ∈ B ∧ q ∉ M ∧ q ∉ N ∧ q ≠ t
  h0 : n₀ ∈ N
  hm₁ : m₁ ∈ M
  hn₁ : n₁ ∈ N
  hm₂ : m₂ ∈ M
  hn₂ : n₂ ∈ N
  outM : ∀ a ∈ M, ∀ b, BranchLink G B a b → b ∈ M ∨ b = p ∨ (b ∈ N ∧ s(a, b) = s(m₁, n₁)) ∨ (b = t ∧ s(a, b) = s(m₂, t))
  outN : ∀ a ∈ N, ∀ b, BranchLink G B a b → b ∈ N ∨ (b = q ∧ s(a, b) = s(q, n₀)) ∨ (b ∈ M ∧ s(a, b) = s(m₁, n₁)) ∨ (b = t ∧ s(a, b) = s(n₂, t))
  outT : ∀ b, BranchLink G B t b → (b ∈ M ∧ s(t, b) = s(m₂, t)) ∨ (b ∈ N ∧ s(t, b) = s(n₂, t))

/-- The nodes before the end. -/
def fanGrowCore (B M N : Finset V) (t : V) : Finset V := B.filter fun v => v ∉ M ∧ v ∉ N ∧ v ≠ t

open Classical in
/-- The price of the links before the end. -/
noncomputable def fanGrowPart (B M N : Finset V) (t : V) (lo : Sym2 V → ℝ) (E : Sym2 V) : ℝ := if ∀ v ∈ E, v ∈ fanGrowCore B M N t then lo E else 0

/-- **The part of a tour before the end**: if the tour does not use the link `q n₀`, or uses none of the links from `N` to `M` and to `t`, its part before the end gives a walk from the start to `p` through all nodes there. -/
theorem fanGrow_core (S : FanGrowEnd G B M N p q n₀ m₁ n₁ m₂ n₂ t) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {X : List V} (hX : ModesTour G B g t X) (hg : g ∈ fanGrowCore B M N t)
    (h : modesUse s(q, n₀) X = 0 ∨ (modesUse s(m₁, n₁) X = 0 ∧ modesUse s(n₂, t) X = 0)) : ∃ W, ModesTour G (fanGrowCore B M N t) g p W ∧ walkWeight lo W ≤ walkWeight (fanGrowPart B M N t lo) X := by
  classical
  obtain ⟨o, ho⟩ : ∃ o, (o = p ∧ modesUse s(q, n₀) X = 0) ∨ (o = q ∧ modesUse s(m₁, n₁) X = 0 ∧ modesUse s(n₂, t) X = 0) := by
    rcases h with h | h
    · exact ⟨p, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨q, Or.inr ⟨rfl, h⟩⟩
  clear h
  have cp : p ∈ fanGrowCore B M N t := Finset.mem_filter.2 ⟨S.hp.1, S.hp.2⟩
  have cq : q ∈ fanGrowCore B M N t := Finset.mem_filter.2 ⟨S.hq.1, S.hq.2⟩
  have co : o ∈ fanGrowCore B M N t := by rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  obtain ⟨φ, hφ⟩ : ∃ φ : V → V, φ = fun v => if v ∈ N then o else if v ∈ M ∨ v = t then p else v := ⟨_, rfl⟩
  have fN : ∀ v ∈ N, φ v = o := fun v hv => by rw [hφ]; simp [hv]
  have fM : ∀ v ∈ M, φ v = p := fun v hv => by rw [hφ]; simp [hv, S.disj v hv]
  have ft : φ t = p := by rw [hφ]; simp [S.tN]
  have fc : ∀ v ∈ fanGrowCore B M N t, φ v = v := fun v hv => by
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hv
    rw [hφ]; simp [h1, h2, h3]
  have cases4 : ∀ v ∈ B, v ∈ N ∨ v ∈ M ∨ v = t ∨ v ∈ fanGrowCore B M N t := fun v hv => by
    by_cases h1 : v ∈ N; · exact Or.inl h1
    by_cases h2 : v ∈ M; · exact Or.inr (Or.inl h2)
    by_cases h3 : v = t; · exact Or.inr (Or.inr (Or.inl h3))
    exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.2 ⟨hv, h2, h1, h3⟩)))
  -- a used link from a node of the end is moved to a single node
  have out : ∀ x y, BranchLink G B x y → modesUse s(x, y) X ≠ 0 → x ∉ fanGrowCore B M N t → φ x = φ y := fun x y hl hu hx => by
    rcases cases4 x hl.2.1 with h | h | rfl | h
    · rcases S.outN x h y hl with h' | ⟨rfl, h'⟩ | ⟨h1, h'⟩ | ⟨rfl, h'⟩
      · rw [fN x h, fN y h']
      · rw [fN x h, fc _ cq]
        rcases ho with ⟨-, ho⟩ | ⟨ho, -⟩
        · rw [h'] at hu; exact absurd ho hu
        · exact ho
      · rw [fN x h, fM y h1]
        rcases ho with ⟨ho, -⟩ | ⟨-, ho, -⟩
        · exact ho
        · rw [h'] at hu; exact absurd ho hu
      · rw [fN x h, ft]
        rcases ho with ⟨ho, -⟩ | ⟨-, -, ho⟩
        · exact ho
        · rw [h'] at hu; exact absurd ho hu
    · rcases S.outM x h y hl with h' | rfl | ⟨h1, h'⟩ | ⟨rfl, h'⟩
      · rw [fM x h, fM y h']
      · rw [fM x h, fc _ cp]
      · rw [fM x h, fN y h1]
        rcases ho with ⟨ho, -⟩ | ⟨-, ho, -⟩
        · exact ho.symm
        · rw [h'] at hu; exact absurd ho hu
      · rw [fM x h, ft]
    · rcases S.outT y hl with ⟨h1, -⟩ | ⟨h1, h'⟩
      · rw [ft, fM y h1]
      · rw [ft, fN y h1]
        rcases ho with ⟨ho, -⟩ | ⟨-, -, ho⟩
        · exact ho.symm
        · rw [h'] at hu; exact absurd ho hu
    · exact absurd h hx
  have pos : ∀ x y, BranchLink G B x y → 0 ≤ fanGrowPart B M N t lo s(x, y) := fun x y hl => by
    unfold fanGrowPart
    split_ifs
    exacts [(hlo x y hl).le, le_rfl]
  obtain ⟨W, w1, w2, w3⟩ := fanGrow_collapse (B' := fanGrowCore B M N t) (lo := lo) (ψ := fanGrowPart B M N t lo) φ (fun v hv => by
    rcases cases4 v hv with h | h | rfl | h
    · rw [fN v h]; exact co
    · rw [fM v h]; exact cp
    · rw [ft]; exact cp
    · rw [fc v h]; exact h) X g t (looks_way hX) fun x y hl hu => by
      by_cases hx : x ∈ fanGrowCore B M N t
      · by_cases hy : y ∈ fanGrowCore B M N t
        · right
          rw [fc x hx, fc y hy]
          refine ⟨⟨hl.1, hx, hy⟩, le_of_eq ?_⟩
          unfold fanGrowPart
          rw [ite_eq_left]
          intro v hv
          rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
        · exact Or.inl ⟨(out y x (looks_symm hl) (by rwa [Sym2.eq_swap]) hy).symm, pos x y hl⟩
      · exact Or.inl ⟨out x y hl hu hx, pos x y hl⟩
  rw [fc g hg, ft] at w1
  exact ⟨W, w1.tour fun v hv => by
    have := w2 v ((hX.mem v).2 (Finset.mem_filter.1 hv).1)
    rwa [fc v hv] at this, w3⟩

/-- The price of a tour: its part before the end and its uses of two links of the end. -/
theorem fanGrow_price (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {X : List V} (hX : X.IsChain (BranchLink G B)) {E F : Sym2 V} (hEF : E ≠ F) (hE : ∃ v ∈ E, v ∉ fanGrowCore B M N t) (hF : ∃ v ∈ F, v ∉ fanGrowCore B M N t) :
    walkWeight (fanGrowPart B M N t lo) X + modesUse E X * lo E + modesUse F X * lo F ≤ walkWeight lo X := by
  classical
  have h1 := looks_use_weight {E, F} lo X
  rw [Finset.sum_pair hEF] at h1
  have h2 := looks_weight_add (fanGrowPart B M N t lo) (fun D => if D ∈ ({E, F} : Finset (Sym2 V)) then lo D else 0) X
  have h3 := walkWeight_le_mul (R := BranchLink G B) (f := fun D => fanGrowPart B M N t lo D + if D ∈ ({E, F} : Finset (Sym2 V)) then lo D else 0) (g := lo) (c := 1) (fun x y hl => by
    have h0 := (hlo x y hl).le
    have key : ∀ D : Sym2 V, (∃ v ∈ D, v ∉ fanGrowCore B M N t) → fanGrowPart B M N t lo D = 0 := fun D ⟨v, h, h'⟩ => by
      unfold fanGrowPart
      rw [ite_eq_right fun h2 => h' (h2 v h)]
    by_cases c : s(x, y) ∈ ({E, F} : Finset (Sym2 V))
    · have : fanGrowPart B M N t lo s(x, y) = 0 := by
        rcases Finset.mem_insert.1 c with h | h
        · rw [h]; exact key _ hE
        · rw [Finset.mem_singleton.1 h]; exact key _ hF
      rw [this, ite_eq_left c]; linarith
    · rw [ite_eq_right c]
      unfold fanGrowPart
      split_ifs <;> linarith) X hX
  linarith

/-- **The exit behind two groups.**  Four links of the end are heavy: `s(q, n₀)`, `s(m₁, n₁)`, `s(m₂, t)` and `s(n₂, t)` (`r1` to `r4`).  The four ways inside the end are: `U₁` from `p` through all nodes of the end to `t`; `U₂` from `q` through `N` and back; `U₃` from `p` through `M` to `t`; `U₄` from `n₂` to `t` over the other link of `t`. -/
theorem fanGrow_exit [Fintype V] (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hα : 0 ≤ α) (hμ : 24 * α ≤ μ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {P : List V} (hP : ModesTour G B g t P) (hT : walkWeight lo P = T) (hmin : ∀ Q, ModesTour G B g t Q → T ≤ walkWeight lo Q)
    (S : FanGrowEnd G B M N p q n₀ m₁ n₁ m₂ n₂ t) (hg : g ∈ fanGrowCore B M N t) (r1 : μ ≤ lo s(q, n₀)) (r2 : μ ≤ lo s(m₁, n₁)) (r3 : μ ≤ lo s(m₂, t)) (r4 : μ ≤ lo s(n₂, t)) {U₁ U₂ U₃ U₄ : List V}
    (u1 : LooksWay G B p t U₁) (c1 : ∀ v, v ∈ M ∨ v ∈ N ∨ v = t → v ∈ U₁) (d1 : modesUse s(m₁, n₁) U₁ ≠ 0 ∧ modesUse s(n₂, t) U₁ ≠ 0) (w1 : walkWeight lo U₁ ≤ lo s(m₁, n₁) + lo s(n₂, t) + α / 16)
    (u2 : LooksWay G B q q U₂) (c2 : ∀ v ∈ N, v ∈ U₂) (d2 : modesUse s(q, n₀) U₂ ≠ 0) (w2 : walkWeight lo U₂ ≤ 2 * lo s(q, n₀) + α / 16)
    (u3 : LooksWay G B p t U₃) (c3 : ∀ v ∈ M, v ∈ U₃) (w3 : walkWeight lo U₃ ≤ lo s(m₂, t) + α / 16) (u4 : LooksWay G B n₂ t U₄) (w4 : walkWeight lo U₄ ≤ lo s(m₁, n₁) + lo s(m₂, t) + α / 16) : FanChangeGain G B lo θ g t (α / 32) := by
  have sub : fanGrowCore B M N t ⊆ B := Finset.filter_subset _ _
  have ct : t ∉ fanGrowCore B M N t := fun h => (Finset.mem_filter.1 h).2.2.2 rfl
  have cM : ∀ v ∈ M, v ∉ fanGrowCore B M N t := fun v hv h => (Finset.mem_filter.1 h).2.1 hv
  have cN : ∀ v ∈ N, v ∉ fanGrowCore B M N t := fun v hv h => (Finset.mem_filter.1 h).2.2.1 hv
  obtain ⟨-, g1, g2, g3⟩ := Finset.mem_filter.1 hg
  have hq := S.hq.2
  have hp := S.hp.2
  have tm : ∀ v ∈ M, t ≠ v := fun v hv h => S.tM (h ▸ hv)
  have tn : ∀ v ∈ N, t ≠ v := fun v hv h => S.tN (h ▸ hv)
  have dt : ∀ {a b x : V}, t ≠ a → t ≠ b → s(a, b) ≠ s(x, t) := fun ha hb h => by
    have : t ∈ s(_, _) := h ▸ (Sym2.mem_mk_right _ t)
    rcases Sym2.mem_iff.1 this with h | h
    exacts [ha h, hb h]
  -- each tour ends with one of the two links of `t`
  have ends : ∀ X, ModesTour G B g t X → modesUse s(m₂, t) X ≠ 0 ∨ modesUse s(n₂, t) X ≠ 0 := fun X hX => by
    refine fanGrow_ends (looks_way hX) (fun z hz => ?_) (List.mem_of_mem_getLast? hX.last) ⟨g, List.mem_of_mem_head? hX.head, g3⟩
    rcases S.outT z hz with ⟨-, h⟩ | ⟨-, h⟩
    · left; rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h (tm _ S.hm₂)
      · exact h
    · right; rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h (tn _ S.hn₂)
      · exact h
  by_cases k0 : ∃ Z, ModesTour G B g t Z ∧ walkWeight lo Z ≤ T + α / 16 ∧ modesUse s(m₂, t) Z ≠ 0 ∧ modesUse s(n₂, t) Z ≠ 0
  · obtain ⟨Z, z1, z2, z3, z4⟩ := k0
    refine (fanGrow_fixed (μ := μ) (α := α / 8) h1 h2 (by linarith) (by linarith) hmin z1 (by linarith) fun X hX _ => ?_).mono (by linarith)
    rcases ends X hX with h | h
    exacts [⟨_, r3, z3, h⟩, ⟨_, r4, z4, h⟩]
  by_cases k1 : ∀ X, ModesTour G B g t X → walkWeight lo X ≤ T + α / 16 → modesUse s(m₂, t) X ≠ 0
  · exact (fanGrow_all (α := α / 16) h1 h2 (by linarith) (by linarith) hP hT hmin r3 k1).mono (by linarith)
  by_cases k2 : ∀ X, ModesTour G B g t X → walkWeight lo X ≤ T + α / 16 → modesUse s(q, n₀) X ≠ 0
  · exact (fanGrow_all (α := α / 16) h1 h2 (by linarith) (by linarith) hP hT hmin r1 k2).mono (by linarith)
  push Not at k1 k2
  obtain ⟨X₁, x1, x2, x3⟩ := k1
  obtain ⟨X₂, y1, y2, y3⟩ := k2
  have x4 := (ends X₁ x1).resolve_left (by omega)
  -- the link from `N` to `t` is not much dearer than the way over `M`
  have bn : lo s(n₂, t) ≤ lo s(m₁, n₁) + lo s(m₂, t) + α / 8 := by
    obtain ⟨Z, z1, z2⟩ := fanGate_swap x1 u4 x4
    have := hmin Z z1
    have := z2 lo
    linarith
  -- a cheapest walk before the end
  obtain ⟨W₀, w0, -⟩ := fanGrow_core S hlo y1 hg (Or.inl y3)
  obtain ⟨W, wt, wmin⟩ := chords_shortest ⟨W₀, w0⟩ fun a b h => hlo a b ⟨h.1, sub h.2.1, sub h.2.2⟩
  have cast2 : ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → 2 ≤ n → 2 * r ≤ n * r := fun hr hn => mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hr
  have cast1 : ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → n ≠ 0 → r ≤ n * r := fun {n r} hr hn => by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    exact le_mul_of_one_le_left hr h
  have eM : ∃ v ∈ s(m₂, t), v ∉ fanGrowCore B M N t := ⟨t, by simp, ct⟩
  have eN : ∃ v ∈ s(n₂, t), v ∉ fanGrowCore B M N t := ⟨t, by simp, ct⟩
  have eR : ∃ v ∈ s(m₁, n₁), v ∉ fanGrowCore B M N t := ⟨m₁, by simp, cM _ S.hm₁⟩
  have eL : ∃ v ∈ s(q, n₀), v ∉ fanGrowCore B M N t := ⟨n₀, by simp, cN _ S.h0⟩
  have m0 : 0 ≤ μ := by linarith
  -- the walk `S₀` is nearly best
  have base : walkWeight lo W + lo s(m₁, n₁) + lo s(n₂, t) ≤ T + 3 / 16 * α := by
    obtain ⟨W', a1, a2⟩ := fanGrow_core S hlo y1 hg (Or.inl y3)
    have a3 := wmin W' a1
    by_cases c : modesUse s(n₂, t) X₂ = 0
    · have c' := (ends X₂ y1).resolve_right (by omega)
      have b1 := fanGrow_twice (S := fun v => v ∈ N) (E := s(m₁, n₁)) (looks_way y1) ((y1.mem n₁).2 (u2.sub _ (c2 _ S.hn₁))) S.hn₁ g2 S.tN fun a b hl hu ha hb => by
          rcases S.outN a ha b hl with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
          · exact absurd h hb
          · rw [h] at hu; exact absurd y3 hu
          · exact h
          · rw [h] at hu; exact absurd c hu
      have b2 := fanGrow_price hlo y1.chain (dt (tm _ S.hm₁) (tn _ S.hn₁) : s(m₁, n₁) ≠ s(m₂, t)) eR eM
      have b3 := cast2 (m0.trans r2) b1
      have b4 := cast1 (m0.trans r3) c'
      linarith
    · have c' : modesUse s(m₂, t) X₂ = 0 := by
        by_contra h
        exact k0 ⟨X₂, y1, y2, h, c⟩
      have b1 := fanGrow_once (S := fun v => v ∈ N ∨ v = t) (E := s(m₁, n₁)) (looks_way y1) (List.mem_of_mem_getLast? y1.last) (List.mem_of_mem_head? y1.head) (Or.inr rfl) (by simp [g2, g3]) fun a b hl hu ha hb => by
        rcases ha with ha | rfl
        · rcases S.outN a ha b hl with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
          · exact absurd (Or.inl h) hb
          · rw [h] at hu; exact absurd y3 hu
          · exact h
          · exact absurd (Or.inr h) hb
        · rcases S.outT b hl with ⟨-, h⟩ | ⟨h, -⟩
          · rw [h] at hu; exact absurd c' hu
          · exact absurd (Or.inl h) hb
      have b2 := fanGrow_price hlo y1.chain (dt (tm _ S.hm₁) (tn _ S.hn₁) : s(m₁, n₁) ≠ s(n₂, t)) eR eN
      have b3 := cast1 (m0.trans r2) b1
      have b4 := cast1 (m0.trans r4) c
      linarith
  -- the walks through the whole graph
  have wB : LooksWay G B g p W := ⟨wt.head, wt.last, wt.chain.imp fun _ _ h => ⟨h.1, sub h.2.1, sub h.2.2⟩, fun v hv => sub ((wt.mem v).1 hv)⟩
  obtain ⟨l₁, l₂, a1, a2, a3, a4⟩ := fanGrow_split wB ((wt.mem q).2 (Finset.mem_filter.2 ⟨S.hq.1, S.hq.2⟩))
  obtain ⟨M₁, b1, -, b3, b4⟩ := fanGrow_glue a2 u1
  obtain ⟨S₀, s1, s2, s3, s4⟩ := fanGrow_glue a1 b1
  obtain ⟨M₂, c1', -, c3', c4'⟩ := fanGrow_glue a2 u3
  obtain ⟨M₃, e1, -, e3, e4⟩ := fanGrow_glue u2 c1'
  obtain ⟨Q, q1, q2, q3, q4⟩ := fanGrow_glue a1 e1
  have cov : ∀ v ∈ B, v ∈ M ∨ v ∈ N ∨ v = t ∨ v ∈ l₁ ∨ v ∈ l₂ := fun v hv => by
    by_cases h1 : v ∈ M; · exact Or.inl h1
    by_cases h2 : v ∈ N; · exact Or.inr (Or.inl h2)
    by_cases h3 : v = t; · exact Or.inr (Or.inr (Or.inl h3))
    exact Or.inr (Or.inr (Or.inr ((a4 v).1 ((wt.mem v).2 (Finset.mem_filter.2 ⟨hv, h1, h2, h3⟩)))))
  have hS : ModesTour G B g t S₀ := s1.tour fun v hv => by
    rw [s4, b4]
    rcases cov v hv with h | h | h | h | h
    · exact Or.inr (Or.inr (c1 v (Or.inl h)))
    · exact Or.inr (Or.inr (c1 v (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (c1 v (Or.inr (Or.inr h))))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hQ : ModesTour G B g t Q := q1.tour fun v hv => by
    rw [q4, e4, c4']
    rcases cov v hv with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (c3 v h)))
    · exact Or.inr (Or.inl (c2 v h))
    · exact Or.inr (Or.inr (Or.inr (h ▸ List.mem_of_mem_getLast? u3.last)))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  have pS : walkWeight lo S₀ ≤ T + α / 2 := by rw [s3, b3]; have := a3 lo; linarith
  have uS1 : modesUse s(m₁, n₁) S₀ ≠ 0 := by have := d1.1; rw [fanGrow_use_add s3, fanGrow_use_add b3]; omega
  have uS2 : modesUse s(n₂, t) S₀ ≠ 0 := by have := d1.2; rw [fanGrow_use_add s3, fanGrow_use_add b3]; omega
  -- a tour that shares neither of the two links with `S₀` hangs `N` on the link `q n₀`
  have other : ∀ X, ModesTour G B g t X → modesUse s(m₁, n₁) X = 0 → modesUse s(n₂, t) X = 0 → modesUse s(q, n₀) X ≠ 0 ∧ walkWeight lo Q ≤ walkWeight lo X + α / 8 := fun X hX f1 f2 => by
    obtain ⟨W', f3, f4⟩ := fanGrow_core S hlo hX hg (Or.inr ⟨f1, f2⟩)
    have f5 := wmin W' f3
    have f6 := (ends X hX).resolve_right (by omega)
    have f7 := fanGrow_twice (S := fun v => v ∈ N) (E := s(q, n₀)) (looks_way hX) ((hX.mem n₀).2 (u2.sub _ (c2 _ S.h0))) S.h0 g2 S.tN fun a b hl hu ha hb => by
      rcases S.outN a ha b hl with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h hb
      · exact h
      · rw [h] at hu; exact absurd f1 hu
      · rw [h] at hu; exact absurd f2 hu
    have f8 := fanGrow_price hlo hX.chain (dt hq.2.2.symm (tn _ S.h0) : s(q, n₀) ≠ s(m₂, t)) eL eM
    have f9 := cast2 (m0.trans r1) f7
    have f10 := cast1 (m0.trans r3) f6
    refine ⟨by omega, ?_⟩
    rw [q3, e3, c3']
    have := a3 lo
    linarith
  by_cases k3 : ∃ X, ModesTour G B g t X ∧ walkWeight lo X ≤ T + α ∧ modesUse s(m₁, n₁) X = 0 ∧ modesUse s(n₂, t) X = 0
  · obtain ⟨X, x1, x2, x3, x4⟩ := k3
    have := (other X x1 x3 x4).2
    refine (fanGrow_look h1 h2 hα hμ hmin hS pS hQ (by linarith) s2 q2 ⟨q, List.mem_of_mem_getLast? a1.last, by simp⟩ r1 (by rw [fanGrow_use_add q3, fanGrow_use_add e3]; omega) fun Y hY _ => ?_).mono (by linarith)
    by_cases y1 : modesUse s(m₁, n₁) Y = 0
    · by_cases y2 : modesUse s(n₂, t) Y = 0
      · exact Or.inl (other Y hY y1 y2).1
      · exact Or.inr ⟨_, r4, uS2, y2⟩
    · exact Or.inr ⟨_, r2, uS1, y1⟩
  · refine (fanGrow_fixed h1 h2 hα hμ hmin hS pS fun Y hY y0 => ?_).mono (by linarith)
    by_cases y1 : modesUse s(m₁, n₁) Y = 0
    · exact ⟨_, r4, uS2, fun y2 => k3 ⟨Y, hY, y0, y1, y2⟩⟩
    · exact ⟨_, r2, uS1, y1⟩

end Exit

/-! ## The last two columns of a ladder -/

section Ladder

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ T μ α : ℝ} {g e : V} {c : Bool → ℕ → V} {K k : ℕ}

omit [DecidableEq V] in
/-- The neighbours of a node of a ladder. -/
theorem fanGrow_nbr (H : RungsLadder G B K c) {a : Bool} {j : ℕ} {b : V} (hj : j ≤ K) (h : BranchLink G B (c a j) b) : b = c (!a) j ∨ (j < K ∧ b = c a (j + 1)) ∨ ∃ i, i + 1 = j ∧ b = c a i := by
  obtain ⟨a', i, hi, rfl⟩ := (H.mem b).1 h.2.2
  rcases H.link_cases hj hi h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, rfl, rfl⟩)

omit [DecidableEq V] in
/-- Different places are different nodes. -/
theorem fanGrow_ne (H : RungsLadder G B K c) {a b : Bool} {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K) (h : ¬ (a = b ∧ i = j)) : c a i ≠ c b j := fun h' => h (H.inj _ _ _ _ hi hj h')

omit [DecidableEq V] in
/-- A chain of links is a way. -/
theorem fanGrow_way {x y : V} {l : List V} (h : (x :: l).IsChain (BranchLink G B)) (hx : x ∈ B) (hy : (x :: l).getLast? = some y) : LooksWay G B x y (x :: l) :=
  ⟨rfl, hy, h, rungs_stay (S := fun v => v ∈ B) _ h (fun _ _ _ _ hl _ => hl.2.2) x rfl hx⟩

/-- The corner of the last column has two links only, and every tour uses one of them. -/
theorem fanGrow_corner_use (H : RungsLadder G B (k + 1) c) (a : Bool) : (∀ z, BranchLink G B (c (!a) (k + 1)) z → z = c a (k + 1) ∨ z = c (!a) k) ∧
    ∀ X, ModesTour G B g e X → modesUse s(c a (k + 1), c (!a) (k + 1)) X ≠ 0 ∨ modesUse s(c (!a) k, c (!a) (k + 1)) X ≠ 0 := by
  have lx : BranchLink G B (c a (k + 1)) (c (!a) (k + 1)) := H.rung a le_rfl
  have hv : ∀ z, BranchLink G B (c (!a) (k + 1)) z → z = c a (k + 1) ∨ z = c (!a) k := fun z hz => by
    rcases fanGrow_nbr H le_rfl hz with h | ⟨h, -⟩ | ⟨i, hi, h⟩
    · rw [Bool.not_not] at h; exact Or.inl h
    · exact absurd h (lt_irrefl _)
    · obtain rfl : i = k := by omega
      exact Or.inr h
  exact ⟨hv, fun X hX => fanGrow_ends (looks_way hX) hv ((hX.mem _).2 lx.2.2) ⟨_, (hX.mem _).2 lx.2.1, lx.1.ne⟩⟩

/-- **The corner**: the last rung and the longer link of the last gap are heavy, the other link of this gap is light.  The start lies in the last two columns, or the exit is not the corner. -/
theorem fanGrow_corner [Fintype V] (H : RungsLadder G B (k + 1) c) (a : Bool) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hα : 0 ≤ α) (hμ : 24 * α ≤ μ) {P : List V} (hP : ModesTour G B g e P) (hT : walkWeight lo P = T) (hmin : ∀ Q, ModesTour G B g e Q → T ≤ walkWeight lo Q)
    (r1 : μ ≤ rungsRung c lo (k + 1)) (r2 : μ ≤ rungsSide c lo (!a) k) (r3 : rungsSide c lo a k ≤ α / 8) (hge : (∃ b, g = c b k ∨ g = c b (k + 1)) ∨ e ≠ c (!a) (k + 1)) : FanChangeGain G B lo θ g e (α / 8) := by
  have lx : BranchLink G B (c a (k + 1)) (c (!a) (k + 1)) := H.rung a le_rfl
  have ly : BranchLink G B (c (!a) k) (c (!a) (k + 1)) := H.side (!a) (Nat.lt_succ_self k)
  have lz : BranchLink G B (c a k) (c a (k + 1)) := H.side a (Nat.lt_succ_self k)
  obtain ⟨hv, use⟩ := fanGrow_corner_use (g := g) (e := e) H a
  have x1 : μ ≤ lo s(c a (k + 1), c (!a) (k + 1)) := (rungs_rung lo a _).symm ▸ r1
  have one : ∀ v ∈ B, LooksWay G B v v [v] ∧ walkWeight lo [v] ≤ α / 4 := fun v hv =>
    ⟨⟨rfl, rfl, List.isChain_singleton _, fun z hz => by rw [List.mem_singleton.1 hz]; exact hv⟩, by simp only [walkWeight]; linarith⟩
  have start : (∃ b, g = c b k ∨ g = c b (k + 1)) → FanChangeGain G B lo θ g e (α / 8) := fun ⟨b, hb⟩ => by
    have hb' : b = a ∨ b = !a := by cases a <;> cases b <;> simp
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl
    · obtain ⟨d1, d2⟩ := fanGrow_back lz
      have r3 : lo s(c b k, c b (k + 1)) ≤ α / 8 := r3
      exact fanGrow_start h1 h2 hα hμ hP hT hmin d1 (by rw [d2]; linarith) ⟨c b (k + 1), by simp, by simp⟩ x1 r2 use
    · exact fanGrow_start h1 h2 hα hμ hP hT hmin (one _ ly.2.1).1 (one _ ly.2.1).2 ⟨_, List.mem_singleton_self _, by simp⟩ r2 x1 fun X hX => (use X hX).symm
    · exact fanGrow_start h1 h2 hα hμ hP hT hmin (one _ lx.2.1).1 (one _ lx.2.1).2 ⟨_, List.mem_singleton_self _, by simp⟩ x1 r2 use
    · exact fanGrow_start h1 h2 hα hμ hP hT hmin (one _ lx.2.2).1 (one _ lx.2.2).2 ⟨_, List.mem_singleton_self _, by simp⟩ x1 r2 use
  by_cases hg : g = c (!a) (k + 1)
  · exact start ⟨_, Or.inr hg⟩
  rcases hge with h | he
  · exact start h
  · exact (fanGrow_two h1 h2 hα hμ hP hT hmin hv lx ly x1 r2 hg he).mono (by linarith)

/-- The last two columns, no change of the shorter side between the last two gaps. -/
theorem fanGrow_end_same (H : RungsLadder G B (k + 2) c) (a : Bool) :
    FanGrowEnd G B {c a (k + 1), c a (k + 2)} {c (!a) (k + 1)} (c a k) (c (!a) k) (c (!a) (k + 1)) (c a (k + 1)) (c (!a) (k + 1)) (c a (k + 2)) (c (!a) (k + 1)) (c (!a) (k + 2)) where
  disj v hv := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl <;> exact fanGrow_ne H (by omega) (by omega) (by simp)
  tM := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fanGrow_ne H (by omega) (by omega) (by simp), fanGrow_ne H (by omega) (by omega) (by simp)⟩
  tN := by
    simp only [Finset.mem_singleton]
    exact fanGrow_ne H (by omega) (by omega) (by simp)
  hp := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨H.node _ (by omega), ⟨?_, ?_⟩, ?_, ?_⟩ <;> exact fanGrow_ne H (by omega) (by omega) (by simp)
  hq := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨H.node _ (by omega), ⟨?_, ?_⟩, ?_, ?_⟩ <;> exact fanGrow_ne H (by omega) (by omega) (by simp)
  h0 := by simp
  hm₁ := by simp
  hn₁ := by simp
  hm₂ := by simp
  hn₂ := by simp
  outM x hx b hb := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · rcases fanGrow_nbr H (by omega) hb with rfl | ⟨-, rfl⟩ | ⟨i, hi, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl (Or.inr rfl)
      · obtain rfl : i = k := by omega
        exact Or.inr (Or.inl rfl)
    · rcases fanGrow_nbr H le_rfl hb with rfl | ⟨h, -⟩ | ⟨i, hi, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact absurd h (lt_irrefl _)
      · obtain rfl : i = k + 1 := by omega
        exact Or.inl (Or.inl rfl)
  outN x hx b hb := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    subst hx
    rcases fanGrow_nbr H (by omega) hb with rfl | ⟨-, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [Bool.not_not]; exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Sym2.eq_swap⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · obtain rfl : i = k := by omega
      exact Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩)
  outT b hb := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases fanGrow_nbr H le_rfl hb with rfl | ⟨h, -⟩ | ⟨i, hi, rfl⟩
    · rw [Bool.not_not]; exact Or.inl ⟨Or.inr rfl, Sym2.eq_swap⟩
    · exact absurd h (lt_irrefl _)
    · obtain rfl : i = k + 1 := by omega
      exact Or.inr ⟨rfl, Sym2.eq_swap⟩

/-- The last two columns, with a change of the shorter side between the last two gaps. -/
theorem fanGrow_end_change (H : RungsLadder G B (k + 2) c) (a : Bool) :
    FanGrowEnd G B {c (!a) (k + 1)} {c a (k + 1), c a (k + 2)} (c (!a) k) (c a k) (c a (k + 1)) (c (!a) (k + 1)) (c a (k + 1)) (c (!a) (k + 1)) (c a (k + 2)) (c (!a) (k + 2)) where
  disj v hv := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv ⊢
    subst hv
    exact ⟨fanGrow_ne H (by omega) (by omega) (by simp), fanGrow_ne H (by omega) (by omega) (by simp)⟩
  tM := (fanGrow_end_same H a).tN
  tN := (fanGrow_end_same H a).tM
  hp := ⟨(fanGrow_end_same H a).hq.1, (fanGrow_end_same H a).hq.2.2.1, (fanGrow_end_same H a).hq.2.1, (fanGrow_end_same H a).hq.2.2.2⟩
  hq := ⟨(fanGrow_end_same H a).hp.1, (fanGrow_end_same H a).hp.2.2.1, (fanGrow_end_same H a).hp.2.1, (fanGrow_end_same H a).hp.2.2.2⟩
  h0 := by simp
  hm₁ := by simp
  hn₁ := by simp
  hm₂ := by simp
  hn₂ := by simp
  outM x hx b hb := by
    rcases (fanGrow_end_same H a).outN x hx b hb with h | ⟨h, -⟩ | ⟨h, h'⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h'.trans Sym2.eq_swap⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  outN x hx b hb := by
    rcases (fanGrow_end_same H a).outM x hx b hb with h | rfl | ⟨h, h'⟩ | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Sym2.eq_swap
      · rcases H.link_cases le_rfl (by omega) hb with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · exact Or.inr (Or.inr (Or.inl ⟨h, h'.trans Sym2.eq_swap⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  outT b hb := ((fanGrow_end_same H a).outT b hb).symm

omit [DecidableEq V] in
/-- The nodes of the first columns lie before the end. -/
theorem fanGrow_core_mem [DecidableEq V] (H : RungsLadder G B (k + 2) c) (a b : Bool) {x : ℕ} (hx : x ≤ k) : c b x ∈ fanGrowCore B {c a (k + 1), c a (k + 2)} {c (!a) (k + 1)} (c (!a) (k + 2)) := by
  simp only [fanGrowCore, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨H.node _ (by omega), ⟨?_, ?_⟩, ?_, ?_⟩ <;> exact fanGrow_ne H (by omega) (by omega) (by omega)

/-- **The exit in the corner**, the start before the last two columns; the last two rungs and the longer links of the last two gaps are heavy, the shorter ones are light. -/
theorem fanGrow_exit_ladder [Fintype V] (H : RungsLadder G B (k + 2) c) (a a' b : Bool) {x : ℕ} (hx : x ≤ k) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hα : 0 ≤ α) (hμ : 24 * α ≤ μ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {P : List V}
    (hP : ModesTour G B (c b x) (c (!a) (k + 2)) P) (hT : walkWeight lo P = T) (hmin : ∀ Q, ModesTour G B (c b x) (c (!a) (k + 2)) Q → T ≤ walkWeight lo Q)
    (r1 : μ ≤ rungsRung c lo (k + 2)) (r2 : μ ≤ rungsSide c lo (!a) (k + 1)) (r3 : μ ≤ rungsRung c lo (k + 1)) (r4 : μ ≤ rungsSide c lo (!a') k) (s1 : rungsSide c lo a (k + 1) ≤ α / 64) (s2 : rungsSide c lo a' k ≤ α / 64) :
    FanChangeGain G B lo θ (c b x) (c (!a) (k + 2)) (α / 32) := by
  have l1 : BranchLink G B (c a k) (c a (k + 1)) := H.side a (by omega)
  have l2 : BranchLink G B (c (!a) k) (c (!a) (k + 1)) := H.side (!a) (by omega)
  have l3 : BranchLink G B (c a (k + 1)) (c a (k + 2)) := H.side a (by omega)
  have l4 : BranchLink G B (c (!a) (k + 1)) (c (!a) (k + 2)) := H.side (!a) (by omega)
  have l5 : BranchLink G B (c a (k + 1)) (c (!a) (k + 1)) := H.rung a (by omega)
  have l6 : BranchLink G B (c a (k + 2)) (c (!a) (k + 2)) := H.rung a le_rfl
  have e1 : lo s(c a (k + 1), c (!a) (k + 1)) = rungsRung c lo (k + 1) := rungs_rung lo a _
  have e2 : lo s(c a (k + 2), c (!a) (k + 2)) = rungsRung c lo (k + 2) := rungs_rung lo a _
  have e3 : lo s(c (!a) (k + 1), c a (k + 1)) = rungsRung c lo (k + 1) := by rw [Sym2.eq_swap]; exact e1
  have e4 : lo s(c a (k + 1), c a (k + 2)) = rungsSide c lo a (k + 1) := rfl
  have e5 : lo s(c a (k + 2), c a (k + 1)) = rungsSide c lo a (k + 1) := by rw [Sym2.eq_swap]; rfl
  have e6 : lo s(c (!a) (k + 1), c (!a) (k + 2)) = rungsSide c lo (!a) (k + 1) := rfl
  have e7 : lo s(c a k, c a (k + 1)) = rungsSide c lo a k := rfl
  have e8 : lo s(c (!a) k, c (!a) (k + 1)) = rungsSide c lo (!a) k := rfl
  have e9 : lo s(c a (k + 1), c a k) = rungsSide c lo a k := by rw [Sym2.eq_swap]; rfl
  have ha : a' = a ∨ a' = !a := by cases a <;> cases a' <;> simp
  rcases ha with rfl | rfl
  · obtain ⟨d1, d2⟩ := fanGrow_back l2
    refine fanGrow_exit h1 h2 hα hμ hlo hP hT hmin (fanGrow_end_same H a') (fanGrow_core_mem H a' b hx) r4 (by rw [e1]; exact r3) (by rw [e2]; exact r1) r2
      (U₁ := [c a' k, c a' (k + 1), c a' (k + 2), c a' (k + 1), c (!a') (k + 1), c (!a') (k + 2)]) (U₃ := [c a' k, c a' (k + 1), c a' (k + 2), c (!a') (k + 2)]) (U₄ := [c (!a') (k + 1), c a' (k + 1), c a' (k + 2), c (!a') (k + 2)])
      (fanGrow_way ?_ l1.2.1 rfl) (fun v hv => ?_) ⟨(by simp [modesUse]), (by simp [modesUse])⟩ ?_
      d1 (fun v hv => ?_) (by simp [modesUse]) ?_ (fanGrow_way ?_ l1.2.1 rfl) (fun v hv => ?_) ?_ (fanGrow_way ?_ l2.2.2 rfl) ?_
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨l1, l3, looks_symm l3, l5, l4⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
    · simp only [walkWeight]; rw [e7, e4, e5, e1, e6]; linarith
    · simp only [Finset.mem_singleton] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
    · rw [d2]; linarith
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨l1, l3, l6⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
    · simp only [walkWeight]; rw [e7, e4, e2]; linarith
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨looks_symm l5, l3, l6⟩
    · simp only [walkWeight]; rw [e3, e4, e1, e2]; linarith
  · rw [Bool.not_not] at r4
    have cm : c b x ∈ fanGrowCore B {c (!a) (k + 1)} {c a (k + 1), c a (k + 2)} (c (!a) (k + 2)) := by
      obtain ⟨p1, p2, p3, p4⟩ := Finset.mem_filter.1 (fanGrow_core_mem H a b hx)
      exact Finset.mem_filter.2 ⟨p1, p3, p2, p4⟩
    refine fanGrow_exit h1 h2 hα hμ hlo hP hT hmin (fanGrow_end_change H a) cm r4 (by rw [e3]; exact r3) r2 (by rw [e2]; exact r1)
      (U₁ := [c (!a) k, c (!a) (k + 1), c a (k + 1), c a (k + 2), c (!a) (k + 2)]) (U₂ := [c a k, c a (k + 1), c a (k + 2), c a (k + 1), c a k]) (U₃ := [c (!a) k, c (!a) (k + 1), c (!a) (k + 2)]) (U₄ := [c a (k + 2), c a (k + 1), c (!a) (k + 1), c (!a) (k + 2)])
      (fanGrow_way ?_ l2.2.1 rfl) (fun v hv => ?_) ⟨(by simp [modesUse]), (by simp [modesUse])⟩ ?_
      (fanGrow_way ?_ l1.2.1 rfl) (fun v hv => ?_) (by simp [modesUse]) ?_ (fanGrow_way ?_ l2.2.1 rfl) (fun v hv => ?_) ?_ (fanGrow_way ?_ l3.2.2 rfl) ?_
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨l2, looks_symm l5, l3, l6⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
    · simp only [walkWeight]; rw [e8, e3, e4, e2]; linarith
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨l1, l3, looks_symm l3, looks_symm l1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
    · simp only [walkWeight]; rw [e7, e4, e5, e9]; linarith
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨l2, l4⟩
    · simp only [Finset.mem_singleton] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
    · simp only [walkWeight]; rw [e8, e6]; linarith
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨looks_symm l3, l5, l4⟩
    · simp only [walkWeight]; rw [e5, e1, e3, e6]; linarith

/-- **Everything before the last two columns is light**: a cheap way `l` leads from the start to column `k`, and from there one sees a heavy link of the corner. -/
theorem fanGrow_light [Fintype V] (H : RungsLadder G B (k + 2) c) (a a' : Bool) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hα : 0 ≤ α) (hμ : 24 * α ≤ μ) {P : List V} (hP : ModesTour G B g e P) (hT : walkWeight lo P = T)
    (hmin : ∀ Q, ModesTour G B g e Q → T ≤ walkWeight lo Q) (r1 : μ ≤ rungsRung c lo (k + 2)) (r2 : μ ≤ rungsSide c lo (!a) (k + 1)) (s1 : rungsSide c lo a (k + 1) ≤ α / 64) (s2 : rungsSide c lo a' k ≤ α / 64) {l : List V} (hl : LooksWay G B g (c a' k) l) (l1 : walkWeight lo l ≤ α / 64) :
    FanChangeGain G B lo θ g e (α / 8) := by
  have use := (fanGrow_corner_use (g := g) (e := e) (k := k + 1) H a).2
  have x1 : μ ≤ lo s(c a (k + 2), c (!a) (k + 2)) := (rungs_rung lo a _).symm ▸ r1
  obtain ⟨M, m1, -, m3, -⟩ := fanGrow_glue hl (rungs_pair (H.side a' (show k < k + 2 by omega)))
  have m4 : walkWeight lo M ≤ α / 32 := by
    have e : lo s(c a' k, c a' (k + 1)) = rungsSide c lo a' k := rfl
    rw [m3, rungs_pair_weight, e]; linarith
  have ha : a' = a ∨ a' = !a := by cases a <;> cases a' <;> simp
  rcases ha with rfl | rfl
  · obtain ⟨N, n1, -, n3, -⟩ := fanGrow_glue m1 (rungs_pair (H.side a' (show k + 1 < k + 2 by omega)))
    obtain ⟨L, k1, k2, k3⟩ := fanGrow_there n1
    have e : lo s(c a' (k + 1), c a' (k + 1 + 1)) = rungsSide c lo a' (k + 1) := rfl
    exact fanGrow_start h1 h2 hα hμ hP hT hmin k1 (by rw [k3, n3, rungs_pair_weight, e]; linarith) ⟨_, k2, by simp⟩ x1 r2 use
  · obtain ⟨L, k1, k2, k3⟩ := fanGrow_there m1
    exact fanGrow_start h1 h2 hα hμ hP hT hmin k1 (by rw [k3]; linarith) ⟨_, k2, by simp⟩ r2 x1 fun X hX => (use X hX).symm

/-- **The gain from the last two columns.**  `T` is the least price.  The last rung and the longer link of the last gap cost at least `T / C₁`.  Either rung `K - 1` and the longer link of gap `K - 2` cost at least `T / C`, or all of the first `K - 1` columns can be reached from each other at a price of at most `T / (1536 C₁)`. -/
theorem fanGrow_tail [Fintype V] (H : RungsLadder G B K c) (hK : 1 ≤ K) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) {f : ℕ → Bool} (hs : ∀ j < K, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    {P : List V} (hP : ModesTour G B g e P) (hT : walkWeight lo P = T) (hmin : ∀ Q, ModesTour G B g e Q → T ≤ walkWeight lo Q) {C₁ C : ℝ} (c1 : 1 ≤ C₁) (c2 : C₁ ≤ C) (r1 : T ≤ C₁ * rungsRung c lo K) (r2 : T ≤ C₁ * rungsSide c lo (!f (K - 1)) (K - 1))
    (hd : 2 ≤ K → (T ≤ C * rungsRung c lo (K - 1) ∧ T ≤ C * rungsSide c lo (!f (K - 2)) (K - 2)) ∨ ∀ b, ∀ x ≤ K - 2, ∃ l, LooksWay G B (c b x) (c (f (K - 2)) (K - 2)) l ∧ 1536 * C₁ * walkWeight lo l ≤ T) :
    FanChangeGain G B lo θ g e (T / (10 ^ 180 * C)) := by
  have T0 : 0 ≤ T := hT ▸ fanLadders_nonneg hlo hP.chain
  have C1 : 0 < C₁ := by linarith
  have C0 : 0 < C := by linarith
  have ps : ∀ a, ∀ i < K, 0 < rungsSide c lo a i := fun a i hi => hlo _ _ (H.side a hi)
  obtain ⟨X, hX⟩ : ∃ X, X = T / C := ⟨_, rfl⟩
  have eX : T / (10 ^ 180 * C) = X / 10 ^ 180 := by rw [hX, div_div, mul_comm]
  have X0 : 0 ≤ X := hX ▸ div_nonneg T0 C0.le
  have XY : X ≤ T / C₁ := hX ▸ div_le_div_of_nonneg_left T0 C1 c2
  rw [eX]
  have small : ∀ {r : ℝ}, 1 ≤ r * 10 ^ 180 → X / 10 ^ 180 ≤ X * r := fun hr => by
    rw [div_le_iff₀ (by positivity), mul_assoc]
    exact le_mul_of_one_le_right X0 hr
  by_cases k1 : X / 1536 ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j
  · have g : FanChangeGain G B lo θ g e (_ / (3 * 10 ^ 175)) := fanSides_gain H h1 h2 hlo hg he
    refine g.mono ((small (r := 1 / 1536 / (3 * 10 ^ 175)) (by norm_num)).trans ?_)
    rw [← mul_div_assoc, mul_one_div]
    exact div_le_div_of_nonneg_right k1 (by positivity)
  -- the shorter links are light
  have light : ∀ j < K, rungsSide c lo (f j) j ≤ X / 1536 := fun j hj => by
    have b1 : rungsSide c lo (f j) j ≤ fanTwoGatesMin c lo j := by
      have := hs j hj
      refine le_min ?_ ?_ <;> revert this <;> cases f j <;> simp
    exact (b1.trans (Finset.single_le_sum (f := fun j => fanTwoGatesMin c lo j) (fun j hj => le_min (ps _ j (Finset.mem_range.1 hj)).le (ps _ j (Finset.mem_range.1 hj)).le) (Finset.mem_range.2 hj))).trans (not_le.1 k1).le
  have Y0 : 0 ≤ T / C₁ := div_nonneg T0 C1.le
  have r1' : T / C₁ ≤ rungsRung c lo K := by rw [div_le_iff₀ C1]; linarith
  have r2' : T / C₁ ≤ rungsSide c lo (!f (K - 1)) (K - 1) := by rw [div_le_iff₀ C1]; linarith
  have fin : X / 10 ^ 180 ≤ T / C₁ / 24 / 8 := (small (r := 1 / 192) (by norm_num)).trans (by linarith)
  have fin' : X / 10 ^ 180 ≤ X / 24 / 32 := (small (r := 1 / 768) (by norm_num)).trans (by linarith)
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel] at r2'
  by_cases k2 : (∃ b, g = c b k ∨ g = c b (k + 1)) ∨ e ≠ c (!f k) (k + 1)
  · exact (fanGrow_corner (α := T / C₁ / 24) H (f k) h1 h2 (by linarith) (by linarith) hP hT hmin r1' r2' (by have := light k (by omega); linarith) k2).mono fin
  push Not at k2
  obtain ⟨k3, rfl⟩ := k2
  obtain ⟨b, x, hx, rfl⟩ := (H.mem g).1 hg
  have hx' : x + 1 ≤ k := by
    have h1 : x ≠ k := fun h => (k3 b).1 (h ▸ rfl)
    have h2 : x ≠ k + 1 := fun h => (k3 b).2 (h ▸ rfl)
    omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases hd (by omega) with ⟨d1, d2⟩ | d
  · have d1 : X ≤ rungsRung c lo (m + 1) := by rw [hX, div_le_iff₀ C0]; rw [mul_comm]; exact d1
    have d2 : X ≤ rungsSide c lo (!f m) m := by rw [hX, div_le_iff₀ C0]; rw [mul_comm]; exact d2
    exact (fanGrow_exit_ladder (α := X / 24) H (f (m + 1)) (f m) b (by omega) h1 h2 (by linarith) (by linarith) hlo hP hT hmin (XY.trans r1') (XY.trans r2') d1 d2 (by have := light (m + 1) (by omega); linarith) (by have := light m (by omega); linarith)).mono fin'
  · obtain ⟨l, l1, l2⟩ := d b x (by omega)
    have l3 : walkWeight lo l ≤ T / C₁ / 24 / 64 := by
      rw [div_div, div_div, le_div_iff₀ (by positivity)]; linarith
    exact (fanGrow_light (α := T / C₁ / 24) H (f (m + 1)) (f m) h1 h2 (by linarith) (by linarith) hP hT hmin r1' r2' (by have := light (m + 1) (by omega); linarith) (by have := light m (by omega); linarith) l1 l3).mono fin

end Ladder

/-! ## Longer side links that grow -/

section Grow

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ C D : ℝ} {g e : V} {c : Bool → ℕ → V} {K : ℕ} {f : ℕ → Bool}

omit [DecidableEq V] in
/-- From a gain to a plan. -/
theorem fanGrow_of_gain [Fintype V] {T X Y : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {P : List V} (hP : ModesTour G B g e P) (hT : walkWeight lo P = T) (hX : 1 ≤ X) (hY : 2 * (10 ^ 180 * X) ≤ Y)
    (h : FanChangeGain G B lo θ g e (T / (10 ^ 180 * X))) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / Y) W := by
  have a1 : 1 ≤ 10 ^ 180 * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hX
  refine fanWays_mono hlo (sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hY) θ) (fanWays_of_gain (C := 10 ^ 180 * X) h2 (by linarith) hlo a1 hP ?_ h)
  rw [mul_div_cancel₀ _ (by linarith : 10 ^ 180 * X ≠ 0), hT]

omit [DecidableEq V] in
/-- A tour that crosses at the rung `0` only: the last rung is not used. -/
theorem fanGrow_round (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) :
    ∃ Q, ModesTour G B g e Q ∧ walkWeight lo Q ≤ 3 * ∑ j ∈ Finset.range K, (rungsSide c lo false j + rungsSide c lo true j) + 2 * rungsRung c lo 0 := by
  obtain ⟨b, x, hx, rfl⟩ := (H.mem g).1 hg
  obtain ⟨b', y, hy, rfl⟩ := (H.mem e).1 he
  have ps : ∀ a, ∀ m < K, 0 ≤ rungsSide c lo a m := fun a m hm => (hlo _ _ (H.side a hm)).le
  have sb : ∀ a, ∑ j ∈ Finset.range K, (rungsSide c lo false j + rungsSide c lo true j) = ∑ j ∈ Finset.range K, rungsSide c lo a j + ∑ j ∈ Finset.range K, rungsSide c lo (!a) j := fun a => by
    rw [Finset.sum_add_distrib]; cases a
    · rfl
    · exact add_comm _ _
  have s0 : ∀ a, 0 ≤ ∑ j ∈ Finset.range K, rungsSide c lo a j := fun a => Finset.sum_nonneg fun j hj => ps a j (Finset.mem_range.1 hj)
  have r0 : 0 < rungsRung c lo 0 := hlo _ _ (H.rung false (Nat.zero_le K))
  -- along the own side to the last column and back, and over the rung `0`
  obtain ⟨l₁, a1, a2, -⟩ := longRungs_between H b hx le_rfl
  obtain ⟨l₂, b1, b2, b3⟩ := longRungs_between H b le_rfl (Nat.zero_le K)
  obtain ⟨l₃, d1, d2, d3⟩ := longRungs_between H (!b) (Nat.zero_le K) le_rfl
  obtain ⟨M₁, m1, -, m3, m4⟩ := fanGrow_glue a1 b1
  obtain ⟨M₂, n1, -, n3, n4⟩ := fanGrow_glue m1 (rungs_pair (H.rung b (Nat.zero_le K)))
  obtain ⟨M₃, p1, -, p3, p4⟩ := fanGrow_glue n1 d1
  have a2 := a2 lo (ps b); have b2 := b2 lo (ps b); have d2 := d2 lo (ps (!b))
  have w3 : walkWeight lo M₃ ≤ 2 * ∑ j ∈ Finset.range K, rungsSide c lo b j + rungsRung c lo 0 + ∑ j ∈ Finset.range K, rungsSide c lo (!b) j := by
    rw [p3, n3, m3, rungs_pair_weight, rungs_rung lo b]; linarith
  have cov : ∀ v ∈ B, v ∈ M₃ := fun v hv => by
    obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rw [p4, n4, m4]
    have : a = b ∨ a = !b := by cases a <;> cases b <;> simp
    rcases this with rfl | rfl
    · exact Or.inl (Or.inl (Or.inr (b3 j (Or.inr ⟨Nat.zero_le _, hj⟩))))
    · exact Or.inr (d3 j (Or.inl ⟨Nat.zero_le _, hj⟩))
  have hb : b' = !b ∨ b' = b := by cases b <;> cases b' <;> simp
  rw [sb b]
  have q1 := s0 b
  have q2 := s0 (!b)
  rcases hb with rfl | rfl
  · obtain ⟨l₄, e1, e2, -⟩ := longRungs_between H (!b) le_rfl hy
    obtain ⟨Q, t1, -, t3, t4⟩ := fanGrow_glue p1 e1
    have e2 := e2 lo (ps (!b))
    exact ⟨Q, t1.tour fun v hv => (t4 v).2 (Or.inl (cov v hv)), by rw [t3]; linarith⟩
  · obtain ⟨l₄, e1, e2, -⟩ := longRungs_between H (!b') le_rfl (Nat.zero_le K)
    obtain ⟨l₅, k1, k2, -⟩ := longRungs_between H b' (Nat.zero_le K) hy
    obtain ⟨M₄, o1, -, o3, o4⟩ := fanGrow_glue p1 e1
    obtain ⟨M₅, i1, -, i3, i4⟩ := fanGrow_glue o1 (rungs_pair (looks_symm (H.rung b' (Nat.zero_le K))))
    obtain ⟨Q, t1, -, t3, t4⟩ := fanGrow_glue i1 k1
    have e2 := e2 lo (ps (!b')); have k2 := k2 lo (ps b')
    refine ⟨Q, t1.tour fun v hv => (t4 v).2 (Or.inl ((i4 v).2 (Or.inl ((o4 v).2 (Or.inl (cov v hv)))))), ?_⟩
    rw [t3, i3, o3, rungs_pair_weight, Sym2.eq_swap, rungs_rung lo b']; linarith

omit [DecidableEq V] in
/-- A way between two of the first `n + 1` columns that crosses at the rung `0`. -/
theorem fanGrow_first (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (a b : Bool) {x n : ℕ} (hx : x ≤ n) (hn : n ≤ K) :
    ∃ l, LooksWay G B (c b x) (c a n) l ∧ walkWeight lo l ≤ ∑ j ∈ Finset.range n, (rungsSide c lo false j + rungsSide c lo true j) * 2 + rungsRung c lo 0 := by
  have ps : ∀ a, ∀ m < n, 0 ≤ rungsSide c lo a m := fun a m hm => (hlo _ _ (H.side a (by omega))).le
  have r0 : 0 < rungsRung c lo 0 := hlo _ _ (H.rung false (Nat.zero_le K))
  obtain ⟨l₁, a1, a2, -⟩ := longRungs_along H b 0 x (by omega)
  obtain ⟨l₂, b1, b2, -⟩ := longRungs_along H a 0 n (by omega)
  simp only [Nat.zero_add] at a1 a2 b1 b2
  have a3 : walkWeight lo l₁ ≤ ∑ j ∈ Finset.range n, (rungsSide c lo false j + rungsSide c lo true j) := by
    rw [a2]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hx) fun m hm _ => ps b m (Finset.mem_range.1 hm)).trans (Finset.sum_le_sum fun m hm => ?_)
    have h1 := ps false m (Finset.mem_range.1 hm); have h2 := ps true m (Finset.mem_range.1 hm)
    cases b <;> linarith
  have b3 : walkWeight lo l₂ ≤ ∑ j ∈ Finset.range n, (rungsSide c lo false j + rungsSide c lo true j) := by
    rw [b2]
    refine Finset.sum_le_sum fun m hm => ?_
    have h1 := ps false m (Finset.mem_range.1 hm); have h2 := ps true m (Finset.mem_range.1 hm)
    cases a <;> linarith
  rw [← Finset.sum_mul]
  have hab : a = b ∨ a = !b := by cases a <;> cases b <;> simp
  rcases hab with rfl | rfl
  · obtain ⟨M, m1, -, m3, -⟩ := fanGrow_glue (ladders_reverse a1) b1
    exact ⟨M, m1, by rw [m3, looks_reverse]; linarith⟩
  · obtain ⟨M, m1, -, m3, -⟩ := fanGrow_glue (ladders_reverse a1) (rungs_pair (H.rung b (Nat.zero_le K)))
    obtain ⟨N, n1, -, n3, -⟩ := fanGrow_glue m1 b1
    exact ⟨N, n1, by rw [n3, m3, looks_reverse, rungs_pair_weight, rungs_rung lo b]; linarith⟩

/-- **Growing longer side links**: `f j` names the shorter side link of gap `j`.  The longer links up to the last gap cost together at most `D` times the last one, and those up to the last gap but one at most `D` times the longer link there.
Three rungs are compared with the longer link of a gap: rung `0` is at most `C` times that of gap `0`; the last rung is at least `1 / C` times that of the last gap, and the last rung but one at least `1 / C` times that of the last gap but one.  Nothing is asked of the other rungs. -/
structure FanGrowSides (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) (f : ℕ → Bool) (C D : ℝ) : Prop where
  short : ∀ j < K, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j
  first : rungsRung c lo 0 ≤ C * rungsSide c lo (!f 0) 0
  last : rungsSide c lo (!f (K - 1)) (K - 1) ≤ C * rungsRung c lo K
  before : 2 ≤ K → rungsSide c lo (!f (K - 2)) (K - 2) ≤ C * rungsRung c lo (K - 1)
  sum : ∑ j ∈ Finset.range K, rungsSide c lo (!f j) j ≤ D * rungsSide c lo (!f (K - 1)) (K - 1)
  sum_before : 2 ≤ K → ∑ j ∈ Finset.range (K - 1), rungsSide c lo (!f j) j ≤ D * rungsSide c lo (!f (K - 2)) (K - 2)

/-- **The plan**, the longer links growing from left to right; the start and the exit are any nodes. -/
theorem fanGrow_plan [Fintype V] (H : RungsLadder G B K c) (hK : 1 ≤ K) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (hC : 1 ≤ C) (hD : 1 ≤ D) (d : FanGrowSides c lo K f C D) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / (10 ^ 186 * C ^ 4 * D ^ 2)) W := by
  obtain ⟨Q, q1, q2⟩ := fanGrow_round H hlo hg he
  obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨Q, q1⟩ hlo
  obtain ⟨T, hT⟩ : ∃ T, walkWeight lo P = T := ⟨_, rfl⟩
  have T0 : 0 ≤ T := hT ▸ fanLadders_nonneg hlo hP.chain
  rw [hT] at hmin
  have pl : ∀ j < K, 0 < rungsSide c lo (!f j) j := fun j hj => hlo _ _ (H.side _ hj)
  have two : ∀ j < K, rungsSide c lo false j + rungsSide c lo true j ≤ 2 * rungsSide c lo (!f j) j := fun j hj => by
    have := d.short j hj
    revert this
    cases f j <;> intro h <;> simp only [Bool.not_false, Bool.not_true] at h ⊢ <;> linarith
  set L := rungsSide c lo (!f (K - 1)) (K - 1) with hL
  have L0 : 0 < L := pl _ (by omega)
  have CD : 1 ≤ C * D := one_le_mul_of_one_le_of_one_le hC hD
  have CC : C * D ≤ C ^ 2 * D := by rw [pow_two, mul_assoc]; exact le_mul_of_one_le_left (by linarith) hC
  have DC : D ≤ C * D := le_mul_of_one_le_left (by linarith) hC
  have TL : T ≤ 8 * (C * D) * L := by
    have a1 := (hmin Q q1).trans q2
    have a2 : ∑ j ∈ Finset.range K, (rungsSide c lo false j + rungsSide c lo true j) ≤ 2 * (D * L) := by
      refine (Finset.sum_le_sum fun j hj => two j (Finset.mem_range.1 hj)).trans ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left d.sum (by norm_num)
    have a3 : rungsSide c lo (!f 0) 0 ≤ D * L := (Finset.single_le_sum (f := fun j => rungsSide c lo (!f j) j) (fun j hj => (pl j (Finset.mem_range.1 hj)).le) (Finset.mem_range.2 (by omega : 0 < K))).trans d.sum
    have a4 := d.first.trans (mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ C))
    have a5 := mul_le_mul_of_nonneg_right DC L0.le
    linarith [mul_assoc C D L]
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 8 * (C ^ 2 * D) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 9216 * C₁ * (C ^ 2 * D) := ⟨_, rfl⟩
  have c1 : 1 ≤ C₁ := by rw [hC₁]; linarith
  have c2 : C₁ ≤ C₂ := by
    have := mul_le_mul_of_nonneg_left (CD.trans CC) (by linarith : 0 ≤ 9216 * C₁)
    rw [hC₂]; linarith
  have g : FanChangeGain G B lo θ g e (T / (10 ^ 180 * C₂)) := by
    refine fanGrow_tail H hK h1 h2 hlo hg he d.short hP hT hmin c1 c2 ?_ ?_ fun hK2 => ?_
    · have := mul_le_mul_of_nonneg_left d.last (by linarith : 0 ≤ 8 * (C * D))
      calc T ≤ _ := TL
        _ ≤ _ := this
        _ = _ := by rw [hC₁]; ring
    · refine TL.trans (mul_le_mul_of_nonneg_right ?_ L0.le)
      rw [hC₁]; linarith
    · set L' := rungsSide c lo (!f (K - 2)) (K - 2) with hL'
      have L0' : 0 < L' := pl _ (by omega)
      by_cases k : 1536 * C₁ * (3 * 2 * (C * D) * L') ≤ T
      · refine Or.inr fun b x hx => ?_
        obtain ⟨l, l1, l2⟩ := fanGrow_first H hlo (f (K - 2)) b hx (Nat.sub_le _ _)
        refine ⟨l, l1, (mul_le_mul_of_nonneg_left (l2.trans ?_) (by linarith)).trans k⟩
        have b0 : ∀ j ∈ Finset.range (K - 1), 0 ≤ rungsSide c lo (!f j) j := fun j hj => (pl j (by have := Finset.mem_range.1 hj; omega)).le
        have b1 : ∑ j ∈ Finset.range (K - 2), (rungsSide c lo false j + rungsSide c lo true j) * 2 ≤ 4 * (D * L') := by
          have : ∑ j ∈ Finset.range (K - 2), (rungsSide c lo false j + rungsSide c lo true j) * 2 ≤ ∑ j ∈ Finset.range (K - 2), 4 * rungsSide c lo (!f j) j :=
            Finset.sum_le_sum fun j hj => by have := two j (by have := Finset.mem_range.1 hj; omega); linarith
          rw [← Finset.mul_sum] at this
          exact this.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j hj _ => b0 j hj).trans (d.sum_before hK2)) (by norm_num))
        have b2 : rungsSide c lo (!f 0) 0 ≤ D * L' := (Finset.single_le_sum b0 (Finset.mem_range.2 (by omega : 0 < K - 1))).trans (d.sum_before hK2)
        have b3 := d.first.trans (mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ C))
        have b4 := mul_le_mul_of_nonneg_right DC L0'.le
        have b5 : 0 ≤ C * D * L' := by positivity
        linarith [mul_assoc C D L']
      · have k := (not_le.1 k).le
        have b1 := mul_le_mul_of_nonneg_left (d.before hK2) (by positivity : 0 ≤ 9216 * C₁ * (C * D))
        have b2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left CC (by linarith : 0 ≤ 9216 * C₁)) L0'.le
        refine Or.inl ⟨?_, ?_⟩
        · calc T ≤ _ := k
            _ = 9216 * C₁ * (C * D) * L' := by ring
            _ ≤ _ := b1
            _ = _ := by rw [hC₂]; ring
        · calc T ≤ _ := k
            _ = 9216 * C₁ * (C * D) * L' := by ring
            _ ≤ _ := b2
            _ = _ := by rw [hC₂]
  refine fanGrow_of_gain h1 h2 hlo hP hT (c1.trans c2) ?_ g
  have : 0 ≤ C ^ 4 * D ^ 2 := by positivity
  rw [hC₂, hC₁]
  calc 2 * (10 ^ 180 * (9216 * (8 * (C ^ 2 * D)) * (C ^ 2 * D))) = 147456 * 10 ^ 180 * (C ^ 4 * D ^ 2) := by ring
    _ ≤ 10 ^ 186 * (C ^ 4 * D ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) this
    _ = _ := by ring

/-- **A small ladder before one large gap.**  `S` is the price of all side links before the last two gaps and of the rung `0`; it is at most `L / (10⁵ C³)`, where `L` is the longer link of the last gap.  The longer link of the last gap but one is at most `C L`, and the last rung at least `L / C`.  Nothing is asked of the other rungs and of the order of the sizes among the first gaps. -/
theorem fanGrow_scales_plan [Fintype V] (H : RungsLadder G B K c) (hK : 2 ≤ K) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (hC : 1 ≤ C) (hs : ∀ j < K, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    (hb : rungsSide c lo (!f (K - 2)) (K - 2) ≤ C * rungsSide c lo (!f (K - 1)) (K - 1)) (hr : rungsSide c lo (!f (K - 1)) (K - 1) ≤ C * rungsRung c lo K)
    (hS : 10 ^ 5 * C ^ 3 * (∑ j ∈ Finset.range (K - 2), (rungsSide c lo false j + rungsSide c lo true j) + rungsRung c lo 0) ≤ rungsSide c lo (!f (K - 1)) (K - 1)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / (10 ^ 182 * C ^ 2)) W := by
  obtain ⟨Q, q1, q2⟩ := fanGrow_round H hlo hg he
  obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨Q, q1⟩ hlo
  obtain ⟨T, hT⟩ : ∃ T, walkWeight lo P = T := ⟨_, rfl⟩
  rw [hT] at hmin
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega] at hb hr hS
  rw [Nat.add_sub_cancel] at hb hS
  have two : ∀ j < k + 2, rungsSide c lo false j + rungsSide c lo true j ≤ 2 * rungsSide c lo (!f j) j := fun j hj => by
    have := hs j hj
    revert this
    cases f j <;> intro h <;> simp only [Bool.not_false, Bool.not_true] at h ⊢ <;> linarith
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at q2
  have t1 := two k (by omega)
  have t2 := two (k + 1) (by omega)
  have r0 : 0 < rungsRung c lo 0 := hlo _ _ (H.rung false (Nat.zero_le _))
  have s0 : 0 ≤ ∑ j ∈ Finset.range k, (rungsSide c lo false j + rungsSide c lo true j) := Finset.sum_nonneg fun j hj => by
    have hj := Finset.mem_range.1 hj
    exact add_nonneg (hlo _ _ (H.side false (by omega))).le (hlo _ _ (H.side true (by omega))).le
  have L0 : 0 < rungsSide c lo (!f (k + 1)) (k + 1) := hlo _ _ (H.side _ (by omega))
  set L := rungsSide c lo (!f (k + 1)) (k + 1) with hL
  set S := ∑ j ∈ Finset.range k, (rungsSide c lo false j + rungsSide c lo true j) + rungsRung c lo 0 with hS'
  have S0 : 0 ≤ S := by linarith
  have C3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have C2 : C ≤ C ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left (by linarith) hC
  have SL : 10 ^ 5 * S ≤ L := by
    have := mul_le_mul_of_nonneg_right C3 (by positivity : 0 ≤ 10 ^ 5 * S)
    linarith
  have CL : L ≤ C * L := le_mul_of_one_le_left L0.le hC
  have TL : T ≤ 13 * C * L := by
    have := hmin Q q1
    linarith
  -- each tour uses one of the two links of the corner
  have LT : L ≤ C * T := by
    have pay : ∀ E, modesUse E P ≠ 0 → lo E ≤ T := fun E hE => by
      have a1 := fanGate_uses (fun a b h => (hlo a b h).le) E P hP.chain
      have a2 : (1 : ℝ) ≤ modesUse E P := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hE
      have a3 : 0 ≤ lo E := by
        induction E with
        | _ x y => exact (hlo x y (fanTwoGates_link P hP.chain hE)).le
      have := mul_le_mul_of_nonneg_right a2 a3
      linarith
    rcases (fanGrow_corner_use (k := k + 1) H (f (k + 1))).2 P hP with h | h
    · have := pay _ h
      rw [rungs_rung lo] at this
      exact hr.trans (mul_le_mul_of_nonneg_left this (by linarith))
    · exact (pay _ h).trans (le_mul_of_one_le_left (hT ▸ fanLadders_nonneg hlo hP.chain) hC)
  have g : FanChangeGain G B lo θ g e (T / (10 ^ 180 * (13 * C ^ 2))) := by
    refine fanGrow_tail H (by omega) h1 h2 hlo hg he hs hP hT hmin (by linarith) le_rfl ?_ ?_ fun _ => Or.inr fun b x hx => ?_
    · have := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 13 * C)
      calc T ≤ _ := TL
        _ ≤ _ := this
        _ = _ := by ring
    · exact TL.trans (mul_le_mul_of_nonneg_right (by linarith) L0.le)
    · obtain ⟨l, l1, l2⟩ := fanGrow_first H hlo (f (k + 2 - 2)) b hx (Nat.sub_le _ _)
      refine ⟨l, l1, ?_⟩
      rw [Nat.add_sub_cancel, ← Finset.sum_mul] at l2
      have a1 : walkWeight lo l ≤ 2 * S := by linarith
      have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ C * (1536 * (13 * C ^ 2)))
      have a3 : C * (1536 * (13 * C ^ 2)) * (2 * S) ≤ 10 ^ 5 * C ^ 3 * S := by
        have : 0 ≤ C ^ 3 * S := by positivity
        calc C * (1536 * (13 * C ^ 2)) * (2 * S) = 39936 * (C ^ 3 * S) := by ring
          _ ≤ 10 ^ 5 * (C ^ 3 * S) := mul_le_mul_of_nonneg_right (by norm_num) this
          _ = _ := by ring
      refine le_of_mul_le_mul_left ?_ (by linarith : 0 < C)
      calc C * (1536 * (13 * C ^ 2) * walkWeight lo l) = C * (1536 * (13 * C ^ 2)) * walkWeight lo l := by ring
        _ ≤ C * T := by linarith
  refine fanGrow_of_gain h1 h2 hlo hP hT (by linarith) ?_ g
  have : 0 ≤ C ^ 2 := by positivity
  linarith

end Grow

/-! ## The ratio -/

section Ratio

variable {I : Instance} {K : ℕ} {c : Bool → ℕ → Fin I.known.n} {f : ℕ → Bool} {C D : ℝ}

/-- A gain below `1`. -/
theorem fanGrow_lt {n : ℕ} (hn : 1 ≤ n) {X : ℝ} (hX : 1 ≤ X) : 1 / (10 ^ n * X) < 1 := by
  have h : (1 : ℝ) < 10 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  rw [div_lt_one (by positivity)]
  exact h.trans_le (le_mul_of_one_le_right (by positivity) hX)

/-- **Longer side links that grow, rungs of their size: a gain that does not depend on the length.**  `f` names the shorter side link of each gap.  The conditions are those of `FanGrowSides`; `s` and `t` are any nodes of the ladder.  The ratio is at most `min(ϑ, 2) - 1 / (10¹⁸⁶ C⁴ D²)`. -/
theorem fanGrow_ratio (H : RungsLadder I.known.G Finset.univ K c) (hK : 1 ≤ K) (hC : 1 ≤ C) (hD : 1 ≤ D) (d : FanGrowSides c I.known.lo K f C D) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 186 * C ^ 4 * D ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 186 * C ^ 4 * D ^ 2) := by
  refine fanManyGates_rule h2 ?_ (fanGrow_plan H hK h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (Finset.mem_univ _) (Finset.mem_univ _) hC hD d)
  rw [mul_assoc]
  exact fanGrow_lt (by omega) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hD))

/-- The same for longer side links that shrink: the conditions hold for the ladder read from right to left. -/
theorem fanGrow_ratio_turned (H : RungsLadder I.known.G Finset.univ K c) (hK : 1 ≤ K) (hC : 1 ≤ C) (hD : 1 ≤ D) (d : FanGrowSides (fun a j => c a (K - j)) I.known.lo K f C D) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 186 * C ^ 4 * D ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 186 * C ^ 4 * D ^ 2) :=
  fanGrow_ratio H.turn hK hC hD d h1 h2

/-- **Two scales**: a small ladder, of any shape, before one large gap.  See `fanGrow_scales_plan` for the conditions. -/
theorem fanGrow_scales (H : RungsLadder I.known.G Finset.univ K c) (hK : 2 ≤ K) (hC : 1 ≤ C) (hs : ∀ j < K, rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!f j) j)
    (hb : rungsSide c I.known.lo (!f (K - 2)) (K - 2) ≤ C * rungsSide c I.known.lo (!f (K - 1)) (K - 1)) (hr : rungsSide c I.known.lo (!f (K - 1)) (K - 1) ≤ C * rungsRung c I.known.lo K)
    (hS : 10 ^ 5 * C ^ 3 * (∑ j ∈ Finset.range (K - 2), (rungsSide c I.known.lo false j + rungsSide c I.known.lo true j) + rungsRung c I.known.lo 0) ≤ rungsSide c I.known.lo (!f (K - 1)) (K - 1)) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 182 * C ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 182 * C ^ 2) :=
  fanManyGates_rule h2 (fanGrow_lt (by omega) (one_le_pow₀ hC)) (fanGrow_scales_plan H hK h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (Finset.mem_univ _) (Finset.mem_univ _) hC hs hb hr hS)

/-- The sum of numbers that grow by a factor `q > 1`. -/
theorem fanGrow_sum {q : ℝ} (hq : 1 < q) {l : ℕ → ℝ} (h0 : ∀ j, 0 < l j) (hl : ∀ j, q * l j ≤ l (j + 1)) (n : ℕ) : ∑ j ∈ Finset.range (n + 1), l j ≤ q / (q - 1) * l n := by
  have q1 : 0 < q - 1 := by linarith
  have e : q / (q - 1) = 1 / (q - 1) + 1 := by field_simp; ring
  induction n with
  | zero =>
    rw [Finset.sum_range_one, e]
    have : 0 < 1 / (q - 1) * l 0 := mul_pos (by positivity) (h0 0)
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := mul_le_mul_of_nonneg_left (hl n) (by positivity : 0 ≤ 1 / (q - 1))
    have h2 : 1 / (q - 1) * (q * l n) = q / (q - 1) * l n := by ring
    rw [h2] at h1
    rw [e, add_mul, one_mul]
    linarith

/-- **The instances**: `n ≥ 1` gaps; the longer link `l j` of gap `j` grows at least by the factor `q > 1` from gap to gap, by any amounts; the shorter link is any `σ j ≤ l j`, on any side `f j`.  The rung `0` is at most `C l 0`, the last two rungs `i + 1` are at least `l i / C`, all other rungs are any numbers.  `s` and `t` are any two nodes. -/
theorem fanGrow_example {n : ℕ} (hn : 1 ≤ n) {q C θ : ℝ} {r l σ : ℕ → ℝ} (hq : 1 < q) (hC : 1 ≤ C) (hr : ∀ i, 0 < r i) (h0 : ∀ j, 0 < l j) (hl : ∀ j, q * l j ≤ l (j + 1)) (hσ : ∀ j, 0 < σ j ∧ σ j ≤ l j)
    (r1 : r 0 ≤ C * l 0) (r2 : ∀ i < n, n ≤ i + 2 → l i ≤ C * r (i + 1)) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else l j) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then l j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / (10 ^ 186 * C ^ 4 * (q / (q - 1)) ^ 2))) J ≤ min θ 2 - 1 / (10 ^ 186 * C ^ 4 * (q / (q - 1)) ^ 2) := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := r) (α := fun j => if f j then l j else σ j) (β := fun j => if f j then σ j else l j) hr (fun j => by split_ifs; exacts [h0 j, (hσ j).1]) (fun j => by split_ifs; exacts [(hσ j).1, h0 j]) (by linarith : 1 ≤ θ) hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have a1 : ∀ j < n, rungsSide c I'.lo (!f j) j = l j := fun j hj => by
    cases h : f j
    · rw [Bool.not_false, e2 j hj]; simp [h]
    · rw [Bool.not_true, e3 j hj]; simp [h]
  have a2 : ∀ j < n, rungsSide c I'.lo (f j) j = σ j := fun j hj => by
    cases h : f j
    · rw [e3 j hj]; simp [h]
    · rw [e2 j hj]; simp [h]
  have D1 : 1 ≤ q / (q - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have d : FanGrowSides c I'.lo n f C (q / (q - 1)) := by
    refine ⟨fun j hj => by rw [a1 j hj, a2 j hj]; exact (hσ j).2, by rw [e1 0 (by omega), a1 0 (by omega)]; exact r1, ?_, fun h => ?_, ?_, fun h => ?_⟩
    · have := r2 (n - 1) (by omega) (by omega)
      rw [show n - 1 + 1 = n by omega] at this
      rw [a1 _ (by omega), e1 n le_rfl]; exact this
    · have := r2 (n - 2) (by omega) (by omega)
      rw [show n - 2 + 1 = n - 1 by omega] at this
      rw [a1 _ (by omega), e1 _ (by omega)]; exact this
    · have := fanGrow_sum hq h0 hl (n - 1)
      rw [show n - 1 + 1 = n by omega] at this
      rw [a1 _ (by omega), Finset.sum_congr rfl fun j hj => a1 j (Finset.mem_range.1 hj)]; exact this
    · have := fanGrow_sum hq h0 hl (n - 2)
      rw [show n - 2 + 1 = n - 1 by omega] at this
      rw [a1 _ (by omega), Finset.sum_congr rfl fun j hj => a1 j (by have := Finset.mem_range.1 hj; omega)]; exact this
  have := fanGrow_ratio (I := ⟨_, w, h'⟩) H hn hC D1 d (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

/-- **Longer side links `q ^ j`, rungs of their size** (items (1) and (2) of the task): `q > 1`; the longer link of gap `j` costs `q ^ j`, the shorter one is any `σ j ≤ q ^ j` on any side; the rung `i` is any number between `q ^ i / C` and `C q ^ i`; `s` and `t` are any two nodes.  One gain for all lengths. -/
theorem fanGrow_geometric {n : ℕ} (hn : 1 ≤ n) {q C θ : ℝ} {r σ : ℕ → ℝ} (hq : 1 < q) (hC : 1 ≤ C) (hr : ∀ i, q ^ i / C ≤ r i ∧ r i ≤ C * q ^ i) (hσ : ∀ j, 0 < σ j ∧ σ j ≤ q ^ j) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else q ^ j) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then q ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / (10 ^ 186 * C ^ 4 * (q / (q - 1)) ^ 2))) J ≤ min θ 2 - 1 / (10 ^ 186 * C ^ 4 * (q / (q - 1)) ^ 2) := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have C0 : 0 < C := by linarith
  refine fanGrow_example hn hq hC (fun i => (div_pos (p i) C0).trans_le (hr i).1) p (fun j => by rw [pow_succ]; exact (mul_comm _ _).le) hσ (hr 0).2 (fun i _ _ => ?_) h1 h2 f b b' hx hy hne
  have a1 := (div_le_iff₀ C0).1 (hr (i + 1)).1
  have a2 : q ^ i ≤ q ^ (i + 1) := pow_le_pow_right₀ hq.le (Nat.le_succ i)
  linarith

/-- **Links `2 ^ j`** (item (1) of the task): the rung `i` lies between `2 ^ i / C` and `C 2 ^ i`.  The gain is `1 / (4 · 10¹⁸⁶ C⁴)`; it depends on `C` only. -/
theorem fanGrow_double {n : ℕ} (hn : 1 ≤ n) {C θ : ℝ} {r σ : ℕ → ℝ} (hC : 1 ≤ C) (hr : ∀ i, 2 ^ i / C ≤ r i ∧ r i ≤ C * 2 ^ i) (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / (4 * 10 ^ 186 * C ^ 4))) J ≤ min θ 2 - 1 / (4 * 10 ^ 186 * C ^ 4) := by
  have := fanGrow_geometric hn (by norm_num : (1 : ℝ) < 2) hC hr hσ h1 h2 f b b' hx hy hne
  rwa [show (10 : ℝ) ^ 186 * C ^ 4 * (2 / (2 - 1)) ^ 2 = 4 * 10 ^ 186 * C ^ 4 by ring] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
