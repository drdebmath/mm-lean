module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpBlocksMid
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)` and very short gaps in the middle: they are the ladders with fewer gaps, for all `n` at once

Hub task #8162 (continues `EstimatesFanAboveHumpBlocksMid`, #8147), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**
**Item (1) of the task** (one very short side link in the very middle gap) **is not proved**.
**Item (2)** (both side links of one middle gap short) **is proved for very short links only** (at most `1/21000` of their size), with all other side links at least `4 ϑ / 15` of their size (Result 3).
**Item (3)** (all side links at least a quarter of their size) **and item (4)** (a family with ratio at least `2`) **are not proved**.
The open case `FanAboveHumpBlocksMidLeft` is reduced to the smaller case `FanAboveHumpBlocksDeepLeft` (Result 4).

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  Rungs have their size as lower end, side links a lower end `e a j` in `(0, size]`; upper ends are `ϑ` times the lower ends.  A link *lacks* what is missing to `4 ϑ / 15` of its size; `Size` is the sum of the sizes of all gaps.

1. **Joining nodes, any graph** (`fanAboveHumpBlocksDeep_contract`).  Let `φ` join nodes of a graph, so that two nodes over the same node `x` are joined by a walk through all nodes over `x`, for at most `τ x`.  Give each link of the smaller graph the least price of a link over it.  If `τ x + τ y ≤ η` times each link between a node over `x` and one over `y`, a plan with ratio `ρ` for the smaller graph gives a plan with ratio `(1 + η) ρ + 2 η` for the larger one.
   For ladders (`fanAboveHumpBlocksDeep_runs`): any runs of columns can be joined, at several places at once, with any positive lower ends, if `3 ϑ` times the side links inside the runs is at most `η` times each link that is left there.
2. **Closed tours** (`fanAboveHumpBlocksDeep_round`), `s = t`: every `n ≥ 2`, `ϑ ≤ 15/4`, ratio `99/50`, if all side links together lack at most `4 ϑ / 15 · Size / 164`.  The robot walks the round trip over all side links and the two end rungs, whatever it sees.  This case was not covered before; it is needed because `s ≠ t` may fall together when columns are joined.
3. **One very short gap in the middle** (`fanAboveHumpBlocksDeep_pair`): every `n ≥ 4`, all pairs `s ≠ t`, `ϑ ≤ 15/4`, ratio `1999/1000`, if both side links of the gap `p` are at most `1/21000` of its size and all others are at least `4 ϑ / 15` of theirs.  Here `n - 1 ≤ 2 p ≤ n + 1`: `p = n / 2` for even `n`, either of the two gaps of largest size for odd `n`.
4. **What is left** (`FanAboveHumpBlocksDeepLeft`): the old case, without the instances of `FanAboveHumpBlocksDeepJoin`.  In these a run of `k ≥ 1` gaps `p, …, p + k - 1` lies in the middle (`n - k ≤ 2 p ≤ n - k + 2`, and `n - k ≥ 3`); its side links are together at most `1/90000` of the smallest rung at the joined columns, and those of each side at most `1/90000` of the two side links next to them on this side; and the ladder with `n - k` gaps that is left is not in `FanAboveHumpBlocksMidLeft` (or lacks little as in Result 2, if `s` and `t` fall together).
   Everything else is settled with one constant (`fanAboveHumpBlocksDeep_settled`): all `n ≥ 3`, all pairs, `1 ≤ ϑ ≤ 15/4`, ratio at most `3999/2000`.
   The case left is contained in the old one (`fanAboveHumpBlocksDeep_left_old`), and it is smaller for every `n ≥ 4` and `199/100 < ϑ ≤ 15/4` (`fanAboveHumpBlocksDeep_example`: gap `n / 2` very short on both sides, all other links of full size, any `s`, `t`).

## Proof

*Result 1.*  The robot follows the plan for the smaller graph.  When this plan enters `x`, the robot walks through all nodes over `x`; so it knows all links that the plan knows at `x`, and which of them is the cheapest.  Each step costs at most `τ x + τ y` more.  A tour of the larger graph projects to a tour of the smaller one that is not dearer (`fanAboveHumpBlocksDeep_project`).

*Why the same ladders come back.*  If the columns `p, …, p + k` are joined, the rung is the cheapest of theirs, of size `2 ^ min(p, n - k - p)`, and the other columns and gaps move up.  With `n - k ≤ 2 p ≤ n - k + 2` all sizes are those of the ladder with `n - k` gaps (`fanAboveHumpBlocksDeep_middle`).

*Result 2.*  A closed tour passes the two links of a gap an even number of times together, and at least once.  If it uses only one of them, twice, the round trip pays at most `17/20` of the size (in units of the least weights) more than `39/20` times the tour in this gap.  But then the tour uses a rung next to this gap, or passes the next gap four times.
This is counted column by column from both ends to the middle, with the potential `fanAboveHumpBlocksDeepPot` (`0` behind a gap with an unused link, `-2` times the size behind any other), for all `n` at once (`fanAboveHumpBlocksDeep_total`: ratio `39/20`).

No computation or search was used; nothing here rests on one.

## Status

"Ladder" means `RungsLadder`; "tour" means `ModesTour`; "plan" means `FanAboveHumpBlocksPlan`; "positive" means weights `≥ 0` on the links; "ends" means `s` and `t` in columns `≤ n`, and `s ≠ t`; "sizes" means side links in `(0, size]`.

| source | Lean | status |
|---|---|---|
| (none) links over a link, their least price | `fanAboveHumpBlocksDeepOver`, `fanAboveHumpBlocksDeepLeast`; `fanAboveHumpBlocksDeep_over`, `fanAboveHumpBlocksDeep_least_le`, `fanAboveHumpBlocksDeep_least_eq`, `fanAboveHumpBlocksDeep_least_local` | DEFINED; PROVED (hypotheses: none; a link; a link over `x y`; the same weights at the nodes over an end of the link) |
| (none) two walks one after the other | `fanAboveHumpBlocksDeep_glue` | PROVED (hypotheses: two walks that meet) |
| (none) a walk projects | `fanAboveHumpBlocksDeep_project` | PROVED (hypotheses: a link joins nodes over the same node or over a link, positive, a walk) |
| (none) the lifted walk | `fanAboveHumpBlocksDeepLift`, `fanAboveHumpBlocksDeepSeen`; `fanAboveHumpBlocksDeep_lift_prefix`, `fanAboveHumpBlocksDeep_lift`, `fanAboveHumpBlocksDeep_lift_online` | DEFINED; PROVED (hypotheses: none; a walk for each step that visits all nodes over its end, for at most `κ` times the step, a walk in the smaller graph, a first walk that visits all nodes over its start; the same without prices, each walk begins at the chosen node) |
| (none) a walk pays for a node | `fanAboveHumpBlocksDeep_node` | PROVED (hypotheses: positive, links at the node at least `Λ`, the walk has this node and another one) |
| (none) **joining nodes** | `fanAboveHumpBlocksDeep_contract` | PROVED (hypotheses: `η, ρ, τ ≥ 0`, the smaller graph has two nodes, `φ` is onto and maps links to links or to one node, each link has one over it, positive, walks over a node for at most `τ`, `τ` small as in Result 1, the least prices are allowed weights, a plan for the smaller graph) |
| (none) the potential; the first column; one more column; one half | `fanAboveHumpBlocksDeepPot`; `fanAboveHumpBlocksDeep_first`, `fanAboveHumpBlocksDeep_step`, `fanAboveHumpBlocksDeep_half` | DEFINED; PROVED (hypotheses: at most two passages, even degrees, each gap used, no column cut off, weights as given, the potential before) |
| (none) a sum read from both ends; a closed tour is connected | `fanAboveHumpBlocksDeep_turn`; `fanAboveHumpBlocksDeep_cut` | PROVED (hypotheses: `M ≤ n`; passages of a tour) |
| (none) **the round trip against closed tours** | `fanAboveHumpBlocksDeep_total` | PROVED (hypotheses: `n ≥ 2`, `u > 0`, rungs and side links between `u` and `15/4 u` times their size, passages of a closed tour, at most two of each side link) |
| (none) the round trip | `fanAboveHumpBlocksDeep_trip` | PROVED (hypotheses: ladder, `s` in a column `≤ n`) |
| (none) **closed tours, `s = t`** | `fanAboveHumpBlocksDeep_round` | PROVED (hypotheses: `n ≥ 2`, `1 ≤ θ ≤ 15/4`, sizes, both sides together lack at most `4 θ / 15 · Size / 164`, `s` in a column `≤ n`) |
| (none) runs of columns | `FanAboveHumpBlocksDeepRuns`, `fanAboveHumpBlocksDeepIn`; `FanAboveHumpBlocksDeepRuns.succ` | DEFINED; PROVED (hypotheses: runs, `j < n`) |
| (none) **joining columns, any ladder** | `fanAboveHumpBlocksDeep_runs` | PROVED (hypotheses: runs, `1 ≤ θ`, `η, ρ ≥ 0`, positive lower ends, the side links that are left, the least lower end of the rungs of a run, `3 θ ·` side links inside the runs `≤ η ·` each link left there, ends, a plan with ratio `ρ` for the shorter ladder) |
| (none) a run in the middle | `fanAboveHumpBlocksDeepLo`, `fanAboveHumpBlocksDeepHi`, `fanAboveHumpBlocksDeepCol`, `fanAboveHumpBlocksDeepGap`, `fanAboveHumpBlocksDeepRest`; `fanAboveHumpBlocksDeep_middle_runs`, `fanAboveHumpBlocksDeep_rest`, `fanAboveHumpBlocksDeep_col` | DEFINED; PROVED (hypotheses: `N + k = n`; `p ≤ N` for the first and third; `N ≤ 2 p ≤ N + 2` and `j < N` for the second; `j ≤ n` for the third) |
| (none) **very short middle gaps: the ladder with `n - k` gaps** | `fanAboveHumpBlocksDeep_middle` | PROVED (hypotheses: `N + k = n`, `p ≤ N`, `N ≤ 2 p ≤ N + 2`, `1 ≤ θ`, `η, ρ ≥ 0`, positive lower ends, `3 θ ·` the run `≤ η ·` the rung and the side links next to it, ends, a plan with ratio `ρ` for `N` gaps) |
| (none) larger ratios; the known cases as plans | `fanAboveHumpBlocksDeep_mono`; `fanAboveHumpBlocksDeep_known` | PROVED (hypotheses: `ρ ≤ ρ'`, positive lower ends, a plan; `n ≥ 3`, `1 ≤ θ ≤ 15/4`, sizes, ends, not `FanAboveHumpBlocksMidLeft`) |
| (none) **one very short gap** (item (2), very short links) | `fanAboveHumpBlocksDeep_pair` | PROVED (hypotheses: `n ≥ 4`, `n - 1 ≤ 2 p ≤ n + 1`, `1 ≤ θ ≤ 15/4`, sizes, both links of gap `p` at most `1/21000` of its size, all others at least `4 θ / 15` of theirs, ends) |
| (none) what is left, and that it was open before | `FanAboveHumpBlocksDeepJoin`, `FanAboveHumpBlocksDeepLeft`; `fanAboveHumpBlocksDeep_left_old` | DEFINED; PROVED (hypothesis: the case itself) |
| (none) **what is taken out is settled; everything else** | `fanAboveHumpBlocksDeep_joined`; `fanAboveHumpBlocksDeep_settled` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, sizes, ends, and `FanAboveHumpBlocksDeepJoin`; or `n ≥ 3` and not `FanAboveHumpBlocksDeepLeft`) |
| (none) a family that leaves the open case | `fanAboveHumpBlocksDeep_example` | PROVED (hypotheses: `n ≥ 4`, `199/100 < θ ≤ 15/4`, both links of gap `n / 2` equal to `ε`, `0 < ε ≤ size / 675000`, all others of full size) |
| (none) item (1): one very short side link in the very middle gap | none | NOT STATED: no rule, no lower bound |
| (none) item (2) for links between `1/21000` and `4 ϑ / 15` of their size, or beside other short links | none | NOT STATED, except for what `fanAboveHumpBlocksDeep_settled` covers |
| (none) item (3): side links at least a quarter of their size, `ϑ ≤ 15/4` | none | NOT STATED: no rule, no lower bound |
| (none) item (4): a family with ratio at least `2` at some `ϑ < 1827/500` | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY |

## What is not covered

1. **The case `FanAboveHumpBlocksDeepLeft`** for `n ≥ 3`, `199/100 < ϑ ≤ 15/4`.  It contains, among others:
   one very short side link beside a long one in the very middle gap (item (1)) for `ϑ > 56/25`: joining its two nodes gives a graph that is no ladder;
   both side links of a middle gap short, but not very short; very short gaps beside links that are themselves short, so that the ladder that is left is open;
   a very short gap that is not in the middle (the joined ladder has other sizes; `fanAboveHumpBlocksDeep_runs` applies, but no plan for it is given);
   a run with fewer than three gaps left; `s` and `t` that fall together while the other links lack more than in Result 2.
2. **`n = 3`** with any link below `4 ϑ / 15` of its size: nothing new here (`FanAboveHumpBlocksDeepJoin` needs `n ≥ 4`).
3. **Item (3)**, for every `n ≥ 3`: only its instances outside `FanAboveHumpBlocksDeepLeft` are settled.
4. **A lower bound for every rule**, or a family with ratio at least `2` for some `ϑ < 1827/500` (item (4)).
5. Rungs with other lower ends than their sizes, and side links longer than their size (Result 1 allows any positive lower ends).
6. `ϑ > 15/4`.
7. Factors other than `2` (`q ^ min(j, n - j)`, `q ≠ 2`).
8. The case `s = t` when the side links lack more than in Result 2, or `n ≤ 1`; `n = 0`; `n = 1` and `n = 2` with `s ≠ t` are `fanAboveHumpShortAll_one` and `fanAboveHumpShortBoth_two`.
9. The constants `1/21000`, `1/90000`, `1/675000`, `99/50`, `1999/1000` and `3999/2000` are not optimised.
10. The growing ladder; graphs that are not ladders (only Result 1 speaks about them); randomised algorithms; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpBlocksDeep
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpTwo
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpShort
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEqual
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLong
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpAll
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpCross
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEven
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenFar
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenBoth
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpOddFar
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpOddBoth
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpBlocks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpWide
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpBlocksMid

/-! ### Joining nodes: a plan for the smaller graph serves the larger one -/

section Contract

variable {V V' : Type} [Fintype V] {G : SimpleGraph V} {G' : SimpleGraph V'} {φ : V → V'} {w : Sym2 V → ℝ} {p q r : V}

open Classical in
/-- The links over a link of the smaller graph. -/
noncomputable def fanAboveHumpBlocksDeepOver (G : SimpleGraph V) (φ : V → V') (E : Sym2 V') : Finset (Sym2 V) :=
  Finset.univ.filter fun e => e.map φ = E ∧ ∃ u v, BranchLink G Finset.univ u v ∧ e = s(u, v)

theorem fanAboveHumpBlocksDeep_over {E : Sym2 V'} {e : Sym2 V} : e ∈ fanAboveHumpBlocksDeepOver G φ E ↔ e.map φ = E ∧ ∃ u v, BranchLink G Finset.univ u v ∧ e = s(u, v) := by
  classical
  unfold fanAboveHumpBlocksDeepOver
  exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

open Classical in
/-- The price of a link of the smaller graph: the least price of a link over it. -/
noncomputable def fanAboveHumpBlocksDeepLeast (G : SimpleGraph V) (φ : V → V') (w : Sym2 V → ℝ) (E : Sym2 V') : ℝ :=
  if h : (fanAboveHumpBlocksDeepOver G φ E).Nonempty then (fanAboveHumpBlocksDeepOver G φ E).inf' h w else 0

theorem fanAboveHumpBlocksDeep_least_le {u v : V} (h : BranchLink G Finset.univ u v) : fanAboveHumpBlocksDeepLeast G φ w s(φ u, φ v) ≤ w s(u, v) := by
  have m : s(u, v) ∈ fanAboveHumpBlocksDeepOver G φ s(φ u, φ v) := fanAboveHumpBlocksDeep_over.2 ⟨rfl, u, v, h, rfl⟩
  unfold fanAboveHumpBlocksDeepLeast
  rw [dite_eq_left ⟨_, m⟩]
  exact Finset.inf'_le _ m

theorem fanAboveHumpBlocksDeep_least_eq {x y : V'} (h : ∃ u v, BranchLink G Finset.univ u v ∧ φ u = x ∧ φ v = y) (w : Sym2 V → ℝ) :
    ∃ u v, BranchLink G Finset.univ u v ∧ φ u = x ∧ φ v = y ∧ fanAboveHumpBlocksDeepLeast G φ w s(x, y) = w s(u, v) := by
  obtain ⟨u, v, h1, rfl, rfl⟩ := h
  have m : s(u, v) ∈ fanAboveHumpBlocksDeepOver G φ s(φ u, φ v) := fanAboveHumpBlocksDeep_over.2 ⟨rfl, u, v, h1, rfl⟩
  obtain ⟨e, he, k⟩ := Finset.exists_mem_eq_inf' ⟨_, m⟩ w
  have l : fanAboveHumpBlocksDeepLeast G φ w s(φ u, φ v) = w e := by
    unfold fanAboveHumpBlocksDeepLeast
    rw [dite_eq_left ⟨_, m⟩]; exact k
  obtain ⟨k1, u', v', k2, rfl⟩ := fanAboveHumpBlocksDeep_over.1 he
  rw [Sym2.map_mk, Sym2.eq_iff] at k1
  rcases k1 with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨u', v', k2, a, b, l⟩
  · exact ⟨v', u', k2.symm, b, a, by rw [l, Sym2.eq_swap]⟩

/-- This price is known when the nodes over one end are visited. -/
theorem fanAboveHumpBlocksDeep_least_local {w w' : Sym2 V → ℝ} {x : V'} (h : ∀ e, (∃ v ∈ e, φ v = x) → w e = w' e) {E : Sym2 V'} (hx : x ∈ E) : fanAboveHumpBlocksDeepLeast G φ w E = fanAboveHumpBlocksDeepLeast G φ w' E := by
  unfold fanAboveHumpBlocksDeepLeast
  split_ifs with k
  · refine Finset.inf'_congr _ rfl fun e he => h e ?_
    have := (fanAboveHumpBlocksDeep_over.1 he).1
    rw [← this, Sym2.mem_map] at hx
    exact hx
  · rfl

omit [Fintype V] in
theorem fanAboveHumpBlocksDeep_glue {B : Finset V} {A T : List V} (hA : LooksWay G B p q A) (hT : LooksWay G B q r T) :
    LooksWay G B p r (A ++ T.tail) ∧ (∀ w, walkWeight w (A ++ T.tail) = walkWeight w A + walkWeight w T) ∧ ∀ v, v ∈ A ++ T.tail ↔ v ∈ A ∨ v ∈ T := by
  obtain ⟨A', T', h1, h2, h3⟩ := looks_glue hA.last hT.head
  have e : A ++ T.tail = A.dropLast ++ T := by rw [h3, h1, h2]; simp
  rw [e]
  exact ⟨hA.glue hT, fun w => looks_glue_weight w hA.last hT.head, looks_glue_mem hA.last hT.head⟩

/-- **A walk projects** to a walk of the smaller graph that is not dearer. -/
theorem fanAboveHumpBlocksDeep_project [Fintype V'] (h1 : ∀ u v, BranchLink G Finset.univ u v → φ u = φ v ∨ BranchLink G' Finset.univ (φ u) (φ v)) (nn : ∀ u v, BranchLink G Finset.univ u v → 0 ≤ w s(u, v)) :
    ∀ (l : List V) (p q : V), LooksWay G Finset.univ p q l → ∃ l', LooksWay G' Finset.univ (φ p) (φ q) l' ∧ (∀ v ∈ l, φ v ∈ l') ∧ walkWeight (fanAboveHumpBlocksDeepLeast G φ w) l' ≤ walkWeight w l
  | [], p, q, h => by have := h.head; simp at this
  | [x], p, q, h => by
    obtain rfl : x = p := by simpa using h.head
    obtain rfl : x = q := by simpa using h.last
    exact ⟨[φ x], ⟨rfl, rfl, List.isChain_singleton _, fun v _ => Finset.mem_univ v⟩, by simp, by simp [walkWeight]⟩
  | x :: y :: l, p, q, h => by
    obtain rfl : x = p := by simpa using h.head
    have hc := List.isChain_cons_cons.1 h.chain
    obtain ⟨l', a1, a2, a3⟩ := fanAboveHumpBlocksDeep_project h1 nn (y :: l) y q ⟨rfl, by rw [← h.last, List.getLast?_cons_cons], hc.2, fun v _ => Finset.mem_univ v⟩
    have a4 := nn _ _ hc.1
    simp only [walkWeight]
    by_cases k : φ x = φ y
    · refine ⟨l', k ▸ a1, fun v hv => ?_, by linarith⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [k]; exact List.mem_of_mem_head? a1.head
      · exact a2 v hv
    · have k1 := (h1 _ _ hc.1).resolve_left k
      obtain ⟨T, rfl⟩ : ∃ T, l' = φ y :: T := by
        have := a1.head
        cases l' with
        | nil => simp at this
        | cons z T => exact ⟨T, by simpa using this⟩
      refine ⟨φ x :: φ y :: T, ⟨rfl, by rw [List.getLast?_cons_cons]; exact a1.last, List.isChain_cons_cons.2 ⟨k1, a1.chain⟩, fun v _ => Finset.mem_univ v⟩, fun v hv => ?_, ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (a2 v hv)
      · simp only [walkWeight]
        linarith [fanAboveHumpBlocksDeep_least_le (φ := φ) (w := w) hc.1]

/-- A walk of the smaller graph, lifted: `g x y` is the walk that stands for the step from `x` to `y`. -/
def fanAboveHumpBlocksDeepLift (g : V' → V' → List V) : V' → List V' → List V
  | _, [] => []
  | x, y :: l => (g x y).tail ++ fanAboveHumpBlocksDeepLift g y l

omit [Fintype V] in
theorem fanAboveHumpBlocksDeep_lift_prefix (g : V' → V' → List V) : ∀ (l l' : List V') (x : V'), fanAboveHumpBlocksDeepLift g x l <+: fanAboveHumpBlocksDeepLift g x (l ++ l')
  | [], _, _ => List.nil_prefix
  | y :: l, l', x => by
    simp only [List.cons_append, fanAboveHumpBlocksDeepLift]
    exact (List.prefix_append_right_inj _).2 (fanAboveHumpBlocksDeep_lift_prefix g l l' y)

/-- **The lifted walk**: where it leads, what it visits, what it costs. -/
theorem fanAboveHumpBlocksDeep_lift [Fintype V'] {g : V' → V' → List V} {β : V' → V} {u : Sym2 V' → ℝ} {κ : ℝ} {Q : Prop} (hg : ∀ x y, BranchLink G' Finset.univ x y → LooksWay G Finset.univ (β x) (β y) (g x y) ∧ (∀ z, φ z = y → z ∈ g x y) ∧ (Q → walkWeight w (g x y) ≤ κ * u s(x, y))) :
    ∀ (l : List V') (x y : V') (A : List V), LooksWay G' Finset.univ x y (x :: l) → LooksWay G Finset.univ p (β x) A → (∀ z, φ z = x → z ∈ A) →
      LooksWay G Finset.univ p (β y) (A ++ fanAboveHumpBlocksDeepLift g x l) ∧ (∀ z, φ z ∈ x :: l → z ∈ A ++ fanAboveHumpBlocksDeepLift g x l) ∧ (Q → walkWeight w (A ++ fanAboveHumpBlocksDeepLift g x l) ≤ walkWeight w A + κ * walkWeight u (x :: l))
  | [], x, y, A, h, hA, hx => by
    obtain rfl : x = y := by simpa using h.last
    simp only [fanAboveHumpBlocksDeepLift, List.append_nil]
    exact ⟨hA, fun z hz => hx z (List.mem_singleton.1 hz), fun _ => by simp [walkWeight]⟩
  | z :: l, x, y, A, h, hA, hx => by
    have hc := List.isChain_cons_cons.1 h.chain
    obtain ⟨g1, g2, g3⟩ := hg x z hc.1
    obtain ⟨a1, a2, a3⟩ := fanAboveHumpBlocksDeep_glue hA g1
    obtain ⟨b1, b2, b3⟩ := fanAboveHumpBlocksDeep_lift hg l z y (A ++ (g x z).tail) ⟨rfl, by rw [← h.last, List.getLast?_cons_cons], hc.2, fun v _ => Finset.mem_univ v⟩ a1 fun v hv => (a3 v).2 (Or.inr (g2 v hv))
    rw [List.append_assoc] at b1 b2 b3
    simp only [fanAboveHumpBlocksDeepLift]
    refine ⟨b1, fun v hv => ?_, fun hQ => ?_⟩
    · rcases List.mem_cons.1 hv with hv | hv
      · exact List.mem_append_left _ (hx v hv)
      · exact b2 v hv
    · have := b3 hQ
      rw [a2] at this
      simp only [walkWeight] at this ⊢
      linarith [g3 hQ]

open Classical in
/-- What is known when the nodes over `x` are visited. -/
noncomputable def fanAboveHumpBlocksDeepSeen (φ : V → V') (w : Sym2 V → ℝ) (x : V') : Sym2 V → ℝ := fun e => if ∃ v ∈ e, φ v = x then w e else 0

/-- **Two lifts of the same walk** differ only behind a visited node with a link of different weight. -/
theorem fanAboveHumpBlocksDeep_lift_online {S : (Sym2 V → ℝ) → V' → V' → List V} [Fintype V'] {β : V' → V} (hβ : ∀ x, φ (β x) = x) (hS0 : ∀ ν x y, BranchLink G' Finset.univ x y → (S ν x y).head? = some (β x)) (hS : ∀ ν x y, BranchLink G' Finset.univ x y → ∀ z, φ z = y → z ∈ S ν x y) (w w' : Sym2 V → ℝ) :
    ∀ (l : List V') (x : V') (A : List V), (x :: l).IsChain (BranchLink G' Finset.univ) → (∀ z, φ z = x → z ∈ A) →
      fanAboveHumpBlocksDeepLift (fun x => S (fanAboveHumpBlocksDeepSeen φ w x) x) x l = fanAboveHumpBlocksDeepLift (fun x => S (fanAboveHumpBlocksDeepSeen φ w' x) x) x l ∨
        ∃ a e, a <+: A ++ fanAboveHumpBlocksDeepLift (fun x => S (fanAboveHumpBlocksDeepSeen φ w x) x) x l ∧ a <+: A ++ fanAboveHumpBlocksDeepLift (fun x => S (fanAboveHumpBlocksDeepSeen φ w' x) x) x l ∧ (∃ z ∈ a, z ∈ e) ∧ w e ≠ w' e
  | [], _, _, _, _ => Or.inl rfl
  | y :: l, x, A, h, hx => by
    have hc := List.isChain_cons_cons.1 h
    by_cases all : ∀ e, (∃ v ∈ e, φ v = x) → w e = w' e
    · have same : fanAboveHumpBlocksDeepSeen φ w x = fanAboveHumpBlocksDeepSeen φ w' x := by
        funext e
        unfold fanAboveHumpBlocksDeepSeen
        split_ifs with he
        · exact all e he
        · rfl
      simp only [fanAboveHumpBlocksDeepLift, same]
      have cov : ∀ z, φ z = y → z ∈ A ++ (S (fanAboveHumpBlocksDeepSeen φ w' x) x y).tail := fun z hz => by
        have m := hS (fanAboveHumpBlocksDeepSeen φ w' x) x y hc.1 z hz
        have m0 := hS0 (fanAboveHumpBlocksDeepSeen φ w' x) x y hc.1
        cases hT : S (fanAboveHumpBlocksDeepSeen φ w' x) x y with
        | nil => rw [hT] at m; simp at m
        | cons a T =>
          rw [hT] at m m0
          obtain rfl : a = β x := by simpa using m0
          rcases List.mem_cons.1 m with rfl | m
          · exact List.mem_append_left _ (hx _ (hβ x))
          · exact List.mem_append_right _ m
      rcases fanAboveHumpBlocksDeep_lift_online hβ hS0 hS w w' l y (A ++ (S (fanAboveHumpBlocksDeepSeen φ w' x) x y).tail) hc.2 cov with e | ⟨a, e, a1, a2, a3⟩
      · left; rw [e]
      · right; rw [List.append_assoc] at a1 a2; exact ⟨a, e, a1, a2, a3⟩
    · push Not at all
      obtain ⟨e, ⟨v, h1, h2⟩, h3⟩ := all
      exact Or.inr ⟨A, e, List.prefix_append _ _, List.prefix_append _ _, ⟨v, hx v h2, h1⟩, h3⟩

omit [Fintype V] in
/-- A walk pays for a node, if it has another one. -/
theorem fanAboveHumpBlocksDeep_node {B : Finset V} (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) {v : V} {Λ : ℝ} (h : ∀ z, BranchLink G B v z → Λ ≤ w s(v, z)) : ∀ l : List V, l.IsChain (BranchLink G B) → v ∈ l → (∃ z ∈ l, z ≠ v) → Λ ≤ walkWeight w l
  | [], _, hv, _ => by simp at hv
  | [x], _, hv, hz => by
    obtain ⟨z, h1, h2⟩ := hz
    rw [List.mem_singleton] at hv h1
    exact absurd (h1.trans hv.symm) h2
  | x :: y :: l, hc, hv, hz => by
    have k := List.isChain_cons_cons.1 hc
    have pos : 0 ≤ walkWeight w (y :: l) := by
      obtain ⟨q, hq⟩ : ∃ q, (y :: l).getLast? = some q := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      have := rungs_potential (w := w) (B := B) (G := G) (f := fun _ => 0) (fun a b hab => by simpa using nn a b hab) (y :: l) y q ⟨rfl, hq, k.2, fun u hu => ?_⟩
      · simpa using this
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        cases i with
        | zero => exact k.1.2.2
        | succ i => exact ((List.isChain_iff_getElem.1 k.2) i hi).2.2
    simp only [walkWeight]
    by_cases hx : x = v
    · subst hx; linarith [h y k.1]
    by_cases hy : y = v
    · subst hy
      have := h x k.1.symm
      rw [Sym2.eq_swap] at this; linarith
    have := fanAboveHumpBlocksDeep_node nn h (y :: l) k.2 ((List.mem_cons.1 hv).resolve_left (Ne.symm hx)) ⟨y, List.mem_cons_self, hy⟩
    linarith [nn _ _ k.1]

/-- **Joining nodes.**  `φ` joins nodes; two nodes over the same node are joined by a walk through all nodes over it, for at most `τ`; `τ` is small against each link that is left.
A plan with ratio `ρ` for the smaller graph with the least prices gives a plan with ratio `(1 + η) ρ + 2 η`. -/
theorem fanAboveHumpBlocksDeep_contract [Fintype V'] {Ok : (Sym2 V → ℝ) → Prop} {Ok' : (Sym2 V' → ℝ) → Prop} {τ : V' → ℝ} {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (h0 : ∀ x, 0 ≤ τ x) (two : ∀ x : V', ∃ z : V', z ≠ x)
    (h1 : ∀ u v, BranchLink G Finset.univ u v → φ u = φ v ∨ BranchLink G' Finset.univ (φ u) (φ v)) (h2 : ∀ x y, BranchLink G' Finset.univ x y → ∃ u v, BranchLink G Finset.univ u v ∧ φ u = x ∧ φ v = y) (onto : ∀ x, ∃ v, φ v = x)
    (nn : ∀ w, Ok w → ∀ u v, BranchLink G Finset.univ u v → 0 ≤ w s(u, v)) (fib : ∀ u v, φ u = φ v → ∃ l, LooksWay G Finset.univ u v l ∧ (∀ z, φ z = φ u → z ∈ l) ∧ ∀ w, Ok w → walkWeight w l ≤ τ (φ u))
    (small : ∀ w, Ok w → ∀ u v, BranchLink G Finset.univ u v → BranchLink G' Finset.univ (φ u) (φ v) → τ (φ u) + τ (φ v) ≤ η * w s(u, v)) (ok : ∀ w, Ok w → Ok' (fanAboveHumpBlocksDeepLeast G φ w))
    {s t : V} {W' : (Sym2 V' → ℝ) → List V'} (P : ModesPlan G' Ok' Finset.univ (φ s) (φ t) ρ W') : ∃ W, ModesPlan G Ok Finset.univ s t ((1 + η) * ρ + 2 * η) W := by
  choose β hβ using onto
  have step : ∀ (ν : Sym2 V → ℝ) (x y : V'), BranchLink G' Finset.univ x y → ∃ L, LooksWay G Finset.univ (β x) (β y) L ∧ (∀ z, φ z = y → z ∈ L) ∧ ∀ w, Ok w → (∀ e, (∃ v ∈ e, φ v = x) → w e = ν e) → walkWeight w L ≤ (1 + η) * fanAboveHumpBlocksDeepLeast G φ w s(x, y) := fun ν x y hxy => by
    obtain ⟨u, v, k1, k2, k3, k4⟩ := fanAboveHumpBlocksDeep_least_eq (h2 x y hxy) ν
    obtain ⟨l1, a1, -, a3⟩ := fib (β x) u (by rw [hβ, k2])
    obtain ⟨l2, b1, b2, b3⟩ := fib v (β y) (by rw [hβ, k3])
    obtain ⟨L1, c1, c2, -⟩ := longRungs_glue a1 (rungs_pair k1)
    obtain ⟨L, d1, d2, d3⟩ := longRungs_glue c1 b1
    refine ⟨L, d1, fun z hz => (d3 z).2 (Or.inr (b2 z (by rw [hz, k3]))), fun w hw he => ?_⟩
    rw [d2, c2, rungs_pair_weight, fanAboveHumpBlocksDeep_least_local he (Sym2.mem_mk_left x y), k4, ← he _ ⟨u, Sym2.mem_mk_left u v, k2⟩]
    have e1 := a3 w hw
    have e2 := b3 w hw
    have e3 := small w hw u v k1 (by rw [k2, k3]; exact hxy)
    rw [hβ] at e1
    rw [k2] at e3
    linarith
  choose! S hS1 hS2 hS3 using step
  obtain ⟨A₀, a1, a2, a3⟩ := fib s (β (φ s)) (by rw [hβ])
  obtain ⟨E₀, e1, -, e3⟩ := fib (β (φ t)) t (by rw [hβ])
  have seen : ∀ w x e, (∃ v ∈ e, φ v = x) → w e = fanAboveHumpBlocksDeepSeen φ w x e := fun w x e he => by unfold fanAboveHumpBlocksDeepSeen; exact (ite_eq_left he).symm
  obtain ⟨g, hg⟩ : ∃ g : (Sym2 V → ℝ) → V' → V' → List V, g = fun w x => S (fanAboveHumpBlocksDeepSeen φ w x) x := ⟨_, rfl⟩
  have way : ∀ w, W' (fanAboveHumpBlocksDeepLeast G φ w) = φ s :: (W' (fanAboveHumpBlocksDeepLeast G φ w)).tail := fun w => by
    have := (P.tour (fanAboveHumpBlocksDeepLeast G φ w)).head
    cases h : W' (fanAboveHumpBlocksDeepLeast G φ w) with
    | nil => rw [h] at this; simp at this
    | cons a l => rw [h] at this; simp at this; simp [this]
  have lift := fun w => fanAboveHumpBlocksDeep_lift (G := G) (φ := φ) (w := w) (p := s) (g := g w) (β := β) (u := fanAboveHumpBlocksDeepLeast G φ w) (κ := 1 + η) (Q := Ok w)
    (fun x y hxy => ⟨by rw [hg]; exact hS1 _ x y hxy, fun z hz => by rw [hg]; exact hS2 _ x y hxy z hz, fun hw => by rw [hg]; exact hS3 _ x y hxy w hw (seen w x)⟩)
    (W' (fanAboveHumpBlocksDeepLeast G φ w)).tail (φ s) (φ t) A₀ (by rw [← way w]; exact looks_way (P.tour _)) a1 a2
  refine ⟨fun w => (A₀ ++ fanAboveHumpBlocksDeepLift (g w) (φ s) (W' (fanAboveHumpBlocksDeepLeast G φ w)).tail) ++ E₀.tail, fun w w' => ?_, fun w => ?_, fun w hw Q hQ => ?_⟩
  · have on := fun l h => fanAboveHumpBlocksDeep_lift_online (G' := G') (φ := φ) (S := S) hβ (fun ν x y h => (hS1 ν x y h).head) hS2 w w' l (φ s) A₀ h a2
    rw [hg]
    rcases P.online (fanAboveHumpBlocksDeepLeast G φ w) (fanAboveHumpBlocksDeepLeast G φ w') with same | ⟨a, E, b1, b2, ⟨x, b3, b4⟩, b5⟩
    · dsimp only
      rw [← same]
      rcases on (W' (fanAboveHumpBlocksDeepLeast G φ w)).tail (by rw [← way w]; exact (P.tour _).chain) with k | ⟨a, e, k1, k2, k3⟩
      · left; rw [k]
      · right; exact ⟨a, e, k1.trans (List.prefix_append _ _), k2.trans (List.prefix_append _ _), k3⟩
    · right
      dsimp only
      rw [way w] at b1
      rw [way w'] at b2
      obtain ⟨T, rfl⟩ : ∃ T, a = φ s :: T := by
        cases a with
        | nil => simp at b3
        | cons z T => exact ⟨T, by rw [(List.cons_prefix_cons.1 b1).1]⟩
      obtain ⟨T1, h1⟩ := (List.cons_prefix_cons.1 b1).2
      obtain ⟨T2, h2⟩ := (List.cons_prefix_cons.1 b2).2
      have hT : (φ s :: T).IsChain (BranchLink G' Finset.univ) := by
        have := (P.tour (fanAboveHumpBlocksDeepLeast G φ w)).chain
        rw [way w, ← h1, ← List.cons_append] at this
        exact (List.isChain_append.1 this).1
      have p1 := fanAboveHumpBlocksDeep_lift_prefix (fun x => S (fanAboveHumpBlocksDeepSeen φ w x) x) T T1 (φ s)
      have p2 := fanAboveHumpBlocksDeep_lift_prefix (fun x => S (fanAboveHumpBlocksDeepSeen φ w' x) x) T T2 (φ s)
      rw [h1] at p1
      rw [h2] at p2
      have q1 := ((List.prefix_append_right_inj A₀).2 p1).trans (List.prefix_append _ E₀.tail)
      have q2 := ((List.prefix_append_right_inj A₀).2 p2).trans (List.prefix_append _ E₀.tail)
      rcases on T hT with k | ⟨a, e, k1, k2, k3⟩
      · obtain ⟨e, ⟨v, m1, m2⟩, m3⟩ : ∃ e, (∃ v ∈ e, φ v = x) ∧ w e ≠ w' e := by
          by_contra hc
          push Not at hc
          exact b5 (fanAboveHumpBlocksDeep_least_local hc b4)
        obtain ⟨y, hy⟩ : ∃ y, (φ s :: T).getLast? = some y := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
        have c := (fanAboveHumpBlocksDeep_lift (G := G) (φ := φ) (w := w) (p := s) (g := fun x => S (fanAboveHumpBlocksDeepSeen φ w x) x) (β := β) (u := fanAboveHumpBlocksDeepLeast G φ w) (κ := 1 + η) (Q := Ok w)
          (fun x y hxy => ⟨hS1 _ x y hxy, hS2 _ x y hxy, fun hw => hS3 _ x y hxy w hw (seen w x)⟩) T (φ s) y A₀ ⟨rfl, hy, hT, fun v _ => Finset.mem_univ v⟩ a1 a2).2.1 v (by rw [m2]; exact b3)
        exact ⟨_, e, q1, by rw [k]; exact q2, ⟨v, c, m1⟩, m3⟩
      · exact ⟨a, e, k1.trans q1, k2.trans q2, k3⟩
  · obtain ⟨b1, b2, -⟩ := lift w
    obtain ⟨c1, -, c3⟩ := fanAboveHumpBlocksDeep_glue b1 e1
    refine ⟨c1.head, c1.last, c1.chain, fun v => ⟨fun _ => Finset.mem_univ v, fun _ => (c3 v).2 (Or.inl (b2 v ?_))⟩⟩
    rw [← way w]; exact ((P.tour _).mem _).2 (Finset.mem_univ _)
  · obtain ⟨b1, -, b3⟩ := lift w
    obtain ⟨-, c2, -⟩ := fanAboveHumpBlocksDeep_glue b1 e1
    rw [c2]
    have d1 := b3 hw
    rw [← way w] at d1
    have d2 := a3 w hw
    have d3 := e3 w hw
    rw [hβ] at d3
    obtain ⟨Q', f1, f2, f3⟩ := fanAboveHumpBlocksDeep_project (G' := G') h1 (nn w hw) Q s t (looks_way hQ)
    have tQ : ModesTour G' Finset.univ (φ s) (φ t) Q' := ⟨f1.head, f1.last, f1.chain, fun x => ⟨fun _ => Finset.mem_univ x, fun _ => by rw [← hβ x]; exact f2 _ ((hQ.mem _).2 (Finset.mem_univ _))⟩⟩
    have d4 := P.cost _ (ok w hw) Q' tQ
    have nn' : ∀ x y, BranchLink G' Finset.univ x y → 0 ≤ fanAboveHumpBlocksDeepLeast G φ w s(x, y) := fun x y hxy => by
      obtain ⟨u, v, k1, -, -, k4⟩ := fanAboveHumpBlocksDeep_least_eq (h2 x y hxy) w
      rw [k4]; exact nn w hw u v k1
    have low : ∀ x, τ x ≤ η * walkWeight (fanAboveHumpBlocksDeepLeast G φ w) Q' := fun x => by
      have := fanAboveHumpBlocksDeep_node (w := fun e => η * fanAboveHumpBlocksDeepLeast G φ w e) (fun u v huv => mul_nonneg hη (nn' u v huv)) (v := x) (Λ := τ x) (fun z hz => by
        obtain ⟨u, v, k1, k2, k3, k4⟩ := fanAboveHumpBlocksDeep_least_eq (h2 x z hz) w
        have := small w hw u v k1 (by rw [k2, k3]; exact hz)
        rw [k2, k3] at this
        rw [k4]; linarith [h0 z]) Q' tQ.chain ((tQ.mem _).2 (Finset.mem_univ _)) (by obtain ⟨z, hz⟩ := two x; exact ⟨z, (tQ.mem _).2 (Finset.mem_univ _), hz⟩)
      have e : ∀ l : List V', walkWeight (fun e => η * fanAboveHumpBlocksDeepLeast G φ w e) l = η * walkWeight (fanAboveHumpBlocksDeepLeast G φ w) l := fun l => by
        induction l with
        | nil => simp [walkWeight]
        | cons a l ih => cases l with
          | nil => simp [walkWeight]
          | cons b l => simp only [walkWeight] at ih ⊢; rw [ih]; ring
      rwa [e] at this
    have l1 := low (φ s)
    have l2 := low (φ t)
    have m1 := mul_le_mul_of_nonneg_left d4 (show 0 ≤ 1 + η by linarith)
    have m2 := mul_le_mul_of_nonneg_left f3 (show 0 ≤ (1 + η) * ρ + 2 * η by positivity)
    linarith

end Contract

/-! ### The round trip over all side links against each closed tour -/

/-- The potential: `0` behind a gap with an unused link, `-2` behind any other. -/
noncomputable def fanAboveHumpBlocksDeepPot (k k' : ℕ) : ℝ := if k = 0 ∨ k' = 0 then 0 else -2

/-- The first column and the first gap. -/
theorem fanAboveHumpBlocksDeep_first {m m' N : ℕ} {P r a b : ℝ} (hm : m ≤ 2) (hm' : m' ≤ 2) (par : (N + m) % 2 = 0) (par' : (N + m') % 2 = 0) (cross : ¬(m = 0 ∧ m' = 0)) (join : N = 0 → ¬(m = 0 ∨ m' = 0))
    (hP : 0 < P) (hr : P / 2 ≤ r ∧ r ≤ 15 / 4 * P) (ha : P ≤ a ∧ a ≤ 15 / 4 * P) (hb : P ≤ b ∧ b ≤ 15 / 4 * P) : r + (a + b - 39 / 20 * ((m : ℝ) * a + (m' : ℝ) * b + (N : ℝ) * r)) ≤ fanAboveHumpBlocksDeepPot m m' * P := by
  obtain ⟨r1, r2⟩ := hr; obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  have c0 := fanAboveHumpBlocksMid_count N (r := r) (by linarith)
  unfold fanAboveHumpBlocksDeepPot
  have k3 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  have k3' : m' = 0 ∨ m' = 1 ∨ m' = 2 := by omega
  rcases c0 with rfl | rfl | ⟨c, c'⟩ <;> rcases k3 with rfl | rfl | rfl <;> rcases k3' with rfl | rfl | rfl
  all_goals first
    | (exfalso; omega)
    | (exfalso; revert join; simp; done)
    | (norm_num; linarith)

/-- One more column and gap. -/
theorem fanAboveHumpBlocksDeep_step {k k' m m' N : ℕ} {D P r a b : ℝ} (hk : k ≤ 2) (hk' : k' ≤ 2) (hm : m ≤ 2) (hm' : m' ≤ 2) (same : (k + k') % 2 = 0) (par : (k + N + m) % 2 = 0) (par' : (k' + N + m') % 2 = 0) (cross : ¬(m = 0 ∧ m' = 0))
    (join : N = 0 → ¬((k = 0 ∨ k' = 0) ∧ (m = 0 ∨ m' = 0))) (hP : 0 < P) (hr : P ≤ r) (ha : 2 * P ≤ a ∧ a ≤ 15 / 4 * (2 * P)) (hb : 2 * P ≤ b ∧ b ≤ 15 / 4 * (2 * P)) (hD : D ≤ fanAboveHumpBlocksDeepPot k k' * P) :
    D + (a + b - 39 / 20 * ((m : ℝ) * a + (m' : ℝ) * b + (N : ℝ) * r)) ≤ fanAboveHumpBlocksDeepPot m m' * (2 * P) := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  have c0 := fanAboveHumpBlocksMid_count N (r := r) (by linarith)
  have hD0 : D ≤ 0 := hD.trans (by unfold fanAboveHumpBlocksDeepPot; split_ifs <;> linarith)
  have hD2 : ¬(k = 0 ∨ k' = 0) → D ≤ -2 * P := fun h => by unfold fanAboveHumpBlocksDeepPot at hD; rwa [ite_eq_right h] at hD
  clear hD
  unfold fanAboveHumpBlocksDeepPot
  have k3 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  have k3' : m' = 0 ∨ m' = 1 ∨ m' = 2 := by omega
  by_cases h : k = 0 ∨ k' = 0
  · clear hD2
    rcases c0 with rfl | rfl | ⟨c, c'⟩ <;> rcases k3 with rfl | rfl | rfl <;> rcases k3' with rfl | rfl | rfl
    all_goals first
      | (exfalso; omega)
      | (norm_num; linarith)
  · have := hD2 h
    clear hD2 hD0
    rcases c0 with rfl | rfl | ⟨c, c'⟩ <;> rcases k3 with rfl | rfl | rfl <;> rcases k3' with rfl | rfl | rfl
    all_goals first
      | (exfalso; omega)
      | (norm_num; linarith)

/-- **One half**: gaps that grow by the factor `2`. -/
theorem fanAboveHumpBlocksDeep_half {A B r g : ℕ → ℝ} {m m' ν : ℕ → ℕ} {K : ℕ} (hg : ∀ i, 0 < g i ∧ g (i + 1) = 2 * g i) (r0 : g 0 / 2 ≤ r 0 ∧ r 0 ≤ 15 / 4 * g 0) (hr : ∀ i, i + 1 ≤ K → g i ≤ r (i + 1))
    (hA : ∀ i ≤ K, g i ≤ A i ∧ A i ≤ 15 / 4 * g i) (hB : ∀ i ≤ K, g i ≤ B i ∧ B i ≤ 15 / 4 * g i) (hm : ∀ i, m i ≤ 2) (hm' : ∀ i, m' i ≤ 2) (same : ∀ i, (m i + m' i) % 2 = 0) (cross : ∀ i ≤ K, ¬(m i = 0 ∧ m' i = 0))
    (p0 : (ν 0 + m 0) % 2 = 0) (p0' : (ν 0 + m' 0) % 2 = 0) (p : ∀ i, i + 1 ≤ K → (m i + ν (i + 1) + m (i + 1)) % 2 = 0) (p' : ∀ i, i + 1 ≤ K → (m' i + ν (i + 1) + m' (i + 1)) % 2 = 0)
    (j0 : ν 0 = 0 → ¬(m 0 = 0 ∨ m' 0 = 0)) (join : ∀ i, i + 1 ≤ K → ν (i + 1) = 0 → ¬((m i = 0 ∨ m' i = 0) ∧ (m (i + 1) = 0 ∨ m' (i + 1) = 0))) :
    ∀ k ≤ K, r 0 + ∑ i ∈ Finset.range (k + 1), (A i + B i - 39 / 20 * ((m i : ℝ) * A i + (m' i : ℝ) * B i + (ν i : ℝ) * r i)) ≤ fanAboveHumpBlocksDeepPot (m k) (m' k) * g k
  | 0, _ => by
    simp only [Nat.zero_add, Finset.sum_range_one]
    exact fanAboveHumpBlocksDeep_first (hm 0) (hm' 0) p0 p0' (cross 0 (Nat.zero_le _)) j0 (hg 0).1 r0 (hA 0 (Nat.zero_le _)) (hB 0 (Nat.zero_le _))
  | k + 1, hk => by
    have ih := fanAboveHumpBlocksDeep_half hg r0 hr hA hB hm hm' same cross p0 p0' p p' j0 join k (by omega)
    have a := hA (k + 1) hk
    have b := hB (k + 1) hk
    rw [(hg k).2] at a b
    rw [Finset.sum_range_succ, ← add_assoc, (hg k).2]
    exact fanAboveHumpBlocksDeep_step (hm k) (hm' k) (hm _) (hm' _) (same k) (p k hk) (p' k hk) (cross _ hk) (join k hk) (hg k).1 (hr k hk) a b ih

theorem fanAboveHumpBlocksDeep_turn (f : ℕ → ℝ) {n M : ℕ} (h : M ≤ n) : ∑ j ∈ Finset.range n, f j = ∑ j ∈ Finset.range M, f j + ∑ i ∈ Finset.range (n - M), f (n - 1 - i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add, Nat.add_sub_cancel_left, ← Finset.sum_range_reflect (fun x => f (M + x)) d]
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  have := Finset.mem_range.1 hi
  congr 1; omega

/-- **A closed tour is connected**: each gap is used; a column without its rung has not both an unused link before and an unused link behind. -/
theorem fanAboveHumpBlocksDeep_cut {n : ℕ} {s t : Bool × ℕ} {m : Bool → ℕ → ℕ} {ν : ℕ → ℕ} (u : FanAboveHumpUse n s t m ν) :
    (∀ i < n, ¬(m false i = 0 ∧ m true i = 0)) ∧ ∀ i ≤ n, ν i = 0 → ∀ b d, (i = 0 ∨ m b (i - 1) = 0) → (i = n ∨ m d i = 0) → b ≠ d ∧ (i = 0 ∨ i = n) := by
  have one : ∀ i ≤ n, ν i = 0 → ∀ b, (i = 0 ∨ m b (i - 1) = 0) → m b i = 0 → False := fun i hi h b h1 h2 => by
    have cl : FanStatesClosed m ν fun a j => a = b ∧ j = i := by
      refine ⟨fun a j hj => ?_, fun j hj => ?_⟩
      · constructor
        · rintro ⟨rfl, rfl⟩; exact absurd h2 hj
        · rintro ⟨rfl, e⟩
          rcases h1 with h1 | h1
          · omega
          · rw [← e, Nat.add_sub_cancel] at h1; exact absurd h1 hj
      · have : j ≠ i := fun e => hj (e ▸ h)
        simp [this]
    have := (u.all _ cl b i (!b) i hi hi).1 ⟨rfl, rfl⟩
    revert this; cases b <;> simp
  refine ⟨fun i hi h => ?_, fun i hi h b d h1 h2 => ?_⟩
  · have cl : FanStatesClosed m ν fun _ j => j ≤ i := ⟨fun a j hj => by
      have : j ≠ i := fun e => hj (by rw [e]; cases a; exacts [h.1, h.2])
      constructor <;> intro <;> omega, fun _ _ => Iff.rfl⟩
    have := (u.all _ cl false i false (i + 1) hi.le hi).1 le_rfl
    omega
  · have out : ∀ a, m a n = 0 := fun a => by by_contra k; exact absurd (u.inside.1 a n k) (lt_irrefl _)
    by_cases e : b = d
    · subst e
      exact (one i hi h b h1 (h2.elim (fun e => e ▸ out b) id)).elim
    by_cases i0 : i = 0
    · exact ⟨e, Or.inl i0⟩
    by_cases i1 : i = n
    · exact ⟨e, Or.inr i1⟩
    exfalso
    have h1 := h1.resolve_left i0
    have h2 := h2.resolve_left i1
    have cl : FanStatesClosed m ν fun a j => j < i ∨ (j = i ∧ a = d) := by
      refine ⟨fun a j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_trichotomy (j + 1) i with k | k | k
        · exact iff_of_true (Or.inl (by omega)) (Or.inl k)
        · refine iff_of_true (Or.inl (by omega)) (Or.inr ⟨k, ?_⟩)
          by_contra k2
          have : a = b := by cases a <;> cases b <;> cases d <;> simp_all
          rw [this, show j = i - 1 by omega] at hj; exact hj h1
        · refine iff_of_false ?_ (by omega)
          rintro (k2 | ⟨rfl, rfl⟩)
          · omega
          · exact hj h2
      · have : j ≠ i := fun e => hj (e ▸ h)
        simp [this]
    have := (u.all _ cl d i b i hi hi).1 (Or.inr ⟨rfl, rfl⟩)
    rcases this with k | k
    · omega
    · exact e k.2

/-- **The round trip has at most `39/20` of the price of each closed tour**: rungs and side links between `u` and `15/4 u` times their size, `n ≥ 2`. -/
theorem fanAboveHumpBlocksDeep_total {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 < u) {R : ℕ → ℝ} {S : Bool → ℕ → ℝ} (hR : ∀ i ≤ n, u * 2 ^ min i (n - i) ≤ R i ∧ R i ≤ 15 / 4 * (u * 2 ^ min i (n - i)))
    (hS : ∀ a, ∀ j < n, u * 2 ^ min j (n - j) ≤ S a j ∧ S a j ≤ 15 / 4 * (u * 2 ^ min j (n - j))) {z : Bool × ℕ} {m : Bool → ℕ → ℕ} {ν : ℕ → ℕ} (U : FanAboveHumpUse n z z m ν) (m2 : ∀ a j, m a j ≤ 2) :
    R 0 + R n + ∑ j ∈ Finset.range n, (S false j + S true j) ≤ 39 / 20 * (∑ j ∈ Finset.range n, ((m false j : ℝ) * S false j + (m true j : ℝ) * S true j) + ∑ i ∈ Finset.range (n + 1), (ν i : ℝ) * R i) := by
  obtain ⟨cross, cut⟩ := fanAboveHumpBlocksDeep_cut U
  have out : ∀ a, m a n = 0 := fun a => by by_contra k; exact absurd (U.inside.1 a n k) (lt_irrefl _)
  have par : ∀ a i, (ν i + (if i = 0 then 0 else m a (i - 1)) + m a i) % 2 = 0 := fun a i => by
    have := U.even (a, i)
    rw [Nat.even_iff] at this
    unfold fanStatesDeg at this
    dsimp only at this
    split_ifs at this ⊢ <;> omega
  have join : ∀ i ≤ n, ν i = 0 → 0 < i → i < n → ¬((m false (i - 1) = 0 ∨ m true (i - 1) = 0) ∧ (m false i = 0 ∨ m true i = 0)) := fun i hi h i0 i1 ⟨h1, h2⟩ => by
    obtain ⟨b, hb⟩ : ∃ b, m b (i - 1) = 0 := h1.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨d, hd⟩ : ∃ d, m d i = 0 := h2.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    have := (cut i hi h b d (Or.inr hb) (Or.inr hd)).2
    omega
  have same : ∀ i, (m false i + m true i) % 2 = 0 := fun i => by
    induction i with
    | zero => have a := par false 0; have b := par true 0; simp only [ite_true] at a b; omega
    | succ i ih => have a := par false (i + 1); have b := par true (i + 1); simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at a b; omega
  obtain ⟨M, hM⟩ : ∃ M, M = (n + 1) / 2 := ⟨_, rfl⟩
  have pp : ∀ i : ℕ, (0 : ℝ) < 2 ^ i := fun i => by positivity
  have low : ∀ i, i < M → (2 : ℝ) ^ min i (n - i) = 2 ^ i := fun i hi => by congr 1; omega
  have high : ∀ i, i ≤ n - 1 - M → (2 : ℝ) ^ min (n - 1 - i) (n - (n - 1 - i)) = 2 ^ (i + 1) := fun i hi => by congr 1; omega
  have highR : ∀ i, i ≤ n - 1 - M → (2 : ℝ) ^ min (n - i) (n - (n - i)) = 2 ^ i := fun i hi => by congr 1; omega
  have pot : ∀ (k k' : ℕ) (P : ℝ), 0 < P → fanAboveHumpBlocksDeepPot k k' * P ≤ 0 := fun k k' P hP => by unfold fanAboveHumpBlocksDeepPot; split_ifs <;> linarith
  have L := (fanAboveHumpBlocksDeep_half (A := S false) (B := S true) (r := R) (g := fun i => u * 2 ^ i) (m := m false) (m' := m true) (ν := ν) (K := M - 1) (fun i => ⟨mul_pos hu (pp i), by rw [pow_succ]; ring⟩)
    (by have := hR 0 (Nat.zero_le n); rw [low 0 (by omega)] at this; constructor <;> linarith [this.1, this.2, mul_pos hu (pp 0)])
    (fun i hi => by have := (hR (i + 1) (by omega)).1; rw [low (i + 1) (by omega), pow_succ] at this; linarith [mul_pos hu (pp i)])
    (fun i hi => by have := hS false i (by omega); rwa [low i (by omega)] at this) (fun i hi => by have := hS true i (by omega); rwa [low i (by omega)] at this)
    (m2 false) (m2 true) same (fun i hi => cross i (by omega)) (by simpa using par false 0) (by simpa using par true 0)
    (fun i _ => by have := par false (i + 1); simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at this; omega) (fun i _ => by have := par true (i + 1); simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at this; omega)
    (fun h h' => by
      obtain ⟨d, hd⟩ : ∃ d, m d 0 = 0 := h'.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      exact (cut 0 (Nat.zero_le n) h d d (Or.inl rfl) (Or.inr hd)).1 rfl)
    (fun i hi h => by simpa only [Nat.add_sub_cancel] using join (i + 1) (by omega) h (by omega) (by omega)) (M - 1) le_rfl).trans (pot _ _ _ (mul_pos hu (pp _)))
  have T := (fanAboveHumpBlocksDeep_half (A := fun i => S false (n - 1 - i)) (B := fun i => S true (n - 1 - i)) (r := fun i => R (n - i)) (g := fun i => u * 2 ^ (i + 1)) (m := fun i => m false (n - 1 - i)) (m' := fun i => m true (n - 1 - i)) (ν := fun i => ν (n - i)) (K := n - 1 - M)
    (fun i => ⟨mul_pos hu (pp _), by rw [pow_succ _ (i + 1)]; ring⟩)
    (by have := hR (n - 0) (by omega); rw [highR 0 (by omega)] at this; constructor <;> linarith [this.1, this.2, mul_pos hu (pp 0)])
    (fun i hi => by have := (hR (n - (i + 1)) (by omega)).1; rwa [highR (i + 1) (by omega)] at this)
    (fun i hi => by have := hS false (n - 1 - i) (by omega); rwa [high i (by omega)] at this) (fun i hi => by have := hS true (n - 1 - i) (by omega); rwa [high i (by omega)] at this)
    (fun _ => m2 _ _) (fun _ => m2 _ _) (fun _ => same _) (fun i hi => cross _ (by omega))
    (by have := par false n; rw [ite_eq_right (by omega), out] at this; simpa using this) (by have := par true n; rw [ite_eq_right (by omega), out] at this; simpa using this)
    (fun i hi => by have := par false (n - (i + 1)); rw [ite_eq_right (by omega), show n - (i + 1) - 1 = n - 1 - (i + 1) by omega, show m false (n - (i + 1)) = m false (n - 1 - i) by congr 1; omega] at this; omega)
    (fun i hi => by have := par true (n - (i + 1)); rw [ite_eq_right (by omega), show n - (i + 1) - 1 = n - 1 - (i + 1) by omega, show m true (n - (i + 1)) = m true (n - 1 - i) by congr 1; omega] at this; omega)
    (fun h h' => by
      obtain ⟨d, hd⟩ : ∃ d, m d (n - 1 - 0) = 0 := h'.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      exact (cut n le_rfl h d d (Or.inr hd) (Or.inl rfl)).1 rfl)
    (fun i hi h ⟨k1, k2⟩ => join (n - (i + 1)) (by omega) h (by omega) (by omega) ⟨by rwa [show n - (i + 1) - 1 = n - 1 - (i + 1) by omega], by rwa [show n - (i + 1) = n - 1 - i by omega]⟩) (n - 1 - M) le_rfl).trans (pot _ _ _ (mul_pos hu (pp _)))
  rw [show M - 1 + 1 = M by omega] at L
  rw [show n - 1 - M + 1 = n - M by omega] at T
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Nat.sub_zero] at L T
  have e1 := fanAboveHumpBlocksDeep_turn (S false) (show M ≤ n by omega)
  have e2 := fanAboveHumpBlocksDeep_turn (S true) (show M ≤ n by omega)
  have e3 := fanAboveHumpBlocksDeep_turn (fun j => (m false j : ℝ) * S false j) (show M ≤ n by omega)
  have e4 := fanAboveHumpBlocksDeep_turn (fun j => (m true j : ℝ) * S true j) (show M ≤ n by omega)
  have e5 := fanAboveHumpBlocksDeep_turn (fun j => (ν j : ℝ) * R j) (show M + 1 ≤ n + 1 by omega)
  rw [Finset.sum_range_succ (fun j => (ν j : ℝ) * R j) M, show n + 1 - (M + 1) = n - M by omega] at e5
  simp only [Nat.add_sub_cancel] at e5
  have e6 : 0 ≤ (ν M : ℝ) * R M := mul_nonneg (Nat.cast_nonneg _) ((mul_pos hu (pp _)).le.trans (hR M (by omega)).1)
  simp only [Finset.sum_add_distrib]
  rw [e1, e2, e3, e4, e5]
  linarith

/-- The round trip. -/
theorem fanAboveHumpBlocksDeep_trip {V : Type} {G : SimpleGraph V} {B : Finset V} {n : ℕ} {c : Bool → ℕ → V} (H : RungsLadder G B n c) {s : Bool × ℕ} (hs : s.2 ≤ n) :
    ∃ l, ModesTour G B (c s.1 s.2) (c s.1 s.2) l ∧ ∀ w : Sym2 V → ℝ, walkWeight w l = rungsRung c w 0 + rungsRung c w n + ∑ j ∈ Finset.range n, (rungsSide c w false j + rungsSide c w true j) := by
  obtain ⟨a, x⟩ := s
  dsimp only at hs ⊢
  obtain ⟨l1, a1, a2, a3⟩ := fanAbove_up H a (Nat.zero_le x) hs
  obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H (!a) (Nat.zero_le n) le_rfl
  obtain ⟨l3, c1, c2, c3⟩ := fanAbove_up H a hs le_rfl
  obtain ⟨L1, d1, d2, d3⟩ := longRungs_glue (ladders_reverse a1) (rungs_pair (H.rung a (Nat.zero_le n)))
  obtain ⟨L2, e1, e2, e3⟩ := longRungs_glue d1 b1
  have k := H.rung (!a) (le_refl n)
  rw [Bool.not_not] at k
  obtain ⟨L3, f1, f2, f3⟩ := longRungs_glue e1 (rungs_pair k)
  obtain ⟨L, g1, g2, g3⟩ := longRungs_glue f1 (ladders_reverse c1)
  refine ⟨L, ⟨g1.head, g1.last, g1.chain, fun v => ⟨g1.sub v, fun hv => ?_⟩⟩, fun w => ?_⟩
  · obtain ⟨b, i, hi, rfl⟩ := (H.mem v).1 hv
    rw [g3, f3, e3, d3]
    by_cases h : b = a
    · subst h
      rcases Nat.le_total i x with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_reverse.2 (a3 i (Nat.zero_le _) h)))))
      · exact Or.inr (List.mem_reverse.2 (c3 i h hi))
    · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      exact Or.inl (Or.inl (Or.inr (b3 i (Nat.zero_le _) hi)))
  · have r0 := rungs_rung (c := c) w a 0
    have r1 := rungs_rung (c := c) w (!a) n
    rw [Bool.not_not] at r1
    rw [g2, f2, e2, d2, looks_reverse, looks_reverse, rungs_pair_weight, rungs_pair_weight, a2, b2, c2, r0, r1, Finset.sum_add_distrib]
    have := Finset.sum_Ico_consecutive (rungsSide c w a) (Nat.zero_le x) hs
    simp only [← Finset.range_eq_Ico] at this ⊢
    cases a
    · simp only [Bool.not_false]; linarith
    · simp only [Bool.not_true]; linarith

/-- **Closed tours (`s = t`)**: ratio `99/50` for `n ≥ 2`, `ϑ ≤ 15/4`, if the side links lack little. -/
theorem fanAboveHumpBlocksDeep_round {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j))
    (small : 164 * (fanAboveHumpBlocksMidLack n θ e false + fanAboveHumpBlocksMidLack n θ e true) ≤ 4 / 15 * θ * fanAboveHumpBlocksMidSize n) {s : Bool × ℕ} (hs : s.2 ≤ n) :
    FanAboveHumpBlocksPlan n θ (99 / 50) e (fun i => 2 ^ min i (n - i)) s s := by
  have pp : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  have u0 : 0 < 4 / 15 * θ := by linarith
  obtain ⟨I, c, H, -, -⟩ := fanAboveHumpBlocksMid_instance (n := n) pp (fun a j hj => (he a j hj).1) (s := (false, 0)) (t := (true, 0)) (Nat.zero_le n) (Nat.zero_le n) (by simp)
  obtain ⟨l, l1, l2⟩ := fanAboveHumpBlocksDeep_trip H hs
  refine ⟨I.n, I.G, c, fun _ => l, H, fun _ _ => Or.inl rfl, fun _ => l1, fun w hw Q hQ => ?_⟩
  have nn := fanAboveHumpBlocks_near_nonneg H (fun i _ => (pp i).le) (fun a j hj => (he a j hj).1.le) hw
  obtain ⟨m, ν, U, -, m2, hT⟩ := fanAboveHump_use H hs hs hQ
  have cost := hT w nn
  obtain ⟨S, hS⟩ : ∃ S : Bool → ℕ → ℝ, ∀ a j, S a j = max (rungsSide c w a j) (4 / 15 * θ * 2 ^ min j (n - j)) := ⟨_, fun _ _ => rfl⟩
  have key := fanAboveHumpBlocksDeep_total hn u0 (R := rungsRung c w) (S := S) (fun i hi => ⟨(mul_le_of_le_one_left (pp i).le (by linarith)).trans (hw.1 i hi).1, (hw.1 i hi).2.trans (le_of_eq (by ring))⟩) (fun a j hj => by
    rw [hS]
    have k := mul_le_mul_of_nonneg_left (he a j hj).2 (show 0 ≤ θ by linarith)
    have := mul_pos u0 (pp j)
    exact ⟨le_max_right _ _, max_le (by linarith [(hw.2 a j hj).2]) (by linarith)⟩) U m2
  have up : ∀ a, ∀ j < n, (m a j : ℝ) * S a j ≤ (m a j : ℝ) * rungsSide c w a j + 2 * max 0 (4 / 15 * θ * 2 ^ min j (n - j) - e a j) := fun a j hj => by
    have k0 : S a j ≤ rungsSide c w a j + max 0 (4 / 15 * θ * 2 ^ min j (n - j) - e a j) := by
      rw [hS]
      exact max_le (by linarith [le_max_left 0 (4 / 15 * θ * 2 ^ min j (n - j) - e a j)]) (by linarith [le_max_right 0 (4 / 15 * θ * 2 ^ min j (n - j) - e a j), (hw.2 a j hj).1])
    have k1 := mul_le_mul_of_nonneg_left k0 (Nat.cast_nonneg (α := ℝ) (m a j))
    have k2 := mul_le_mul_of_nonneg_right (show (m a j : ℝ) ≤ 2 by exact_mod_cast m2 a j) (le_max_left 0 (4 / 15 * θ * 2 ^ min j (n - j) - e a j))
    linarith
  have s1 : ∑ j ∈ Finset.range n, ((m false j : ℝ) * S false j + (m true j : ℝ) * S true j) ≤ ∑ j ∈ Finset.range n, ((m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j) + 2 * (fanAboveHumpBlocksMidLack n θ e false + fanAboveHumpBlocksMidLack n θ e true) := by
    unfold fanAboveHumpBlocksMidLack
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj => by linarith [up false j (Finset.mem_range.1 hj), up true j (Finset.mem_range.1 hj)]
  have s2 : ∑ j ∈ Finset.range n, (rungsSide c w false j + rungsSide c w true j) ≤ ∑ j ∈ Finset.range n, (S false j + S true j) := Finset.sum_le_sum fun j _ => by rw [hS, hS]; exact add_le_add (le_max_left _ _) (le_max_left _ _)
  have s3 : 2 * (4 / 15 * θ * fanAboveHumpBlocksMidSize n) ≤ ∑ j ∈ Finset.range n, (S false j + S true j) := by
    unfold fanAboveHumpBlocksMidSize
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [hS, hS]; linarith [le_max_right (rungsSide c w false j) (4 / 15 * θ * 2 ^ min j (n - j)), le_max_right (rungsSide c w true j) (4 / 15 * θ * 2 ^ min j (n - j))]
  have r0 := (pp 0).le.trans (hw.1 0 (Nat.zero_le n)).1
  have r1 := (pp n).le.trans (hw.1 n le_rfl).1
  have q0 := fanAboveHumpBlocks_nonneg nn (looks_way hQ)
  unfold fanStatesCost at cost
  rw [l2]
  linarith

/-! ### Joining columns of a ladder -/

/-- Column `i` of the ladder with `N` gaps stands for the columns `lo i, …, hi i` of the ladder with `n` gaps. -/
structure FanAboveHumpBlocksDeepRuns (n N : ℕ) (lo hi col : ℕ → ℕ) : Prop where
  inside : ∀ i ≤ N, lo i ≤ hi i ∧ hi i ≤ n ∧ ∀ j, lo i ≤ j → j ≤ hi i → col j = i
  of : ∀ j ≤ n, col j ≤ N ∧ lo (col j) ≤ j ∧ j ≤ hi (col j)
  next : ∀ i < N, lo (i + 1) = hi i + 1
  last : hi N = n

theorem FanAboveHumpBlocksDeepRuns.succ {n N : ℕ} {lo hi col : ℕ → ℕ} (R : FanAboveHumpBlocksDeepRuns n N lo hi col) {j : ℕ} (hj : j < n) : col (j + 1) = col j ∨ (j = hi (col j) ∧ col j < N ∧ col (j + 1) = col j + 1) := by
  obtain ⟨a1, a2, a3⟩ := R.of j hj.le
  rcases Nat.lt_or_ge j (hi (col j)) with h | h
  · exact Or.inl ((R.inside _ a1).2.2 _ (by omega) h)
  · have e : j = hi (col j) := by omega
    have lt : col j < N := by
      rcases Nat.lt_or_ge (col j) N with k | k
      · exact k
      · have k1 : col j = N := by omega
        rw [k1, R.last] at e; omega
    have k := R.next _ lt
    have k2 := R.inside (col j + 1) lt
    exact Or.inr ⟨e, lt, k2.2.2 _ (by omega) (by omega)⟩

/-- The side links of one side inside a joined column. -/
noncomputable def fanAboveHumpBlocksDeepIn (lo hi : ℕ → ℕ) (e : Bool → ℕ → ℝ) (a : Bool) (i : ℕ) : ℝ := ∑ j ∈ Finset.Ico (lo i) (hi i), e a j

/-- **Joining columns whose side links are very short**: any ladder, any positive lower ends.  The joined column has the cheapest of its rungs.  A plan with ratio `ρ` for the shorter ladder gives a plan with ratio `(1 + η) ρ + 2 η`, if `3 θ` times the side links inside the joined columns is at most `η` times each link that is left there. -/
theorem fanAboveHumpBlocksDeep_runs {n N : ℕ} {lo hi col : ℕ → ℕ} (R : FanAboveHumpBlocksDeepRuns n N lo hi col) {θ η ρ : ℝ} (h1 : 1 ≤ θ) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) {e e' : Bool → ℕ → ℝ} {f f' : ℕ → ℝ} (hf : ∀ i, 0 < f i) (he : ∀ a, ∀ j < n, 0 < e a j)
    (side : ∀ a, ∀ j < N, e' a j = e a (hi j)) (rung : ∀ i ≤ N, (∀ j, lo i ≤ j → j ≤ hi i → f' i ≤ f j) ∧ ∃ j, lo i ≤ j ∧ j ≤ hi i ∧ f j = f' i)
    (small : ∀ i ≤ N, 3 * θ * (fanAboveHumpBlocksDeepIn lo hi e false i + fanAboveHumpBlocksDeepIn lo hi e true i) ≤ η * f' i) (small' : ∀ a, ∀ j < N, 3 * θ * (fanAboveHumpBlocksDeepIn lo hi e a j + fanAboveHumpBlocksDeepIn lo hi e a (j + 1)) ≤ η * e' a j)
    {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t) (P : FanAboveHumpBlocksPlan N θ ρ e' f' (s.1, col s.2) (t.1, col t.2)) : FanAboveHumpBlocksPlan n θ ((1 + η) * ρ + 2 * η) e f s t := by
  obtain ⟨M, G', c', W', H', P⟩ := P
  obtain ⟨I, c, H, -, -⟩ := fanAboveHumpBlocksMid_instance (n := n) hf he hs ht hst
  have θ0 : 0 ≤ θ := by linarith
  -- the coordinates
  have coord : ∀ v : Fin I.n, ∃ z : Bool × ℕ, z.2 ≤ n ∧ c z.1 z.2 = v := fun v => by obtain ⟨a, j, hj, h⟩ := (H.mem v).1 (Finset.mem_univ v); exact ⟨(a, j), hj, h⟩
  have coord' : ∀ v : Fin M, ∃ z : Bool × ℕ, z.2 ≤ N ∧ c' z.1 z.2 = v := fun v => by obtain ⟨a, j, hj, h⟩ := (H'.mem v).1 (Finset.mem_univ v); exact ⟨(a, j), hj, h⟩
  choose κ k1 k2 using coord
  choose κ' k1' k2' using coord'
  have κe : ∀ a, ∀ j ≤ n, κ (c a j) = (a, j) := fun a j hj => by
    have := H.inj _ _ _ _ (k1 (c a j)) hj (k2 (c a j)); exact Prod.ext this.1 this.2
  have κe' : ∀ a, ∀ j ≤ N, κ' (c' a j) = (a, j) := fun a j hj => by
    have := H'.inj _ _ _ _ (k1' (c' a j)) hj (k2' (c' a j)); exact Prod.ext this.1 this.2
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin I.n → Fin M, ∀ a, ∀ j ≤ n, φ (c a j) = c' a (col j) := ⟨fun v => c' (κ v).1 (col (κ v).2), fun a j hj => by simp only [κe a j hj]⟩
  have at_run : ∀ i ≤ N, ∀ j, lo i ≤ j → j ≤ hi i → j ≤ n ∧ col j = i := fun i hi j j1 j2 => ⟨j2.trans (R.inside i hi).2.1, (R.inside i hi).2.2 j j1 j2⟩
  have hiN : ∀ i < N, hi i < n := fun i hi' => by have := R.next i hi'; have := R.inside (i + 1) hi'; omega
  have in0 : ∀ a, ∀ i ≤ N, 0 ≤ fanAboveHumpBlocksDeepIn lo hi e a i := fun a i hi' => Finset.sum_nonneg fun j hj => (he a j (by rw [Finset.mem_Ico] at hj; have := (R.inside i hi').2.1; omega)).le
  have near0 : ∀ w, FanAboveHumpBlocksNear n θ e f c w → ∀ u v, BranchLink I.G Finset.univ u v → 0 ≤ w s(u, v) := fun w hw => fanAboveHumpBlocks_near_nonneg H (fun i _ => (hf i).le) (fun a j hj => (he a j hj).le) hw
  have no : ∀ x, ¬BranchLink G' Finset.univ x x := fun x h => G'.loopless.irrefl x h.1
  have lifts : ∀ x y, BranchLink G' Finset.univ x y → ∃ u v, BranchLink I.G Finset.univ u v ∧ φ u = x ∧ φ v = y := fun x y hxy => by
    rcases (H'.link x y).1 hxy with ⟨a, i, hi', rfl, rfl⟩ | ⟨a, i, hi', h⟩
    · obtain ⟨b1, b2⟩ := at_run i hi' (lo i) le_rfl (R.inside i hi').1
      exact ⟨_, _, H.rung a b1, by rw [hφ a _ b1, b2], by rw [hφ _ _ b1, b2]⟩
    · obtain ⟨b1, b2⟩ := at_run i hi'.le (hi i) (R.inside i hi'.le).1 le_rfl
      have b3 := R.next i hi'
      obtain ⟨b4, b5⟩ := at_run (i + 1) hi' (hi i + 1) (by omega) (by have := (R.inside (i + 1) hi').1; omega)
      have l := H.side a (hiN i hi')
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, l, by rw [hφ a _ b1, b2], by rw [hφ a _ b4, b5]⟩
      · exact ⟨_, _, l.symm, by rw [hφ a _ b4, b5], by rw [hφ a _ b1, b2]⟩
  have ok : ∀ w, FanAboveHumpBlocksNear n θ e f c w → FanAboveHumpBlocksNear N θ e' f' c' (fanAboveHumpBlocksDeepLeast I.G φ w) := by
    refine fun w hw => ⟨fun i hi' => ⟨?_, ?_⟩, fun a j hj => ⟨?_, ?_⟩⟩
    · obtain ⟨u, v, b1, b2, b3, b4⟩ := fanAboveHumpBlocksDeep_least_eq (lifts _ _ (H'.rung false hi')) w
      unfold rungsRung
      rw [show c' true i = c' (!false) i from rfl, b4]
      rcases (H.link u v).1 b1 with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, h⟩
      · rw [hφ a j hj] at b2
        obtain ⟨o1, o2, o3⟩ := R.of j hj
        obtain ⟨-, rfl⟩ := H'.inj _ _ _ _ o1 hi' b2
        rw [rungs_rung (c := c) w a j]
        exact ((rung _ hi').1 j o2 o3).trans (hw.1 j hj).1
      · exfalso
        have c1 := (R.of j hj.le).1
        have c2 := (R.of (j + 1) hj).1
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hφ _ _ (by omega)] at b2 b3
        · have g1 := (H'.inj _ _ _ _ c1 hi' b2).1
          have g2 := (H'.inj _ _ _ _ c2 hi' b3).1
          rw [g1] at g2; simp at g2
        · have g1 := (H'.inj _ _ _ _ c2 hi' b2).1
          have g2 := (H'.inj _ _ _ _ c1 hi' b3).1
          rw [g1] at g2; simp at g2
    · obtain ⟨j, j1, j2, j3⟩ := (rung i hi').2
      obtain ⟨b1, b2⟩ := at_run i hi' j j1 j2
      have := fanAboveHumpBlocksDeep_least_le (φ := φ) (w := w) (H.rung false b1)
      rw [hφ _ _ b1, hφ _ _ b1, b2] at this
      rw [← j3]
      exact this.trans (hw.1 j b1).2
    · obtain ⟨u, v, b1, b2, b3, b4⟩ := fanAboveHumpBlocksDeep_least_eq (lifts _ _ (H'.side a hj)) w
      unfold rungsSide
      rw [b4, side a j hj]
      rcases (H.link u v).1 b1 with ⟨b, i, hi', rfl, rfl⟩ | ⟨b, i, hi', h⟩
      · exfalso
        have c1 := (R.of i hi').1
        rw [hφ _ _ hi'] at b2 b3
        have g1 := (H'.inj _ _ _ _ c1 hj.le b2).2
        have g2 := (H'.inj _ _ _ _ c1 hj b3).2
        omega
      · have c1 := (R.of i hi'.le).1
        have c2 := (R.of (i + 1) hi').1
        have c3 := R.succ hi'
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hφ _ _ hi'.le] at b2
          rw [hφ _ _ hi'] at b3
          obtain ⟨rfl, g1⟩ := H'.inj _ _ _ _ c1 hj.le b2
          have g2 := (H'.inj _ _ _ _ c2 hj b3).2
          obtain ⟨g3, -, -⟩ := c3.resolve_left (by omega)
          rw [← g1, ← g3]
          exact (hw.2 b i hi').1
        · exfalso
          rw [hφ _ _ hi'] at b2
          rw [hφ _ _ hi'.le] at b3
          have g1 := (H'.inj _ _ _ _ c2 hj.le b2).2
          have g2 := (H'.inj _ _ _ _ c1 hj b3).2
          omega
    · have o := hiN j hj
      obtain ⟨b1, b2⟩ := at_run j hj.le (hi j) (R.inside j hj.le).1 le_rfl
      obtain ⟨b4, b5⟩ := at_run (j + 1) hj (hi j + 1) (by have := R.next j hj; omega) (by have := (R.inside (j + 1) hj).1; have := R.next j hj; omega)
      have := fanAboveHumpBlocksDeep_least_le (φ := φ) (w := w) (H.side a o)
      rw [hφ _ _ b1, hφ _ _ b4, b2, b5] at this
      rw [side a j hj]
      exact this.trans (hw.2 a _ o).2
  obtain ⟨W, hW⟩ := fanAboveHumpBlocksDeep_contract (G := I.G) (G' := G') (φ := φ) (Ok := FanAboveHumpBlocksNear n θ e f c) (Ok' := FanAboveHumpBlocksNear N θ e' f' c') (τ := fun x => 3 * θ * fanAboveHumpBlocksDeepIn lo hi e (κ' x).1 (κ' x).2) (η := η) (ρ := ρ) (s := c s.1 s.2) (t := c t.1 t.2) (W' := W') hη hρ
    (fun x => mul_nonneg (by linarith) (in0 _ _ (k1' x)))
    (fun x => ⟨c' (!(κ' x).1) 0, fun h => by
      have := κe' (!(κ' x).1) 0 (Nat.zero_le N)
      rw [h] at this
      have := congrArg Prod.fst this
      revert this; cases (κ' x).1 <;> simp⟩)
    (fun u v huv => by
      rcases (H.link u v).1 huv with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, h⟩
      · right; rw [hφ a j hj, hφ _ j hj]; exact H'.rung a (R.of j hj).1
      · rcases R.succ hj with k | ⟨-, k3, k⟩
        · left; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hφ a j hj.le, hφ a (j + 1) hj, k]
        · right
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hφ a j hj.le, hφ a (j + 1) hj, k]
          exacts [H'.side a k3, (H'.side a k3).symm])
    lifts
    (fun x => ⟨c (κ' x).1 (lo (κ' x).2), by
      obtain ⟨b1, b2⟩ := at_run _ (k1' x) (lo (κ' x).2) le_rfl (R.inside _ (k1' x)).1
      rw [hφ _ _ b1, b2, k2']⟩)
    near0
    (fun u v huv => by
      obtain ⟨⟨a, j⟩, hj, rfl⟩ : ∃ z : Bool × ℕ, z.2 ≤ n ∧ c z.1 z.2 = u := ⟨_, k1 u, k2 u⟩
      obtain ⟨⟨b, j'⟩, hj', rfl⟩ : ∃ z : Bool × ℕ, z.2 ≤ n ∧ c z.1 z.2 = v := ⟨_, k1 v, k2 v⟩
      dsimp only at hj hj' huv ⊢
      rw [hφ a j hj, hφ b j' hj'] at huv
      obtain ⟨i1, i2, i3⟩ := R.of j hj
      obtain ⟨i1', i2', i3'⟩ := R.of j' hj'
      obtain ⟨rfl, ec⟩ := H'.inj _ _ _ _ i1 i1' huv
      rw [← ec] at i2' i3'
      have hin := (R.inside _ i1).2.1
      obtain ⟨l1, a1, a2, a3⟩ := fanAbove_up H a i2 hj
      obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H a (i2.trans i3) hin
      obtain ⟨l3, c1, c2, c3⟩ := fanAbove_up H a i3' hin
      obtain ⟨L1, d1, d2, d3⟩ := longRungs_glue (ladders_reverse a1) b1
      obtain ⟨L, e1, e2, e3⟩ := longRungs_glue d1 (ladders_reverse c1)
      refine ⟨L, e1, fun z hz => ?_, fun w hw => ?_⟩
      · obtain ⟨⟨d, i⟩, hi', rfl⟩ : ∃ z' : Bool × ℕ, z'.2 ≤ n ∧ c z'.1 z'.2 = z := ⟨_, k1 z, k2 z⟩
        dsimp only at hi' hz ⊢
        rw [hφ d i hi', hφ a j hj] at hz
        obtain ⟨o1, o2, o3⟩ := R.of i hi'
        obtain ⟨rfl, eq⟩ := H'.inj _ _ _ _ o1 i1 hz
        rw [eq] at o2 o3
        rw [e3, d3]; exact Or.inl (Or.inr (b3 i o2 o3))
      · rw [hφ a j hj, κe' a _ i1]
        have part : ∀ x y, lo (col j) ≤ x → y ≤ hi (col j) → ∑ m ∈ Finset.Ico x y, rungsSide c w a m ≤ θ * fanAboveHumpBlocksDeepIn lo hi e a (col j) := fun x y hx hy => by
          unfold fanAboveHumpBlocksDeepIn
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hx hy) fun m hm _ => ?_).trans (Finset.sum_le_sum fun m hm => ?_) <;> rw [Finset.mem_Ico] at hm
          · exact (he a m (by omega)).le.trans (hw.2 a m (by omega)).1
          · exact (hw.2 a m (by omega)).2
        rw [e2, d2, looks_reverse, looks_reverse, a2, b2, c2]
        linarith [part _ _ le_rfl i3, part _ _ le_rfl le_rfl, part _ _ i2' le_rfl])
    (fun w hw u v huv hφ' => by
      rcases (H.link u v).1 huv with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, h⟩
      · obtain ⟨i1, i2, i3⟩ := R.of j hj
        rw [hφ a j hj, hφ _ j hj, κe' a _ i1, κe' _ _ i1, rungs_rung (c := c) w a j]
        have a1 := small _ i1
        have a2 := mul_le_mul_of_nonneg_left (((rung _ i1).1 j i2 i3).trans (hw.1 j hj).1) hη
        dsimp only
        cases a <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
      · have key : col (j + 1) ≠ col j → 3 * θ * fanAboveHumpBlocksDeepIn lo hi e a (col j) + 3 * θ * fanAboveHumpBlocksDeepIn lo hi e a (col (j + 1)) ≤ η * rungsSide c w a j := fun k => by
          obtain ⟨g1, g2, g3⟩ := (R.succ hj).resolve_left k
          have a1 := small' a _ g2
          rw [side a _ g2, ← g1] at a1
          rw [g3]
          have a2 := mul_le_mul_of_nonneg_left (hw.2 a j hj).1 hη
          linarith
        have c1 := (R.of j hj.le).1
        have c2 := (R.of (j + 1) hj).1
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hφ a j hj.le, hφ a (j + 1) hj] at hφ' ⊢
          rw [κe' a _ c1, κe' a _ c2]
          exact key fun k => no _ (by rw [k] at hφ'; exact hφ')
        · rw [hφ a j hj.le, hφ a (j + 1) hj] at hφ' ⊢
          rw [κe' a _ c1, κe' a _ c2, Sym2.eq_swap, add_comm]
          exact key fun k => no _ (by rw [k] at hφ'; exact hφ'))
    ok (by rw [hφ _ _ hs, hφ _ _ ht]; exact P)
  exact ⟨I.n, I.G, c, W, H, hW⟩

/-! ### Very short middle gaps: the ladder with fewer gaps -/

/-- First, last column of the run that column `i` stands for, if the columns `p, …, p + k` are joined; and the column that `j` belongs to. -/
def fanAboveHumpBlocksDeepLo (p k i : ℕ) : ℕ := if i ≤ p then i else i + k
/-- The last column of the run. -/
def fanAboveHumpBlocksDeepHi (p k i : ℕ) : ℕ := if i < p then i else i + k
/-- The joined column to which column `j` belongs. -/
def fanAboveHumpBlocksDeepCol (p k j : ℕ) : ℕ := if j ≤ p then j else if j ≤ p + k then p else j - k

/-- The side links of the side `a` in the gaps `p, …, p + k - 1`. -/
noncomputable def fanAboveHumpBlocksDeepGap (e : Bool → ℕ → ℝ) (p k : ℕ) (a : Bool) : ℝ := ∑ j ∈ Finset.Ico p (p + k), e a j

/-- The side links that are left when these gaps are taken out. -/
def fanAboveHumpBlocksDeepRest (e : Bool → ℕ → ℝ) (p k : ℕ) (a : Bool) (j : ℕ) : ℝ := e a (fanAboveHumpBlocksDeepHi p k j)

theorem fanAboveHumpBlocksDeep_middle_runs {n N p k : ℕ} (hN : N + k = n) (hp : p ≤ N) : FanAboveHumpBlocksDeepRuns n N (fanAboveHumpBlocksDeepLo p k) (fanAboveHumpBlocksDeepHi p k) (fanAboveHumpBlocksDeepCol p k) := by
  unfold fanAboveHumpBlocksDeepLo fanAboveHumpBlocksDeepHi fanAboveHumpBlocksDeepCol
  refine ⟨fun i hi => ⟨by split_ifs <;> omega, by split_ifs <;> omega, fun j h1 h2 => ?_⟩, fun j hj => ⟨by split_ifs <;> omega, ?_, ?_⟩, fun i hi => ?_, ?_⟩
  · split_ifs at h1 h2 ⊢ <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- **Very short gaps in the middle**: without the gaps `p, …, p + k - 1` the ladder with sizes `2 ^ min(j, n - j)` is the ladder with `N = n - k` gaps and sizes `2 ^ min(j, N - j)`, if `N ≤ 2 p ≤ N + 2`. -/
theorem fanAboveHumpBlocksDeep_middle {n N p k : ℕ} (hN : N + k = n) (hp : p ≤ N) (p1 : N ≤ 2 * p) (p2 : 2 * p ≤ N + 2) {θ η ρ : ℝ} (h1 : 1 ≤ θ) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j)
    (small : 3 * θ * (fanAboveHumpBlocksDeepGap e p k false + fanAboveHumpBlocksDeepGap e p k true) ≤ η * 2 ^ min p (N - p)) (left : ∀ a, 0 < p → 3 * θ * fanAboveHumpBlocksDeepGap e p k a ≤ η * e a (p - 1)) (right : ∀ a, p < N → 3 * θ * fanAboveHumpBlocksDeepGap e p k a ≤ η * e a (p + k))
    {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t) (P : FanAboveHumpBlocksPlan N θ ρ (fanAboveHumpBlocksDeepRest e p k) (fun i => 2 ^ min i (N - i)) (s.1, fanAboveHumpBlocksDeepCol p k s.2) (t.1, fanAboveHumpBlocksDeepCol p k t.2)) :
    FanAboveHumpBlocksPlan n θ ((1 + η) * ρ + 2 * η) e (fun i => 2 ^ min i (n - i)) s t := by
  have pw : ∀ x y : ℕ, x ≤ y → (2 : ℝ) ^ x ≤ 2 ^ y := fun x y h => pow_le_pow_right₀ (by norm_num) h
  have at_p : ∀ a, fanAboveHumpBlocksDeepIn (fanAboveHumpBlocksDeepLo p k) (fanAboveHumpBlocksDeepHi p k) e a p = fanAboveHumpBlocksDeepGap e p k a := fun a => by
    simp [fanAboveHumpBlocksDeepIn, fanAboveHumpBlocksDeepGap, fanAboveHumpBlocksDeepLo, fanAboveHumpBlocksDeepHi]
  have off : ∀ a i, i ≠ p → fanAboveHumpBlocksDeepIn (fanAboveHumpBlocksDeepLo p k) (fanAboveHumpBlocksDeepHi p k) e a i = 0 := fun a i hi => by
    have : fanAboveHumpBlocksDeepLo p k i = fanAboveHumpBlocksDeepHi p k i := by unfold fanAboveHumpBlocksDeepLo fanAboveHumpBlocksDeepHi; split_ifs <;> omega
    unfold fanAboveHumpBlocksDeepIn
    rw [this, Finset.Ico_self, Finset.sum_empty]
  refine fanAboveHumpBlocksDeep_runs (fanAboveHumpBlocksDeep_middle_runs hN hp) h1 hη hρ (fun i => by positivity) he (fun a j _ => rfl) (fun i hi => ⟨fun j j1 j2 => ?_, ?_⟩) (fun i hi => ?_) (fun a j hj => ?_) hs ht hst P
  · unfold fanAboveHumpBlocksDeepLo at j1
    unfold fanAboveHumpBlocksDeepHi at j2
    refine pw _ _ ?_
    split_ifs at j1 j2 <;> omega
  · unfold fanAboveHumpBlocksDeepLo fanAboveHumpBlocksDeepHi
    rcases Nat.lt_trichotomy i p with h | rfl | h
    · exact ⟨i, by rw [ite_eq_left h.le], by rw [ite_eq_left h], congrArg _ (by omega)⟩
    · rcases Nat.le_total i (N - i) with h | h
      · exact ⟨i, by split_ifs <;> omega, by split_ifs <;> omega, congrArg _ (by omega)⟩
      · exact ⟨i + k, by split_ifs <;> omega, by split_ifs <;> omega, congrArg _ (by omega)⟩
    · refine ⟨i + k, by split_ifs <;> omega, by split_ifs <;> omega, congrArg _ (by omega)⟩
  · by_cases h : i = p
    · subst h; rw [at_p, at_p]; exact small
    · rw [off _ _ h, off _ _ h, add_zero, mul_zero]; positivity
  · have e0 : 0 ≤ η * fanAboveHumpBlocksDeepRest e p k a j := mul_nonneg hη (he a _ (by unfold fanAboveHumpBlocksDeepHi; split_ifs <;> omega)).le
    by_cases h : j = p
    · subst h
      rw [at_p, off _ _ (by omega), add_zero]
      have := right a hj
      unfold fanAboveHumpBlocksDeepHi
      rwa [ite_eq_right (lt_irrefl _)]
    by_cases h' : j + 1 = p
    · subst h'
      rw [at_p, off _ _ (by omega), zero_add]
      have := left a (by omega)
      unfold fanAboveHumpBlocksDeepHi
      rwa [ite_eq_left (by omega)]
    · rw [off _ _ h, off _ _ h', add_zero, mul_zero]; exact e0

/-- A plan with ratio `ρ` has every larger ratio. -/
theorem fanAboveHumpBlocksDeep_mono {n : ℕ} {θ ρ ρ' : ℝ} (h : ρ ≤ ρ') {e : Bool → ℕ → ℝ} {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) (he : ∀ a, ∀ j < n, 0 < e a j) {s t : Bool × ℕ} (P : FanAboveHumpBlocksPlan n θ ρ e f s t) : FanAboveHumpBlocksPlan n θ ρ' e f s t := by
  obtain ⟨M, G, c, W, H, hW⟩ := P
  refine ⟨M, G, c, W, H, hW.online, hW.tour, fun w hw Q hQ => (hW.cost w hw Q hQ).trans (mul_le_mul_of_nonneg_right h ?_)⟩
  exact fanAboveHumpBlocks_nonneg (fanAboveHumpBlocks_near_nonneg H (fun i _ => (hf i).le) (fun a j hj => (he a j hj).le) hw) (looks_way hQ)

/-- Outside `FanAboveHumpBlocksMidLeft` there is a plan with ratio `1999/1000`. -/
theorem fanAboveHumpBlocksDeep_known {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j)) {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t) (left : ¬FanAboveHumpBlocksMidLeft n θ e s t) :
    FanAboveHumpBlocksPlan n θ (1999 / 1000) e (fun i => 2 ^ min i (n - i)) s t := by
  obtain ⟨I, c, H, -, h0, e1, e2, g1, g2, ρ, r1, W, -⟩ := fanAboveHumpBlocksMid_settled hn h1 h2 he s.1 t.1 hs ht hst left
  exact fanAboveHumpBlocksDeep_mono r1 (fun i => by positivity) (fun a j hj => (he a j hj).1) (fanAboveHumpBlocks_of_global H h0 e1 e2 g1 g2 W)

/-- The side links that are left are at most their sizes in the shorter ladder. -/
theorem fanAboveHumpBlocksDeep_rest {n N p k : ℕ} (hN : N + k = n) (p1 : N ≤ 2 * p) (p2 : 2 * p ≤ N + 2) {j : ℕ} (hj : j < N) :
    fanAboveHumpBlocksDeepHi p k j < n ∧ min (fanAboveHumpBlocksDeepHi p k j) (n - fanAboveHumpBlocksDeepHi p k j) = min j (N - j) := by
  unfold fanAboveHumpBlocksDeepHi
  split_ifs <;> omega

theorem fanAboveHumpBlocksDeep_col {n N p k : ℕ} (hN : N + k = n) (hp : p ≤ N) {j : ℕ} (hj : j ≤ n) : fanAboveHumpBlocksDeepCol p k j ≤ N := by
  unfold fanAboveHumpBlocksDeepCol; split_ifs <;> omega

/-- **Both side links of one middle gap very short** (item (2) for very short links), all other side links at least `4 θ / 15` of their size: every `n ≥ 4`, all pairs `s ≠ t`, ratio `1999/1000`.  The middle gap is `n / 2` for even `n`, and either of the two gaps of largest size for odd `n`. -/
theorem fanAboveHumpBlocksDeep_pair {n p : ℕ} (hn : 4 ≤ n) (p1 : n ≤ 2 * p + 1) (p2 : 2 * p ≤ n + 1) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j))
    (short : ∀ a, 21000 * e a p ≤ 2 ^ min p (n - p)) (long : ∀ a, ∀ j < n, j ≠ p → 4 / 15 * θ * 2 ^ min j (n - j) ≤ e a j) {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t) : FanAboveHumpBlocksPlan n θ (1999 / 1000) e (fun i => 2 ^ min i (n - i)) s t := by
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = n := ⟨n - 1, by omega⟩
  have pp : ∀ i : ℕ, (0 : ℝ) < 2 ^ i := fun i => by positivity
  have pos : ∀ a, ∀ j < n, 0 < e a j := fun a j hj => (he a j hj).1
  have gap : ∀ a, fanAboveHumpBlocksDeepGap e p 1 a = e a p := fun a => by simp [fanAboveHumpBlocksDeepGap]
  have half : ∀ x y : ℕ, x ≤ y + 1 → (2 : ℝ) ^ x ≤ 2 * 2 ^ y := fun x y h => by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) h
  have hrest : ∀ a, ∀ j < N, 0 < fanAboveHumpBlocksDeepRest e p 1 a j ∧ 4 / 15 * θ * 2 ^ min j (N - j) ≤ fanAboveHumpBlocksDeepRest e p 1 a j ∧ fanAboveHumpBlocksDeepRest e p 1 a j ≤ 2 ^ min j (N - j) := fun a j hj => by
    obtain ⟨g1, g2⟩ := fanAboveHumpBlocksDeep_rest (k := 1) hN (by omega) (by omega : 2 * p ≤ N + 2) hj
    have ne : fanAboveHumpBlocksDeepHi p 1 j ≠ p := by unfold fanAboveHumpBlocksDeepHi; split_ifs <;> omega
    have k1 := he a _ g1
    have k2 := long a _ g1 ne
    rw [g2] at k1 k2
    exact ⟨k1.1, k2, k1.2⟩
  have cs := fanAboveHumpBlocksDeep_col (p := p) (k := 1) hN (by omega) hs
  have ct := fanAboveHumpBlocksDeep_col (p := p) (k := 1) hN (by omega) ht
  have P : FanAboveHumpBlocksPlan N θ (199 / 100) (fanAboveHumpBlocksDeepRest e p 1) (fun i => 2 ^ min i (N - i)) (s.1, fanAboveHumpBlocksDeepCol p 1 s.2) (t.1, fanAboveHumpBlocksDeepCol p 1 t.2) := by
    by_cases h : (s.1, fanAboveHumpBlocksDeepCol p 1 s.2) = (t.1, fanAboveHumpBlocksDeepCol p 1 t.2)
    · rw [← h]
      refine fanAboveHumpBlocksDeep_mono (by norm_num) (fun i => by positivity) (fun a j hj => (hrest a j hj).1) (fanAboveHumpBlocksDeep_round (by omega) h1 h2 (fun a j hj => ⟨(hrest a j hj).1, (hrest a j hj).2.2⟩) ?_ cs)
      have z : ∀ a, fanAboveHumpBlocksMidLack N θ (fanAboveHumpBlocksDeepRest e p 1) a = 0 := fun a => Finset.sum_eq_zero fun j hj => max_eq_left (by linarith [(hrest a j (Finset.mem_range.1 hj)).2.1])
      rw [z, z]
      have := mul_nonneg (show 0 ≤ 4 / 15 * θ by linarith) (fanAboveHumpBlocksMid_size_nonneg N)
      linarith
    · obtain ⟨ρ, -, r1, -, C⟩ := fanAboveHumpBlocks_full (show 3 ≤ N by omega) h1 h2
      exact fanAboveHumpBlocksDeep_mono r1 (fun i => by positivity) (fun a j hj => (hrest a j hj).1) (C _ hrest _ _ cs ct h)
  have sm : ∀ a, e a p ≤ 2 / 21000 * 2 ^ min p (N - p) := fun a => by linarith [short a, half (min p (n - p)) (min p (N - p)) (by omega)]
  have θs : ∀ x : ℝ, 0 ≤ x → 3 * θ * x ≤ 45 / 4 * x := fun x hx => mul_le_mul_of_nonneg_right (by linarith) hx
  have nb : ∀ a, ∀ j < n, j ≠ p → min p (n - p) ≤ min j (n - j) + 1 → 3 * θ * e a p ≤ 1 / 450 * e a j := fun a j hj ne h => by
    have k1 := long a j hj ne
    have k2 := mul_le_mul_of_nonneg_left (half _ _ h) (show 0 ≤ 4 / 15 * θ by linarith)
    have k3 := mul_le_mul_of_nonneg_left (short a) (show 0 ≤ 4 / 15 * θ by linarith)
    have k4 := mul_pos (show 0 < θ by linarith) (pos a p (by omega))
    linarith
  refine fanAboveHumpBlocksDeep_mono (by norm_num : (1 + 1 / 450) * (199 / 100) + 2 * (1 / 450) ≤ (1999 / 1000 : ℝ)) (fun i => by positivity) pos
    (fanAboveHumpBlocksDeep_middle (k := 1) hN (by omega) (by omega) (by omega) h1 (by norm_num) (by norm_num) pos ?_ (fun a h => ?_) (fun a h => ?_) hs ht hst P)
  · rw [gap, gap]
    have := θs _ (add_nonneg (pos false p (by omega)).le (pos true p (by omega)).le)
    linarith [sm false, sm true, pp (min p (N - p))]
  · rw [gap]; exact nb a (p - 1) (by omega) (by omega) (by omega)
  · rw [gap]; exact nb a (p + 1) (by omega) (by omega) (by omega)

/-! ### What is left -/

/-- **Taking out very short middle gaps leads to a settled ladder.**  The gaps `p, …, p + k - 1` lie in the middle (`n - k ≤ 2 p ≤ n - k + 2`), at least three gaps are left; their side links are together at most `1/90000` of the smallest rung next to them, on each side at most `1/90000` of the two side links next to them; and the ladder with `n - k` gaps is not in `FanAboveHumpBlocksMidLeft`, or, if `s` and `t` fall together, its side links lack little. -/
def FanAboveHumpBlocksDeepJoin (n : ℕ) (θ : ℝ) (e : Bool → ℕ → ℝ) (s t : Bool × ℕ) : Prop :=
  ∃ p k, 1 ≤ k ∧ k + 3 ≤ n ∧ n - k ≤ 2 * p ∧ 2 * p ≤ n - k + 2 ∧ 90000 * (fanAboveHumpBlocksDeepGap e p k false + fanAboveHumpBlocksDeepGap e p k true) ≤ 2 ^ min p (n - k - p) ∧
    (∀ a, (0 < p → 90000 * fanAboveHumpBlocksDeepGap e p k a ≤ e a (p - 1)) ∧ (p < n - k → 90000 * fanAboveHumpBlocksDeepGap e p k a ≤ e a (p + k))) ∧
    ((s.1, fanAboveHumpBlocksDeepCol p k s.2) = (t.1, fanAboveHumpBlocksDeepCol p k t.2) → 164 * (fanAboveHumpBlocksMidLack (n - k) θ (fanAboveHumpBlocksDeepRest e p k) false + fanAboveHumpBlocksMidLack (n - k) θ (fanAboveHumpBlocksDeepRest e p k) true) ≤ 4 / 15 * θ * fanAboveHumpBlocksMidSize (n - k)) ∧
    ((s.1, fanAboveHumpBlocksDeepCol p k s.2) ≠ (t.1, fanAboveHumpBlocksDeepCol p k t.2) → ¬FanAboveHumpBlocksMidLeft (n - k) θ (fanAboveHumpBlocksDeepRest e p k) (s.1, fanAboveHumpBlocksDeepCol p k s.2) (t.1, fanAboveHumpBlocksDeepCol p k t.2))

/-- **What is left** of `FanAboveHumpBlocksMidLeft`: taking out very short middle gaps does not lead to a settled ladder. -/
def FanAboveHumpBlocksDeepLeft (n : ℕ) (θ : ℝ) (e : Bool → ℕ → ℝ) (s t : Bool × ℕ) : Prop := FanAboveHumpBlocksMidLeft n θ e s t ∧ ¬FanAboveHumpBlocksDeepJoin n θ e s t

/-- What is left was open before. -/
theorem fanAboveHumpBlocksDeep_left_old {n : ℕ} {θ : ℝ} {e : Bool → ℕ → ℝ} {s t : Bool × ℕ} (h : FanAboveHumpBlocksDeepLeft n θ e s t) : FanAboveHumpBlocksMidLeft n θ e s t := h.1

/-- **What is taken out is settled**: ratio `3999/2000`. -/
theorem fanAboveHumpBlocksDeep_joined {n : ℕ} {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j)) {s t : Bool × ℕ} (hs : s.2 ≤ n) (ht : t.2 ≤ n) (hst : s ≠ t) (J : FanAboveHumpBlocksDeepJoin n θ e s t) :
    FanAboveHumpBlocksPlan n θ (3999 / 2000) e (fun i => 2 ^ min i (n - i)) s t := by
  obtain ⟨p, k, k0, k1, p1, p2, small, near, same, diff⟩ := J
  obtain ⟨N, hN⟩ : ∃ N, N + k = n := ⟨n - k, by omega⟩
  rw [show n - k = N by omega] at *
  have pos : ∀ a, ∀ j < n, 0 < e a j := fun a j hj => (he a j hj).1
  have hrest : ∀ a, ∀ j < N, 0 < fanAboveHumpBlocksDeepRest e p k a j ∧ fanAboveHumpBlocksDeepRest e p k a j ≤ 2 ^ min j (N - j) := fun a j hj => by
    obtain ⟨g1, g2⟩ := fanAboveHumpBlocksDeep_rest hN p1 p2 hj
    have := he a _ g1
    rw [g2] at this
    exact this
  have hp : p ≤ N := by omega
  have cs := fanAboveHumpBlocksDeep_col (p := p) hN hp hs
  have ct := fanAboveHumpBlocksDeep_col (p := p) hN hp ht
  have P : FanAboveHumpBlocksPlan N θ (1999 / 1000) (fanAboveHumpBlocksDeepRest e p k) (fun i => 2 ^ min i (N - i)) (s.1, fanAboveHumpBlocksDeepCol p k s.2) (t.1, fanAboveHumpBlocksDeepCol p k t.2) := by
    by_cases h : (s.1, fanAboveHumpBlocksDeepCol p k s.2) = (t.1, fanAboveHumpBlocksDeepCol p k t.2)
    · have q := same h
      rw [← h]
      exact fanAboveHumpBlocksDeep_mono (by norm_num) (fun i => by positivity) (fun a j hj => (hrest a j hj).1) (fanAboveHumpBlocksDeep_round (by omega) h1 h2 hrest q cs)
    · exact fanAboveHumpBlocksDeep_known (by omega) h1 h2 hrest cs ct h (diff h)
  have g0 : ∀ a, 0 ≤ fanAboveHumpBlocksDeepGap e p k a := fun a => Finset.sum_nonneg fun j hj => (pos a j (by rw [Finset.mem_Ico] at hj; omega)).le
  have θs : ∀ x : ℝ, 0 ≤ x → 3 * θ * x ≤ 45 / 4 * x := fun x hx => mul_le_mul_of_nonneg_right (by linarith) hx
  refine fanAboveHumpBlocksDeep_mono (by norm_num : (1 + 1 / 8000) * (1999 / 1000) + 2 * (1 / 8000) ≤ (3999 / 2000 : ℝ)) (fun i => by positivity) pos
    (fanAboveHumpBlocksDeep_middle hN hp p1 p2 h1 (by norm_num) (by norm_num) pos ?_ (fun a h => ?_) (fun a h => ?_) hs ht hst P)
  · linarith [θs _ (add_nonneg (g0 false) (g0 true))]
  · linarith [θs _ (g0 a), (near a).1 h]
  · linarith [θs _ (g0 a), (near a).2 h]

/-- **Every `n ≥ 3`, all pairs `s ≠ t`, side links of any length up to their size, one constant, outside `FanAboveHumpBlocksDeepLeft`**: ratio at most `3999/2000` for `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpBlocksDeep_settled {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y))
    (left : ¬FanAboveHumpBlocksDeepLeft n θ e (b, x) (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (3999 / 2000) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (3999 / 2000)) J ∧ ratio (fanAboveLastRule (3999 / 2000)) J ≤ 3999 / 2000 := by
  have P : FanAboveHumpBlocksPlan n θ (3999 / 2000) e (fun i => 2 ^ min i (n - i)) (b, x) (b', y) := by
    by_cases h : FanAboveHumpBlocksMidLeft n θ e (b, x) (b', y)
    · exact fanAboveHumpBlocksDeep_joined h1 h2 he hx hy hne (not_not.1 fun k => left ⟨h, k⟩)
    · exact fanAboveHumpBlocksDeep_mono (by norm_num) (fun i => by positivity) (fun a j hj => (he a j hj).1) (fanAboveHumpBlocksDeep_known hn h1 h2 he hx hy hne h)
  exact fanAboveHumpBlocks_ratio h1 (by norm_num) (fun i => by positivity) (fun a j hj => (he a j hj).1) hx hy hne P

/-- **A family taken out of the open case**: `n ≥ 4`, `199/100 < ϑ ≤ 15/4`, both side links of gap `n / 2` at most `1/675000` of its size, all others of full size, any pair `s ≠ t`.  Each instance is in `FanAboveHumpBlocksMidLeft`, none is in `FanAboveHumpBlocksDeepLeft`. -/
theorem fanAboveHumpBlocksDeep_example {n : ℕ} (hn : 4 ≤ n) {θ : ℝ} (h1 : 199 / 100 < θ) (h2 : θ ≤ 15 / 4) {ε : ℝ} (e0 : 0 < ε) (e1 : 675000 * ε ≤ 2 ^ min (n / 2) (n - n / 2)) (s t : Bool × ℕ) :
    FanAboveHumpBlocksMidLeft n θ (fun _ j => if j = n / 2 then ε else 2 ^ min j (n - j)) s t ∧ ¬FanAboveHumpBlocksDeepLeft n θ (fun _ j => if j = n / 2 then ε else 2 ^ min j (n - j)) s t := by
  obtain ⟨p, hp⟩ : ∃ p, p = n / 2 := ⟨_, rfl⟩
  rw [← hp] at e1 ⊢
  have pp : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  have half : ∀ x y : ℕ, x ≤ y + 1 → (2 : ℝ) ^ x ≤ 2 * 2 ^ y := fun x y h => by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) h
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 2 ^ min p (n - p) := ⟨_, rfl⟩
  have Z0 : 0 < Z := hZ ▸ pp p
  rw [← hZ] at e1
  -- all other gaps together
  obtain ⟨O, hO⟩ : ∃ O : ℝ, O = ∑ j ∈ (Finset.range n).erase p, (2 : ℝ) ^ min j (n - j) := ⟨_, rfl⟩
  have mem : p ∈ Finset.range n := Finset.mem_range.2 (by omega)
  have size : fanAboveHumpBlocksMidSize n = Z + O := by unfold fanAboveHumpBlocksMidSize; rw [hO, hZ]; exact (Finset.add_sum_erase _ (fun j => (2 : ℝ) ^ min j (n - j)) mem).symm
  have O1 : Z ≤ 2 * O := by
    have k1 : (2 : ℝ) ^ min (p - 1) (n - (p - 1)) ≤ O := by
      rw [hO]; exact Finset.single_le_sum (f := fun j => (2 : ℝ) ^ min j (n - j)) (fun j _ => (pp j).le) (Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩)
    have k2 := half (min p (n - p)) (min (p - 1) (n - (p - 1))) (by omega)
    rw [← hZ] at k2; linarith
  have O2 : O ≤ 4 * Z := by
    have k := fanAboveHumpBlocksMid_outer n (p + 1)
    have k1 : ∑ j ∈ Finset.range n, (if min j (n - j) < p + 1 then (2 : ℝ) ^ min j (n - j) else 0) = fanAboveHumpBlocksMidSize n := Finset.sum_congr rfl fun j _ => ite_eq_left (by omega)
    have k2 : (2 : ℝ) ^ (p + 1) = 2 * Z := by rw [hZ, pow_succ', show min p (n - p) = p by omega]
    rw [k1, size, k2] at k; linarith
  have full : ∀ j, j ≠ p → (if j = p then ε else (2 : ℝ) ^ min j (n - j)) = 2 ^ min j (n - j) := fun j h => ite_eq_right h
  have at_p : (if p = p then ε else (2 : ℝ) ^ min p (n - p)) = ε := ite_eq_left rfl
  have u1 : 4 / 15 * θ ≤ 1 := by linarith
  have uZ := mul_le_mul_of_nonneg_right h1.le Z0.le
  have lack : ∀ a, 4 / 15 * θ * Z - ε ≤ fanAboveHumpBlocksMidLack n θ (fun _ j => if j = p then ε else 2 ^ min j (n - j)) a := fun a => by
    unfold fanAboveHumpBlocksMidLack
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => max 0 (4 / 15 * θ * 2 ^ min j (n - j) - if j = p then ε else 2 ^ min j (n - j))) (fun j _ => le_max_left _ _) mem)
    rw [at_p, ← hZ]; exact le_max_right _ _
  refine ⟨⟨⟨false, p, by omega, by omega, ?_⟩, h1, fun _ => ?_, fun _ => ⟨p, by omega, fun a => ?_⟩, fun a h => ?_⟩, fun h => h.2 ⟨p, 1, le_rfl, by omega, by omega, by omega, ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩, fun _ => ?_, fun _ h => ?_⟩⟩
  · dsimp only; rw [at_p, ← hZ]; linarith
  · rw [size]
    have k := mul_le_mul_of_nonneg_left (show Z + O ≤ 5 * Z by linarith) (show 0 ≤ 4 / 15 * θ by linarith)
    linarith [lack false, lack true]
  · dsimp only; rw [at_p, ← hZ]; linarith
  · have k := h.1
    have off : ∀ z : Bool × ℕ, 0 ≤ fanAboveHumpBlocksMidOff n a z := fun z => by unfold fanAboveHumpBlocksMidOff fanAboveHumpBlocksMidEnd; split_ifs; exacts [(pp _).le, le_rfl]
    have k2 : ∑ j ∈ Finset.range n, (if j = p then ε else (2 : ℝ) ^ min j (n - j)) = ε + O := by
      rw [← Finset.add_sum_erase _ _ mem, at_p, hO]
      exact congrArg _ (Finset.sum_congr rfl fun j hj => full j (Finset.mem_erase.1 hj).1)
    rw [k2, size] at k
    linarith [off s, off t]
  · have k := half (min p (n - p)) (min p (n - 1 - p)) (by omega)
    rw [← hZ] at k
    simp only [fanAboveHumpBlocksDeepGap, Nat.Ico_succ_singleton, Finset.sum_singleton, ite_true]
    linarith
  · have k := half (min p (n - p)) (min (p - 1) (n - (p - 1))) (by omega)
    rw [← hZ] at k
    simp only [fanAboveHumpBlocksDeepGap, Nat.Ico_succ_singleton, Finset.sum_singleton, ite_true]
    rw [full _ (by omega)]; linarith
  · have k := half (min p (n - p)) (min (p + 1) (n - (p + 1))) (by omega)
    rw [← hZ] at k
    simp only [fanAboveHumpBlocksDeepGap, Nat.Ico_succ_singleton, Finset.sum_singleton, ite_true]
    rw [full _ (by omega)]; linarith
  · have z : ∀ a, fanAboveHumpBlocksMidLack (n - 1) θ (fanAboveHumpBlocksDeepRest (fun _ j => if j = p then ε else 2 ^ min j (n - j)) p 1) a = 0 := fun a => Finset.sum_eq_zero fun j hj => max_eq_left (by
      have g := (fanAboveHumpBlocksDeep_rest (p := p) (k := 1) (show n - 1 + 1 = n by omega) (by omega) (by omega) (Finset.mem_range.1 hj)).2
      have ne : fanAboveHumpBlocksDeepHi p 1 j ≠ p := by unfold fanAboveHumpBlocksDeepHi; split_ifs <;> omega
      unfold fanAboveHumpBlocksDeepRest
      dsimp only
      rw [ite_eq_right ne, g]
      linarith [mul_le_of_le_one_left (show (0 : ℝ) ≤ 2 ^ min j (n - 1 - j) by positivity) u1])
    rw [z, z]
    linarith [mul_nonneg (show 0 ≤ 4 / 15 * θ by linarith) (fanAboveHumpBlocksMid_size_nonneg (n - 1))]
  · obtain ⟨a, j, -, hj, k⟩ := h.1
    have g := (fanAboveHumpBlocksDeep_rest (p := p) (k := 1) (show n - 1 + 1 = n by omega) (by omega) (by omega) (show j < n - 1 by omega)).2
    have ne : fanAboveHumpBlocksDeepHi p 1 j ≠ p := by unfold fanAboveHumpBlocksDeepHi; split_ifs <;> omega
    unfold fanAboveHumpBlocksDeepRest at k
    dsimp only at k
    rw [ite_eq_right ne, g] at k
    linarith [mul_le_of_le_one_left (show (0 : ℝ) ≤ 2 ^ min j (n - 1 - j) by positivity) u1]

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpBlocksDeep
