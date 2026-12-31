module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanLightBlocks
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with light blocks of any length, a gain that does not fall with the length

Hub task #7659 (continues `EstimatesFanLightBlocks`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, **item (1) is proved in full**, for any number of geometric fans in a row, each of any length, with one absolute constant, for `s` and `t` on the short side.  Of **item (2)** (light blocks of any
length, any rungs and long links) only two cases are proved, results 1 and 2 below.  **Item (3)** is open.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links, on the sides `false` (short) and `true` (long).  `P` is a walk of least lower weight.

1. **Light ways on both sides of a gap** (`fanAnyBlocks_light`): `A` is a set of gaps; the two nodes before each of them, and the two nodes behind it, are joined by ways of at most `1/500` of its shorter side link.  One plan gains half of all shorter side links of `A`.  Any two ends, any number of gaps, blocks of
   **any length**, any side links in the other gaps.
2. **A condition at the last long-side node before a gap** (`FanAnyBlocksStrict`, `fanAnyBlocks_fixed`).  Let `r` be the rung and `l` the long link to the left of this node.  If every way from the short side to its left neighbour costs more than the short side between, by at least `|r - l| + ζ`, then the **fixed** walk
   `P` gains `(θ - 1) ζ` there, and all these gains add up.  `ζ` is also at most the rung, the left link and both gap links.  `s` and `t` on the short side, no two such gaps next to each other; blocks of any length.
3. **The class** `FanAnyBlocks D` holds the ladders in which the gaps of 1 and 2 give at least `1/D` of the short side.  Ratio at most `min(ϑ, 2) - 1 / (4 · 10³¹ D)` for `5/3 ≤ ϑ ≤ 2` (`fanAnyBlocks_ratio`).
4. **Item (1)** (`fanAnyBlocks_fans`, `fanAnyBlocks_example`): `N` fans in a row, rungs `q^i`, long links `q^(i+1)`, `1 ≤ q ≤ 3`, short links together at most `1/2` in each fan, and behind each fan a heavy gap of any length: ratio at most `min(ϑ, 2) - 10⁻³⁶`, whatever `N`, `q`, the lengths of the fans and the heavy gaps are.

## Proof

*Why the thresholds of `EstimatesFanLightBlocks` give nothing here.*  Contract the links up to `q^i`: the columns `0, …, i` become one group with the short side.  The next class is `{rung i + 1, long link i}`, both of weight `q^(i+1)`, with the way `q^i` between them.  The quotient is `1/q` at every scale.

*What replaces them* (`fanAnyBlocks_turn`).  Let `v` be the last long-side node before a gap, `b` its left neighbour.  Suppose a tour turns back at `v`: it does not use the long link behind `v`, and only one of `r` and `l`.  Cut `v` out (this saves `2 r` or `2 l`).  The tour still visits `b`, by a loop from the short side to
`b` and back.  Both halves of the loop run along the long side, so the columns of one half contain those of the other; give up the half with fewer columns and go over the short side, `r`, `v`, `l` instead (`fanAnyBlocks_leg`, `fanAnyBlocks_insert`).  This saves at least `ζ`.  The new tour uses no link at another such
node that was unused before, so all such nodes of a tour can be treated one after the other (`fanAnyBlocks_turns`).

*The gain.*  `P` never turns back at `v`, because it has least lower weight.  If the offline walk `Z` turns back, it is longer than `P` by `ζ`.  If it does not, `P` and `Z` share one of `r`, `l` and the two side links of the gap (`fanAnyBlocks_common`, by two cuts), and a shared link pays `θ - 1` times its lower weight.

*Fans.*  In a fan with last rung `q^(n+1)` the condition holds with `ζ = min(q^n / 2, μ)`.  If the heavy gap `μ` is at least `500 q^(n+1)`, result 1 applies to it; if not, `ζ ≥ μ / 3000`.  The robot uses the plan of the kind of gaps that gives more; the choice depends on the lower weights only.

## Computation (evidence only, less than one CPU-second, not part of any proof)

One fan, short side contracted to one point, `n` light gaps, heavy gap `μ` on both sides, `s` and `t` on the short side.  The program computes, in floating point, the largest ratio of **one fixed walk**, that of least lower weight, over all offline tours and all true weights in `[1, θ]` times the lower ends.  This is an **upper bound**
on the value of the game, not the value.  For `μ = q^n`:

| `θ` | `q` | `n = 1` | `4` | `5` | `6` | `7` | `30` |
|---|---|---|---|---|---|---|---|
| `5/3` | `1.5` | `1.000` | `1.000` | `1.000` | `1.000` | `1.000` | `1.000` |
| `5/3` | `2` | `1.056` | `1.081` | `1.082` | `1.083` | `1.083` | `1.083` |
| `5/3` | `3` | `1.125` | `1.165` | `1.166` | `1.167` | `1.167` | `1.167` |
| `2` | `1.5` | `1.100` | `1.154` | `1.159` | `1.162` | `1.163` | `1.167` |
| `2` | `2` | `1.167` | `1.242` | `1.246` | `1.248` | `1.249` | `1.250` |
| `2` | `3` | `1.250` | `1.331` | `1.332` | `1.333` | `1.333` | `1.333` |

For `μ = 1000 q^n` the fixed walk has ratio about `θ`; there a look at the heavy gap is needed (result 1).

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0`.

| source | Lean | status |
|---|---|---|
| (none) the last piece of a way to a long-side node | `fanAnyBlocks_leg` | PROVED (hypotheses: ladder data, `n < K`, the way does not visit the next long-side node) |
| (none) a node is put into the loop at its left neighbour | `fanAnyBlocks_insert` | PROVED (hypotheses: ladder data, `n < K`, ends on the side `false`, the walk visits the neighbour and not the node, each half of a loop costs at least `h` more than the short side) |
| (none) a tour that turns back is not short; all such nodes at once | `fanAnyBlocks_turn`, `fanAnyBlocks_turns` | PROVED (hypotheses: ladder data, `FanAnyBlocksStrict`, `FanAnyBlocksTurn`, ends on the side `false`; for the second no two of the nodes next to each other) |
| (none) two tours that do not turn back share a link | `fanAnyBlocks_common` | PROVED (hypotheses: `RungsLadder`, `n + 1 < K`, neither tour turns back) |
| (none) the gain of a fixed walk | `fanAnyBlocks_fixed` | PROVED (hypotheses: ladder data, `θ ≥ 1`, `FanAnyBlocksStrict` at each gap of `Ψ`, no two next to each other, ends on the side `false`, `P` of least lower weight) |
| (none) the gain at gaps with light ways | `fanAnyBlocks_light` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, both ends in the ladder, `A ⊆ Finset.range K`, the ways with quotient `1/500`) |
| (none) ratio for the class | `FanAnyBlocks.plan`, `fanAnyBlocks_ratio` | PROVED (hypotheses: `FanAnyBlocks D`, `D ≥ 1`, `5/3 ≤ ϑ ≤ 2`; for the plan lower ends `> 0`, `η · 4 · 10³¹ D ≤ 1`) |
| (none) item (1): the fans are in the class | `fanAnyBlocks_fans` | PROVED (hypotheses: ladder data, `FanAnyBlocksFans`, ends on the side `false`) |
| (none) item (1): ratio `min(ϑ, 2) - 10⁻³⁶` | `fanAnyBlocks_ratio_fans` | PROVED (hypotheses: `FanAnyBlocks 25000`, `5/3 ≤ ϑ ≤ 2`) |
| (none) item (1): the instances | `fanAnyBlocks_example` | PROVED (hypotheses: `1 ≤ q ≤ 3`, `μ > 0`, `ε > 0`, `(m + 1) ε ≤ 1/2` and `≤ μ`, `5/3 ≤ θ ≤ 2`, `s ≠ t` on the short side) |
| (none) item (2) for any rungs and long links | none | NOT STATED: open |
| (none) item (3): any quotients, one absolute constant | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Item (2) in general.**  Missing are gaps where the ways are not light and the condition of result 2 fails or holds only with a small `ζ`: (a) *ties*, where `r` and the way over the left neighbour (or `l` and the way back plus `r`) cost about the same, for example long links equal to the sum of the two rungs at their
  ends; there a fixed walk does not gain; (b) a long link `l` that is short against `r`, so that several long-side nodes form one group.
* **Fans that fall towards the heavy gap** (the heavy gap before the fan): result 2 is stated for the last column before a gap only.  It holds for the ladder read from its other end, but `FanAnyBlocks` does not mix both directions.
* **Item (3)**: heavy gaps next to each other with neither light ways nor the condition; a side `false` of more than `D` times what the gaps give; ladders whose short side changes.
* **Ends on the long side**, except in result 1; fans with `q > 3`; fans whose first rungs are not equal; short links in a fan that are together more than `1/2` or more than the heavy gap.
* `ϑ > 2` and `ϑ < 5/3`.  Randomised algorithms.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAnyBlocks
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanUnevenGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLightBlocks

/-! ## The loop at the left neighbour of a node, and a node put into it -/

section Insert

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ}

/-- **The last piece of a way to `c true n` that does not visit `c true (n + 1)`.**  Either the way has a last node on the side `false`, in a column `i ≤ n`; from there it goes over the rung `i` and then along the side `true`, through all columns `m, …, n`, and costs at least the rung and the side links between.
Or the whole way lies on the side `true`. -/
theorem fanAnyBlocks_leg (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {n : ℕ} (hn : n < K) : ∀ (L : List V) (p : V), LooksWay G B p (c true n) L → c true (n + 1) ∉ L →
    (∃ i ≤ n, ∃ L₁ S, LooksWay G B p (c false i) L₁ ∧ LooksWay G B (c false i) (c true n) S ∧ (∀ v, v ∈ L ↔ v ∈ L₁ ∨ v ∈ S) ∧ (∀ w, walkWeight w L = walkWeight w L₁ + walkWeight w S) ∧
      (∃ m ≤ n, (∀ v ∈ S, v = c false i ∨ ∃ u, m ≤ u ∧ u ≤ n ∧ v = c true u) ∧ ∀ u, m ≤ u → u ≤ n → c true u ∈ S) ∧ rungsRung c lo i + ∑ j ∈ Finset.Ico i n, rungsSide c lo true j ≤ walkWeight lo S) ∨
    ∃ i ≤ n, p = c true i ∧ ∃ m ≤ i, (∀ v ∈ L, ∃ u, m ≤ u ∧ u ≤ n ∧ v = c true u) ∧ (∀ u, m ≤ u → u ≤ n → c true u ∈ L) ∧ ∑ j ∈ Finset.Ico i n, rungsSide c lo true j ≤ walkWeight lo L
  | [], _, h, _ => absurd h.head (by simp)
  | [x], p, h, _ => by
    obtain rfl : x = p := by simpa using h.head
    obtain rfl : x = c true n := by simpa using h.last
    exact Or.inr ⟨n, le_rfl, rfl, n, le_rfl, fun v hv => ⟨n, le_rfl, le_rfl, List.mem_singleton.1 hv⟩, fun u h1 h2 => by rw [le_antisymm h2 h1]; simp, by simp [walkWeight]⟩
  | x :: y :: L, p, h, hv => by
    obtain rfl : x = p := by simpa using h.head
    obtain ⟨-, h2⟩ := fanGate_cut (A := [x]) (x := y) (R := L) h
    have hl : BranchLink G B x y := (List.isChain_cons_cons.1 h.chain).1
    have hw : ∀ w : Sym2 V → ℝ, walkWeight w (x :: y :: L) = w s(x, y) + walkWeight w (y :: L) := fun _ => rfl
    rcases fanAnyBlocks_leg H hlo hn (y :: L) y h2 (fun h' => hv (List.mem_cons_of_mem _ h')) with ⟨i, hi, L₁, S, a1, a2, a3, a4, a5, a6⟩ | ⟨i, hi, rfl, m, hm, a1, a2, a3⟩
    · obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (rungs_pair hl) a1
      refine Or.inl ⟨i, hi, M, S, m1, a2, fun v => ?_, fun w => ?_, a5, a6⟩
      · rw [m3, List.mem_cons, a3]
        have : y ∈ L₁ := List.mem_of_mem_head? a1.head
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (h | h | h)
          exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inr h), Or.inr h]
        · rintro (((h | h) | h) | h)
          exacts [Or.inl h, Or.inr (Or.inl (h ▸ this)), Or.inr (Or.inl h), Or.inr (Or.inr h)]
      · rw [hw, a4, m2, rungs_pair_weight, add_assoc]
    · obtain ⟨b, i', hi', rfl⟩ := (H.mem _).1 hl.2.1
      have h0 := hlo _ _ hl
      have pos : ∀ j < K, 0 < rungsSide c lo true j := fun j hj => hlo _ _ (H.side true hj)
      rcases H.link_cases hi' (by omega) hl with ⟨h3, rfl⟩ | ⟨rfl, h3⟩
      · obtain rfl : b = false := by
          cases b
          exacts [rfl, absurd h3 (by decide)]
        refine Or.inl ⟨i', hi, [c false i'], _, ⟨rfl, rfl, List.isChain_singleton _, by simpa using hl.2.1⟩, h, fun v => ?_, fun w => by simp [walkWeight], ⟨m, hm.trans hi, fun v hv => ?_, fun u h3 h4 => List.mem_cons_of_mem _ (a2 u h3 h4)⟩, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
        · rcases List.mem_cons.1 hv with h | h
          exacts [Or.inl h, Or.inr (a1 v h)]
        · rw [hw]; exact add_le_add le_rfl a3
      · right
        rcases h3 with rfl | rfl
        · refine ⟨i', by omega, rfl, min m i', min_le_right _ _, fun v hv => ?_, fun u h3 h4 => ?_, ?_⟩
          · rcases List.mem_cons.1 hv with rfl | h
            · exact ⟨i', min_le_right _ _, by omega, rfl⟩
            · obtain ⟨u, u1, u2, u3⟩ := a1 v h
              exact ⟨u, (min_le_left _ _).trans u1, u2, u3⟩
          · by_cases hu : m ≤ u
            · exact List.mem_cons_of_mem _ (a2 u hu h4)
            · obtain rfl : u = i' := by omega
              exact List.mem_cons_self
          · rw [hw, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
            exact add_le_add le_rfl a3
        · have hin : i + 1 ≤ n := by
            by_contra h'
            obtain rfl : i = n := by omega
            exact hv List.mem_cons_self
          refine ⟨i + 1, hin, rfl, m, by omega, fun v hv => ?_, fun u h3 h4 => List.mem_cons_of_mem _ (a2 u h3 h4), ?_⟩
          · rcases List.mem_cons.1 hv with rfl | h
            · exact ⟨i + 1, by omega, hin, rfl⟩
            · exact a1 v h
          · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)] at a3
            rw [hw]
            linarith [pos i (by omega)]

/-- **A node is put into the loop at its left neighbour.**  `Z` goes from the side `false` to the side `false`, visits `c true n` and not `c true (n + 1)`.  The loop from the side `false` to `c true n` and back has two halves; the shorter one is given up, and the way goes over the short side, the rung `n + 1` and
the side link instead.  `h` is what one half costs more than the short side. -/
theorem fanAnyBlocks_insert (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {n : ℕ} (hn : n < K) {h : ℝ}
    (hh : ∀ i ≤ n, ∑ j ∈ Finset.Ico i (n + 1), rungsSide c lo false j + h ≤ rungsRung c lo i + ∑ j ∈ Finset.Ico i n, rungsSide c lo true j)
    {i₀ i₁ : ℕ} (h0 : i₀ ≤ K) (h1 : i₁ ≤ K) {Z : List V} (hZ : LooksWay G B (c false i₀) (c false i₁) Z) (h2 : c true n ∈ Z) (h3 : c true (n + 1) ∉ Z) :
    ∃ Z', LooksWay G B (c false i₀) (c false i₁) Z' ∧ (∀ v ∈ Z, v ∈ Z') ∧ c true (n + 1) ∈ Z' ∧ walkWeight lo Z' + h ≤ walkWeight lo Z + rungsRung c lo (n + 1) + rungsSide c lo true n ∧
      ∀ w : Sym2 V → ℝ, (∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) → walkWeight w Z' ≤ walkWeight w Z + ∑ j ∈ Finset.range K, rungsSide c w false j + rungsRung c w (n + 1) + rungsSide c w true n := by
  obtain ⟨A, R, rfl⟩ := List.append_of_mem h2
  obtain ⟨c1, c2⟩ := fanGate_cut hZ
  have wZ : ∀ w : Sym2 V → ℝ, walkWeight w (A ++ c true n :: R) = walkWeight w (A ++ [c true n]) + walkWeight w (c true n :: R) := fun w => modes_append_weight w _ _ _
  have mZ : ∀ v, v ∈ A ++ c true n :: R ↔ v ∈ A ++ [c true n] ∨ v ∈ c true n :: R := fun v => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have side : ∀ {i i' : ℕ}, i ≤ K → i' ≤ K → c false i ≠ c true i' := fun hi hi' h => absurd (H.inj _ _ _ _ hi hi' h).1 (by simp)
  have l1 : LooksWay G B (c false (n + 1)) (c true (n + 1)) [c false (n + 1), c true (n + 1)] := rungs_pair (H.rung false (show n + 1 ≤ K from hn))
  have l2 : LooksWay G B (c true (n + 1)) (c true n) [c true (n + 1), c true n] := rungs_pair (looks_symm (H.side true hn))
  have top : ∀ {i}, i ≤ n → ∃ T, LooksWay G B (c false i) (c true n) T ∧ c true (n + 1) ∈ T ∧ walkWeight lo T = ∑ j ∈ Finset.Ico i (n + 1), rungsSide c lo false j + rungsRung c lo (n + 1) + rungsSide c lo true n ∧
      ∀ w : Sym2 V → ℝ, (∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) → walkWeight w T ≤ ∑ j ∈ Finset.range K, rungsSide c w false j + rungsRung c w (n + 1) + rungsSide c w true n := fun {i} hi => by
    obtain ⟨t, t1, -, t2, -⟩ := fanLadders_leg H false (show i ≤ n + 1 by omega) (show n + 1 ≤ K from hn)
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue t1 l1
    obtain ⟨T, q1, q2, q3⟩ := longRungs_glue m1 l2
    have e : ∀ w : Sym2 V → ℝ, walkWeight w T = ∑ j ∈ Finset.Ico i (n + 1), rungsSide c w false j + rungsRung c w (n + 1) + rungsSide c w true n := fun w => by
      rw [q2, m2, t2, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := c true (n + 1))]; rfl
    refine ⟨T, q1, (q3 _).2 (Or.inr (by simp)), e lo, fun w hw => ?_⟩
    rw [e]
    have : ∑ j ∈ Finset.Ico i (n + 1), rungsSide c w false j ≤ ∑ j ∈ Finset.range K, rungsSide c w false j :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hj).2; omega)) fun j hj _ => hw _ _ (H.side false (Finset.mem_range.1 hj))
    linarith
  -- the two halves of the loop
  have r2 := ladders_reverse c2
  rcases fanAnyBlocks_leg H hlo hn _ _ c1 (fun h => h3 ((mZ _).2 (Or.inl h))) with ⟨i, hi, L, S, a1, a2, a3, a4, ⟨m, hm, a5, a6⟩, a7⟩ | ⟨i, hi, h, -⟩
  swap
  · exact absurd h (side h0 (by omega))
  rcases fanAnyBlocks_leg H hlo hn _ _ r2 (fun h => h3 ((mZ _).2 (Or.inr (List.mem_reverse.1 h)))) with ⟨i', hi', L', S', b1, b2, b3, b4, ⟨m', hm', b5, b6⟩, b7⟩ | ⟨i', hi', h, -⟩
  swap
  · exact absurd h (side h1 (by omega))
  have nn : ∀ {w : Sym2 V → ℝ}, (∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) → ∀ {p q l}, LooksWay G B p q l → 0 ≤ walkWeight w l := fun {_} hw {_ _ _} hl => fanTwoGates_nonneg hw _ hl.chain
  rcases le_total m' m with hmm | hmm
  · -- the first half is given up
    obtain ⟨T, t1, t2, t3, t4⟩ := top hi
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue a1 t1
    obtain ⟨Q, q1, q2, q3⟩ := longRungs_glue m1 c2
    refine ⟨Q, q1, fun v hv => ?_, (q3 _).2 (Or.inl ((m3 _).2 (Or.inr t2))), ?_, fun w hw => ?_⟩
    · rw [q3, m3]
      rcases (mZ v).1 hv with h | h
      · rcases (a3 v).1 h with h | h
        · exact Or.inl (Or.inl h)
        · rcases a5 v h with rfl | ⟨u, u1, u2, rfl⟩
          · exact Or.inl (Or.inl (List.mem_of_mem_getLast? a1.last))
          · exact Or.inr (List.mem_reverse.1 ((b3 _).2 (Or.inr (b6 u (hmm.trans u1) u2))))
      · exact Or.inr h
    · rw [q2, m2, t3, wZ, a4]
      linarith [hh i hi]
    · rw [q2, m2, wZ, a4]
      linarith [t4 w hw, nn hw a2]
  · -- the second half is given up
    obtain ⟨T, t1, t2, t3, t4⟩ := top hi'
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue b1 t1
    obtain ⟨Q, q1, q2, q3⟩ := longRungs_glue c1 (ladders_reverse m1)
    have e2 : ∀ w : Sym2 V → ℝ, walkWeight w (c true n :: R) = walkWeight w L' + walkWeight w S' := fun w => by rw [← looks_reverse, b4]
    refine ⟨Q, q1, fun v hv => ?_, (q3 _).2 (Or.inr (List.mem_reverse.2 ((m3 _).2 (Or.inr t2)))), ?_, fun w hw => ?_⟩
    · rw [q3, List.mem_reverse, m3]
      rcases (mZ v).1 hv with h | h
      · exact Or.inl h
      · rcases (b3 v).1 (List.mem_reverse.2 h) with h | h
        · exact Or.inr (Or.inl h)
        · rcases b5 v h with rfl | ⟨u, u1, u2, rfl⟩
          · exact Or.inr (Or.inl (List.mem_of_mem_getLast? b1.last))
          · exact Or.inl ((a3 _).2 (Or.inr (a6 u (hmm.trans u1) u2)))
    · rw [q2, looks_reverse, m2, t3, wZ, e2]
      linarith [hh i' hi']
    · rw [q2, looks_reverse, m2, wZ, e2]
      linarith [t4 w hw, nn hw b2]

end Insert

/-! ## A tour that turns back at such a node is not short -/

section Turn

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ}

/-- **The condition at a gap** `n + 1`, with the number `ζ`.  `ζ` is at most the four links at the last long-side node `c true (n + 1)` before the gap and in the gap: the rung, the side link to the left, and the two side links of the gap.  And every way from the side `false` to the left neighbour `c true n`
over a rung `i ≤ n` costs more than the side `false` between, by at least `ζ` plus the difference of the rung `n + 1` and the side link `n`. -/
structure FanAnyBlocksStrict (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (n : ℕ) (ζ : ℝ) : Prop where
  lt : n + 1 < K
  pos : 0 < ζ
  rung : ζ ≤ rungsRung c lo (n + 1)
  left : ζ ≤ rungsSide c lo true n
  right : ∀ a, ζ ≤ rungsSide c lo a (n + 1)
  loop : ∀ i ≤ n, ∑ j ∈ Finset.Ico i (n + 1), rungsSide c lo false j + |rungsRung c lo (n + 1) - rungsSide c lo true n| + ζ ≤ rungsRung c lo i + ∑ j ∈ Finset.Ico i n, rungsSide c lo true j

/-- The walk turns back at `c true (n + 1)`: it does not use the long link of the gap behind, and only one of the rung and the side link before. -/
def FanAnyBlocksTurn (c : Bool → ℕ → V) (Z : List V) (n : ℕ) : Prop := longRungsUse c Z (some true, n + 1) = 0 ∧ (longRungsUse c Z (none, n + 1) = 0 ∨ longRungsUse c Z (some true, n) = 0)

/-- **A tour that turns back there can be made shorter by `ζ`.**  The new tour uses no new links but those of the side `false`, the rung and the side link at the node. -/
theorem fanAnyBlocks_turn (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {n : ℕ} {ζ : ℝ} (D : FanAnyBlocksStrict K c lo n ζ) {i₀ i₁ : ℕ} (h0 : i₀ ≤ K) (h1 : i₁ ≤ K) {Z : List V}
    (hZ : ModesTour G B (c false i₀) (c false i₁) Z) (ht : FanAnyBlocksTurn c Z n) :
    ∃ Z', ModesTour G B (c false i₀) (c false i₁) Z' ∧ walkWeight lo Z' + ζ ≤ walkWeight lo Z ∧ ∀ x ∈ oppositeLinks K, x.1 ≠ some false → x ≠ (none, n + 1) → x ≠ (some true, n) → longRungsUse c Z x = 0 → longRungsUse c Z' x = 0 := by
  have hn := D.lt
  have side : ∀ {i i' : ℕ}, i ≤ K → i' ≤ K → c false i ≠ c true i' := fun hi hi' h => absurd (H.inj _ _ _ _ hi hi' h).1 (by simp)
  obtain ⟨g0, ht⟩ := ht
  -- the links at the node
  have nb : ∀ y, modesUse s(c true (n + 1), y) Z ≠ 0 → (y = c false (n + 1) ∧ longRungsUse c Z (none, n + 1) ≠ 0) ∨ (y = c true n ∧ longRungsUse c Z (some true, n) ≠ 0) := fun y hy => by
    have hl := fanTwoGates_link Z hZ.chain hy
    obtain ⟨b, i, hi, rfl⟩ := (H.mem y).1 hl.2.2
    rcases H.link_cases hn.le hi hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl | h⟩
    · refine Or.inl ⟨rfl, ?_⟩
      rw [Sym2.eq_swap] at hy; exact hy
    · exact absurd g0 hy
    · obtain rfl : i = n := by omega
      refine Or.inr ⟨rfl, ?_⟩
      rw [Sym2.eq_swap] at hy; exact hy
  -- the node is cut out
  have cut : ∃ Z₀, LooksWay G B (c false i₀) (c false i₁) Z₀ ∧ (∀ y, y ∈ Z₀ ↔ y ∈ Z ∧ y ≠ c true (n + 1)) ∧ walkWeight lo Z₀ + rungsRung c lo (n + 1) + rungsSide c lo true n ≤ walkWeight lo Z + |rungsRung c lo (n + 1) - rungsSide c lo true n| ∧
      ∀ w : Sym2 V → ℝ, (∀ a b, 0 ≤ w s(a, b)) → walkWeight w Z₀ ≤ walkWeight w Z := by
    obtain ⟨z, l, hz, hl, hl'⟩ : ∃ z, ∃ l : ℝ, (∀ y, modesUse s(c true (n + 1), y) Z ≠ 0 → y = z) ∧ l = lo s(c true (n + 1), z) ∧ (0 < l ∧ rungsRung c lo (n + 1) + rungsSide c lo true n ≤ 2 * l + |rungsRung c lo (n + 1) - rungsSide c lo true n|) := by
      rcases ht with h | h
      · refine ⟨c true n, _, fun y hy => ?_, rfl, ?_⟩
        · rcases nb y hy with ⟨-, h'⟩ | ⟨h', -⟩
          exacts [absurd h h', h']
        · rw [Sym2.eq_swap]
          change 0 < rungsSide c lo true n ∧ _ ≤ 2 * rungsSide c lo true n + _
          exact ⟨hlo _ _ (H.side true (by omega)), by linarith [le_abs_self (rungsRung c lo (n + 1) - rungsSide c lo true n)]⟩
      · refine ⟨c false (n + 1), _, fun y hy => ?_, rfl, ?_⟩
        · rcases nb y hy with ⟨h', -⟩ | ⟨-, h'⟩
          exacts [h', absurd h h']
        · rw [Sym2.eq_swap]
          change 0 < rungsRung c lo (n + 1) ∧ _ ≤ 2 * rungsRung c lo (n + 1) + _
          exact ⟨hlo _ _ (H.rung false hn.le), by linarith [neg_abs_le (rungsRung c lo (n + 1) - rungsSide c lo true n)]⟩
    obtain ⟨Z₀, a1, a2, m, a3, a4⟩ := fanTwoGates_out (looks_way hZ) (side h0 hn.le) (side h1 hn.le) hz
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast a3 ((hZ.mem _).2 (H.node true hn.le))
    refine ⟨Z₀, a1, a2, ?_, fun w hw => ?_⟩
    · have := a4 lo
      rw [← hl] at this
      have := mul_le_mul_of_nonneg_right hm hl'.1.le
      linarith [hl'.2]
    · rw [← a4 w]
      have := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) m)) (hw (c true (n + 1)) z)
      linarith
  obtain ⟨Z₀, a1, a2, a3, a4⟩ := cut
  have hne : c true n ≠ c true (n + 1) := fun h => by have := (H.inj _ _ _ _ (by omega) hn.le h).2; omega
  obtain ⟨Z', b1, b2, b3, b4, b5⟩ := fanAnyBlocks_insert H hlo (show n < K by omega) (h := |rungsRung c lo (n + 1) - rungsSide c lo true n| + ζ) (fun i hi => by linarith [D.loop i hi]) h0 h1 a1 ((a2 _).2 ⟨(hZ.mem _).2 (H.node true (by omega)), hne⟩) fun h => ((a2 _).1 h).2 rfl
  refine ⟨Z', b1.tour fun v hv => ?_, by linarith, fun x hx x1 x2 x3 h => ?_⟩
  · by_cases h : v = c true (n + 1)
    · rw [h]; exact b3
    · exact b2 v ((a2 v).2 ⟨(hZ.mem v).2 hv, h⟩)
  · have mk : ∀ y ∈ oppositeLinks K, y ≠ x → fanTwoGatesMark (oppositeEdge c x) (oppositeEdge c y) = 0 := fun y hy hne => ite_eq_right fun h' => hne (opposite_edge_inj H (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) h')
    have e1 : ∑ j ∈ Finset.range K, rungsSide c (fanTwoGatesMark (oppositeEdge c x)) false j = 0 := Finset.sum_eq_zero fun j hj => mk (some false, j) (opposite_links.2 ⟨(Finset.mem_range.1 hj).le, Or.inr (Finset.mem_range.1 hj)⟩) fun h => x1 (by rw [← h])
    have e2 : rungsRung c (fanTwoGatesMark (oppositeEdge c x)) (n + 1) = 0 := mk (none, n + 1) (opposite_links.2 ⟨hn.le, Or.inl rfl⟩) (Ne.symm x2)
    have e3 : rungsSide c (fanTwoGatesMark (oppositeEdge c x)) true n = 0 := mk (some true, n) (opposite_links.2 ⟨by omega, Or.inr (by omega)⟩) (Ne.symm x3)
    have q := (b5 (fanTwoGatesMark (oppositeEdge c x)) fun a b _ => fanTwoGates_mark _ _).trans (add_le_add (add_le_add (add_le_add (a4 (fanTwoGatesMark (oppositeEdge c x)) fun a b => fanTwoGates_mark _ _) le_rfl) le_rfl) le_rfl)
    rw [e1, e2, e3, fanTwoGates_use, fanTwoGates_use] at q
    have h' : modesUse (oppositeEdge c x) Z = 0 := h
    rw [h'] at q
    have : (modesUse (oppositeEdge c x) Z' : ℝ) ≤ 0 := by simpa using q
    exact Nat.le_zero.1 (by exact_mod_cast this)

/-- **All such nodes at once.** -/
theorem fanAnyBlocks_turns (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {ζ : ℕ → ℝ} {i₀ i₁ : ℕ} (h0 : i₀ ≤ K) (h1 : i₁ ≤ K) (S : Finset ℕ) : (∀ n ∈ S, FanAnyBlocksStrict K c lo n (ζ n)) → (∀ n ∈ S, n + 1 ∉ S) →
    ∀ Z, ModesTour G B (c false i₀) (c false i₁) Z → (∀ n ∈ S, FanAnyBlocksTurn c Z n) → ∃ Z', ModesTour G B (c false i₀) (c false i₁) Z' ∧ walkWeight lo Z' + ∑ n ∈ S, ζ n ≤ walkWeight lo Z := by
  induction S using Finset.induction_on with
  | empty => exact fun _ _ Z hZ _ => ⟨Z, hZ, by simp⟩
  | insert n S hn ih =>
    intro h2 h3 Z hZ ht
    obtain ⟨Z₁, a1, a2, a3⟩ := fanAnyBlocks_turn H hlo (h2 n (Finset.mem_insert_self _ _)) h0 h1 hZ (ht n (Finset.mem_insert_self _ _))
    obtain ⟨Z₂, b1, b2⟩ := ih (fun k hk => h2 k (Finset.mem_insert_of_mem hk)) (fun k hk h => h3 k (Finset.mem_insert_of_mem hk) (Finset.mem_insert_of_mem h)) Z₁ a1 fun k hk => by
      have hk' := (h2 k (Finset.mem_insert_of_mem hk)).lt
      have n1 : k ≠ n := fun h => hn (h ▸ hk)
      have n2 : k + 1 ≠ n := fun h => h3 k (Finset.mem_insert_of_mem hk) (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨t1, t2⟩ := ht k (Finset.mem_insert_of_mem hk)
      refine ⟨a3 _ (opposite_links.2 ⟨hk'.le, Or.inr hk'⟩) (by simp) (by simp) (by simpa using n2) t1, t2.imp (fun h => ?_) fun h => ?_⟩
      · exact a3 _ (opposite_links.2 ⟨hk'.le, Or.inl rfl⟩) (by simp) (by simpa using n1) (by simp) h
      · exact a3 _ (opposite_links.2 ⟨by omega, Or.inr (by omega)⟩) (by simp) (by simp) (by simpa using n1) h
    exact ⟨Z₂, b1, by rw [Finset.sum_insert hn]; linarith⟩

/-- **Two tours that do not turn back at the node share one of the four links** at the node and in the gap. -/
theorem fanAnyBlocks_common (H : RungsLadder G B K c) {g e : V} {n : ℕ} (hn : n + 1 < K) {P Z : List V} (hP : ModesTour G B g e P) (hZ : ModesTour G B g e Z) (p : ¬ FanAnyBlocksTurn c P n) (z : ¬ FanAnyBlocksTurn c Z n) :
    ∃ y, (y = (none, n + 1) ∨ y = (some true, n) ∨ ∃ a, y = (some a, n + 1)) ∧ longRungsUse c P y ≠ 0 ∧ longRungsUse c Z y ≠ 0 := by
  have F : ∀ {Q}, ModesTour G B g e Q → longRungsUse c Q (none, n + 1) = 0 → longRungsUse c Q (some true, n) = 0 → longRungsUse c Q (some false, n + 1) = 0 → False := fun {Q} hQ q1 q2 q3 => by
    have := longRungs_cut H (fun a i => i ≤ n + 1 ∧ ¬ (a = true ∧ i = n + 1)) hQ (fun x hx => ?_) (a := false) (b := false) (i := 0) (k := K) (Nat.zero_le _) le_rfl
    · have h : K ≤ n + 1 := (this.1 ⟨Nat.zero_le _, by simp⟩).1
      omega
    · obtain ⟨hx1, hx2⟩ := opposite_mem_cut.1 hx
      obtain ⟨x, j⟩ := x
      rcases x with _ | _ | _
      · by_cases h : j = n + 1
        · subst h; exact q1
        · exact absurd (by simp only [oppositeTail, oppositeHead]; constructor <;> rintro ⟨h1, -⟩ <;> exact ⟨h1, fun h' => h h'.2⟩) hx2
      · by_cases h : j = n + 1
        · subst h; exact q3
        · exact absurd (by simp only [oppositeTail, oppositeHead]; simp; omega) hx2
      · by_cases h : j = n
        · subst h; exact q2
        · exact absurd (by simp only [oppositeTail, oppositeHead]; simp; omega) hx2
  have gap : ∀ {Q}, ModesTour G B g e Q → longRungsUse c Q (some true, n + 1) = 0 → longRungsUse c Q (some false, n + 1) ≠ 0 := fun {Q} hQ q => by
    obtain ⟨a, ha⟩ := longRungs_gap H hQ hn
    cases a
    exacts [ha, absurd q ha]
  simp only [FanAnyBlocksTurn, not_and_or, not_or] at p z
  by_contra hc
  push Not at hc
  have h1 := hc (none, n + 1) (Or.inl rfl)
  have h2 := hc (some true, n) (Or.inr (Or.inl rfl))
  have h3 := hc (some true, n + 1) (Or.inr (Or.inr ⟨true, rfl⟩))
  have h4 := hc (some false, n + 1) (Or.inr (Or.inr ⟨false, rfl⟩))
  rcases p with p | ⟨p1, p2⟩
  · have z' := h3 p
    have z4 := gap hZ z'
    rcases z with z | ⟨z1, z2⟩
    · exact z z'
    · exact F hP (by_contra fun h => z1 (h1 h)) (by_contra fun h => z2 (h2 h)) (by_contra fun h => z4 (h4 h))
  · by_cases p3 : longRungsUse c P (some true, n + 1) = 0
    · exact F hZ (h1 p1) (h2 p2) (h4 (gap hP p3))
    · have z' := h3 p3
      rcases z with z | ⟨z1, -⟩
      · exact z z'
      · exact z1 (h1 p1)

end Turn

/-! ## The gain -/

section Gain

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- **One fixed walk gains at all gaps with the condition.**  `P` is a walk of least lower weight between two nodes of the side `false`; no two of the gaps follow each other.  Nothing is asked of the other gaps, of their number, or of the lengths of the blocks. -/
theorem fanAnyBlocks_fixed (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {ζ : ℕ → ℝ} {i₀ i₁ : ℕ} (h0 : i₀ ≤ K) (h1 : i₁ ≤ K) (Ψ : Finset ℕ) (h2 : ∀ n ∈ Ψ, FanAnyBlocksStrict K c lo n (ζ n)) (h3 : ∀ n ∈ Ψ, n + 1 ∉ Ψ)
    {P : List V} (hP : ModesTour G B (c false i₀) (c false i₁) P) (hmin : ∀ Q, ModesTour G B (c false i₀) (c false i₁) Q → walkWeight lo P ≤ walkWeight lo Q) {w : Sym2 V → ℝ} (hw : ChordsOk G B lo θ w) {Z : List V} (hZ : ModesTour G B (c false i₀) (c false i₁) Z) :
    walkWeight w P + (θ - 1) * ∑ n ∈ Ψ, ζ n ≤ θ * walkWeight w Z := by
  classical
  have hP' : ∀ n ∈ Ψ, ¬ FanAnyBlocksTurn c P n := fun n hn h => by
    obtain ⟨Q, q1, q2, -⟩ := fanAnyBlocks_turn H hlo (h2 n hn) h0 h1 hP h
    linarith [hmin Q q1, (h2 n hn).pos]
  obtain ⟨Z', z1, z2⟩ := fanAnyBlocks_turns H hlo h0 h1 (Ψ.filter fun n => FanAnyBlocksTurn c Z n) (fun n hn => h2 n (Finset.mem_filter.1 hn).1) (fun n hn h => h3 n (Finset.mem_filter.1 hn).1 (Finset.mem_filter.1 h).1) Z hZ fun n hn => (Finset.mem_filter.1 hn).2
  have hcmp := (add_le_add (hmin Z' z1) le_rfl).trans z2
  set O := Ψ.filter fun n => ¬ FanAnyBlocksTurn c Z n with hO
  have hsplit := Finset.sum_filter_add_sum_filter_not Ψ (fun n => FanAnyBlocksTurn c Z n) ζ
  -- the shared links
  have hy : ∀ n, ∃ y : Option Bool × ℕ, n ∈ O → (y = (none, n + 1) ∨ y = (some true, n) ∨ ∃ a, y = (some a, n + 1)) ∧ longRungsUse c P y ≠ 0 ∧ longRungsUse c Z y ≠ 0 := fun n => by
    by_cases hn : n ∈ O
    · obtain ⟨n1, n2⟩ := Finset.mem_filter.1 hn
      obtain ⟨y, hy⟩ := fanAnyBlocks_common H (h2 n n1).lt hP hZ (hP' n n1) n2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨(none, 0), fun h => absurd h hn⟩
  choose y hy using hy
  have ymem : ∀ n ∈ O, y n ∈ oppositeLinks K ∧ ζ n ≤ lo (oppositeEdge c (y n)) := fun n hn => by
    have D := h2 n (Finset.mem_filter.1 hn).1
    have := D.lt
    rcases (hy n hn).1 with h | h | ⟨a, h⟩ <;> rw [h]
    · exact ⟨opposite_links.2 ⟨by omega, Or.inl rfl⟩, D.rung⟩
    · exact ⟨opposite_links.2 ⟨by omega, Or.inr (by omega)⟩, D.left⟩
    · exact ⟨opposite_links.2 ⟨by omega, Or.inr (by omega)⟩, D.right a⟩
  have yinj : ∀ n ∈ O, ∀ k ∈ O, y n = y k → n = k := fun n hn k hk h => by
    have n1 := h3 n (Finset.mem_filter.1 hn).1
    have k1 := h3 k (Finset.mem_filter.1 hk).1
    have n2 := (Finset.mem_filter.1 hn).1
    have k2 := (Finset.mem_filter.1 hk).1
    have nk : k ≠ n + 1 := fun h => n1 (h ▸ k2)
    have kn : n ≠ k + 1 := fun h => k1 (h ▸ n2)
    rcases (hy n hn).1 with h' | h' | ⟨a, h'⟩ <;> rcases (hy k hk).1 with h'' | h'' | ⟨b, h''⟩ <;> rw [h', h''] at h <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h <;> omega
  -- the account
  set t : Option Bool × ℕ → ℝ := fun x => θ * ((longRungsUse c Z x : ℝ) * (w (oppositeEdge c x) - lo (oppositeEdge c x))) + (longRungsUse c P x : ℝ) * (θ * lo (oppositeEdge c x) - w (oppositeEdge c x)) with ht
  have ok : ∀ x ∈ oppositeLinks K, lo (oppositeEdge c x) ≤ w (oppositeEdge c x) ∧ w (oppositeEdge c x) ≤ θ * lo (oppositeEdge c x) := fun x hx => hw _ _ (fanLightBlocks_link H hx)
  have t0 : ∀ x ∈ oppositeLinks K, 0 ≤ t x := fun x hx =>
    add_nonneg (mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (ok x hx).1))) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (ok x hx).2))
  have t1 : ∀ n ∈ O, (θ - 1) * ζ n ≤ t (y n) := fun n hn => by
    obtain ⟨m1, m2⟩ := ymem n hn
    obtain ⟨-, u1, u2⟩ := hy n hn
    have c1 : (1 : ℝ) ≤ longRungsUse c P (y n) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 u1
    have c2 : (1 : ℝ) ≤ longRungsUse c Z (y n) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 u2
    obtain ⟨o1, o2⟩ := ok _ m1
    have a1 := mul_le_mul_of_nonneg_right c1 (sub_nonneg.2 o2)
    have a2 := mul_le_mul_of_nonneg_right c2 (sub_nonneg.2 o1)
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ θ)
    have a4 := mul_le_mul_of_nonneg_left m2 (sub_nonneg.2 hθ)
    have a5 := mul_le_mul_of_nonneg_left o1 (sub_nonneg.2 hθ)
    simp only [ht]
    linarith
  have t2 : (θ - 1) * ∑ n ∈ O, ζ n ≤ ∑ x ∈ oppositeLinks K, t x := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum t1).trans ?_
    rw [← Finset.sum_image (f := t) (g := y) fun n hn k hk h => yinj n hn k hk h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx; exact (ymem n hn).1) fun x hx _ => t0 x hx
  have hsum : ∑ x ∈ oppositeLinks K, t x = θ * walkWeight w Z - θ * walkWeight lo Z + θ * walkWeight lo P - walkWeight w P := by
    rw [fanUnevenGates_weight H w hZ, fanUnevenGates_weight H lo hZ, fanUnevenGates_weight H lo hP, fanUnevenGates_weight H w hP, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ht]; ring
  have s0 : 0 ≤ ∑ n ∈ Ψ.filter (fun n => FanAnyBlocksTurn c Z n), ζ n := Finset.sum_nonneg fun n hn => (h2 n (Finset.mem_filter.1 hn).1).pos.le
  have := mul_le_mul_of_nonneg_left hcmp (by linarith : 0 ≤ θ)
  rw [← hsplit]
  linarith

/-- **Gaps with light ways on both sides, blocks of any length.**  At each gap of `A` the two nodes before the gap are joined by a way of at most `1/500` of its shorter side link, and so are the two nodes behind it.  One plan gains half of all these links.  The ways are of any kind and of any number of links;
nothing is asked of the other gaps or of the lengths of the blocks. -/
theorem fanAnyBlocks_light [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {g e : V} (hg : g ∈ B) (he : e ∈ B) (A : Finset ℕ) (hA : A ⊆ Finset.range K)
    (hl : ∀ j ∈ A, ∀ i, i = j ∨ i = j + 1 → ∃ T, LooksWay G B (c false i) (c true i) T ∧ 500 * walkWeight lo T ≤ fanTwoGatesMin c lo j) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w (W w) + (∑ j ∈ A, fanTwoGatesMin c lo j) / 2 ≤ θ * walkWeight w Z := by
  classical
  obtain ⟨a₀, i₀, hi₀, rfl⟩ := (H.mem g).1 hg
  obtain ⟨b₀, k₀, hk₀, rfl⟩ := (H.mem e).1 he
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H a₀ b₀ hi₀ hk₀) hlo
  set m := fanTwoGatesMin c lo with hm
  have mle : ∀ a j, m j ≤ lo (oppositeEdge c (some a, j)) := fun a j => fanTwoGates_min_le c lo a j
  have m0 : ∀ j ∈ A, 0 < m j := fun j hj => lt_min (hlo _ _ (H.side false (Finset.mem_range.1 (hA hj)))) (hlo _ _ (H.side true (Finset.mem_range.1 (hA hj))))
  obtain ⟨Cl, hCl⟩ : ∃ Cl : Option Bool × ℕ → Finset (Option Bool × ℕ), ∀ x, Cl x = match x with
      | (none, _) => ∅
      | (some a, j) => if j ∈ A then {(some !a, j)} else ∅ := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Option Bool × ℕ → ℝ, ∀ x, d x = match x with
      | (none, _) => 0
      | (some _, j) => if j ∈ A then m j / 250 else 0 := ⟨_, fun _ => rfl⟩
  have dn : ∀ j, d (none, j) = 0 := fun j => hd _
  have ds : ∀ a, ∀ j ∈ A, d (some a, j) = m j / 250 := fun a j hj => (hd _).trans (ite_eq_left hj)
  have do' : ∀ a j, j ∉ A → d (some a, j) = 0 := fun a j hj => (hd _).trans (ite_eq_right hj)
  have Cs : ∀ a, ∀ j ∈ A, Cl (some a, j) = {(some !a, j)} := fun a j hj => (hCl _).trans (ite_eq_left hj)
  have d0 : ∀ x, 0 ≤ d x := fun x => by
    obtain ⟨_ | a, j⟩ := x
    · rw [dn]
    · by_cases hj : j ∈ A
      · rw [ds a j hj]; linarith [m0 j hj]
      · rw [do' a j hj]
  have way : ∀ j ∈ A, ∀ i, i = j ∨ i = j + 1 → ∀ a, ∃ T, LooksWay G B (c a i) (c (!a) i) T ∧ θ * walkWeight lo T ≤ m j / 250 := fun j hj i hi a => by
    obtain ⟨T, t1, t2⟩ := hl j hj i hi
    have t0 := fanLadders_nonneg hlo t1.chain
    have := mul_le_mul_of_nonneg_right h2 t0
    cases a
    · exact ⟨T, t1, by linarith⟩
    · exact ⟨_, ladders_reverse t1, by rw [looks_reverse]; linarith⟩
  obtain ⟨W, w1, w2, w3⟩ := fanLightBlocks_ledger H (by linarith : 1 ≤ θ) hlo Cl d (fun x => 6 * d x) (fun x _ => d0 x) (fun x hx y hy => by
      obtain ⟨_ | a, j⟩ := x
      · rw [hCl] at hy; exact absurd hy (Finset.notMem_empty _)
      · by_cases hj : j ∈ A
        · rw [Cs a j hj, Finset.mem_singleton] at hy
          subst hy
          have hjK := Finset.mem_range.1 (hA hj)
          obtain ⟨T, t1, t2⟩ := way j hj j (Or.inl rfl) a
          obtain ⟨T', t3, t4⟩ := way j hj (j + 1) (Or.inr rfl) a
          rw [ds a j hj]
          exact ⟨_, _, _, _, T, T', rfl, rfl, H.side a hjK, H.side (!a) hjK, t1, t3, t2, t4⟩
        · have : Cl (some a, j) = ∅ := (hCl _).trans (ite_eq_right hj)
          rw [this] at hy; exact absurd hy (Finset.notMem_empty _)) (fun x _ => by
      have : ((Cl x).card : ℝ) ≤ 1 := by
        obtain ⟨_ | a, j⟩ := x
        · rw [hCl]; simp
        · by_cases hj : j ∈ A
          · rw [Cs a j hj]; simp
          · rw [show Cl (some a, j) = ∅ from (hCl _).trans (ite_eq_right hj)]; simp
      have := mul_le_mul_of_nonneg_right this (d0 x)
      linarith) hP hmin
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  obtain ⟨X, x1, x2, x3, x4⟩ := w3 w hw Z hZ
  refine le_trans (add_le_add le_rfl ?_) x1
  rw [fanUnevenGates_sum]
  have r0 : 0 ≤ ∑ i ∈ Finset.range (K + 1), X (none, i) := Finset.sum_nonneg fun i hi => by
    have := x2 (none, i) (opposite_links.2 ⟨by have := Finset.mem_range.1 hi; omega, Or.inl rfl⟩)
    rw [dn] at this; linarith
  have s0 : ∀ j ∈ Finset.range K, (if j ∈ A then m j / 2 else 0) ≤ X (some false, j) + X (some true, j) := fun j hj => by
    have hjK := Finset.mem_range.1 hj
    have mem : ∀ a : Bool, (some a, j) ∈ oppositeLinks K := fun a => opposite_links.2 ⟨hjK.le, Or.inr hjK⟩
    have b1 := x2 _ (mem false)
    have b2 := x2 _ (mem true)
    split_ifs with hjA
    · obtain ⟨a, ha⟩ := longRungs_gap H hP hjK
      obtain ⟨b, hb⟩ := longRungs_gap H hZ hjK
      have hm0 := m0 j hjA
      have big : ∀ a, 2 / 3 * m j ≤ (θ - 1) * lo (oppositeEdge c (some a, j)) := fun a => mul_le_mul (by linarith) (mle a j) hm0.le (by linarith)
      rw [ds _ j hjA] at b1 b2
      by_cases hab : b = a
      · subst hab
        have q := x3 _ (mem b) ha hb
        rw [ds _ j hjA] at q
        have := big b
        cases b <;> linarith
      · obtain rfl : b = !a := (show ∀ a b : Bool, ¬ b = a → b = !a by decide) a b hab
        have q := x4 _ (mem a) _ (mem !a) (by rw [Cs a j hjA]; simp) (by rw [Cs _ j hjA]; simp) ha hb
        rw [ds _ j hjA, ds _ j hjA] at q
        have := big a
        cases a <;> simp only [Bool.not_false, Bool.not_true] at q <;> linarith
    · rw [do' _ j hjA] at b1 b2; linarith
  have s1 := Finset.sum_le_sum s0
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hA, ← Finset.sum_div] at s1
  linarith

end Gain

/-! ## The class, and the ratio -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- **Ladders with blocks of any length between the gaps that matter.**  `g` and `e` are any two nodes of the side `false`.  A gap that matters is in `A`, if the two nodes before it and the two nodes behind it are joined by ways of at most `1/500` of its shorter side link; or it is the gap `n + 1` with `n ∈ Ψ` and
`FanAnyBlocksStrict`, no two of these next to each other.  The side `false` is together at most `D` times what these gaps give.  Nothing is asked of the number of gaps or of the lengths of the blocks. -/
def FanAnyBlocks (D : ℝ) (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (i₀ i₁ : ℕ) (A Ψ : Finset ℕ) (ζ : ℕ → ℝ), RungsLadder G B K c ∧ i₀ ≤ K ∧ i₁ ≤ K ∧ g = c false i₀ ∧ e = c false i₁ ∧ A ⊆ Finset.range K ∧
    (∀ j ∈ A, ∀ i, i = j ∨ i = j + 1 → ∃ T, LooksWay G B (c false i) (c true i) T ∧ 500 * walkWeight lo T ≤ fanTwoGatesMin c lo j) ∧ (∀ n ∈ Ψ, FanAnyBlocksStrict K c lo n (ζ n)) ∧ (∀ n ∈ Ψ, n + 1 ∉ Ψ) ∧
    ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ D * (∑ j ∈ A, fanTwoGatesMin c lo j + ∑ n ∈ Ψ, ζ n)

/-- **A plan with ratio `θ - η`** for every `η ≤ 1 / (4 · 10³¹ D)`. -/
theorem FanAnyBlocks.plan [Fintype V] [DecidableEq V] {D : ℝ} (hD : 1 ≤ D) (h : FanAnyBlocks D G B lo g e) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {η : ℝ} (hη : η * (4 * 10 ^ 31 * D) ≤ 1) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  obtain ⟨K, c, i₀, i₁, A, Ψ, ζ, H, hi₀, hi₁, rfl, rfl, hA, hl, a1, a2, hs⟩ := h
  have hg := H.node false hi₀
  have he := H.node false hi₁
  have sA : 0 ≤ ∑ j ∈ A, fanTwoGatesMin c lo j := Finset.sum_nonneg fun j hj => le_min (hlo _ _ (H.side false (Finset.mem_range.1 (hA hj)))).le (hlo _ _ (H.side true (Finset.mem_range.1 (hA hj)))).le
  have sΨ : 0 ≤ ∑ n ∈ Ψ, ζ n := Finset.sum_nonneg fun n hn => (a1 n hn).pos.le
  have key : ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false i₀) (c false i₁) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i₀) (c false i₁) Z →
      walkWeight w (W w) + (∑ j ∈ A, fanTwoGatesMin c lo j + ∑ n ∈ Ψ, ζ n) / 4 ≤ θ * walkWeight w Z := by
    rcases le_total (∑ n ∈ Ψ, ζ n) (∑ j ∈ A, fanTwoGatesMin c lo j) with h | h
    · obtain ⟨W, w1, w2, w3⟩ := fanAnyBlocks_light H h1 h2 hlo hg he A hA hl
      exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ]⟩
    · obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H false false hi₀ hi₁) hlo
      refine ⟨fun _ => P, modes_online_const P, fun _ => hP, fun w hw Z hZ => ?_⟩
      have := fanAnyBlocks_fixed H (by linarith : 1 ≤ θ) hlo hi₀ hi₁ Ψ a1 a2 hP hmin hw hZ
      have := mul_le_mul_of_nonneg_right (show 2 / 3 ≤ θ - 1 by linarith) sΨ
      linarith
  obtain ⟨W, w1, w2, w3⟩ := key
  exact fanThroughGates_finish H h1 h2 hlo hg he (D := 4 * D) (by linarith) (by linarith) w1 w2 w3 (by linarith)

/-- **The ratio on the class**: at most `min(ϑ, 2) - 1 / (4 · 10³¹ D)` for `5/3 ≤ ϑ ≤ 2`. -/
theorem fanAnyBlocks_ratio {D : ℝ} (hD : 1 ≤ D) {I : Instance} (h : FanAnyBlocks D I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (4 * 10 ^ 31 * D))) I ≤ min I.known.vartheta 2 - 1 / (4 * 10 ^ 31 * D) :=
  fanManyGates_rule h2 ((div_lt_one (by linarith)).2 (by linarith)) (h.plan hD h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (le_of_eq (one_div_mul_cancel (by linarith))))

end Ratio

/-! ## Geometric fans, any number of them, each of any length -/

section Fans

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ}

/-- **`N` geometric fans in a row.**  Fan `b` has the columns `p b, …, p b + m b + 1` and `m b + 1 ≥ 1` light gaps; behind it comes a heavy gap with the short link `μ b`.  The rungs of a fan are `1, q, q², …`, its long links `q, q², …`; its short links are together at most `1/2` and at most `μ b`.  The last column has
the rung `1`.  The lengths `m b` and the heavy gaps `μ b` are arbitrary and may all be different. -/
structure FanAnyBlocksFans (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (N : ℕ) (p m : ℕ → ℕ) (q : ℝ) (μ : ℕ → ℝ) : Prop where
  first : p 0 = 0
  step : ∀ b, p (b + 1) = p b + m b + 2
  last : p N = K
  one_le : 1 ≤ q
  le_three : q ≤ 3
  rung : ∀ b < N, ∀ i ≤ m b + 1, rungsRung c lo (p b + i) = q ^ i
  rung_last : rungsRung c lo K = 1
  long : ∀ b < N, ∀ i ≤ m b, rungsSide c lo true (p b + i) = q ^ (i + 1)
  gap : ∀ b < N, rungsSide c lo false (p b + m b + 1) = μ b
  gap_long : ∀ b < N, μ b ≤ rungsSide c lo true (p b + m b + 1)
  light : ∀ b < N, 2 * ∑ j ∈ Finset.Ico (p b) (p b + m b + 1), rungsSide c lo false j ≤ 1
  light_gap : ∀ b < N, ∑ j ∈ Finset.Ico (p b) (p b + m b + 1), rungsSide c lo false j ≤ μ b

/-- **Item (1): these ladders are in the class with one absolute constant.** -/
theorem fanAnyBlocks_fans {N : ℕ} {p m : ℕ → ℕ} {q : ℝ} {μ : ℕ → ℝ} (H : RungsLadder G B K c) (F : FanAnyBlocksFans K c lo N p m q μ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {i₀ i₁ : ℕ} (h0 : i₀ ≤ K) (h1 : i₁ ≤ K) :
    FanAnyBlocks 25000 G B lo (c false i₀) (c false i₁) := by
  classical
  have mono : Monotone p := monotone_nat_of_le_succ fun b => by rw [F.step]; omega
  have pK : ∀ b < N, p b + m b + 2 ≤ K := fun b hb => by rw [← F.step, ← F.last]; exact mono hb
  have far : ∀ {b b'}, b < b' → p b + m b + 2 ≤ p b' := fun {b b'} h => by rw [← F.step]; exact mono h
  have q0 : 0 < q := by linarith [F.one_le]
  have pow1 : ∀ i, 1 ≤ q ^ i := fun i => one_le_pow₀ F.one_le
  have pos : ∀ a, ∀ j < K, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have μ0 : ∀ b < N, 0 < μ b := fun b hb => by rw [← F.gap b hb]; exact pos _ _ (by have := pK b hb; omega)
  have find : ∀ M ≤ N, ∀ i < p M, ∃ b < M, ∃ s ≤ m b + 1, i = p b + s := fun M => by
    induction M with
    | zero => intro _ i hi; rw [F.first] at hi; omega
    | succ M ih =>
      intro hM i hi
      by_cases h : i < p M
      · obtain ⟨b, hb, s, hs, e⟩ := ih (by omega) i h
        exact ⟨b, by omega, s, hs, e⟩
      · rw [F.step] at hi
        exact ⟨M, by omega, i - p M, by omega, by omega⟩
  have short : ∀ b < N, ∀ j, p b ≤ j → j < p b + m b + 1 → rungsSide c lo false j ≤ 1 := fun b hb j j1 j2 => by
    have a : rungsSide c lo false j ≤ ∑ j ∈ Finset.Ico (p b) (p b + m b + 1), rungsSide c lo false j := Finset.single_le_sum (f := fun j => rungsSide c lo false j) (fun i hi => (pos false i (by have := (Finset.mem_Ico.1 hi).2; have := pK b hb; omega)).le) (Finset.mem_Ico.2 ⟨j1, j2⟩)
    have := F.light b hb
    have := pos false j (by have := pK b hb; omega)
    linarith
  have order : ∀ j < K, rungsSide c lo false j ≤ rungsSide c lo true j := fun j hj => by
    obtain ⟨b, hb, s, hs, rfl⟩ := find N le_rfl j (by rw [F.last]; exact hj)
    by_cases h : s = m b + 1
    · subst h
      rw [← add_assoc, F.gap b hb]; exact F.gap_long b hb
    · rw [F.long b hb s (by omega)]
      exact (short b hb _ (by omega) (by omega)).trans (pow1 _)
  have rung1 : ∀ i < K, 1 ≤ rungsRung c lo i := fun i hi => by
    obtain ⟨b, hb, s, hs, rfl⟩ := find N le_rfl i (by rw [F.last]; exact hi)
    rw [F.rung b hb s hs]; exact pow1 _
  have gmin : ∀ b < N, fanTwoGatesMin c lo (p b + m b + 1) = μ b := fun b hb => by
    rw [fanTwoGatesMin, F.gap b hb]; exact min_eq_left (F.gap_long b hb)
  -- the way over the long side
  have geo : ∀ b < N, ∀ s ≤ m b, q ^ m b ≤ q ^ s + ∑ j ∈ Finset.Ico (p b + s) (p b + m b), rungsSide c lo true j := fun b hb s hs => by
    have nn : ∀ j ∈ Finset.Ico (p b + s) (p b + m b), 0 ≤ rungsSide c lo true j := fun j hj => (pos true j (by have := (Finset.mem_Ico.1 hj).2; have := pK b hb; omega)).le
    rcases hs.eq_or_lt with rfl | h
    · linarith [Finset.sum_nonneg nn]
    · have a := Finset.single_le_sum nn (Finset.mem_Ico.2 ⟨show p b + s ≤ p b + (m b - 1) by omega, by omega⟩)
      rw [F.long b hb _ (by omega), show m b - 1 + 1 = m b by omega] at a
      linarith [pow1 s]
  have ζ' : ∀ b < N, min (rungsRung c lo (p b + m b) / 2) (rungsSide c lo false (p b + m b + 1)) = min (q ^ m b / 2) (μ b) := fun b hb => by
    rw [F.rung b hb _ (by omega), F.gap b hb]
  have strict : ∀ b < N, FanAnyBlocksStrict K c lo (p b + m b) (min (rungsRung c lo (p b + m b) / 2) (rungsSide c lo false (p b + m b + 1))) := fun b hb => by
    have hK := pK b hb
    have e1 : rungsRung c lo (p b + m b + 1) = q ^ (m b + 1) := F.rung b hb (m b + 1) le_rfl
    have e2 := F.long b hb (m b) le_rfl
    have le1 : q ^ m b / 2 ≤ q ^ (m b + 1) := by
      have := mul_le_mul_of_nonneg_left F.one_le (zero_le_one.trans (pow1 (m b)))
      rw [pow_succ]; linarith [pow1 (m b)]
    rw [ζ' b hb]
    refine ⟨by omega, lt_min (by linarith [pow1 (m b)]) (μ0 b hb), ?_, ?_, fun a => ?_, fun i hi => ?_⟩
    · rw [e1]; exact (min_le_left _ _).trans le1
    · rw [e2]; exact (min_le_left _ _).trans le1
    · refine (min_le_right _ _).trans ?_
      cases a
      exacts [(F.gap b hb).ge, F.gap_long b hb]
    · rw [e1, e2, sub_self, abs_zero, add_zero]
      have z := min_le_left (q ^ m b / 2) (μ b)
      have l := F.light b hb
      have p1 := pow1 (m b)
      by_cases h : p b ≤ i
      · obtain ⟨s, rfl⟩ : ∃ s, i = p b + s := ⟨i - p b, by omega⟩
        have g := geo b hb s (by omega)
        have t : ∑ j ∈ Finset.Ico (p b + s) (p b + m b + 1), rungsSide c lo false j ≤ ∑ j ∈ Finset.Ico (p b) (p b + m b + 1), rungsSide c lo false j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega)) fun j hj _ => (pos false j (by have := (Finset.mem_Ico.1 hj).2; omega)).le
        rw [F.rung b hb s (by omega)]
        linarith
      · have g := geo b hb 0 (Nat.zero_le _)
        rw [pow_zero, add_zero] at g
        have t : ∑ j ∈ Finset.Ico i (p b), rungsSide c lo false j ≤ ∑ j ∈ Finset.Ico i (p b), rungsSide c lo true j := Finset.sum_le_sum fun j hj => order j (by have := (Finset.mem_Ico.1 hj).2; omega)
        rw [← Finset.sum_Ico_consecutive _ (show i ≤ p b by omega) (show p b ≤ p b + m b + 1 by omega), ← Finset.sum_Ico_consecutive _ (show i ≤ p b by omega) (show p b ≤ p b + m b by omega)]
        linarith [rung1 i (by omega)]
  -- the two kinds of gaps
  set I := (Finset.range N).filter fun b => 500 * q ^ (m b + 1) ≤ μ b with hI
  set J := (Finset.range N).filter fun b => ¬ 500 * q ^ (m b + 1) ≤ μ b with hJ
  have inj : ∀ d, d ≤ 1 → ∀ b b', p b + m b + d = p b' + m b' + d → b = b' := fun d _ b b' h => by
    rcases lt_trichotomy b b' with h' | h' | h'
    · have := far h'; omega
    · exact h'
    · have := far h'; omega
  refine ⟨K, c, i₀, i₁, I.image fun b => p b + m b + 1, J.image fun b => p b + m b, fun i => min (rungsRung c lo i / 2) (rungsSide c lo false (i + 1)), H, h0, h1, rfl, rfl, fun j hj => ?_, fun j hj i hi => ?_, fun n hn => ?_, fun n hn h => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
    have := pK b (Finset.mem_range.1 (Finset.mem_filter.1 hb).1)
    exact Finset.mem_range.2 (by omega)
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    have b1 := Finset.mem_range.1 b1
    have hK := pK b b1
    refine ⟨_, rungs_pair (H.rung false (show i ≤ K by omega)), ?_⟩
    rw [rungs_pair_weight, gmin b b1]
    change 500 * rungsRung c lo i ≤ _
    rcases hi with rfl | rfl
    · rw [add_assoc, F.rung b b1 _ le_rfl]; exact b2
    · have : rungsRung c lo (p b + m b + 1 + 1) = 1 := by
        rw [show p b + m b + 1 + 1 = p (b + 1) by rw [F.step]]
        rcases Nat.lt_or_ge (b + 1) N with h | h
        · simpa using F.rung (b + 1) h 0 (Nat.zero_le _)
        · rw [show b + 1 = N by omega, F.last]; exact F.rung_last
      rw [this]
      linarith [pow1 (m b + 1)]
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hn
    exact strict b (Finset.mem_range.1 (Finset.mem_filter.1 hb).1)
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨b', hb', h⟩ := Finset.mem_image.1 h
    rcases lt_trichotomy b b' with h' | rfl | h'
    · have := far h'; omega
    · omega
    · have := far h'; omega
  · have total : ∀ M ≤ N, ∑ j ∈ Finset.range (p M), rungsSide c lo false j ≤ ∑ b ∈ Finset.range M, 2 * μ b := fun M => by
      induction M with
      | zero => intro _; rw [F.first]; simp
      | succ M ih =>
        intro hM
        rw [Finset.sum_range_succ, F.step, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (p M)) (show p M ≤ p M + m M + 2 by omega), Finset.sum_Ico_succ_top (show p M ≤ p M + m M + 1 by omega), F.gap M hM, ← Finset.range_eq_Ico]
        linarith [ih (by omega), F.light_gap M hM]
    have t := total N le_rfl
    rw [F.last] at t
    rw [Finset.sum_image fun b _ b' _ h => inj 1 le_rfl b b' h, Finset.sum_image (g := fun b => p b + m b) fun b _ b' _ h => inj 0 zero_le_one b b' h]
    refine t.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun b => 500 * q ^ (m b + 1) ≤ μ b), mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun b hb => ?_) (Finset.sum_le_sum fun b hb => ?_)
    · have b1 := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
      rw [gmin b b1]; linarith [μ0 b b1]
    · obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      have b1 := Finset.mem_range.1 b1
      rw [ζ' b b1]
      have := mul_le_mul_of_nonneg_left F.le_three (zero_le_one.trans (pow1 (m b)))
      rw [not_le, pow_succ] at b2
      have := μ0 b b1
      rcases min_choice (q ^ m b / 2) (μ b) with h | h <;> rw [h] <;> linarith

/-- **One algorithm, one constant**: ratio at most `min(ϑ, 2) - 10⁻³⁶` on the class with `D = 25000`, so on all rows of geometric fans. -/
theorem fanAnyBlocks_ratio_fans {I : Instance} (h : FanAnyBlocks 25000 I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ 36)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 36 := by
  have := fanAnyBlocks_ratio (by norm_num) h h1 h2
  rwa [show (4 * 10 ^ 31 * 25000 : ℝ) = 10 ^ 36 by norm_num] at this

/-- **Item (1) as instances.**  `N` fans in a row, each with `m + 1` light gaps and then one heavy gap of length `μ` (both side links), for **any** `N`, `m`, `μ > 0` and `1 ≤ q ≤ 3`: rungs `1, q, …, q^(m+1)`, long links `q, …, q^(m+1)`, light short links `ε` with `(m + 1) ε` at most `1/2` and at most `μ`.  `s` and `t` are any two
nodes of the short side.  All intervals have the factor `θ`, `5/3 ≤ θ ≤ 2`.  For every choice of true weights the ratio of one algorithm is at most `min(θ, 2) - 10⁻³⁶`. -/
theorem fanAnyBlocks_example {N : ℕ} (m : ℕ) {q μ ε : ℝ} (q1 : 1 ≤ q) (q3 : q ≤ 3) (hμ : 0 < μ) (hε : 0 < ε) (e1 : 2 * ((m + 1) * ε) ≤ 1) (e2 : (m + 1) * ε ≤ μ) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {i k : ℕ} (hi : i ≤ N * (m + 2)) (hk : k ≤ N * (m + 2)) (hne : i ≠ k) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (N * (m + 2)) c ∧ I.vartheta = θ ∧ (∀ j ≤ N * (m + 2), rungsRung c I.lo j = q ^ (j % (m + 2))) ∧ (∀ j < N * (m + 2), rungsSide c I.lo true j = if j % (m + 2) = m + 1 then μ else q ^ (j % (m + 2) + 1)) ∧
      (∀ j < N * (m + 2), rungsSide c I.lo false j = if j % (m + 2) = m + 1 then μ else ε) ∧ I.s = c false i ∧ I.t = c false k ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 36)) J ≤ min θ 2 - 1 / 10 ^ 36 := by
  have q0 : 0 < q := by linarith
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ε1 : ε ≤ 1 := by nlinarith
  obtain ⟨I, c, H, hv, f1, f3, f2, g1, g2⟩ := fanLightBlocks_instance (n := N * (m + 2)) (r := fun j => q ^ (j % (m + 2))) (α := fun j => if j % (m + 2) = m + 1 then μ else ε) (β := fun j => if j % (m + 2) = m + 1 then μ else q ^ (j % (m + 2) + 1)) (fun j => pow_pos q0 _)
    (fun j => by split_ifs; exacts [hμ, hε]) (fun j => by split_ifs; exacts [le_rfl, ε1.trans (one_le_pow₀ q1)]) (by linarith : 1 ≤ θ) (a := false) (b := false) hi hk (fun h => hne (Prod.ext_iff.1 h).2)
  refine ⟨I, c, H, hv, f1, f3, f2, g1, g2, fun J hJ => ?_⟩
  obtain ⟨K, w, h'⟩ := J
  subst hJ
  have md : ∀ b i, i < m + 2 → (b * (m + 2) + i) % (m + 2) = i := fun b i hi => by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have lt : ∀ b < N, b * (m + 2) + m + 2 ≤ N * (m + 2) := fun b hb => by
    have := Nat.mul_le_mul_right (m + 2) (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul] at this; omega
  have sum : ∀ b < N, ∑ j ∈ Finset.Ico (b * (m + 2)) (b * (m + 2) + m + 1), rungsSide c K.lo false j = (m + 1) * ε := fun b hb => by
    rw [Finset.sum_congr rfl (g := fun _ => ε) fun j hj => ?_, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show b * (m + 2) + m + 1 - b * (m + 2) = m + 1 by omega]
    · push_cast; ring
    · obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
      obtain ⟨s, rfl⟩ : ∃ s, j = b * (m + 2) + s := ⟨j - b * (m + 2), by omega⟩
      have := lt b hb
      rw [f2 _ (by omega), md b s (by omega), ite_eq_right (by omega)]
  have F : FanAnyBlocksFans (N * (m + 2)) c K.lo N (fun b => b * (m + 2)) (fun _ => m) q fun _ => μ :=
    { first := Nat.zero_mul _
      step := fun b => by rw [Nat.succ_mul]; omega
      last := rfl
      one_le := q1
      le_three := q3
      rung := fun b hb i hi => by have := lt b hb; rw [f1 _ (by omega), md b i (by omega)]
      rung_last := by rw [f1 _ le_rfl, Nat.mul_mod_left, pow_zero]
      long := fun b hb i hi => by have := lt b hb; rw [f3 _ (by omega), md b i (by omega), ite_eq_right (by omega)]
      gap := fun b hb => by have := lt b hb; rw [f2 _ (by omega), add_assoc, md b (m + 1) (by omega), ite_eq_left rfl]
      gap_long := fun b hb => by have := lt b hb; rw [f3 _ (by omega), add_assoc, md b (m + 1) (by omega), ite_eq_left rfl]
      light := fun b hb => by rw [sum b hb]; exact e1
      light_gap := fun b hb => by rw [sum b hb]; exact e2 }
  have cl := fanAnyBlocks_fans H F (fun a b hab => K.lo_pos _ hab.1) hi hk
  rw [← g1, ← g2] at cl
  have r := fanAnyBlocks_ratio_fans (I := ⟨_, w, h'⟩) cl (h1.trans hv.ge) (hv.le.trans h2)
  rw [hv] at r
  exact r

end Fans

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAnyBlocks
