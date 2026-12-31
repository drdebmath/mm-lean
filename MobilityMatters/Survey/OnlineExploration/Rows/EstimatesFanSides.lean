module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanScales
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with one short side, `s` and `t` on any sides, an absolute constant

Hub task #7679 (continues `EstimatesFanScales`, #7676), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  The task asks for an absolute constant for **all** ladders, or a family that forces `min(ϑ, 2)`.  **Neither is reached.**  Proved is the case that one side has the shorter links of all heavy gaps, by any factor, with `s` and `t`
on **any** sides, so also both on the side of the long links; and a gain in every ladder that reduces the task to one case (see "What is not covered").

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links, on the sides `false` and `true`.  `m j` is the smaller one by lower ends (`fanTwoGatesMin`), `M` the sum of `m j` over **all** gaps.  Nothing is asked of a rung in any theorem.  `5/3 ≤ ϑ ≤ 2`.

1. **The gain in any ladder** (`fanSides_gain`): for any two ends on any sides, the gain is `M / (3 · 10¹⁷⁵)`.  In `fanScales_gain_any` only the gaps between the ends count; `fanTwoGates_gain` counts all gaps, but needs a way of at most `M / 200` between the ends.
   New are the gaps outside the part between the ends (`fanSides_outer`): the gaps on one side of both ends give `1/12` of their smaller links, without a condition on the way between the ends.
2. **The ratio** (`FanSides`, `fanSides_ratio`): if one side is together at most `D M`, up to a part that is light (`10⁻¹⁴`) against every tour, the ratio is at most `min(ϑ, 2) - 1 / (10²⁰⁷ D)`.  With an absolute constant, `min(ϑ, 2) - 10⁻²⁰⁸`:
   * **one side has the shorter link in each heavy gap, by any factor** (`fanSides_ratio_heavy`); the other links of this side are together at most as long as those in the heavy gaps, or light against every tour.  One single heavy gap with everything else on that side light is a special case;
   * every ladder in which one side has the shorter link in each gap (`fanSides_ratio_short`), with instances (`fanSides_example`).  `fanScales_ratio_short` has this for both ends on the short side only.

## Proof

*The gaps outside* (`fanSides_outer`).  Let both ends lie on the left of the gaps, and let `P` be a tour of least lower weight.  If `P` uses only one link of such a gap, everything behind the gap is a round trip that starts and ends with this link.  It can start at either node of the next column, so it can use the other link as well: the price
changes by twice the difference of the two links (`fanSides_flip`).

* `P` uses both links: every offline walk `Z` uses one of them, and a link that both use gains.
* `P` uses only one, and the other one is dearer by more than `m / 40`: if `Z` uses only the dear one, it can be exchanged in `Z` too, so `Z` was not good.  Otherwise a link is shared.
* `P` uses only one, and the lower ends are nearly equal: the robot chooses.  The part of the walk before the gap visits both nodes of the column.  At the first of them the robot sees one link.  If it is cheap it is taken now; if not, the robot takes the other link when it comes to the other node.  Then the chosen link is cheap, or `Z` pays the
  dear one, or both walks share a link.

The robot does this at **all** gaps at once (`fanSides_plan`, by induction on the number of gaps, the first gap first): the gaps are nested, and the choice at one gap does not change the price at another one.  `fanSides_term` is the account of one gap.

*The gain* (`fanSides_gain`): a third of `M` lies between the ends, on the right or on the left of both.

*The ratio* (`FanSides.plan`): if the side is light against every tour, `FanLaddersAny.plan` is used, which allows any ends; otherwise `M` is a fixed part of the best tour.

No program was run for this file.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.

| source | Lean | status |
|---|---|---|
| (none) which of two nodes comes first | `fanSides_first` | PROVED (hypothesis: both nodes lie on the walk) |
| (none) the choice of a link at many gaps, online | `fanSides_plan` | PROVED (hypotheses: `RungsLadder`, a tour, `j < K` for each gap `j` of `S`, both ends in the columns up to each gap of `S`, the tour leaves out the link `f j` at each of them; the price for weights `≥ 0`) |
| (none) the choice of a link at a gap, as a predicate | `FanSidesPick` | DEFINED (hypothesis: none; for each gap `j` of `S`, the chosen side `a j` is the side `b` seen first with `rungsSide c w b j ≤ τ b j`, or the other side when `τ b j < rungsSide c w b j`) |
| (none) links exchanged at given gaps | `fanSides_flip` | PROVED (hypotheses: `RungsLadder`, a tour, `j < K` for each gap `j` of `S`, both ends in the columns up to each gap of `S`, the tour leaves out the link `f j` at each of them; for one weight `≥ 0`) |
| (none) the side links at some gaps are part of the price | `fanSides_sum` | PROVED (hypotheses: `RungsLadder`, a tour, weights `≥ 0`) |
| (none) the account of one gap | `fanSides_term` | PROVED (real inequality; hypotheses: `5/3 ≤ θ ≤ 2` and those in the statement) |
| (none) the gain at the gaps on the right of both ends | `fanSides_outer` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, both ends in the columns up to `n ≤ K`) |
| (none) the gain at all gaps | `fanSides_gain` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, both ends in the ladder) |
| (none) plan and ratio on the class | `FanSides.plan`, `fanSides_ratio` | PROVED (hypotheses: `FanSides` with `D ≥ 1`, `5/3 ≤ ϑ ≤ 2`; for the plan also lower ends `> 0`, both ends in the ladder, `η · 10²⁰⁷ D ≤ 1`) |
| (none) one side has the shorter links of the heavy gaps, absolute constant, any ends (part of items (1), (2)) | `fanSides_ratio_heavy` | PROVED (hypotheses: `RungsLadder` on all nodes, `T ⊆ range K`, link on the side `f` at most the other one at each gap of `T`, the rest of the side `f` at most that in `T` plus `10⁻¹⁴` times every tour, `5/3 ≤ ϑ ≤ 2`) |
| (none) the same, each gap | `fanSides_ratio_short` | PROVED (hypotheses: `RungsLadder` on all nodes, link on the side `f` at most the other one in each gap, `5/3 ≤ ϑ ≤ 2`) |
| (none) the instances | `fanSides_example` | PROVED (hypotheses: rungs and short links `> 0`, `ε j ≤ l j`, `5/3 ≤ θ ≤ 2`, `i ≤ n`, `k ≤ n`, two different nodes for the ends) |
| (none) items (1), (2) for **all** ladders | none | NOT STATED: open, see below |
| (none) a family of ladders that forces `min(ϑ, 2)` | none | NOT STATED: there is none in the classes above for `5/3 ≤ ϑ ≤ 2` and bounded `D` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

Up to constants `fanScales_ratio_short` and `fanScales_ratio_between` are special cases of `fanSides_ratio_short` and `fanSides_ratio`, and `fanTwoGates_gain` and `fanScales_gain_any` of `fanSides_gain`.

## What is not covered

* **Both sides are heavy, and the smaller links are light** (the rest of items (1) and (2), with ends on any sides).  This is the only case left for ladders and `5/3 ≤ ϑ ≤ 2`: `M` is a small part of the best tour, and **each** of the two sides, taken alone, is not, because the long links of the heavy gaps lie partly on one side and partly on the
  other.  Then the gain of `fanSides_gain` is too small, and there is no light side for `FanLaddersAny.plan`.  In `fanSides_ratio` the constant falls like `1 / D` there.
  Part of this is proved in `EstimatesFanHubs` (#7681): the short side may change from gap to gap, and the ratio is absolute if the rungs at the changes are light together.  Changes at heavy rungs are not proved there.
* `ϑ > 2` and `ϑ < 5/3`.  Graphs that are not ladders.  Randomised algorithms.  Lower bounds.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSides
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAnyBlocks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTies
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGroups
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanScales

/-! ## Gaps that a walk crosses over one link only: the robot chooses the link when it sees it -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
/-- Two nodes of a walk: one of them comes first. -/
theorem fanSides_first {x : Bool → V} {l : List V} (h : ∀ a, x a ∈ l) : ∃ b A R, l = A ++ x b :: R ∧ x (!b) ∈ x b :: R := by
  obtain ⟨A, R, rfl⟩ := List.append_of_mem (h false)
  by_cases h1 : x true ∈ x false :: R
  · exact ⟨false, A, R, rfl, h1⟩
  · have h2 := h true
    rw [List.mem_append] at h2
    obtain ⟨A', A'', rfl⟩ := List.append_of_mem (h2.resolve_right h1)
    exact ⟨true, A', A'' ++ x false :: R, by simp, by simp⟩

/-- **The choice of the links.**  At each gap `j` of `S` one link, on the side `b`, is seen first.  If it weighs at most `τ b j` it is taken, otherwise the other link of the gap. -/
def FanSidesPick (c : Bool → ℕ → V) (τ : Bool → ℕ → ℝ) (S : Finset ℕ) (w : Sym2 V → ℝ) (a : ℕ → Bool) : Prop :=
  ∀ j ∈ S, ∃ b, (a j = b ∧ rungsSide c w b j ≤ τ b j) ∨ (a j = !b ∧ τ b j < rungsSide c w b j)

/-- **All gaps at once.**  A tour `P` uses only one link at each gap of `S`, and both ends lie on the left of these gaps.  Then there is an online plan that at each of them takes one of the two links, by the thresholds `τ`; it costs at most as much as `P` with two uses of the old link
exchanged for two uses of the chosen one.  (Behind a gap `P` makes a round trip; it can start at either node, so the robot looks at the link of the first node of the column that it visits.) -/
theorem fanSides_plan : ∀ (N : ℕ) {K : ℕ} {B : Finset V} {c : Bool → ℕ → V} (_ : RungsLadder G B K c) {g e : V} {P : List V} (_ : ModesTour G B g e P) {S : Finset ℕ} (_ : S.card = N) (_ : ∀ j ∈ S, j < K)
    (_ : ∀ j ∈ S, g ∈ fanGateBlock c 0 j ∧ e ∈ fanGateBlock c 0 j) (f : ℕ → Bool) (_ : ∀ j ∈ S, longRungsUse c P (some (f j), j) = 0) (τ : Bool → ℕ → ℝ),
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w : Sym2 V → ℝ, (∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) → ∃ a, FanSidesPick c τ S w a ∧
      walkWeight w (W w) + ∑ j ∈ S, 2 * rungsSide c w (!(f j)) j ≤ walkWeight w P + ∑ j ∈ S, 2 * rungsSide c w (a j) j := by
  classical
  intro N
  induction N with
  | zero =>
    intro K B c H g e P hP S hS _ _ f _ τ
    obtain rfl := Finset.card_eq_zero.1 hS
    exact ⟨_, modes_online_const P, fun _ => hP, fun w _ => ⟨f, fun j hj => absurd hj (Finset.notMem_empty j), le_rfl⟩⟩
  | succ N ih =>
    intro K B c H g e P hP S hS hK hge f hf τ
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    set j := S.min' hne with hj'
    have jS : j ∈ S := Finset.min'_mem S hne
    have hj := hK j jS
    obtain ⟨Z₁, Z₂, n, z1, z2, z3, z4⟩ := fanGate_parts H hj (f j) (hge j jS).1 (hge j jS).2 hP (hf j jS)
    set r := K - (j + 1) with hr
    have HR : RungsLadder G (fanGateBlock c (j + 1) r) r fun a i => c a (j + 1 + i) := fanGate_block H (by omega)
    have HL : RungsLadder G (fanGateBlock c 0 j) j c := by simpa only [Nat.zero_add] using fanGate_block H (m := 0) (n := j) (by omega)
    have subL : fanGateBlock c 0 j ⊆ B := fanGate_sub H (by omega)
    have subR : fanGateBlock c (j + 1) r ⊆ B := fanGate_sub H (by omega)
    -- the other gaps, counted from column `j + 1`
    set S' := (Finset.range r).filter fun i => j + 1 + i ∈ S with hS'
    have mS' : ∀ i, i ∈ S' ↔ j + 1 + i ∈ S := fun i => by
      rw [hS', Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨by have := hK _ h; omega, h⟩⟩
    have himg : S = insert j (S'.image fun i => j + 1 + i) := by
      ext m
      rw [Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hm
        have h1 : j ≤ m := Finset.min'_le S m hm
        rcases h1.eq_or_lt with h2 | h2
        · exact Or.inl h2.symm
        · exact Or.inr ⟨m - (j + 1), (mS' _).2 (by rwa [show j + 1 + (m - (j + 1)) = m by omega]), by omega⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        exacts [jS, (mS' i).1 hi]
    have hjn : j ∉ S'.image fun i => j + 1 + i := fun h => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; omega
    have inj : ∀ x ∈ S', ∀ y ∈ S', j + 1 + x = j + 1 + y → x = y := fun x _ y _ h => by omega
    have total : ∀ φ : ℕ → ℝ, ∑ m ∈ S, φ m = φ j + ∑ i ∈ S', φ (j + 1 + i) := fun φ => by
      conv_lhs => rw [himg]
      rw [Finset.sum_insert hjn, Finset.sum_image inj]
    have cS' : S'.card = N := by
      have h1 := congrArg Finset.card himg
      rw [Finset.card_insert_of_notMem hjn, Finset.card_image_of_injOn (fun x hx y hy h => inj x hx y hy h), hS] at h1
      omega
    -- the round trip behind the gap, from either node
    have behind : ∀ a : Bool, ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B (c a j) (c a j) (W w)) ∧ (∀ w, ∀ v ∈ fanGateBlock c (j + 1) r, v ∈ W w) ∧
        ∀ w : Sym2 V → ℝ, (∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) → ∃ a' : ℕ → Bool, (∀ i ∈ S', ∃ b, (a' i = b ∧ rungsSide c w b (j + 1 + i) ≤ τ b (j + 1 + i)) ∨ (a' i = !b ∧ τ b (j + 1 + i) < rungsSide c w b (j + 1 + i))) ∧
          walkWeight w (W w) + ∑ i ∈ S', 2 * rungsSide c w (!(f (j + 1 + i))) (j + 1 + i) ≤ 2 * rungsSide c w a j + walkWeight w Z₂ + ∑ i ∈ S', 2 * rungsSide c w (a' i) (j + 1 + i) := fun a => by
      have na : c a (j + 1) ∈ fanGateBlock c (j + 1) r := fanGate_mem.2 ⟨a, 0, Nat.zero_le _, rfl⟩
      obtain ⟨X, x1, x2⟩ := fanGate_rotate z2 na
      obtain ⟨W, w1, w2, w3⟩ := ih HR (g := c a (j + 1)) (e := c a (j + 1)) x1 cS' (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
        (fun i _ => ⟨fanGate_mem.2 ⟨a, 0, Nat.zero_le _, rfl⟩, fanGate_mem.2 ⟨a, 0, Nat.zero_le _, rfl⟩⟩) (fun i => f (j + 1 + i)) (fun i hi => by
          have h1 := hf _ ((mS' i).1 hi)
          have h2 := z4 (fanTwoGatesMark (oppositeEdge c (some (f (j + 1 + i)), j + 1 + i)))
          have h3 : (0 : ℝ) ≤ modesUse (oppositeEdge c (some (f (j + 1 + i)), j + 1 + i)) Z₁ := Nat.cast_nonneg _
          have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (fanTwoGates_mark (oppositeEdge c (some (f (j + 1 + i)), j + 1 + i)) s(c (!(f j)) j, c (!(f j)) (j + 1)))
          have h5 := x2 (fanTwoGatesMark (oppositeEdge c (some (f (j + 1 + i)), j + 1 + i)))
          rw [fanTwoGates_use, fanTwoGates_use] at h5
          rw [fanTwoGates_use, fanTwoGates_use, fanTwoGates_use] at h2
          change modesUse _ P = 0 at h1
          rw [h1, Nat.cast_zero] at h2
          change (n : ℝ) * rungsSide c (fanTwoGatesMark (oppositeEdge c (some (f (j + 1 + i)), j + 1 + i))) (!(f j)) j ≥ 0 at h4
          have h6 : (modesUse (oppositeEdge c (some (f (j + 1 + i)), j + 1 + i)) X : ℝ) ≤ 0 := by linarith
          exact Nat.le_zero.1 (by exact_mod_cast h6)) (fun b i => τ b (j + 1 + i))
      have p1 := rungs_pair (H.side a hj)
      have p2 := rungs_pair (looks_symm (H.side a hj))
      have q1 := fun w => fanGate_lift subR (looks_way (w2 w))
      have q2 := fun w => (q1 w).glue p2
      refine ⟨_, longRungs_then (modes_online_const [c a j, c a (j + 1)]) (longRungs_then w1 (modes_online_const [c a (j + 1), c a j]) (fun w => (q1 w).last) fun _ => rfl) (fun _ => p1.last) fun w => (q2 w).head,
        fun w => p1.glue (q2 w), fun w v hv => ?_, fun w hw => ?_⟩
      · rw [looks_glue_mem p1.last (q2 w).head, looks_glue_mem (q1 w).last p2.head]
        exact Or.inr (Or.inl (((w2 w).mem v).2 hv))
      · obtain ⟨a', y1, y2⟩ := w3 w fun a b h => hw a b ⟨h.1, subR h.2.1, subR h.2.2⟩
        refine ⟨a', y1, ?_⟩
        rw [looks_glue_weight w p1.last (q2 w).head, looks_glue_weight w (q1 w).last p2.head, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := c a (j + 1))]
        rw [x2] at y2
        have e1 : w s(c a j, c a (j + 1)) = rungsSide c w a j := rfl
        have y2 : walkWeight w (W w) + ∑ i ∈ S', 2 * rungsSide c w (!(f (j + 1 + i))) (j + 1 + i) ≤ walkWeight w Z₂ + ∑ i ∈ S', 2 * rungsSide c w (a' i) (j + 1 + i) := y2
        rw [e1]; linarith
    choose T t1 t2 t3 t4 using behind
    -- the part before the gap: which node of the column comes first
    obtain ⟨b, A, R, hZ, hR⟩ := fanSides_first (x := fun a => c a j) (l := Z₁) fun a => (z1.mem _).2 (HL.node a le_rfl)
    obtain ⟨M, R', hM⟩ := List.append_of_mem hR
    have z1' := fanGate_lift subL (looks_way z1)
    rw [hZ] at z1'
    obtain ⟨u1, u2⟩ := fanGate_cut z1'
    have u2' := u2
    rw [hM] at u2'
    obtain ⟨u3, u4⟩ := fanGate_cut u2'
    have wZ : ∀ w, walkWeight w Z₁ = walkWeight w (A ++ [c b j]) + walkWeight w (c b j :: R) := fun w => by rw [hZ, modes_append_weight]
    have wR : ∀ w, walkWeight w (c b j :: R) = walkWeight w (M ++ [c (!b) j]) + walkWeight w (c (!b) j :: R') := fun w => by rw [hM, modes_append_weight]
    have mZ : ∀ v ∈ fanGateBlock c 0 j, v ∈ A ++ [c b j] ∨ v ∈ c b j :: R := fun v hv => by
      have := (z1.mem v).2 hv
      rw [hZ] at this; simp at this ⊢; tauto
    have mR : ∀ v ∈ c b j :: R, v ∈ M ++ [c (!b) j] ∨ v ∈ c (!b) j :: R' := fun v hv => by
      rw [hM] at hv; simp at hv ⊢; tauto
    have cov : ∀ v ∈ B, v ∈ fanGateBlock c 0 j ∨ v ∈ fanGateBlock c (j + 1) r := fun v hv => by
      obtain ⟨a, i, hi, rfl⟩ := (H.mem v).1 hv
      rcases Nat.lt_or_ge j i with h | h
      · exact Or.inr (fanGate_mem.2 ⟨a, i - (j + 1), by omega, by rw [show j + 1 + (i - (j + 1)) = i by omega]⟩)
      · exact Or.inl (HL.node a h)
    obtain ⟨W, o1, o2, o3⟩ := looks_step (e := e) u1 (fun _ => 0) (Good := fun w L => (∀ v ∈ B, v ∈ L) ∧ ∃ a, ((a = b ∧ rungsSide c w b j ≤ τ b j) ∨ (a = !b ∧ τ b j < rungsSide c w b j)) ∧ walkWeight w L = walkWeight w Z₁ + walkWeight w (T a w)) fun ν => by
      have seen : ∀ w, chordsSeen (A ++ [c b j]) (fun _ => 0) w = ν → ν s(c b j, c b (j + 1)) = rungsSide c w b j := fun w hw => by
        rw [← hw]; exact looks_seen (x := c b j) (by simp) (by simp)
      by_cases hν : ν s(c b j, c b (j + 1)) ≤ τ b j
      · have v1 := fun w => (t2 b w).glue u2
        refine ⟨_, longRungs_then (t1 b) (modes_online_const _) (fun w => (t2 b w).last) fun _ => u2.head, v1, fun w hw => ⟨fun v hv => ?_, b, Or.inl ⟨rfl, seen w hw ▸ hν⟩, ?_⟩⟩
        · rw [looks_glue_mem u1.last (v1 w).head, looks_glue_mem (t2 b w).last u2.head]
          rcases cov v hv with h | h
          · exact (mZ v h).imp id Or.inr
          · exact Or.inr (Or.inl (t3 b w v h))
        · rw [looks_glue_weight w u1.last (v1 w).head, looks_glue_weight w (t2 b w).last u2.head, wZ]; ring
      · have v1 := fun w => (t2 (!b) w).glue u4
        have v2 := fun w => u3.glue (v1 w)
        refine ⟨_, longRungs_then (modes_online_const _) (longRungs_then (t1 (!b)) (modes_online_const _) (fun w => (t2 (!b) w).last) fun _ => u4.head) (fun _ => u3.last) fun w => (v1 w).head, v2,
          fun w hw => ⟨fun v hv => ?_, !b, Or.inr ⟨rfl, seen w hw ▸ not_le.1 hν⟩, ?_⟩⟩
        · rw [looks_glue_mem u1.last (v2 w).head, looks_glue_mem u3.last (v1 w).head, looks_glue_mem (t2 (!b) w).last u4.head]
          rcases cov v hv with h | h
          · rcases mZ v h with h | h
            · exact Or.inl h
            · exact Or.inr ((mR v h).imp id Or.inr)
          · exact Or.inr (Or.inr (Or.inl (t3 (!b) w v h)))
        · rw [looks_glue_weight w u1.last (v2 w).head, looks_glue_weight w u3.last (v1 w).head, looks_glue_weight w (t2 (!b) w).last u4.head, wZ, wR]; ring
    refine ⟨W, o1, fun w => (o2 w).tour (o3 w).1, fun w hw => ?_⟩
    obtain ⟨a₀, d1, d2⟩ := (o3 w).2
    obtain ⟨a', d3, d4⟩ := t4 a₀ w hw
    have back : ∀ i, j + 1 + i - (j + 1) = i := fun i => by omega
    refine ⟨fun m => if m = j then a₀ else a' (m - (j + 1)), fun m hm => ?_, ?_⟩
    · rw [himg, Finset.mem_insert, Finset.mem_image] at hm
      rcases hm with rfl | ⟨i, hi, rfl⟩
      · exact ⟨b, by simpa using d1⟩
      · obtain ⟨b', hb'⟩ := d3 i hi
        refine ⟨b', ?_⟩
        have e1 : j + 1 + i ≠ j := by omega
        simpa only [e1, ite_false, back] using hb'
    · rw [total, total, d2]
      have e2 : ∑ i ∈ S', 2 * rungsSide c w (if j + 1 + i = j then a₀ else a' (j + 1 + i - (j + 1))) (j + 1 + i) = ∑ i ∈ S', 2 * rungsSide c w (a' i) (j + 1 + i) := Finset.sum_congr rfl fun i _ => by
        have e1 : j + 1 + i ≠ j := by omega
        simp only [e1, ite_false, back]
      rw [e2]
      have k1 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by exact_mod_cast z3) (hw _ _ (H.side (!(f j)) hj))
      change 2 * rungsSide c w (!(f j)) j ≤ (n : ℝ) * rungsSide c w (!(f j)) j at k1
      have k2 := z4 w
      simp only [ite_true]
      linarith

/-- **The links are exchanged at given gaps**, for one weight. -/
theorem fanSides_flip {K : ℕ} {B : Finset V} {c : Bool → ℕ → V} (H : RungsLadder G B K c) {g e : V} {P : List V} (hP : ModesTour G B g e P) {S : Finset ℕ} (hK : ∀ j ∈ S, j < K)
    (hge : ∀ j ∈ S, g ∈ fanGateBlock c 0 j ∧ e ∈ fanGateBlock c 0 j) (f : ℕ → Bool) (hf : ∀ j ∈ S, longRungsUse c P (some (f j), j) = 0) {u : Sym2 V → ℝ} (hu : ∀ a b, BranchLink G B a b → 0 ≤ u s(a, b)) :
    ∃ Q, ModesTour G B g e Q ∧ walkWeight u Q + ∑ j ∈ S, 2 * rungsSide c u (!(f j)) j ≤ walkWeight u P + ∑ j ∈ S, 2 * rungsSide c u (f j) j := by
  obtain ⟨W, -, w2, w3⟩ := fanSides_plan _ H hP rfl hK hge f hf fun b j => if b = f j then rungsSide c u b j else rungsSide c u b j - 1
  obtain ⟨a, a1, a2⟩ := w3 u hu
  unfold FanSidesPick at a1
  dsimp only at a1
  refine ⟨_, w2 u, a2.trans_eq ?_⟩
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have : a j = f j := by
    obtain ⟨b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := a1 j hj
    · by_cases h : b = f j
      · rw [h1, h]
      · rw [ite_eq_right h] at h2; linarith
    · by_cases h : b = f j
      · rw [ite_eq_left h] at h2; exact absurd h2 (lt_irrefl _)
      · rw [h1]; cases b <;> cases hfj : f j <;> simp_all
  rw [this]

end Plan

/-! ## The gain at the gaps outside the part between the ends -/

section Outer

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- The uses of the side links at some gaps are a part of the price. -/
theorem fanSides_sum (H : RungsLadder G B K c) {φ : Sym2 V → ℝ} (hφ : ∀ a b, BranchLink G B a b → 0 ≤ φ s(a, b)) {P : List V} (hP : ModesTour G B g e P) {F : Finset ℕ} (hF : F ⊆ Finset.range K) :
    ∑ j ∈ F, ((longRungsUse c P (some false, j) : ℝ) * rungsSide c φ false j + (longRungsUse c P (some true, j) : ℝ) * rungsSide c φ true j) ≤ walkWeight φ P := by
  rw [longRungs_weight H φ hP]
  have a1 : 0 ≤ ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * rungsRung c φ i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (hφ _ _ (H.rung false (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
  have a2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (longRungsUse c P (some false, j) : ℝ) * rungsSide c φ false j + (longRungsUse c P (some true, j) : ℝ) * rungsSide c φ true j) hF fun j hj _ =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hφ _ _ (H.side false (Finset.mem_range.1 hj)))) (mul_nonneg (Nat.cast_nonneg _) (hφ _ _ (H.side true (Finset.mem_range.1 hj))))
  linarith

/-- **The account of one gap.**  `x`, `X` are the lower ends and the true weights of its links, `p`, `z` the uses by the tour `P` and by an offline walk `Z`.  `O` holds if `P` uses only the link `!f`, `Z` only the link `f`, and `f` is dearer by more than `m / 40`; `S` if `P` uses only `!f` and the lower ends
are nearly equal; then the robot takes the link `a`. -/
theorem fanSides_term {m : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (m0 : 0 ≤ m) {x X p z : Bool → ℝ} {f a : Bool} {O S : Prop} [Decidable O] [Decidable S] (hx : ∀ b, m ≤ x b) (hX : ∀ b, x b ≤ X b ∧ X b ≤ θ * x b)
    (hp : ∀ b, p b = 0 ∨ 1 ≤ p b) (hz : ∀ b, z b = 0 ∨ 1 ≤ z b) (hz' : ∃ b, 1 ≤ z b) (hpf : p f = 0 → 2 ≤ p (!f) ∧ x (!f) ≤ x f) (hpf' : p f ≠ 0 → ∀ b, 1 ≤ p b)
    (hS : S ↔ p f = 0 ∧ x f ≤ x (!f) + m / 40) (hO : O ↔ p f = 0 ∧ ¬ x f ≤ x (!f) + m / 40 ∧ z (!f) = 0) (ha : S → ∃ b, (a = b ∧ X b ≤ x b + m / 6) ∨ (a = !b ∧ x b + m / 6 < X b)) :
    m / 12 + (if S then 2 * (X a - X (!f)) else 0) ≤ (p false * (θ * x false - X false) + p true * (θ * x true - X true)) + θ * (z false * (X false - x false) + z true * (X true - x true)) + θ * (if O then 2 * (x f - x (!f)) else 0) := by
  have hθ : 0 < θ := by linarith
  -- each part is at least 0
  have A0 : ∀ b, 0 ≤ p b * (θ * x b - X b) := fun b => mul_nonneg (by rcases hp b with h | h <;> linarith) (by linarith [(hX b).2])
  have C0 : ∀ b, 0 ≤ θ * (z b * (X b - x b)) := fun b => mul_nonneg hθ.le (mul_nonneg (by rcases hz b with h | h <;> linarith) (by linarith [(hX b).1]))
  have A1 : ∀ b, ∀ k : ℝ, k ≤ p b → k * (θ * x b - X b) ≤ p b * (θ * x b - X b) := fun b k h => mul_le_mul_of_nonneg_right h (by linarith [(hX b).2])
  have C1 : ∀ b, 1 ≤ z b → 5 / 3 * (X b - x b) ≤ θ * (z b * (X b - x b)) := fun b h => by
    have h3 : X b - x b ≤ z b * (X b - x b) := le_mul_of_one_le_left (by linarith [(hX b).1]) h
    have h4 := mul_le_mul h1 h3 (by linarith [(hX b).1]) hθ.le
    exact h4
  have T : ∀ b, 5 / 3 * x b ≤ θ * x b := fun b => mul_le_mul_of_nonneg_right h1 (m0.trans (hx b))
  -- both sides summed in the order of `f`
  have eA : p false * (θ * x false - X false) + p true * (θ * x true - X true) = p f * (θ * x f - X f) + p (!f) * (θ * x (!f) - X (!f)) := by cases f <;> simp [add_comm]
  have eC : θ * (z false * (X false - x false) + z true * (X true - x true)) = θ * (z f * (X f - x f)) + θ * (z (!f) * (X (!f) - x (!f))) := by cases f <;> simp <;> ring
  rw [eA, eC]
  have b1 := A0 f
  have b2 := A0 (!f)
  have b3 := C0 f
  have b4 := C0 (!f)
  have shared : ∀ b, 1 ≤ p b → 1 ≤ z b → m / 12 ≤ p b * (θ * x b - X b) + θ * (z b * (X b - x b)) := fun b h3 h4 => by
    have := A1 b 1 h3
    linarith [C1 b h4, T b, hx b, (hX b).1]
  have cases_f : ∀ b, b = f ∨ b = !f := fun b => by cases b <;> cases f <;> simp
  by_cases h0 : p f = 0
  · obtain ⟨k1, k2⟩ := hpf h0
    by_cases hn : x f ≤ x (!f) + m / 40
    · have s : S := hS.2 ⟨h0, hn⟩
      have o : ¬ O := fun h => (hO.1 h).2.1 hn
      rw [ite_eq_left s, ite_eq_right o]
      have k3 := A1 (!f) 2 k1
      -- the lower end of the chosen link is nearly the old one
      have k4 : θ * x a ≤ θ * x (!f) + m / 20 := by
        have : x a - x (!f) ≤ m / 40 := by
          rcases cases_f a with h | h <;> rw [h] <;> linarith
        have h3 := mul_le_mul_of_nonneg_left this hθ.le
        have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ m / 40 by linarith)
        linarith
      have k5 := T a
      have k6 := hx a
      have k7 := (hX a).1
      have k8 := (hX a).2
      obtain ⟨b, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := ha s
      · subst h3; linarith
      · -- the first link was dear
        obtain ⟨b', hb'⟩ := hz'
        have k9 := C1 b' hb'
        have b5 : θ * (z b' * (X b' - x b')) ≤ θ * (z f * (X f - x f)) + θ * (z (!f) * (X (!f) - x (!f))) := by
          rcases cases_f b' with h | h <;> rw [h] <;> linarith
        by_cases h5 : b' = b
        · subst h5; linarith
        · have h6 : b' = a := by rw [h3]; cases b <;> cases b' <;> simp_all
          subst h6; linarith
    · have s : ¬ S := fun h => hn (hS.1 h).2
      rw [ite_eq_right s]
      by_cases h3 : z (!f) = 0
      · rw [ite_eq_left (hO.2 ⟨h0, hn, h3⟩)]
        have h4 := mul_le_mul h1 (show m / 20 ≤ 2 * (x f - x (!f)) by linarith [not_le.1 hn]) (by linarith) hθ.le
        linarith
      · rw [ite_eq_right fun h => h3 (hO.1 h).2.2]
        have := shared (!f) (by linarith) ((hz _).resolve_left h3)
        linarith
  · have s : ¬ S := fun h => h0 (hS.1 h).1
    have o : ¬ O := fun h => h0 (hO.1 h).1
    rw [ite_eq_right s, ite_eq_right o]
    obtain ⟨b', hb'⟩ := hz'
    have := shared b' (hpf' h0 b') hb'
    rcases cases_f b' with h | h <;> rw [h] at this <;> linarith

/-- **The gaps on the right of both ends**, in any ladder: the gain is `1/12` of their smaller links together.  Nothing is asked of the way between the ends, of the rungs, of the sides on which the ends lie, or of the side links. -/
theorem fanSides_outer [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {a b : Bool} {i k n : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hn : n ≤ K) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c a i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a i) (c b k) Z → walkWeight w (W w) + (∑ j ∈ Finset.Ico n K, fanTwoGatesMin c lo j) / 12 ≤ θ * walkWeight w Z := by
  classical
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H a b (hi.trans hn) (hk.trans hn)) hlo
  set J := Finset.Ico n K with hJ
  have JK : ∀ j ∈ J, j < K := fun j hj => (Finset.mem_Ico.1 hj).2
  have Jr : J ⊆ Finset.range K := fun j hj => Finset.mem_range.2 (JK j hj)
  have ends : ∀ j ∈ J, c a i ∈ fanGateBlock c 0 j ∧ c b k ∈ fanGateBlock c 0 j := fun j hj => by
    have := (Finset.mem_Ico.1 hj).1
    exact ⟨fanGate_mem.2 ⟨a, i, by omega, by rw [Nat.zero_add]⟩, fanGate_mem.2 ⟨b, k, by omega, by rw [Nat.zero_add]⟩⟩
  have lo0 : ∀ a b, BranchLink G B a b → 0 ≤ lo s(a, b) := fun a b h => (hlo a b h).le
  set m := fanTwoGatesMin c lo with hm
  have m0 : ∀ j ∈ J, 0 ≤ m j := fun j hj => le_min (lo0 _ _ (H.side false (JK j hj))) (lo0 _ _ (H.side true (JK j hj)))
  -- the link that `P` does not use
  let f : ℕ → Bool := fun j => if longRungsUse c P (some false, j) = 0 then false else true
  have f1 : ∀ j, longRungsUse c P (some (f j), j) ≠ 0 → ∀ b, longRungsUse c P (some b, j) ≠ 0 := fun j h b => by
    by_cases h3 : longRungsUse c P (some false, j) = 0
    · have e : f j = false := ite_eq_left h3
      rw [e] at h; exact absurd h3 h
    · have e : f j = true := ite_eq_right h3
      rw [e] at h
      cases b
      exacts [h3, h]
  have f2 : ∀ j ∈ J, longRungsUse c P (some (f j), j) = 0 → 2 ≤ longRungsUse c P (some (!(f j)), j) ∧ rungsSide c lo (!(f j)) j ≤ rungsSide c lo (f j) j := fun j hj h => by
    constructor
    · obtain ⟨Z₁, Z₂, r, z1, z2, z3, z4⟩ := fanGate_parts H (JK j hj) (f j) (ends j hj).1 (ends j hj).2 hP h
      have h3 := z4 (fanTwoGatesMark (oppositeEdge c (some (!(f j)), j)))
      rw [fanTwoGates_use, fanTwoGates_use, fanTwoGates_use, show rungsSide c (fanTwoGatesMark (oppositeEdge c (some (!(f j)), j))) (!(f j)) j = 1 from ite_eq_left rfl, mul_one] at h3
      have h4 : modesUse (oppositeEdge c (some (!(f j)), j)) Z₁ + modesUse (oppositeEdge c (some (!(f j)), j)) Z₂ + r = longRungsUse c P (some (!(f j)), j) := by exact_mod_cast h3
      omega
    · obtain ⟨Q, q1, q2⟩ := fanSides_flip H hP (S := {j}) (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact JK j hj) (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact ends j hj) f
        (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact h) lo0
      rw [Finset.sum_singleton, Finset.sum_singleton] at q2
      linarith [hmin Q q1]
  let near : ℕ → Prop := fun j => longRungsUse c P (some (f j), j) = 0 ∧ rungsSide c lo (f j) j ≤ rungsSide c lo (!(f j)) j + m j / 40
  obtain ⟨W, w1, w2, w3⟩ := fanSides_plan _ H hP (S := J.filter near) rfl (fun j hj => JK j (Finset.mem_filter.1 hj).1) (fun j hj => ends j (Finset.mem_filter.1 hj).1) f (fun j hj => (Finset.mem_filter.1 hj).2.1)
    fun b j => rungsSide c lo b j + m j / 6
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  obtain ⟨α, a1, a2⟩ := w3 w fun a b h => (lo0 a b h).trans (hw a b h).1
  -- the offline walk with its dear links exchanged
  let off : ℕ → Prop := fun j => longRungsUse c P (some (f j), j) = 0 ∧ ¬ rungsSide c lo (f j) j ≤ rungsSide c lo (!(f j)) j + m j / 40 ∧ longRungsUse c Z (some (!(f j)), j) = 0
  obtain ⟨Q, q1, q2⟩ := fanSides_flip H hZ (S := J.filter off) (fun j hj => JK j (Finset.mem_filter.1 hj).1) (fun j hj => ends j (Finset.mem_filter.1 hj).1) (fun j => !(f j)) (fun j hj => (Finset.mem_filter.1 hj).2.2.2) lo0
  simp only [Bool.not_not] at q2
  have b1 := fanSides_sum (φ := fun E => θ * lo E + (-1) * w E) H (fun x y h => by linarith [(hw x y h).2]) hP Jr
  have b2 := fanSides_sum (φ := fun E => 1 * w E + (-1) * lo E) H (fun x y h => by linarith [(hw x y h).1]) hZ Jr
  rw [fanLadders_lin] at b1 b2
  have nat : ∀ r : ℕ, (r : ℝ) = 0 ∨ (1 : ℝ) ≤ r := fun r => by
    rcases Nat.eq_zero_or_pos r with h | h
    · exact Or.inl (by rw [h, Nat.cast_zero])
    · exact Or.inr (by exact_mod_cast h)
  have key := Finset.sum_le_sum fun j (hj : j ∈ J) => fanSides_term (θ := θ) (m := m j) h1 h2 (m0 j hj) (x := fun b => rungsSide c lo b j) (X := fun b => rungsSide c w b j) (p := fun b => longRungsUse c P (some b, j)) (z := fun b => longRungsUse c Z (some b, j))
    (f := f j) (a := α j) (O := off j) (S := near j) (fun b => fanTwoGates_min_le c lo b j) (fun b => hw _ _ (H.side b (JK j hj))) (fun b => nat _) (fun b => nat _)
    (by obtain ⟨b, hb⟩ := longRungs_gap H hZ (JK j hj); exact ⟨b, by exact_mod_cast Nat.one_le_iff_ne_zero.2 hb⟩)
    (fun h => by
      have := f2 j hj (by exact_mod_cast h)
      exact ⟨by exact_mod_cast this.1, this.2⟩)
    (fun h b => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (f1 j (by exact_mod_cast h) b))
    (by simp only [near, Nat.cast_eq_zero]) (by simp only [off, Nat.cast_eq_zero]) (fun h => a1 j (Finset.mem_filter.2 ⟨hj, h⟩))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at key
  rw [← Finset.sum_filter, ← Finset.sum_filter] at key
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib] at key a2 q2
  have b1' : ∑ j ∈ J, (longRungsUse c P (some false, j) : ℝ) * (θ * rungsSide c lo false j - rungsSide c w false j) + ∑ j ∈ J, (longRungsUse c P (some true, j) : ℝ) * (θ * rungsSide c lo true j - rungsSide c w true j) ≤ θ * walkWeight lo P + (-1) * walkWeight w P := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le b1
    simp only [rungsSide]; ring
  have b2' : ∑ j ∈ J, (longRungsUse c Z (some false, j) : ℝ) * (rungsSide c w false j - rungsSide c lo false j) + ∑ j ∈ J, (longRungsUse c Z (some true, j) : ℝ) * (rungsSide c w true j - rungsSide c lo true j) ≤ 1 * walkWeight w Z + (-1) * walkWeight lo Z := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le b2
    simp only [rungsSide]; ring
  have hθ : 0 ≤ θ := by linarith
  have c1 := mul_le_mul_of_nonneg_left b2' hθ
  have c2 := mul_le_mul_of_nonneg_left (show walkWeight lo P + 2 * (∑ j ∈ J.filter off, rungsSide c lo (f j) j - ∑ j ∈ J.filter off, rungsSide c lo (!(f j)) j) ≤ walkWeight lo Z by linarith [hmin Q q1]) hθ
  linarith

/-- **The gain in any ladder is a part of ALL smaller side links together**: `1 / (3 · 10¹⁷⁵)` of them, between the ends and outside, for any two ends on any sides.  Nothing is asked of rungs, side links or the way between the ends. -/
theorem fanSides_gain [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w (W w) + (∑ n ∈ Finset.range K, fanTwoGatesMin c lo n) / (3 * 10 ^ 175) ≤ θ * walkWeight w Z := by
  obtain ⟨a, i, hi, rfl⟩ := (H.mem g).1 hg
  obtain ⟨b, k, hk, rfl⟩ := (H.mem e).1 he
  have m0 : ∀ j < K, 0 ≤ fanTwoGatesMin c lo j := fun j hj => le_min (hlo _ _ (H.side false hj)).le (hlo _ _ (H.side true hj)).le
  set p := min i k with hp
  set q := max i k with hq
  have pq : p ≤ q := min_le_max
  have qK : q ≤ K := max_le hi hk
  have s1 := Finset.sum_range_add_sum_Ico (fun n => fanTwoGatesMin c lo n) (pq.trans qK)
  have s2 := Finset.sum_Ico_consecutive (fun n => fanTwoGatesMin c lo n) pq qK
  set M := ∑ n ∈ Finset.range K, fanTwoGatesMin c lo n with hM
  set M₁ := ∑ n ∈ Finset.range p, fanTwoGatesMin c lo n with hM₁
  set M₂ := ∑ n ∈ Finset.Ico p q, fanTwoGatesMin c lo n with hM₂
  set M₃ := ∑ n ∈ Finset.Ico q K, fanTwoGatesMin c lo n with hM₃
  have M0 : 0 ≤ M := Finset.sum_nonneg fun j hj => m0 j (Finset.mem_range.1 hj)
  have big : ∀ x, M / 3 ≤ x → M / (3 * 10 ^ 175) ≤ x / 12 ∧ M / (3 * 10 ^ 175) ≤ x / 10 ^ 175 := fun x hx => by
    have e1 : M / (3 * 10 ^ 175) = M / 3 / 10 ^ 175 := by field_simp
    have x0 : 0 ≤ x := by linarith
    have e2 := div_le_div_of_nonneg_right hx (show (0 : ℝ) ≤ 10 ^ 175 by positivity)
    exact ⟨(e1.trans_le e2).trans (div_le_div_of_nonneg_left x0 (by norm_num) (by norm_num)), e1.trans_le e2⟩
  by_cases c3 : M / 3 ≤ M₃
  · obtain ⟨W, w1, w2, w3⟩ := fanSides_outer H h1 h2 hlo (a := a) (b := b) (n := q) (le_max_left _ _) (le_max_right _ _) qK
    exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ, (big _ c3).1]⟩
  by_cases c2 : M / 3 ≤ M₂
  · obtain ⟨W, w1, w2, w3⟩ := fanScales_gain_any H h1 h2 hlo (a := a) (b := b) hi hk
    exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ, (big _ c2).2]⟩
  have c1 : M / 3 ≤ M₁ := by linarith [not_le.1 c2, not_le.1 c3]
  -- the ladder read from right to left
  have e1 : ∑ n ∈ Finset.Ico (K - p) K, fanTwoGatesMin (fun a j => c a (K - j)) lo n = M₁ := by
    have pK : p ≤ K := pq.trans qK
    rw [hM₁, Finset.sum_Ico_eq_sum_range, show K - (K - p) = p by omega, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    have t := fun a => (fanTwoGates_turned c lo a (show x < K by omega)).1
    rw [show K - 1 - x = K - p + (p - 1 - x) by omega] at t
    exact congrArg₂ min (t false) (t true)
  obtain ⟨W, w1, w2, w3⟩ := fanSides_outer H.turn h1 h2 hlo (a := a) (b := b) (i := K - i) (k := K - k) (n := K - p) (by omega) (by omega) (Nat.sub_le _ _)
  simp only [show K - (K - i) = i by omega, show K - (K - k) = k by omega, e1] at w2 w3
  exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ, (big _ c1).1]⟩

end Outer

/-! ## The ratio -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- **The class**: a ladder with a side `f` that is together at most `D` times the smaller links of all gaps, up to a part that is light (`10⁻¹⁴`) against every tour. -/
def FanSides (D : ℝ) (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (f : Bool), RungsLadder G B K c ∧ ∀ Q, ModesTour G B g e Q → 10 ^ 14 * ∑ j ∈ Finset.range K, rungsSide c lo f j ≤ 10 ^ 14 * (D * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j) + walkWeight lo Q

/-- **A plan with ratio `θ - η`** on the class, for `η ≤ 1 / (10²⁰⁷ D)` and any two ends. -/
theorem FanSides.plan [Fintype V] [DecidableEq V] {D : ℝ} (h : FanSides D G B lo g e) (hD : 1 ≤ D) (hg : g ∈ B) (he : e ∈ B) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {η : ℝ}
    (hη : η * (10 ^ 207 * D) ≤ 1) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  obtain ⟨K, c, f, H, hA⟩ := h
  -- the side `f` is called `false`
  wlog hf : f = false generalizing c f
  · obtain rfl : f = true := by simpa using hf
    have e1 : ∀ j, fanTwoGatesMin (fanScalesSwap c) lo j = fanTwoGatesMin c lo j := fun j => min_comm _ _
    exact this _ false (fanScales_swap H) (fun Q hQ => by simp only [e1]; exact hA Q hQ) rfl
  subst hf
  have D0 : 0 < D := by linarith
  set A := ∑ j ∈ Finset.range K, rungsSide c lo false j with hAd
  set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun j hj => le_min (hlo _ _ (H.side false (Finset.mem_range.1 hj))).le (hlo _ _ (H.side true (Finset.mem_range.1 hj))).le
  have DM : 0 ≤ D * M := mul_nonneg D0.le M0
  obtain ⟨W, w1, w2, w3⟩ := fanSides_gain H h1 h2 hlo hg he
  by_cases hL : ∀ Q, ModesTour G B g e Q → 10000000000000 * A ≤ walkWeight lo Q
  · obtain ⟨W', h⟩ := FanLaddersAny.plan ⟨K, c, Finset.range K, H, subset_rfl, fun j hj h => absurd (Finset.mem_range.2 hj) h, hL⟩ hg he h1 h2 hlo
    refine ⟨W', h.online, h.tour, fun w hw Z hZ => (h.cost w hw Z hZ).trans (mul_le_mul_of_nonneg_right ?_ (fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ.chain))⟩
    have : η ≤ 1 / 10 ^ 31 := by
      rcases le_total η 0 with h | h
      · exact h.trans (by positivity)
      · rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left (show (10 : ℝ) ^ 31 ≤ 10 ^ 207 * D by linarith) h
        linarith
    linarith
  · push Not at hL
    obtain ⟨Q, hQ, hL⟩ := hL
    have hA := hA Q hQ
    refine fanThroughGates_finish H h1 h2 hlo hg he (D := 6 * 10 ^ 175 * D) (by linarith) ?_ w1 w2 w3 ?_
    · rw [← hM, show 6 * 10 ^ 175 * D * (M / (3 * 10 ^ 175)) = 2 * (D * M) by field_simp; ring]
      linarith
    · rcases le_total η 0 with h | h
      · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans zero_le_one
      · have := mul_le_mul_of_nonneg_left (show 10 ^ 31 * (6 * 10 ^ 175 * D) ≤ 10 ^ 207 * D by linarith) h
        linarith

variable {I : Instance}

/-- **The ratio on the class.** -/
theorem fanSides_ratio {D : ℝ} (h : FanSides D I.known.G Finset.univ I.known.lo I.known.s I.known.t) (hD : 1 ≤ D) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 207 * D))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 207 * D) := by
  refine fanManyGates_rule h2 ?_ (h.plan hD (Finset.mem_univ _) (Finset.mem_univ _) h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) ?_)
  · rw [div_lt_one (by positivity)]; linarith
  · rw [one_div, inv_mul_cancel₀ (by positivity)]

/-- **One side has all the shorter links of the heavy gaps**: `T` holds the heavy gaps, in each of them the link on the side `f` is the shorter one, by any factor; the other links of this side are together at most as long as those in `T`, or light against every tour.  `s` and `t` are any two nodes, so they may
both lie on the side of the long links.  The constant is absolute. -/
theorem fanSides_ratio_heavy {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (f : Bool) {T : Finset ℕ} (hT : T ⊆ Finset.range K) (hs : ∀ j ∈ T, rungsSide c I.known.lo f j ≤ rungsSide c I.known.lo (!f) j)
    (hr : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 10 ^ 14 * ∑ j ∈ Finset.range K \ T, rungsSide c I.known.lo f j ≤ 10 ^ 14 * ∑ j ∈ T, rungsSide c I.known.lo f j + walkWeight I.known.lo Q)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 208)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 208 := by
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  have hF : FanSides 10 I.known.G Finset.univ I.known.lo I.known.s I.known.t := ⟨K, c, f, H, fun Q hQ => by
    have a1 : ∑ j ∈ T, rungsSide c I.known.lo f j ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c I.known.lo j :=
      (Finset.sum_le_sum fun j hj => by
        have := hs j hj
        cases f
        · exact le_min le_rfl this
        · exact le_min this le_rfl).trans (Finset.sum_le_sum_of_subset_of_nonneg hT fun j hj _ => le_min (hlo _ _ (H.side false (Finset.mem_range.1 hj))).le (hlo _ _ (H.side true (Finset.mem_range.1 hj))).le)
    have a2 : 0 ≤ ∑ j ∈ T, rungsSide c I.known.lo f j := Finset.sum_nonneg fun j hj => (hlo _ _ (H.side f (Finset.mem_range.1 (hT hj)))).le
    have a3 := hr Q hQ
    rw [← Finset.sum_sdiff hT]
    linarith⟩
  have := fanSides_ratio hF (by norm_num) h1 h2
  rwa [show (10 : ℝ) ^ 207 * 10 = 10 ^ 208 by norm_num] at this

/-- **Every ladder with a short side, any ends**: in each gap the link on the side `f` is the shorter one, by any factor.  Any rungs, any number of gaps, `s` and `t` anywhere. -/
theorem fanSides_ratio_short {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (f : Bool) (hs : ∀ j < K, rungsSide c I.known.lo f j ≤ rungsSide c I.known.lo (!f) j)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 208)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 208 := by
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  refine fanSides_ratio_heavy H f (T := Finset.range K) subset_rfl (fun j hj => hs j (Finset.mem_range.1 hj)) (fun Q hQ => ?_) h1 h2
  rw [Finset.sdiff_self, Finset.sum_empty, mul_zero]
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => (hlo _ _ (H.side f (Finset.mem_range.1 hj))).le)) (fanLadders_nonneg hlo hQ.chain)

/-- **The instances**: any positive rungs `r` and short links `ε`, any long links `l j ≥ ε j`, any two different nodes for `s` and `t`, for example both on the long side. -/
theorem fanSides_example {n : ℕ} {r ε l : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hε : ∀ j, 0 < ε j) (hl : ∀ j, ε j ≤ l j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : (a, i) ≠ (b, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = l j) ∧ (∀ j < n, rungsSide c I.lo false j = ε j) ∧ I.s = c a i ∧ I.t = c b k ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 208)) J ≤ min θ 2 - 1 / 10 ^ 208 := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanLightBlocks_instance (n := n) hr hε hl (by linarith : 1 ≤ θ) hi hk hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanSides_ratio_short (I := ⟨_, w, h'⟩) H false (fun j hj => by
    change rungsSide c I'.lo false j ≤ rungsSide c I'.lo true j
    rw [e2 j hj, e3 j hj]; exact hl j) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSides
