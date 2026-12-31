module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesLongRungs

@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders whose gaps have any lengths, a gain that does not depend on how the gaps compare

Hub task #7567 (continues #7557), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and
Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, **shape (b) of item (2) is proved**, for `s` and `t` in opposite end columns and every
number of columns.  Item (1) (all ladders), shape (a) and item (3) are not.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; `K` is arbitrary.  It is in the class `UnevenSides` with the factor `ρ` if `s` lies in the first and `t` in the last column and if **in every gap** each side link has a
lower end of at most `ρ` times that of the other side link **of the same gap**.  Nothing is asked of different gaps (one may be a million times longer than the next), of the rungs, or of the upper ends.

1. **A plan with ratio `ϑ - c(ϑ, ρ)`** (`UnevenSides.plan`), `c > 0` (`unevenSidesGain_pos`), for every `ϑ > 1`.  `c` depends neither on `K` nor on the rungs nor on the ratio of the lengths of different gaps.  For side links of equal
   length in each gap (`ρ = 1`) it depends on `ϑ` only.  In `EstimatesLongRungs` the gain tends to `0` when neighbouring gaps become very different.
2. One algorithm for each `ρ`, `unevenSidesRule ρ`, has this ratio on the class (`unevenSidesRule_ladder`), at most `min(ϑ, 2) - 1/(2700000 (1 + ρ)²)` for `5/3 ≤ ϑ ≤ 2` (`unevenSidesRule_gain`), and at most `ϑ` on every
   instance (`unevenSidesRule_solves`).
3. **Example** (`unevenSides_alternating`, `unevenSides_alternating_ratio`): gaps of length `1` and `v` in turn, all rungs of length `1`, any `v > 0`, any `K`: ratio at most `min(ϑ, 2) - 1/10800000`.  With these columns every `μ j` of
   `LongRungsEven` is at most `v` if `K ≥ 2` and `v ≤ 1`, so its `Λ` is at least `1/v` (a remark, not proved in Lean).

So shape (b) does not force `min(ϑ, 2)`.  The constants are not optimised.

## Proof

*Pieces.*  Let `P` be a walk of least lower weight.  Where `P` leaves out a side link, the other side link of the gap is a bridge for `P`, and `P` is cut there (`unevenSides_bridge`, `unevenSides_cut`).  This gives pieces in which `P` uses every side
link, with single gaps between them (`unevenSides_part`).

*Inside a piece* (`unevenSides_block`).  If `P` uses at most two rungs there, parity gives the number of uses of every side link, and the robot can walk them in an order in which it sees **all** rungs of the piece before the last crossing
(`unevenSides_choose`).  This order costs no more than `P`, so the look is free.  If `P` uses three rungs or more, some rung is short against the piece.

*At a single gap* with short ways across on both sides the robot looks at the other side and takes the cheaper one (`unevenSides_cross`).  The ways may lead over several columns.

*Against an offline walk `Z`* (`unevenSides_gain`).  As in #7557, a link used by both walks gains `(ϑ - 1)` times its lower end.  A gap whose shorter side link has length `m` gains a fixed part of `m` by itself, unless `P` and `Z` cross it on opposite sides and one
of the ways across next to it is long against `m`.  Then look at the columns on that side up to the next gap that the walks cross on opposite sides.  In all gaps between, a side link is shared.  Either these gaps together are not short against `m`, and pay.
Or all rungs there are long against them; `Z` must use one of these rungs (`unevenSides_between`), it lies in a piece of `P`, and the choice of the last crossing in that piece pays.  Every region is charged by the two gaps at its ends only (`unevenSides_charge`).

*The size of the optimum* as in `EstimatesLongRungs`: a fixed multiple of the sum of all `m`, or all rungs are very long.

## Search (evidence only, about 7 CPU-minutes, not part of any proof)

Value of the finite game with true weights at the ends of the intervals (so a lower bound of the value of the instance), largest one over random instances; in brackets the worst ratio of the safe rule (replan with hidden links at `ϑ` times
the lower end, ties for the old plan).  Rungs in `{1/8, 1/4, 1/2, 1, 2, 4}`.  Shape (a): one side in `{1/2, 3/4, 1}`, the other shorter by the factor.  Shape (b): one gap of length `1`, all others shorter by the factor.

| shape, columns (instances) | `ϑ` | factor 4 | factor 16 | factor 64 |
|---|---|---|---|---|
| (a), 3 (1500) | `5/3` | `1.333 (1.472)` | `1.288 (1.317)` | `1.280 (1.337)` |
| (a), 3 (1500) | `2` | `1.393 (1.571)` | `1.359 (1.500)` | `1.388 (1.524)` |
| (b), 3 (1500) | `5/3` | `1.345 (1.412)` | `1.203 (1.409)` | `1.194 (1.446)` |
| (b), 3 (1500) | `2` | `1.381 (1.526)` | `1.255 (1.526)` | `1.250 (1.597)` |
| (a), 4 (90) | `2` | `1.346 (1.390)` | `1.323 (1.457)` | `1.212 (1.382)` |
| (b), 4 (90) | `2` | `1.334 (1.462)` | `1.250 (1.544)` | `1.245 (1.587)` |
| (a), 5 (20) | `2` | `1.237` | `1.229` | `1.187` |

For (b) with 5 columns only one instance per entry was solved.  The values do not grow with the factor, so the search gives no sign that the gain goes to `0`, for (a) either; it speaks for item (1) and against item (3).  `longRungsRule` picks its plan by
`Classical.choose` and cannot be run; its proved gain falls like `1/Λ`.

## Status

| source | Lean | status |
|---|---|---|
| (none) a walk cut at a bridge; a ladder walk cut at a gap | `unevenSides_bridge`, `unevenSides_cut` | PROVED (hypotheses: one link between the two node sets; the walk leaves out one side link of the gap) |
| (none) the last crossing after a free look at all rungs | `unevenSides_choose`, `unevenSides_block` | PROVED (hypotheses: `RungsLadder`, `θ ≥ 1` for the second, lower ends `> 0`, `s` and `t` in opposite end columns, `P` of least lower weight and using every side link) |
| (none) the plan put together from the pieces | `unevenSides_part` | PROVED (hypotheses: `RungsLadder`, `θ ≥ 1`, lower ends `> 0`, ways across of price at most `D j` where the robot looks, `P` of least lower weight) |
| (none) a rung between two gaps crossed on one side only | `unevenSides_between` | PROVED (hypotheses: `RungsLadder`, a walk through all nodes, a side link left out in both gaps; `s`, `t` anywhere) |
| (none) gain against every offline walk | `unevenSides_gain` | PROVED (hypotheses: `RungsLadder`, `θ > 1`, `ρ ≥ 1`, lower ends `> 0`, side links of each gap within the factor `ρ`, opposite end columns, `P` of least lower weight) |
| (none) the same two steps for `s` and `t` anywhere, used by `EstimatesShortSides` (#7574) | `unevenSides_gain_of_part`, `unevenSides_plan_of_gain` | PROVED (CONDITIONAL: the plan `UnevenSidesPart` for all columns; for the second the gain against every offline walk; both are proved in `EstimatesShortSides`) |
| (none) ratio `θ - c(θ, ρ)` (item (2), shape (b)) | `UnevenSides.plan`, `unevenSidesRule_ladder` | PROVED (hypotheses: `UnevenSides` with `ρ ≥ 1`, `θ > 1`; for the plan lower ends `> 0`) |
| (none) ratio at most `min(ϑ, 2) - 1/(2700000 (1 + ρ)²)` | `unevenSidesRule_gain` | PROVED (hypotheses: `UnevenSides`, `ρ ≥ 1`, `5/3 ≤ ϑ ≤ 2`) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `unevenSidesRule ρ` | `unevenSidesRule_solves` | PROVED (hypothesis: `ρ ≥ 1`; every instance) |
| (none) long gaps between arbitrarily short ones, long rungs | `unevenSides_alternating`, `unevenSides_alternating_ratio` | PROVED (hypotheses: `K ≥ 1`, `θ ≥ 1`, `v > 0`; for the ratio `5/3 ≤ θ ≤ 2`) |
| (none) shape (a): a side link opposite a much shorter one, gain without `ρ` | none | NOT STATED: open |
| (none) **all** ladders, a gain that depends on `ϑ` only (item (1)) | none | NOT STATED: open |
| (none) ladders that force `min(ϑ, 2)` (item (3)) | none | NOT STATED: none found |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Shape (a)**: `c(ϑ, ρ)` tends to `0` as `ρ` grows.  If a side link lies opposite a much shorter one, a gap in which both walks use the short side only shares a short link, and the regions no longer pay.  A look at one step of the walk is not enough either: if
  the robot's walk makes a round trip over long side links and the offline walk visits the same nodes by single rungs, the robot must see these rungs from the short side first and then drop the round trip.
* `s` or `t` in an inner column: see `EstimatesShortSides` (#7574).  (Both in one end column: `rungsRule_ladder` in `EstimatesRungs`.)
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesUnevenSides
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

/-! ## Ways in a ladder, with exact prices -/

section Ways

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V}

/-- The way along one side from column `i` to a column `j ≥ i`, and the way back. -/
theorem unevenSides_leg (H : RungsLadder G B K c) (a : Bool) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    ∃ l, LooksWay G B (c a i) (c a j) l ∧ LooksWay G B (c a j) (c a i) l.reverse ∧
      (∀ w, walkWeight w l = ∑ m ∈ Finset.range K, if i ≤ m ∧ m < j then rungsSide c w a m else 0) ∧ ∀ m, i ≤ m → m ≤ j → c a m ∈ l := by
  obtain ⟨l, h1, h2, h3⟩ := longRungs_along H a i (j - i) (by omega)
  rw [Nat.add_sub_cancel' hij] at h1
  refine ⟨l, h1, ladders_reverse h1, fun w => ?_, fun m m1 m2 => ?_⟩
  · rw [h2, ← Finset.sum_Ico_eq_sum_range (rungsSide c w a) i j, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m
    rw [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  · have := h3 (m - i) (by omega)
    rwa [Nat.add_sub_cancel' m1] at this

/-- **From the last column back to the rung `k`, across, on to column `m ≤ k` and again to the last column.** -/
theorem unevenSides_tail (H : RungsLadder G B K c) (s : Bool) {k m : ℕ} (hk : k ≤ K) (hm : m ≤ k) :
    ∃ l, LooksWay G B (c s K) (c (!s) K) l ∧ (∀ w, walkWeight w l = rungsRung c w k + (∑ j ∈ Finset.range K, (if k ≤ j ∧ j < K then rungsSide c w s j else 0) +
      ∑ j ∈ Finset.range K, (if m ≤ j ∧ j < k then rungsSide c w (!s) j else 0) + ∑ j ∈ Finset.range K, if m ≤ j ∧ j < K then rungsSide c w (!s) j else 0)) ∧
      ∀ i, m ≤ i → i ≤ K → c (!s) i ∈ l := by
  obtain ⟨l1, -, a2, a3, -⟩ := unevenSides_leg H s hk (le_refl K)
  obtain ⟨l2, -, b2, b3, -⟩ := unevenSides_leg H (!s) hm hk
  obtain ⟨l3, d1, -, d3, d4⟩ := unevenSides_leg H (!s) (hm.trans hk) (le_refl K)
  obtain ⟨M1, m1, m2, -⟩ := longRungs_glue a2 (rungs_pair (H.rung s hk))
  obtain ⟨M2, n1, n2, -⟩ := longRungs_glue m1 b2
  obtain ⟨M3, p1, p2, p3⟩ := longRungs_glue n1 d1
  refine ⟨M3, p1, fun w => ?_, fun i h1 h2 => (p3 _).2 (Or.inr (d4 i h1 h2))⟩
  rw [p2, n2, m2, rungs_pair_weight, rungs_rung w, looks_reverse, looks_reverse, a3, b3, d3]
  ring

/-- The other node of column `j` by way of the columns `0, …, j`. -/
theorem unevenSides_left (H : RungsLadder G B K c) (w : Sym2 V → ℝ) : ∀ j ≤ K, ∀ a, ∃ l, LooksWay G B (c a j) (c (!a) j) l ∧ walkWeight w l = rungsLeft c w j
  | 0, h, a => ⟨_, rungs_pair (H.rung a h), by rw [rungs_pair_weight, rungs_rung w a]; rfl⟩
  | j + 1, h, a => by
    rcases le_total (rungsRung c w (j + 1)) (rungsBoth c w j + rungsLeft c w j) with h1 | h1
    · exact ⟨_, rungs_pair (H.rung a h), by rw [rungs_pair_weight, rungs_rung w a, rungsLeft, min_eq_left h1]⟩
    · obtain ⟨l, l1, l2⟩ := unevenSides_left H w j (by omega) a
      have hj : j < K := by omega
      obtain ⟨M, m1, m2, -⟩ := longRungs_glue (rungs_pair (looks_symm (H.side a hj))) l1
      obtain ⟨N, n1, n2, -⟩ := longRungs_glue m1 (rungs_pair (H.side (!a) hj))
      refine ⟨N, n1, ?_⟩
      rw [n2, m2, l2, rungs_pair_weight, rungs_pair_weight, rungsLeft, min_eq_right h1, rungs_both w a, Sym2.eq_swap (a := c a (j + 1))]
      unfold rungsSide
      ring

/-- The distance on the left is at most any rung there and the side links up to it. -/
theorem unevenSides_left_le (w : Sym2 V → ℝ) {i : ℕ} : ∀ {j : ℕ}, i ≤ j → rungsLeft c w j ≤ rungsRung c w i + ∑ m ∈ Finset.Ico i j, rungsBoth c w m := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => cases i <;> simp [rungsLeft]
  | succ j hij ih =>
    rw [Finset.sum_Ico_succ_top hij, rungsLeft]
    exact (min_le_right _ _).trans (by linarith)

/-- The same on the right. -/
theorem unevenSides_right_le (w : Sym2 V → ℝ) : ∀ (d j e : ℕ), e ≤ d → rungsRight c w d j ≤ rungsRung c w (j + e) + ∑ m ∈ Finset.Ico j (j + e), rungsBoth c w m
  | 0, j, e, h => by obtain rfl : e = 0 := by omega
                     simp [rungsRight]
  | d + 1, j, 0, _ => by simp [rungsRight]
  | d + 1, j, e + 1, h => by
    have ih := unevenSides_right_le w d (j + 1) e (by omega)
    rw [rungsRight_succ, Finset.sum_eq_sum_Ico_succ_bot (show j < j + (e + 1) by omega)]
    refine (min_le_right _ _).trans ?_
    rw [show j + 1 + e = j + (e + 1) by omega] at ih
    linarith

end Ways

/-! ## Two walks from one: cutting at a bridge -/

section Cut

variable {V : Type}

/-- A walk that does not use the link `E`. -/
theorem unevenSides_avoid [DecidableEq V] {R : V → V → Prop} {E : Sym2 V} : ∀ l : List V, l.IsChain R → modesUse E l = 0 → l.IsChain fun a b => R a b ∧ s(a, b) ≠ E
  | [], _, _ => List.isChain_nil
  | [x], _, _ => List.isChain_singleton x
  | a :: b :: l, h, h0 => by
    have h := List.isChain_cons_cons.1 h
    have e : modesUse E (a :: b :: l) = (if s(a, b) = E then 1 else 0) + modesUse E (b :: l) := rfl
    rw [e] at h0
    refine List.isChain_cons_cons.2 ⟨⟨h.1, fun hE => ?_⟩, unevenSides_avoid _ h.2 (by omega)⟩
    rw [ite_eq_left hE] at h0
    omega

open Classical in
/-- **A walk cut at a bridge.**  `x₀y₀` is the only link between the nodes in `S` and the others.  A walk that ends outside `S` gives one walk inside `S` that ends in `x₀` and one outside that starts in
`y₀`, together with the same nodes, and the price of both and of the bridge is at most the price of the walk. -/
theorem unevenSides_bridge {R : V → V → Prop} {S : V → Prop} {x₀ y₀ : V} (hb : ∀ a b, R a b → (S a ↔ S b) ∨ (a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀)) (hx₀ : S x₀) (hy₀ : ¬ S y₀)
    {y : V} (hy : ¬ S y) : ∀ (l : List V) (x : V), (x :: l).getLast? = some y → (x :: l).IsChain R → ∃ P₁ P₂ : List V, (P₁.IsChain R ∧ P₁.head? = some (if S x then x else x₀) ∧
      P₁.getLast? = some x₀ ∧ ∀ v ∈ P₁, S v) ∧ (P₂.IsChain R ∧ P₂.head? = some (if S x then y₀ else x) ∧ P₂.getLast? = some y ∧ ∀ v ∈ P₂, ¬ S v) ∧
      (∀ v ∈ x :: l, v ∈ P₁ ∨ v ∈ P₂) ∧ (∀ v ∈ P₂, v ∈ x :: l ∨ v = y₀) ∧
      ∀ w : Sym2 V → ℝ, (∀ a b, R a b → 0 ≤ w s(a, b)) → walkWeight w P₁ + walkWeight w P₂ + (if S x then w s(x₀, y₀) else 0) ≤ walkWeight w (x :: l)
  | [], x, hl, _ => by
    obtain rfl : x = y := by simpa using hl
    refine ⟨[x₀], [x], ⟨List.isChain_singleton _, by simp [hy], rfl, by simpa using hx₀⟩, ⟨List.isChain_singleton _, by simp [hy], rfl, by simpa using hy⟩, by simp, by simp, fun w _ => ?_⟩
    simp [walkWeight, hy]
  | b :: l, x, hl, hc => by
    rw [List.getLast?_cons_cons] at hl
    have hc := List.isChain_cons_cons.1 hc
    obtain ⟨P₁, P₂, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, hm, hs, hw⟩ := unevenSides_bridge hb hx₀ hy₀ hy l b hl hc.2
    have grow : ∀ {P : List V} {q : V}, P.IsChain R → P.head? = some b → P.getLast? = some q → (x :: P).IsChain R ∧ (x :: P).getLast? = some q ∧ ∀ w, walkWeight w (x :: P) = w s(x, b) + walkWeight w P :=
      fun {P q} h1 h2 h3 => by
        cases P with
        | nil => simp at h2
        | cons d P =>
          obtain rfl : d = b := by simpa using h2
          exact ⟨List.isChain_cons_cons.2 ⟨hc.1, h1⟩, by rw [List.getLast?_cons_cons]; exact h3, fun w => rfl⟩
    by_cases hx : S x <;> by_cases hbS : S b
    · rw [ite_eq_left hbS] at a2 b2
      obtain ⟨g1, g2, g3⟩ := grow a1 a2 a3
      refine ⟨x :: P₁, P₂, ⟨g1, by simp [hx], g2, fun v hv => ?_⟩, ⟨b1, by simp [hx, b2], b3, b4⟩, fun v hv => ?_, fun v hv => ?_, fun w hw' => ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact hx
        · exact a4 v hv
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inl (by simp)
        · exact (hm v hv).imp (List.mem_cons_of_mem _) id
      · exact (hs v hv).imp (List.mem_cons_of_mem _) id
      · have := hw w hw'
        rw [ite_eq_left hbS] at this
        rw [ite_eq_left hx, g3]
        simp only [walkWeight]
        linarith
    · obtain ⟨rfl, rfl⟩ : x = x₀ ∧ b = y₀ := by
        rcases hb x b hc.1 with h | h | h
        · exact absurd (h.1 hx) hbS
        · exact h
        · exact absurd (h.1 ▸ hx) hy₀
      rw [ite_eq_right hbS] at a2 b2
      refine ⟨P₁, P₂, ⟨a1, by simp [a2], a3, a4⟩, ⟨b1, by simp [hx, b2], b3, b4⟩, fun v hv => ?_, fun v hv => ?_, fun w hw' => ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inl (List.mem_of_mem_head? a2)
        · exact hm v hv
      · exact (hs v hv).imp (List.mem_cons_of_mem _) id
      · have := hw w hw'
        rw [ite_eq_right hbS] at this
        rw [ite_eq_left hx]
        simp only [walkWeight]
        linarith
    · obtain ⟨rfl, rfl⟩ : x = y₀ ∧ b = x₀ := by
        rcases hb x b hc.1 with h | h | h
        · exact absurd (h.2 hbS) hx
        · exact absurd (h.1 ▸ hx₀) hx
        · exact h
      rw [ite_eq_left hbS] at a2 b2
      refine ⟨P₁, P₂, ⟨a1, by simp [hx, a2], a3, a4⟩, ⟨b1, by simp [b2], b3, b4⟩, fun v hv => ?_, fun v hv => ?_, fun w hw' => ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inr (List.mem_of_mem_head? b2)
        · exact hm v hv
      · exact (hs v hv).imp (List.mem_cons_of_mem _) id
      · have := hw w hw'
        rw [ite_eq_left hbS] at this
        rw [ite_eq_right hx]
        have h0 := hw' _ _ hc.1
        rw [Sym2.eq_swap] at this
        simp only [walkWeight]
        linarith
    · rw [ite_eq_right hbS] at a2 b2
      obtain ⟨g1, g2, g3⟩ := grow b1 b2 b3
      refine ⟨P₁, x :: P₂, ⟨a1, by simp [hx, a2], a3, a4⟩, ⟨g1, by simp [hx], g2, fun v hv => ?_⟩, fun v hv => ?_, fun v hv => ?_, fun w hw' => ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact hx
        · exact b4 v hv
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inr (by simp)
        · exact (hm v hv).imp id (List.mem_cons_of_mem _)
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inl (by simp)
        · exact (hs v hv).imp (List.mem_cons_of_mem _) id
      · have := hw w hw'
        rw [ite_eq_right hbS] at this
        rw [ite_eq_right hx, g3]
        simp only [walkWeight]
        linarith

end Cut

/-! ## A piece in which every side link is used: see all rungs, then cross -/

section Block

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- **The last crossing is chosen after all rungs have been seen.**  `A` is a fixed way that ends in the last column and sees every rung.  The plan `A`, back to the rung `i`, across, on to column `m` and to
the end is replaced by the same with the cheapest rung, if this pays.  It never costs more, and it saves what the rung `i` costs more than any other rung, up to `2θ` times the side links. -/
theorem unevenSides_choose (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {g : V} {s : Bool} {i m : ℕ} (hi : i ≤ K) (hm : m ≤ i)
    {A P : List V} (hA : LooksWay G B g (c s K) A) (hs : ∀ j ≤ K, c s j ∈ A) (ho : ∀ j < m, c (!s) j ∈ A)
    (hP : ∀ w, ChordsOk G B lo θ w → walkWeight w A + (rungsRung c w i + (∑ j ∈ Finset.range K, (if i ≤ j ∧ j < K then rungsSide c w s j else 0) +
      ∑ j ∈ Finset.range K, (if m ≤ j ∧ j < i then rungsSide c w (!s) j else 0) + ∑ j ∈ Finset.range K, if m ≤ j ∧ j < K then rungsSide c w (!s) j else 0)) ≤ walkWeight w P) :
    ∃ (W : (Sym2 V → ℝ) → List V) (T : (Sym2 V → ℝ) → ℝ), ModesOnline W ∧ (∀ w, LooksWay G B g (c (!s) K) (W w)) ∧ (∀ w, ∀ v ∈ B, v ∈ W w) ∧ (∀ w, 0 ≤ T w) ∧
      (∀ w, ChordsOk G B lo θ w → walkWeight w (W w) + T w ≤ walkWeight w P) ∧
      ∀ w, ∀ k ≤ K, rungsRung c w i - rungsRung c w k - 2 * θ * ∑ j ∈ Finset.range K, rungsBoth c lo j ≤ T w := by
  classical
  obtain ⟨L, a1, a2, a3⟩ := unevenSides_tail H s hi hm
  have alt := fun k (hk : k ≤ K) => unevenSides_tail H s hk (Nat.zero_le k)
  choose! N n1 n2 n3 using alt
  have hex : ∀ ν : Sym2 V → ℝ, ∃ k ≤ K, ∀ j ≤ K, rungsRung c ν k ≤ rungsRung c ν j := fun ν => by
    obtain ⟨k, hk, h⟩ := Finset.exists_min_image (Finset.range (K + 1)) (rungsRung c ν) ⟨0, by simp⟩
    exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), fun j hj => h j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
  choose k hk hkm using hex
  set E := 2 * θ * ∑ j ∈ Finset.range K, rungsBoth c lo j with hE
  have seen : ∀ w, ∀ j ≤ K, rungsRung c (chordsSeen A (fun _ => 0) w) j = rungsRung c w j := fun w j hj => by
    have h : chordsSeen A (fun _ => 0) w s(c false j, c true j) = w s(c false j, c true j) := looks_seen (hs j hj) (by cases s <;> simp)
    exact h
  let U : (Sym2 V → ℝ) → List V := fun ν => if rungsRung c ν (k ν) + E ≤ rungsRung c ν i then N (k ν) else L
  have hU : ∀ ν, LooksWay G B (c s K) (c (!s) K) (U ν) := fun ν => by
    simp only [U]; split_ifs
    · exact n1 _ (hk ν)
    · exact a1
  refine ⟨fun w => A.dropLast ++ U (chordsSeen A (fun _ => 0) w), fun w => max 0 (rungsRung c w i - rungsRung c w (k (chordsSeen A (fun _ => 0) w)) - E),
    looks_online hA.last (fun _ => 0) (W := fun ν _ => U ν) (fun _ => modes_online_const _) (fun ν _ => (hU ν).head), fun w => hA.glue (hU _), fun w v hv => ?_, fun w => le_max_left _ _,
    fun w hw => ?_, fun w j hj => ?_⟩
  · obtain ⟨f, j, hj, rfl⟩ := (H.mem v).1 hv
    rw [looks_glue_mem hA.last (hU _).head]
    rcases opposite_two c s f j with h | h <;> rw [h]
    · exact Or.inl (hs j hj)
    · simp only [U]
      split_ifs
      · exact Or.inr (n3 _ (hk _) j (Nat.zero_le _) hj)
      · rcases Nat.lt_or_ge j m with h' | h'
        · exact Or.inl (ho j h')
        · exact Or.inr (a3 j h' hj)
  · obtain ⟨ws, wr⟩ := H.ok hlo hw
    have h0 : ∀ f, ∀ j ∈ Finset.range K, 0 ≤ rungsSide c w f j := fun f j hj => by
      have := ws f j (Finset.mem_range.1 hj); linarith
    have ite0 : ∀ (f : Bool) (Q : ℕ → Prop) [DecidablePred Q], 0 ≤ ∑ j ∈ Finset.range K, (if Q j then rungsSide c w f j else 0) ∧
        ∑ j ∈ Finset.range K, (if Q j then rungsSide c w f j else 0) ≤ ∑ j ∈ Finset.range K, rungsSide c w f j := fun f Q _ =>
      ⟨Finset.sum_nonneg fun j hj => by split_ifs; exacts [h0 f j hj, le_rfl], Finset.sum_le_sum fun j hj => by split_ifs; exacts [le_rfl, h0 f j hj]⟩
    have hp := hP w hw
    show walkWeight w (A.dropLast ++ U _) + _ ≤ _
    rw [looks_glue_weight w hA.last (hU _).head]
    simp only [U]
    rw [seen w _ (hk _), seen w i hi]
    split_ifs with h
    · rw [max_eq_right (by linarith), n2 _ (hk _)]
      have hb : ∑ j ∈ Finset.range K, rungsSide c w s j + ∑ j ∈ Finset.range K, rungsSide c w (!s) j ≤ θ * ∑ j ∈ Finset.range K, rungsBoth c lo j := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [rungs_both lo s j]
        have := (ws s j (Finset.mem_range.1 hj)).2.2
        have := (ws (!s) j (Finset.mem_range.1 hj)).2.2
        linarith
      have b1 := ite0 s (fun j => i ≤ j ∧ j < K)
      have b2 := ite0 (!s) (fun j => m ≤ j ∧ j < i)
      have b3 := ite0 (!s) (fun j => m ≤ j ∧ j < K)
      have b4 := ite0 s (fun j => k (chordsSeen A (fun _ => 0) w) ≤ j ∧ j < K)
      have b5 := ite0 (!s) (fun j => 0 ≤ j ∧ j < k (chordsSeen A (fun _ => 0) w))
      have b6 := ite0 (!s) (fun j => 0 ≤ j ∧ j < K)
      have b7 := Finset.sum_nonneg (h0 s)
      linarith [b1.1, b2.1, b3.1, b4.2, b5.2, b6.2]
    · rw [max_eq_left (by linarith), a2]
      linarith
  · have h1 := hkm (chordsSeen A (fun _ => 0) w) j hj
    rw [seen w _ (hk _), seen w j hj] at h1
    exact le_trans (by linarith) (le_max_right _ _)

variable {p q : Bool} {P : List V}

/-- **Parity at one node set**: the side link of gap `g` on the side `a` and the rungs up to `g`. -/
theorem unevenSides_parity (H : RungsLadder G B K c) (hP : ModesTour G B (c p 0) (c q K) P) (a : Bool) {g : ℕ} (hg : g < K) :
    (longRungsUse c P (some a, g) + ∑ i ∈ Finset.range (g + 1), longRungsUse c P (none, i)) % 2 = 0 ↔ a ≠ p := by
  have h := opposite_cut_parity H (fun f k => f = a ∧ k ≤ g) hP
  have e : oppositeCut K (fun f k => f = a ∧ k ≤ g) = insert (some a, g) ((Finset.range (g + 1)).image fun i => ((none : Option Bool), i)) := by
    ext ⟨x, i⟩
    rw [opposite_mem_cut, opposite_links]
    rcases x with _ | f
    · simp only [oppositeTail, oppositeHead, Finset.mem_insert, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      cases a <;> simp <;> omega
    · simp only [oppositeTail, oppositeHead, Finset.mem_insert, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      by_cases hf : f = a
      · simp [hf]; omega
      · simp [hf]
  rw [e, Finset.sum_insert (by simp), Finset.sum_image (fun x _ y _ h => by simpa using h)] at h
  refine Iff.trans h ?_
  constructor
  · rintro h1 rfl
    have := (h1.1 ⟨rfl, Nat.zero_le _⟩).2
    omega
  · intro h1
    exact ⟨fun h2 => absurd h2.1.symm h1, fun h2 => by have := h2.2; omega⟩

/-- **Parity of all rungs**: even exactly if the walk starts and ends on one side. -/
theorem unevenSides_parity_all (H : RungsLadder G B K c) (hP : ModesTour G B (c p 0) (c q K) P) :
    (∑ i ∈ Finset.range (K + 1), longRungsUse c P (none, i)) % 2 = 0 ↔ p = q := by
  have h := opposite_cut_parity H (fun f _ => f = p) hP
  have e : oppositeCut K (fun f _ => f = p) = (Finset.range (K + 1)).image fun i => ((none : Option Bool), i) := by
    ext ⟨x, i⟩
    rw [opposite_mem_cut, opposite_links]
    rcases x with _ | f
    · simp only [oppositeTail, oppositeHead, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      cases p <;> simp
    · simp [oppositeTail, oppositeHead]
  rw [e, Finset.sum_image (fun x _ y _ h => by simpa using h)] at h
  refine Iff.trans h ?_
  constructor
  · exact fun h1 => (h1.1 rfl).symm
  · rintro rfl; exact Iff.rfl

/-- The first and the last number that is not zero. -/
theorem unevenSides_first_last (n : ℕ → ℕ) (K : ℕ) (h : ∑ i ∈ Finset.range (K + 1), n i ≠ 0) :
    ∃ i₁ i₂, i₁ ≤ i₂ ∧ i₂ ≤ K ∧ n i₁ ≠ 0 ∧ n i₂ ≠ 0 ∧ (∀ g < i₁, ∑ i ∈ Finset.range (g + 1), n i = 0) ∧
      (∀ g, i₂ ≤ g → g ≤ K → ∑ i ∈ Finset.range (g + 1), n i = ∑ i ∈ Finset.range (K + 1), n i) ∧
      ∀ g, i₁ ≤ g → g < i₂ → 1 ≤ ∑ i ∈ Finset.range (g + 1), n i ∧ ∑ i ∈ Finset.range (g + 1), n i + 1 ≤ ∑ i ∈ Finset.range (K + 1), n i := by
  classical
  set F := (Finset.range (K + 1)).filter fun i => n i ≠ 0 with hF
  have hne : F.Nonempty := by
    obtain ⟨i, hi, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨i, Finset.mem_filter.2 ⟨hi, h0⟩⟩
  have m1 := Finset.mem_filter.1 (F.min'_mem hne)
  have m2 := Finset.mem_filter.1 (F.max'_mem hne)
  have l1 : ∀ i ≤ K, n i ≠ 0 → F.min' hne ≤ i ∧ i ≤ F.max' hne := fun i hi h0 =>
    have := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi), h0⟩
    ⟨F.min'_le i this, F.le_max' i this⟩
  have k2 : F.max' hne ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 m2.1)
  refine ⟨F.min' hne, F.max' hne, F.min'_le _ (F.max'_mem hne), k2, m1.2, m2.2, fun g hg => ?_, fun g h1 h2 => ?_, fun g h1 h2 => ⟨?_, ?_⟩⟩
  · refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.1 hi
    by_contra h0
    have h3 := F.min'_le _ (F.max'_mem hne)
    have := (l1 i (by omega) h0).1
    omega
  · refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i hi hi' => ?_
    have := Finset.mem_range.1 hi
    rw [Finset.mem_range] at hi'
    by_contra h0
    have := (l1 i (by omega) h0).2
    omega
  · have := Finset.single_le_sum (f := n) (s := Finset.range (g + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show F.min' hne < g + 1 by omega))
    have := m1.2
    omega
  · have h3 : F.max' hne ∉ Finset.range (g + 1) := by rw [Finset.mem_range]; omega
    have h4 := Finset.sum_le_sum_of_subset (f := n) (s := insert (F.max' hne) (Finset.range (g + 1))) (t := Finset.range (K + 1)) (fun i hi => by
      rw [Finset.mem_insert, Finset.mem_range] at hi
      rw [Finset.mem_range]; omega)
    rw [Finset.sum_insert h3] at h4
    have := m2.2
    omega

/-- **The plan for a piece in which the lower-optimal walk uses every side link.**  It costs at most the walk `P`.  Either some rung is short against the side links, or `P` uses a rung `i` and the plan saves
what this rung costs more than any other rung of the piece, up to `2θ` times the side links. -/
theorem unevenSides_block (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hP : ModesTour G B (c p 0) (c q K) P)
    (hfull : ∀ a, ∀ j < K, longRungsUse c P (some a, j) ≠ 0) (hmin : ∀ Q, ModesTour G B (c p 0) (c q K) Q → walkWeight lo P ≤ walkWeight lo Q) :
    ∃ (W : (Sym2 V → ℝ) → List V) (T : (Sym2 V → ℝ) → ℝ), ModesOnline W ∧ (∀ w, LooksWay G B (c p 0) (c q K) (W w)) ∧ (∀ w, ∀ v ∈ B, v ∈ W w) ∧ (∀ w, 0 ≤ T w) ∧
      (∀ w, ChordsOk G B lo θ w → walkWeight w (W w) + T w ≤ walkWeight w P) ∧
      ((∃ i ≤ K, rungsRung c lo i ≤ 2 * ∑ j ∈ Finset.range K, rungsBoth c lo j) ∨ ∃ i ≤ K, longRungsUse c P (none, i) ≠ 0 ∧
        ∀ w, ∀ k ≤ K, rungsRung c w i - rungsRung c w k - 2 * θ * ∑ j ∈ Finset.range K, rungsBoth c lo j ≤ T w) := by
  have par := unevenSides_parity_all H hP
  set N := ∑ i ∈ Finset.range (K + 1), longRungsUse c P (none, i) with hN
  have mul : ∀ {k m : ℕ} {x : ℝ}, k ≤ m → 0 ≤ x → (k : ℝ) * x ≤ m * x := fun h hx => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hx
  have okl : ChordsOk G B lo θ lo := fun a b h => ⟨le_rfl, by have := hlo a b h; nlinarith⟩
  have N0 : N ≠ 0 := fun h0 => by
    have h1 := longRungs_cut H (fun f _ => f = p) hP (fun x hx => by
      obtain ⟨x, i⟩ := x
      obtain ⟨h1, h2⟩ := opposite_mem_cut.1 hx
      rw [opposite_links] at h1
      rcases x with _ | f
      · exact Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_range.2 (by omega))
      · exact absurd Iff.rfl h2) (a := p) (b := !p) (i := 0) (k := 0) (Nat.zero_le _) (Nat.zero_le _)
    simp at h1
  -- the sides, written from the side `p`
  have hside : ∀ (w : Sym2 V → ℝ) j, (longRungsUse c P (some false, j) : ℝ) * rungsSide c w false j + (longRungsUse c P (some true, j) : ℝ) * rungsSide c w true j =
      (longRungsUse c P (some p, j) : ℝ) * rungsSide c w p j + (longRungsUse c P (some (!p), j) : ℝ) * rungsSide c w (!p) j := fun w j => by
    cases p
    · rfl
    · exact add_comm _ _
  by_cases h3 : 3 ≤ N
  · -- many rungs: some rung is short
    refine ⟨fun _ => P, fun _ => 0, modes_online_const _, fun _ => looks_way hP, fun _ v hv => (hP.mem v).2 hv, fun _ => le_rfl, fun w _ => by simp, Or.inl ?_⟩
    obtain ⟨L, L1, L2, L3⟩ := longRungs_through H p q (Nat.zero_le K) (le_refl K)
    obtain ⟨i, hi, him⟩ := Finset.exists_min_image (Finset.range (K + 1)) (rungsRung c lo) ⟨0, by simp⟩
    have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨M, m1, m2, m3⟩ := L3 i hi
    have hT : ModesTour G B (c p 0) (c q K) (L.dropLast ++ M) := (L1.glue m1).tour fun v hv => by
      obtain ⟨f, m, hm, rfl⟩ := (H.mem v).1 hv
      rw [looks_glue_mem L1.last m1.head]
      rcases opposite_two c p f m with h | h <;> rw [h]
      · exact Or.inl (L2 m hm)
      · exact Or.inr (m2 m hm)
    have k1 := hmin _ hT
    rw [looks_glue_weight lo L1.last m1.head] at k1
    have k2 := m3 lo fun u v h => (hlo u v h).le
    refine ⟨i, hi, ?_⟩
    have r0 : 0 < rungsRung c lo i := hlo _ _ (H.rung false hi)
    have k3 : (N : ℝ) * rungsRung c lo i ≤ ∑ j ∈ Finset.range (K + 1), (longRungsUse c P (none, j) : ℝ) * rungsRung c lo j := by
      rw [hN, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (him j hj) (Nat.cast_nonneg _)
    have k4 : ∑ j ∈ Finset.range K, rungsBoth c lo j ≤ ∑ j ∈ Finset.range K,
        ((longRungsUse c P (some false, j) : ℝ) * rungsSide c lo false j + (longRungsUse c P (some true, j) : ℝ) * rungsSide c lo true j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      have a1 := mul (Nat.one_le_iff_ne_zero.2 (hfull false j hj)) (hlo _ _ (H.side false hj)).le
      have a2 := mul (Nat.one_le_iff_ne_zero.2 (hfull true j hj)) (hlo _ _ (H.side true hj)).le
      unfold rungsBoth rungsSide
      push_cast at a1 a2
      linarith
    rw [longRungs_weight H lo hP] at k1
    have k5 : (((if q = p then 2 else 1 : ℕ) : ℝ) + 2) * rungsRung c lo i ≤ N * rungsRung c lo i := by
      refine mul_le_mul_of_nonneg_right ?_ r0.le
      have : (if q = p then 2 else 1) + 2 ≤ N := by
        split_ifs with h
        · have := par.2 h.symm; omega
        · have := fun h' => h (par.1 h').symm; omega
      exact_mod_cast this
    linarith
  · obtain ⟨i₁, i₂, h12, h2K, n1, n2, r1, r2, r3⟩ := unevenSides_first_last (fun i => longRungsUse c P (none, i)) K N0
    rw [← hN] at r2 r3
    have side0 : ∀ {w}, ChordsOk G B lo θ w → ∀ f, ∀ j < K, 0 ≤ rungsSide c w f j := fun {w} hw f j hj => by
      have := (H.ok hlo hw).1 f j hj; linarith
    have rung0 : ∀ {w}, ChordsOk G B lo θ w → ∀ j ≤ K, 0 ≤ rungsRung c w j := fun {w} hw j hj => by
      have := (H.ok hlo hw).2 j hj; linarith
    have one : ∀ {w}, ChordsOk G B lo θ w → ∀ f, ∀ j < K, rungsSide c w f j ≤ longRungsUse c P (some f, j) * rungsSide c w f j := fun {w} hw f j hj => by
      have := mul (Nat.one_le_iff_ne_zero.2 (hfull f j hj)) (side0 hw f j hj); push_cast at this; linarith
    have two : ∀ {w}, ChordsOk G B lo θ w → ∀ f, ∀ j < K, longRungsUse c P (some f, j) % 2 = 0 → 2 * rungsSide c w f j ≤ longRungsUse c P (some f, j) * rungsSide c w f j := fun {w} hw f j hj he => by
      have h1 := hfull f j hj
      have := mul (show 2 ≤ longRungsUse c P (some f, j) by omega) (side0 hw f j hj); push_cast at this; linarith
    by_cases hpq : p = q
    · -- back to the own side: two crossings
      subst hpq
      have hN2 : N = 2 := by have := par.2 rfl; omega
      obtain ⟨l1, a1, -, a3, a4⟩ := unevenSides_leg H p (Nat.zero_le i₁) (h12.trans h2K)
      obtain ⟨l2, -, b2, b3, b4⟩ := unevenSides_leg H (!p) (Nat.zero_le i₁) (h12.trans h2K)
      obtain ⟨l3, d1, -, d3, d4⟩ := unevenSides_leg H (!p) (Nat.zero_le K) (le_refl K)
      obtain ⟨M1, e1, e2, e3⟩ := longRungs_glue a1 (rungs_pair (H.rung p (h12.trans h2K)))
      obtain ⟨M2, f1, f2, f3⟩ := longRungs_glue e1 b2
      obtain ⟨A, g1, g2, g3⟩ := longRungs_glue f1 d1
      obtain ⟨W, T, w1, w2, w3, w4, w5, w6⟩ := unevenSides_choose H hlo (P := P) h2K h12 g1 (fun j hj => (g3 _).2 (Or.inr (d4 j (Nat.zero_le _) hj)))
        (fun j hj => (g3 _).2 (Or.inl ((f3 _).2 (Or.inl ((e3 _).2 (Or.inl (by rw [Bool.not_not]; exact a4 j (Nat.zero_le _) hj.le))))))) fun w hw => by
          rw [g2, f2, e2, rungs_pair_weight, rungs_rung w, looks_reverse, a3, b3, d3, longRungs_weight H w hP, Bool.not_not]
          have k1 : rungsRung c w i₁ + rungsRung c w i₂ ≤ ∑ j ∈ Finset.range (K + 1), (longRungsUse c P (none, j) : ℝ) * rungsRung c w j := by
            have hnn : ∀ j ∈ Finset.range (K + 1), 0 ≤ (longRungsUse c P (none, j) : ℝ) * rungsRung c w j := fun j hj =>
              mul_nonneg (Nat.cast_nonneg _) (rung0 hw j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
            rcases h12.eq_or_lt with h | h
            · subst h
              have x1 : longRungsUse c P (none, i₁) = 2 := by
                have x2 := r2 i₁ le_rfl h2K
                rw [Finset.sum_range_succ] at x2
                rcases Nat.eq_zero_or_pos i₁ with h0 | h0
                · subst h0; simpa [hN2] using x2
                · have x3 := r1 (i₁ - 1) (by omega)
                  rw [Nat.sub_add_cancel h0] at x3
                  omega
              have x4 := Finset.single_le_sum hnn (Finset.mem_range.2 (Nat.lt_succ_of_le h2K))
              rw [x1] at x4
              push_cast at x4
              linarith
            · have x1 := Finset.sum_le_sum_of_subset_of_nonneg (s := {i₁, i₂}) (t := Finset.range (K + 1)) (fun j hj => by
                rw [Finset.mem_insert, Finset.mem_singleton] at hj
                rw [Finset.mem_range]; omega) fun j hj _ => hnn j hj
              rw [Finset.sum_pair h.ne] at x1
              have x2 := mul (Nat.one_le_iff_ne_zero.2 n1) (rung0 hw i₁ (h12.trans h2K))
              have x3 := mul (Nat.one_le_iff_ne_zero.2 n2) (rung0 hw i₂ h2K)
              push_cast at x2 x3
              linarith
          have k2 : ∑ j ∈ Finset.range K, ((if 0 ≤ j ∧ j < i₁ then rungsSide c w p j else 0) + (if 0 ≤ j ∧ j < i₁ then rungsSide c w (!p) j else 0) +
              (if 0 ≤ j ∧ j < K then rungsSide c w (!p) j else 0) + (if i₂ ≤ j ∧ j < K then rungsSide c w (!p) j else 0) + (if i₁ ≤ j ∧ j < i₂ then rungsSide c w p j else 0) +
              if i₁ ≤ j ∧ j < K then rungsSide c w p j else 0) ≤ ∑ j ∈ Finset.range K,
                ((longRungsUse c P (some false, j) : ℝ) * rungsSide c w false j + (longRungsUse c P (some true, j) : ℝ) * rungsSide c w true j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj := Finset.mem_range.1 hj
            rw [hside]
            have y1 := one hw p j hj
            have y2 := one hw (!p) j hj
            have y3 := side0 hw p j hj
            have y4 := side0 hw (!p) j hj
            have z1 := unevenSides_parity H hP p hj
            have z2 := unevenSides_parity H hP (!p) hj
            by_cases hc : i₁ ≤ j ∧ j < i₂
            · have x := r3 j hc.1 hc.2
              have x0 := two hw p j hj (by simp at z1; omega)
              split_ifs <;> first | omega | linarith
            · have x : (∑ i ∈ Finset.range (j + 1), longRungsUse c P (none, i)) % 2 = 0 := by
                rcases Nat.lt_or_ge j i₁ with h | h
                · rw [r1 j h]
                · rw [r2 j (by omega) hj.le, hN2]
              have x0 := two hw (!p) j hj (by simp at z2; omega)
              split_ifs <;> first | omega | linarith
          simp only [Finset.sum_add_distrib] at k2 ⊢
          linarith
      rw [Bool.not_not] at w2
      exact ⟨W, T, w1, w2, w3, w4, w5, Or.inr ⟨i₂, h2K, n2, w6⟩⟩
    · -- to the other side: one crossing
      obtain rfl : q = !p := by revert hpq; cases p <;> cases q <;> simp
      have hN1 : N = 1 := by
        have h : N % 2 ≠ 0 := fun h => hpq (par.1 h)
        omega
      obtain rfl : i₁ = i₂ := by
        rcases h12.eq_or_lt with h | h
        · exact h
        · have := r3 i₁ le_rfl h; omega
      obtain ⟨l1, a1, -, a3, a4⟩ := unevenSides_leg H p (Nat.zero_le K) (le_refl K)
      obtain ⟨W, T, w1, w2, w3, w4, w5, w6⟩ := unevenSides_choose H hlo (P := P) h2K (Nat.zero_le i₁) a1 (fun j hj => a4 j (Nat.zero_le _) hj) (fun j hj => by omega) fun w hw => by
          rw [a3, longRungs_weight H w hP]
          have k1 : rungsRung c w i₁ ≤ ∑ j ∈ Finset.range (K + 1), (longRungsUse c P (none, j) : ℝ) * rungsRung c w j := by
            have hnn : ∀ j ∈ Finset.range (K + 1), 0 ≤ (longRungsUse c P (none, j) : ℝ) * rungsRung c w j := fun j hj =>
              mul_nonneg (Nat.cast_nonneg _) (rung0 hw j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
            have x4 := Finset.single_le_sum hnn (Finset.mem_range.2 (Nat.lt_succ_of_le h2K))
            have x2 := mul (Nat.one_le_iff_ne_zero.2 n1) (rung0 hw i₁ h2K)
            push_cast at x2
            linarith
          have k2 : ∑ j ∈ Finset.range K, ((if 0 ≤ j ∧ j < K then rungsSide c w p j else 0) + (if i₁ ≤ j ∧ j < K then rungsSide c w p j else 0) +
              (if 0 ≤ j ∧ j < i₁ then rungsSide c w (!p) j else 0) + if 0 ≤ j ∧ j < K then rungsSide c w (!p) j else 0) ≤ ∑ j ∈ Finset.range K,
                ((longRungsUse c P (some false, j) : ℝ) * rungsSide c w false j + (longRungsUse c P (some true, j) : ℝ) * rungsSide c w true j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj := Finset.mem_range.1 hj
            rw [hside]
            have y1 := one hw p j hj
            have y2 := one hw (!p) j hj
            have y3 := side0 hw p j hj
            have y4 := side0 hw (!p) j hj
            have z1 := unevenSides_parity H hP p hj
            have z2 := unevenSides_parity H hP (!p) hj
            rcases Nat.lt_or_ge j i₁ with h | h
            · have x := r1 j h
              have x0 := two hw (!p) j hj (by simp at z2; omega)
              split_ifs <;> first | omega | linarith
            · have x := r2 j h hj.le
              have x0 := two hw p j hj (by simp at z1; omega)
              split_ifs <;> first | omega | linarith
          simp only [Finset.sum_add_distrib] at k2 ⊢
          linarith
      exact ⟨W, T, w1, w2, w3, w4, w5, Or.inr ⟨i₁, h2K, n1, w6⟩⟩

end Block

/-! ## Some columns of a ladder -/

section Columns

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- The nodes of the columns `u, …, v`. -/
def unevenSidesCols (c : Bool → ℕ → V) (u v : ℕ) : Finset V := (Finset.Icc u v ×ˢ (Finset.univ : Finset Bool)).image fun p => c p.2 p.1

/-- Membership. -/
theorem unevenSides_mem {u v : ℕ} {x : V} : x ∈ unevenSidesCols c u v ↔ ∃ a i, u ≤ i ∧ i ≤ v ∧ c a i = x := by
  unfold unevenSidesCols
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, a⟩, h, rfl⟩
    have h := Finset.mem_Icc.1 (Finset.mem_product.1 h).1
    exact ⟨a, i, h.1, h.2, rfl⟩
  · rintro ⟨a, i, h1, h2, rfl⟩
    exact ⟨(i, a), Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, Finset.mem_univ _⟩, rfl⟩

/-- Membership of a node of the ladder. -/
theorem unevenSides_col (H : RungsLadder G B K c) {u v i : ℕ} {a : Bool} (hv : v ≤ K) (hi : i ≤ K) : c a i ∈ unevenSidesCols c u v ↔ u ≤ i ∧ i ≤ v := by
  rw [unevenSides_mem]
  constructor
  · rintro ⟨b, j, h1, h2, h⟩
    obtain ⟨-, rfl⟩ := H.inj _ _ _ _ (h2.trans hv) hi h
    exact ⟨h1, h2⟩
  · exact fun h => ⟨a, i, h.1, h.2, rfl⟩

/-- The columns lie in the ladder. -/
theorem unevenSides_cols_sub (H : RungsLadder G B K c) {u v : ℕ} (hv : v ≤ K) {x : V} (hx : x ∈ unevenSidesCols c u v) : x ∈ B := by
  obtain ⟨a, i, -, h, rfl⟩ := unevenSides_mem.1 hx
  exact H.node a (h.trans hv)

omit [DecidableEq V] in
/-- A way in a part is a way. -/
theorem unevenSides_mono {B' : Finset V} (h : ∀ x ∈ B', x ∈ B) {p q : V} {l : List V} (hl : LooksWay G B' p q l) : LooksWay G B p q l :=
  ⟨hl.head, hl.last, hl.chain.imp fun _ _ k => ⟨k.1, h _ k.2.1, h _ k.2.2⟩, fun v hv => h v (hl.sub v hv)⟩

/-- **Some columns of a ladder are a ladder.** -/
theorem unevenSides_sub (H : RungsLadder G B K c) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ K) : RungsLadder G (unevenSidesCols c u v) (v - u) fun a i => c a (u + i) := by
  refine ⟨fun a b i j hi hj h => ?_, fun x => ?_, fun x y => ?_⟩
  · obtain ⟨h1, h2⟩ := H.inj a b (u + i) (u + j) (by omega) (by omega) h
    exact ⟨h1, by omega⟩
  · rw [unevenSides_mem]
    constructor
    · rintro ⟨a, i, h1, h2, rfl⟩
      exact ⟨a, i - u, by omega, by simp only [Nat.add_sub_cancel' h1]⟩
    · rintro ⟨a, j, hj, rfl⟩
      exact ⟨a, u + j, by omega, by omega, rfl⟩
  · constructor
    · rintro ⟨h1, h2, h3⟩
      rcases (H.link x y).1 ⟨h1, unevenSides_cols_sub H hv h2, unevenSides_cols_sub H hv h3⟩ with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have k := (unevenSides_col H hv hj).1 h2
        exact Or.inl ⟨a, j - u, by omega, by simp only [Nat.add_sub_cancel' k.1], by simp only [Nat.add_sub_cancel' k.1]⟩
      · have k := (unevenSides_col H hv hj.le).1 h2
        have k' := (unevenSides_col H hv hj).1 h3
        exact Or.inr ⟨a, j - u, by omega, Or.inl ⟨by simp only [Nat.add_sub_cancel' k.1], by simp only [← Nat.add_assoc, Nat.add_sub_cancel' k.1]⟩⟩
      · have k := (unevenSides_col H hv hj.le).1 h3
        have k' := (unevenSides_col H hv hj).1 h2
        exact Or.inr ⟨a, j - u, by omega, Or.inr ⟨by simp only [← Nat.add_assoc, Nat.add_sub_cancel' k.1], by simp only [Nat.add_sub_cancel' k.1]⟩⟩
    · rintro (⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact ⟨(H.rung a (show u + j ≤ K by omega)).1, unevenSides_mem.2 ⟨_, _, by omega, by omega, rfl⟩, unevenSides_mem.2 ⟨_, _, by omega, by omega, rfl⟩⟩
      · exact ⟨(H.side a (show u + j < K by omega)).1, unevenSides_mem.2 ⟨_, _, by omega, by omega, rfl⟩, unevenSides_mem.2 ⟨_, u + (j + 1), by omega, by omega, rfl⟩⟩
      · exact ⟨(looks_symm (H.side a (show u + j < K by omega))).1, unevenSides_mem.2 ⟨_, u + (j + 1), by omega, by omega, rfl⟩, unevenSides_mem.2 ⟨_, _, by omega, by omega, rfl⟩⟩

/-- **A walk that leaves out one side link of gap `j` is cut there** into a walk through the columns up to `j` and one through the columns from `j + 1` on. -/
theorem unevenSides_cut (H : RungsLadder G B K c) {u v j : ℕ} (huj : u ≤ j) (hjv : j < v) (hv : v ≤ K) {r p q : Bool} {P : List V}
    (hP : ModesTour G (unevenSidesCols c u v) (c p u) (c q v) P) (h0 : modesUse (oppositeEdge c (some (!r), j)) P = 0) :
    ∃ P₁ P₂, ModesTour G (unevenSidesCols c u j) (c p u) (c r j) P₁ ∧ ModesTour G (unevenSidesCols c (j + 1) v) (c r (j + 1)) (c q v) P₂ ∧
      ∀ w : Sym2 V → ℝ, (∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) → walkWeight w P₁ + rungsSide c w r j + walkWeight w P₂ ≤ walkWeight w P := by
  classical
  obtain ⟨hh, hl, hc, hm⟩ := hP
  have mem1 : ∀ {f i}, i ≤ K → (c f i ∈ unevenSidesCols c u j ↔ u ≤ i ∧ i ≤ j) := fun hi => unevenSides_col H (by omega) hi
  cases P with
  | nil => simp at hh
  | cons x l =>
    obtain rfl : x = c p u := by simpa using hh
    have hav := unevenSides_avoid _ hc h0
    have hb : ∀ a b, (BranchLink G (unevenSidesCols c u v) a b ∧ s(a, b) ≠ oppositeEdge c (some (!r), j)) →
        ((a ∈ unevenSidesCols c u j) ↔ b ∈ unevenSidesCols c u j) ∨ (a = c r j ∧ b = c r (j + 1)) ∨ (a = c r (j + 1) ∧ b = c r j) := by
      rintro a b ⟨⟨h1, h2, h3⟩, h4⟩
      rcases (H.link a b).1 ⟨h1, unevenSides_cols_sub H hv h2, unevenSides_cols_sub H hv h3⟩ with ⟨f, i, hi, rfl, rfl⟩ | ⟨f, i, hi, hh⟩
      · left; rw [mem1 hi, mem1 hi]
      · by_cases hij : i = j
        · subst hij
          by_cases hf : f = r
          · subst hf; exact Or.inr hh
          · obtain rfl : f = !r := by revert hf; cases f <;> cases r <;> simp
            rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd rfl h4
            · exact absurd Sym2.eq_swap h4
        · left
          rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have := (unevenSides_col H hv hi.le).1 h2
            have := (unevenSides_col H hv hi).1 h3
            rw [mem1 hi.le, mem1 hi]; omega
          · have := (unevenSides_col H hv hi.le).1 h3
            have := (unevenSides_col H hv hi).1 h2
            rw [mem1 hi.le, mem1 hi]; omega
    obtain ⟨P₁, P₂, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, hm', hs, hw⟩ := unevenSides_bridge hb ((mem1 (by omega)).2 ⟨huj, le_rfl⟩) (fun h => by have := (mem1 (by omega)).1 h; omega)
      (y := c q v) (fun h => by have := (mem1 hv).1 h; omega) l _ hl hav
    have hpu : c p u ∈ unevenSidesCols c u j := (mem1 (by omega)).2 ⟨le_rfl, huj⟩
    rw [ite_eq_left hpu] at a2 b2
    have sub2 : ∀ x ∈ P₂, x ∈ unevenSidesCols c (j + 1) v := fun x hx => by
      have h1 := b4 x hx
      have h2 : x ∈ unevenSidesCols c u v := by
        rcases hs x hx with h | rfl
        · exact (hm x).1 h
        · exact (unevenSides_col H hv (by omega)).2 ⟨by omega, by omega⟩
      obtain ⟨f, i, i1, i2, rfl⟩ := unevenSides_mem.1 h2
      rw [mem1 (by omega)] at h1
      exact unevenSides_mem.2 ⟨f, i, by omega, i2, rfl⟩
    have chain : ∀ {S : Finset V} {Q : List V}, Q.IsChain (fun a b => BranchLink G (unevenSidesCols c u v) a b ∧ s(a, b) ≠ oppositeEdge c (some (!r), j)) → (∀ x ∈ Q, x ∈ S) →
        Q.IsChain (BranchLink G S) := fun {S} => by
      intro Q
      induction Q with
      | nil => intros; exact List.isChain_nil
      | cons a Q ih =>
        intro h1 h2
        cases Q with
        | nil => exact List.isChain_singleton _
        | cons b Q =>
          have h1 := List.isChain_cons_cons.1 h1
          exact List.isChain_cons_cons.2 ⟨⟨h1.1.1.1, h2 a (by simp), h2 b (by simp)⟩, ih h1.2 fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩
    refine ⟨P₁, P₂, ⟨a2, a3, chain a1 a4, fun x => ⟨a4 x, fun hx => ?_⟩⟩, ⟨b2, b3, chain b1 sub2, fun x => ⟨sub2 x, fun hx => ?_⟩⟩, fun w hw' => ?_⟩
    · obtain ⟨f, i, i1, i2, rfl⟩ := unevenSides_mem.1 hx
      exact (hm' _ ((hm _).2 (unevenSides_mem.2 ⟨f, i, i1, by omega, rfl⟩))).resolve_right fun h => b4 _ h hx
    · obtain ⟨f, i, i1, i2, rfl⟩ := unevenSides_mem.1 hx
      refine (hm' _ ((hm _).2 (unevenSides_mem.2 ⟨f, i, by omega, i2, rfl⟩))).resolve_left fun h => ?_
      have := (mem1 (by omega)).1 (a4 _ h)
      omega
    · have := hw w fun a b h => hw' a b ⟨h.1.1, unevenSides_cols_sub H hv h.1.2.1, unevenSides_cols_sub H hv h.1.2.2⟩
      rw [ite_eq_left hpu] at this
      unfold rungsSide
      linarith

omit [DecidableEq V] in
/-- **A single gap, with a look.**  If both columns next to gap `j` can be crossed at the price `D`, the robot looks at the other side and takes the cheaper one. -/
theorem unevenSides_cross [DecidableEq V] (H : RungsLadder G B K c) {Ok : (Sym2 V → ℝ) → Prop} {j : ℕ} (hj : j < K) (a : Bool) {S : Prop} [Decidable S] {D : ℝ}
    (hS : S → ∀ i, i = j ∨ i = j + 1 → ∀ f, ∃ l, LooksWay G B (c f i) (c (!f) i) l ∧ ∀ w, Ok w → walkWeight w l ≤ D) :
    ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B (c a j) (c a (j + 1)) (W w)) ∧
      ∀ w, Ok w → walkWeight w (W w) ≤ if S then min (rungsSide c w a j) (rungsSide c w (!a) j) + 2 * D else rungsSide c w a j := by
  by_cases h : S
  · obtain ⟨L, l1, l2⟩ := hS h j (Or.inl rfl) a
    obtain ⟨M, m1, m2⟩ := hS h (j + 1) (Or.inr rfl) (!a)
    rw [Bool.not_not] at m1
    refine looks_step l1 (fun _ => 0) (Good := fun w l => Ok w → walkWeight w l ≤ if S then min (rungsSide c w a j) (rungsSide c w (!a) j) + 2 * D else rungsSide c w a j) fun ν => ?_
    have seen : ∀ w : Sym2 V → ℝ, chordsSeen L (fun _ => 0) w = ν → ∀ f, rungsSide c ν f j = rungsSide c w f j := fun w hw f => by
      rw [← hw]
      refine looks_seen (x := c f j) ?_ (by simp)
      rcases opposite_two c a f j with e | e <;> rw [e]
      · exact List.mem_of_mem_head? l1.head
      · exact List.mem_of_getLast? l1.last
    have l1' := ladders_reverse l1
    by_cases hν : rungsSide c ν (!a) j ≤ rungsSide c ν a j
    · refine ⟨fun _ => [c (!a) j, c (!a) (j + 1)].dropLast ++ M, modes_online_const _, fun _ => (rungs_pair (H.side (!a) hj)).glue m1, fun w hw hok => ?_⟩
      rw [seen w hw, seen w hw] at hν
      rw [ite_eq_left h, min_eq_right hν, looks_glue_weight w l1.last (by rfl), looks_glue_weight w (p := c (!a) (j + 1)) (by rfl) m1.head, rungs_pair_weight]
      have := l2 w hok
      have := m2 w hok
      unfold rungsSide
      linarith
    · refine ⟨fun _ => L.reverse.dropLast ++ [c a j, c a (j + 1)], modes_online_const _, fun _ => l1'.glue (rungs_pair (H.side a hj)), fun w hw hok => ?_⟩
      rw [seen w hw, seen w hw] at hν
      rw [ite_eq_left h, min_eq_left (not_le.1 hν).le, looks_glue_weight w l1.last (l1'.glue (rungs_pair (H.side a hj))).head, looks_glue_weight w l1'.last (by rfl), looks_reverse, rungs_pair_weight]
      have := l2 w hok
      unfold rungsSide
      linarith
  · refine ⟨fun _ => [c a j, c a (j + 1)], modes_online_const _, fun _ => rungs_pair (H.side a hj), fun w _ => ?_⟩
    rw [ite_eq_right h, rungs_pair_weight]
    exact le_rfl

end Columns

/-! ## The plan for the whole ladder, piece by piece -/

section Pieces

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {S : ℕ → Prop} {D : ℕ → ℝ}

/-- The weight of the columns `u, …, v` if link `x` of column or gap `i` is used `n x i` times. -/
noncomputable def unevenSidesSum (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (n : Option Bool → ℕ → ℕ) (u v : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico u (v + 1), (n none i : ℝ) * rungsRung c w i + ∑ i ∈ Finset.Ico u v, ((n (some false) i : ℝ) * rungsSide c w false i + (n (some true) i : ℝ) * rungsSide c w true i)

open Classical in
/-- What the look at gap `i` saves: at a gap with short ways across (`S i`) that the counts `n` cross on one side only. -/
noncomputable def unevenSidesSave (S : ℕ → Prop) (D : ℕ → ℝ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (n : Option Bool → ℕ → ℕ) (i : ℕ) : ℝ :=
  if S i then (if n (some true) i = 0 then rungsSide c w false i - min (rungsSide c w false i) (rungsSide c w true i) - 2 * D i
    else if n (some false) i = 0 then rungsSide c w true i - min (rungsSide c w true i) (rungsSide c w false i) - 2 * D i else 0) else 0

/-- The property of a piece `u', …, v'`: some rung is short against its side links, or a rung is used and the plan saves (`T w v'`) what it costs more than any other. -/
def UnevenSidesPiece (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (n : Option Bool → ℕ → ℕ) (T : (Sym2 V → ℝ) → ℕ → ℝ) (u' v' : ℕ) : Prop :=
  (∃ i, u' ≤ i ∧ i ≤ v' ∧ rungsRung c lo i ≤ 2 * ∑ j ∈ Finset.Ico u' v', rungsBoth c lo j) ∨ ∃ i, u' ≤ i ∧ i ≤ v' ∧ n none i ≠ 0 ∧
    ∀ w, ∀ k, u' ≤ k → k ≤ v' → rungsRung c w i - rungsRung c w k - 2 * θ * ∑ j ∈ Finset.Ico u' v', rungsBoth c lo j ≤ T w v'

/-- **The plan `W` for the columns `u, …, v`** with the link counts `n` and the savings `T`. -/
structure UnevenSidesPart (G : SimpleGraph V) (B : Finset V) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (S : ℕ → Prop) (D : ℕ → ℝ) (u v : ℕ) (g e : V) (x : ℝ)
    (n : Option Bool → ℕ → ℕ) (W : (Sym2 V → ℝ) → List V) (T : (Sym2 V → ℝ) → ℕ → ℝ) : Prop where
  online : ModesOnline W
  way : ∀ w, LooksWay G B g e (W w)
  all : ∀ w a i, u ≤ i → i ≤ v → c a i ∈ W w
  nonneg : ∀ w i, 0 ≤ T w i
  sum : unevenSidesSum c lo n u v ≤ x
  cost : ∀ w, ChordsOk G B lo θ w → walkWeight w (W w) + ∑ i ∈ Finset.Ico u (v + 1), T w i + ∑ i ∈ Finset.Ico u v, unevenSidesSave S D c w n i ≤ unevenSidesSum c w n u v
  gap : ∀ i, u ≤ i → i < v → ∃ a, n (some a) i ≠ 0
  piece : ∀ u' v', u ≤ u' → u' ≤ v' → v' ≤ v → (u' = u ∨ ∃ i, i + 1 = u' ∧ ∃ a, n (some a) i = 0) → (v' = v ∨ ∃ a, n (some a) v' = 0) →
    (∀ i, u' ≤ i → i < v' → ∀ a, n (some a) i ≠ 0) → UnevenSidesPiece c lo θ n T u' v'

omit [DecidableEq V] in
/-- Only the counts and savings of the piece matter. -/
theorem unevenSides_piece_congr {n n' : Option Bool → ℕ → ℕ} {T T' : (Sym2 V → ℝ) → ℕ → ℝ} {u' v' : ℕ} (h1 : ∀ i, u' ≤ i → i ≤ v' → n none i = n' none i) (h2 : ∀ w, T w v' = T' w v')
    (h : UnevenSidesPiece c lo θ n T u' v') : UnevenSidesPiece c lo θ n' T' u' v' := by
  rcases h with h | ⟨i, a1, a2, a3, a4⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, a1, a2, by rwa [← h1 i a1 a2], fun w k k1 k2 => by rw [← h2]; exact a4 w k k1 k2⟩

/-- **The base case**: every side link is used. -/
theorem unevenSides_base (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ K) {p q : Bool} {P : List V}
    (hP : ModesTour G (unevenSidesCols c u v) (c p u) (c q v) P) (hfull : ∀ a i, u ≤ i → i < v → modesUse (oppositeEdge c (some a, i)) P ≠ 0)
    (hmin : ∀ Q, ModesTour G (unevenSidesCols c u v) (c p u) (c q v) Q → walkWeight lo P ≤ walkWeight lo Q) :
    ∃ n W T, UnevenSidesPart G B c lo θ S D u v (c p u) (c q v) (walkWeight lo P) n W T := by
  have H' := unevenSides_sub H huv hv
  have mono : ∀ {a b}, BranchLink G (unevenSidesCols c u v) a b → BranchLink G B a b := fun h => ⟨h.1, unevenSides_cols_sub H hv h.2.1, unevenSides_cols_sub H hv h.2.2⟩
  have e1 : u + (v - u) = v := Nat.add_sub_cancel' huv
  have hP' : ModesTour G (unevenSidesCols c u v) ((fun a i => c a (u + i)) p 0) ((fun a i => c a (u + i)) q (v - u)) P := by simpa only [Nat.add_zero, e1] using hP
  have hmin' : ∀ Q, ModesTour G (unevenSidesCols c u v) ((fun a i => c a (u + i)) p 0) ((fun a i => c a (u + i)) q (v - u)) Q → walkWeight lo P ≤ walkWeight lo Q := fun Q hQ =>
    hmin Q (by simpa only [Nat.add_zero, e1] using hQ)
  obtain ⟨W, T, w1, w2, w3, w4, w5, w6⟩ := unevenSides_block H' hθ (fun a b h => hlo a b (mono h)) hP' (fun a j hj => hfull a (u + j) (by omega) (by omega)) hmin'
  have shift : ∀ (f : ℕ → ℝ), ∑ j ∈ Finset.Ico u v, f j = ∑ j ∈ Finset.range (v - u), f (u + j) := fun f => Finset.sum_Ico_eq_sum_range f u v
  have shift' : ∀ (f : ℕ → ℝ), ∑ j ∈ Finset.Ico u (v + 1), f j = ∑ j ∈ Finset.range (v - u + 1), f (u + j) := fun f => by
    rw [Finset.sum_Ico_eq_sum_range, show v + 1 - u = v - u + 1 by omega]
  have hsum : ∀ w, unevenSidesSum c w (fun x i => modesUse (oppositeEdge c (x, i)) P) u v = walkWeight w P := fun w => by
    rw [longRungs_weight H' w hP', unevenSidesSum, shift, shift']
    rfl
  have both : ∑ j ∈ Finset.Ico u v, rungsBoth c lo j = ∑ j ∈ Finset.range (v - u), rungsBoth (fun a i => c a (u + i)) lo j := shift _
  refine ⟨fun x i => modesUse (oppositeEdge c (x, i)) P, W, fun w i => if i = v then T w else 0, w1, fun w => ?_, fun w a i h1 h2 => w3 w _ (unevenSides_mem.2 ⟨a, i, h1, h2, rfl⟩), fun w i => ?_,
    (hsum lo).le, fun w hw => ?_, fun i h1 h2 => ⟨false, hfull false i h1 h2⟩, fun u' v' h1 h2 h3 h4 h5 h6 => ?_⟩
  · have := unevenSides_mono (fun x => unevenSides_cols_sub H hv) (w2 w)
    simpa only [Nat.add_zero, e1] using this
  · show 0 ≤ if i = v then T w else 0
    split_ifs
    · exact w4 w
    · exact le_rfl
  · rw [hsum w, Finset.sum_ite_eq' (Finset.Ico u (v + 1)) v fun _ => T w, ite_eq_left (Finset.mem_Ico.2 ⟨huv, Nat.lt_succ_self v⟩), Finset.sum_eq_zero fun i hi => ?_, add_zero]
    · exact w5 w fun a b h => hw a b (mono h)
    · have hi := Finset.mem_Ico.1 hi
      unfold unevenSidesSave
      rw [ite_eq_right (hfull true i hi.1 hi.2), ite_eq_right (hfull false i hi.1 hi.2), ite_self]
  · obtain rfl : u' = u := by
      by_contra hne
      obtain ⟨i, hi, a, ha⟩ := h4.resolve_left hne
      exact hfull a i (by omega) (by omega) ha
    obtain rfl : v' = v := by
      rcases h5 with h | ⟨a, ha⟩
      · exact h
      · by_contra hne
        exact hfull a v' h2 (by omega) ha
    rcases w6 with ⟨i, hi, h⟩ | ⟨i, hi, h, h'⟩
    · exact Or.inl ⟨u' + i, by omega, by omega, by rw [both]; exact h⟩
    · refine Or.inr ⟨u' + i, by omega, by omega, h, fun w k k1 k2 => ?_⟩
      have := h' w (k - u') (by omega)
      rw [both]
      simp only [ite_true]
      refine le_trans (le_of_eq ?_) this
      have e : rungsRung (fun a i => c a (u' + i)) w (k - u') = rungsRung c w k := by simp only [rungsRung, Nat.add_sub_cancel' k1]
      rw [e]
      rfl

/-- **The step**: two parts and the single gap `j` between them. -/
theorem unevenSides_join (H : RungsLadder G B K c)
    (hS : ∀ j < K, S j → ∀ i, i = j ∨ i = j + 1 → ∀ f, ∃ l, LooksWay G B (c f i) (c (!f) i) l ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ D j)
    {u v j : ℕ} (huj : u ≤ j) (hjv : j < v) (hv : v ≤ K) {r : Bool} {g e : V} {x₁ x₂ x : ℝ} {n₁ n₂ : Option Bool → ℕ → ℕ} {W₁ W₂ : (Sym2 V → ℝ) → List V} {T₁ T₂ : (Sym2 V → ℝ) → ℕ → ℝ}
    (h₁ : UnevenSidesPart G B c lo θ S D u j g (c r j) x₁ n₁ W₁ T₁) (h₂ : UnevenSidesPart G B c lo θ S D (j + 1) v (c r (j + 1)) e x₂ n₂ W₂ T₂)
    (hx : x₁ + rungsSide c lo r j + x₂ ≤ x) : ∃ n W T, UnevenSidesPart G B c lo θ S D u v g e x n W T := by
  classical
  obtain ⟨M, m1, m2, m3⟩ := unevenSides_cross H (Ok := ChordsOk G B lo θ) (j := j) (by omega) r (S := S j) (D := D j) (hS j (by omega))
  set n : Option Bool → ℕ → ℕ := fun x i => if i < j then n₁ x i else if i = j then (match x with | none => n₁ none j | some a => if a = r then 1 else 0) else n₂ x i with hn
  set T : (Sym2 V → ℝ) → ℕ → ℝ := fun w i => if i ≤ j then T₁ w i else T₂ w i with hT
  have nl : ∀ x, ∀ i < j, n x i = n₁ x i := fun x i hi => ite_eq_left hi
  have nr : ∀ x, ∀ i, j < i → n x i = n₂ x i := fun x i hi => by simp only [hn]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have nj : ∀ a, n (some a) j = if a = r then 1 else 0 := fun a => by simp [hn]
  have nn : ∀ i ≤ j, n none i = n₁ none i := fun i hi => by
    rcases hi.lt_or_eq with h | rfl
    · exact nl _ i h
    · simp [hn]
  have Tl : ∀ w, ∀ i ≤ j, T w i = T₁ w i := fun w i hi => ite_eq_left hi
  have Tr : ∀ w, ∀ i, j < i → T w i = T₂ w i := fun w i hi => ite_eq_right (by omega)
  have cut1 : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.Ico u (v + 1), f i = ∑ i ∈ Finset.Ico u (j + 1), f i + ∑ i ∈ Finset.Ico (j + 1) (v + 1), f i := fun f =>
    (Finset.sum_Ico_consecutive f (by omega) (by omega)).symm
  have cut2 : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.Ico u v, f i = ∑ i ∈ Finset.Ico u j, f i + (f j + ∑ i ∈ Finset.Ico (j + 1) v, f i) := fun f => by
    rw [← Finset.sum_Ico_consecutive f huj hjv.le, Finset.sum_eq_sum_Ico_succ_bot hjv]
  have total : ∀ w, unevenSidesSum c w n u v = unevenSidesSum c w n₁ u j + rungsSide c w r j + unevenSidesSum c w n₂ (j + 1) v := fun w => by
    unfold unevenSidesSum
    rw [cut1, cut2, nj, nj]
    have a1 : ∑ i ∈ Finset.Ico u (j + 1), (n none i : ℝ) * rungsRung c w i = ∑ i ∈ Finset.Ico u (j + 1), (n₁ none i : ℝ) * rungsRung c w i :=
      Finset.sum_congr rfl fun i hi => by rw [nn i (by have := Finset.mem_Ico.1 hi; omega)]
    have a2 : ∑ i ∈ Finset.Ico (j + 1) (v + 1), (n none i : ℝ) * rungsRung c w i = ∑ i ∈ Finset.Ico (j + 1) (v + 1), (n₂ none i : ℝ) * rungsRung c w i :=
      Finset.sum_congr rfl fun i hi => by rw [nr _ i (by have := Finset.mem_Ico.1 hi; omega)]
    have a3 : ∑ i ∈ Finset.Ico u j, ((n (some false) i : ℝ) * rungsSide c w false i + (n (some true) i : ℝ) * rungsSide c w true i) =
        ∑ i ∈ Finset.Ico u j, ((n₁ (some false) i : ℝ) * rungsSide c w false i + (n₁ (some true) i : ℝ) * rungsSide c w true i) :=
      Finset.sum_congr rfl fun i hi => by have := Finset.mem_Ico.1 hi; rw [nl _ i this.2, nl _ i this.2]
    have a4 : ∑ i ∈ Finset.Ico (j + 1) v, ((n (some false) i : ℝ) * rungsSide c w false i + (n (some true) i : ℝ) * rungsSide c w true i) =
        ∑ i ∈ Finset.Ico (j + 1) v, ((n₂ (some false) i : ℝ) * rungsSide c w false i + (n₂ (some true) i : ℝ) * rungsSide c w true i) :=
      Finset.sum_congr rfl fun i hi => by have := Finset.mem_Ico.1 hi; rw [nr _ i (by omega), nr _ i (by omega)]
    rw [a1, a2, a3, a4]
    cases r <;> simp <;> ring
  have glue1 : ∀ w, LooksWay G B g (c r (j + 1)) ((W₁ w).dropLast ++ M w) := fun w => (h₁.way w).glue (m2 w)
  refine ⟨n, fun w => ((W₁ w).dropLast ++ M w).dropLast ++ W₂ w, T, ?_, fun w => (glue1 w).glue (h₂.way w), fun w a i i1 i2 => ?_, fun w i => ?_, ?_, fun w hw => ?_, fun i i1 i2 => ?_,
    fun u' v' k1 k2 k3 k4 k5 k6 => ?_⟩
  · exact longRungs_then (longRungs_then h₁.online m1 (fun w => (h₁.way w).last) fun w => (m2 w).head) h₂.online (fun w => (glue1 w).last) fun w => (h₂.way w).head
  · rw [looks_glue_mem (glue1 w).last (h₂.way w).head, looks_glue_mem (h₁.way w).last (m2 w).head]
    rcases Nat.lt_or_ge j i with h | h
    · exact Or.inr (h₂.all w a i h i2)
    · exact Or.inl (Or.inl (h₁.all w a i i1 h))
  · simp only [hT]
    split_ifs
    · exact h₁.nonneg w i
    · exact h₂.nonneg w i
  · rw [total]; linarith [h₁.sum, h₂.sum]
  · rw [looks_glue_weight w (glue1 w).last (h₂.way w).head, looks_glue_weight w (h₁.way w).last (m2 w).head, total, cut1, cut2]
    have b1 : ∑ i ∈ Finset.Ico u (j + 1), T w i = ∑ i ∈ Finset.Ico u (j + 1), T₁ w i := Finset.sum_congr rfl fun i hi => Tl w i (by have := Finset.mem_Ico.1 hi; omega)
    have b2 : ∑ i ∈ Finset.Ico (j + 1) (v + 1), T w i = ∑ i ∈ Finset.Ico (j + 1) (v + 1), T₂ w i := Finset.sum_congr rfl fun i hi => Tr w i (by have := Finset.mem_Ico.1 hi; omega)
    have b3 : ∑ i ∈ Finset.Ico u j, unevenSidesSave S D c w n i = ∑ i ∈ Finset.Ico u j, unevenSidesSave S D c w n₁ i := Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_Ico.1 hi; unfold unevenSidesSave; rw [nl _ i this.2, nl _ i this.2]
    have b4 : ∑ i ∈ Finset.Ico (j + 1) v, unevenSidesSave S D c w n i = ∑ i ∈ Finset.Ico (j + 1) v, unevenSidesSave S D c w n₂ i := Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_Ico.1 hi; unfold unevenSidesSave; rw [nr _ i (by omega), nr _ i (by omega)]
    have b5 : walkWeight w (M w) + unevenSidesSave S D c w n j ≤ rungsSide c w r j := by
      have h := m3 w hw
      unfold unevenSidesSave
      rw [nj, nj]
      by_cases hs : S j
      · rw [ite_eq_left hs] at h ⊢
        cases r <;> simp at h ⊢ <;> linarith
      · rw [ite_eq_right hs] at h ⊢
        linarith
    rw [b1, b2, b3, b4]
    linarith [h₁.cost w hw, h₂.cost w hw]
  · rcases Nat.lt_trichotomy i j with h | rfl | h
    · obtain ⟨a, ha⟩ := h₁.gap i i1 h
      exact ⟨a, by rwa [nl _ i h]⟩
    · exact ⟨r, by rw [nj]; simp⟩
    · obtain ⟨a, ha⟩ := h₂.gap i h i2
      exact ⟨a, by rwa [nr _ i h]⟩
  · have hj0 : n (some (!r)) j = 0 := by rw [nj]; cases r <;> rfl
    rcases Nat.lt_or_ge j u' with h | h
    · refine unevenSides_piece_congr (fun i i1 _ => (nr _ i (by omega)).symm) (fun w => (Tr w _ (by omega)).symm) (h₂.piece u' v' h k2 k3 ?_ ?_ fun i i1 i2 a => by rw [← nr _ i (by omega)]; exact k6 i i1 i2 a)
      · by_cases hu : u' = j + 1
        · exact Or.inl hu
        · obtain ⟨i, hi, a, ha⟩ := k4.resolve_left (by omega)
          exact Or.inr ⟨i, hi, a, by rwa [← nr _ i (by omega)]⟩
      · exact k5.imp id fun ⟨a, ha⟩ => ⟨a, by rwa [← nr _ v' (by omega)]⟩
    · have hvj : v' ≤ j := by
        by_contra hc
        exact k6 j h (by omega) _ hj0
      refine unevenSides_piece_congr (fun i _ i2 => (nn i (by omega)).symm) (fun w => (Tl w _ hvj).symm) (h₁.piece u' v' k1 k2 hvj ?_ ?_ fun i i1 i2 a => by rw [← nl _ i (by omega)]; exact k6 i i1 i2 a)
      · exact k4.imp id fun ⟨i, hi, a, ha⟩ => ⟨i, hi, a, by rwa [← nl _ i (by omega)]⟩
      · rcases hvj.lt_or_eq with h' | h'
        · obtain ⟨a, ha⟩ := k5.resolve_left (by omega)
          exact Or.inr ⟨a, by rwa [← nl _ v' h']⟩
        · exact Or.inl h'

/-- **The plan for all columns `u, …, v`.** -/
theorem unevenSides_part (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b))
    (hS : ∀ j < K, S j → ∀ i, i = j ∨ i = j + 1 → ∀ f, ∃ l, LooksWay G B (c f i) (c (!f) i) l ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ D j) :
    ∀ (N u v : ℕ), v - u = N → u ≤ v → v ≤ K → ∀ (p q : Bool) (P : List V), ModesTour G (unevenSidesCols c u v) (c p u) (c q v) P →
      (∀ Q, ModesTour G (unevenSidesCols c u v) (c p u) (c q v) Q → walkWeight lo P ≤ walkWeight lo Q) →
        ∃ n W T, UnevenSidesPart G B c lo θ S D u v (c p u) (c q v) (walkWeight lo P) n W T := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro u v hN huv hv p q P hP hmin
    by_cases hfull : ∀ a i, u ≤ i → i < v → modesUse (oppositeEdge c (some a, i)) P ≠ 0
    · exact unevenSides_base H hθ hlo huv hv hP hfull hmin
    push Not at hfull
    obtain ⟨a, j, huj, hjv, h0⟩ := hfull
    obtain ⟨r, rfl⟩ : ∃ r, a = !r := ⟨!a, (Bool.not_not a).symm⟩
    obtain ⟨P₁, P₂, hP₁, hP₂, hw⟩ := unevenSides_cut H huj hjv hv hP h0
    have h1 := hw lo fun a b h => (hlo a b h).le
    have m1 : ∀ x ∈ unevenSidesCols c u j, x ∈ unevenSidesCols c u v := fun x hx => by
      obtain ⟨f, i, i1, i2, rfl⟩ := unevenSides_mem.1 hx
      exact unevenSides_mem.2 ⟨f, i, i1, by omega, rfl⟩
    have m2 : ∀ x ∈ unevenSidesCols c (j + 1) v, x ∈ unevenSidesCols c u v := fun x hx => by
      obtain ⟨f, i, i1, i2, rfl⟩ := unevenSides_mem.1 hx
      exact unevenSides_mem.2 ⟨f, i, by omega, i2, rfl⟩
    have hlink : BranchLink G (unevenSidesCols c u v) (c r j) (c r (j + 1)) :=
      ⟨(H.side r (show j < K by omega)).1, unevenSides_mem.2 ⟨r, j, huj, hjv.le, rfl⟩, unevenSides_mem.2 ⟨r, j + 1, by omega, hjv, rfl⟩⟩
    have join : ∀ Q₁ Q₂, ModesTour G (unevenSidesCols c u j) (c p u) (c r j) Q₁ → ModesTour G (unevenSidesCols c (j + 1) v) (c r (j + 1)) (c q v) Q₂ →
        walkWeight lo P ≤ walkWeight lo Q₁ + rungsSide c lo r j + walkWeight lo Q₂ := fun Q₁ Q₂ q1 q2 => by
      obtain ⟨M, k1, k2, k3⟩ := longRungs_glue (unevenSides_mono m1 (looks_way q1)) (rungs_pair hlink)
      obtain ⟨M', l1, l2, l3⟩ := longRungs_glue k1 (unevenSides_mono m2 (looks_way q2))
      have := hmin M' (l1.tour fun x hx => by
        obtain ⟨f, i, i1, i2, rfl⟩ := unevenSides_mem.1 hx
        rcases Nat.lt_or_ge j i with h | h
        · exact (l3 _).2 (Or.inr ((q2.mem _).2 (unevenSides_mem.2 ⟨f, i, h, i2, rfl⟩)))
        · exact (l3 _).2 (Or.inl ((k3 _).2 (Or.inl ((q1.mem _).2 (unevenSides_mem.2 ⟨f, i, i1, h, rfl⟩))))))
      rw [l2, k2, rungs_pair_weight] at this
      exact this
    obtain ⟨n₁, W₁, T₁, h₁⟩ := ih (j - u) (by omega) u j rfl huj (by omega) p r P₁ hP₁ fun Q hQ => by linarith [join Q P₂ hQ hP₂]
    obtain ⟨n₂, W₂, T₂, h₂⟩ := ih (v - (j + 1)) (by omega) (j + 1) v rfl hjv hv r q P₂ hP₂ fun Q hQ => by linarith [join P₁ Q hP₁ hQ]
    exact unevenSides_join H hS huj hjv hv h₁ h₂ h1

end Pieces

/-! ## The offline walk -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {g e : V} {Z : List V}

/-- **Every link of a walk is replaced by a way of price at most `h`.** -/
theorem unevenSides_exchange (H : RungsLadder G B K c) (hZ : ModesTour G B g e Z) (h : Option Bool × ℕ → ℝ)
    (hh : ∀ x ∈ oppositeLinks K, ∃ l, LooksWay G B (c (oppositeTail x).1 (oppositeTail x).2) (c (oppositeHead x).1 (oppositeHead x).2) l ∧ walkWeight lo l ≤ h x) :
    ∃ Q, ModesTour G B g e Q ∧ walkWeight lo Q ≤ ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * h (none, i) +
      ∑ i ∈ Finset.range K, ((longRungsUse c Z (some false, i) : ℝ) * h (some false, i) + (longRungsUse c Z (some true, i) : ℝ) * h (some true, i)) := by
  obtain ⟨φ, hφ⟩ := longRungs_extend H h
  have hloc : ∀ u v, BranchLink G B u v → ∃ T, ModesOnline T ∧ (∀ w, LooksWay G B u v (T w)) ∧ ∀ w, w = lo → walkWeight w (T w) ≤ (fun _ => φ) w s(u, v) := fun u v huv => by
    obtain ⟨x, hx, hor⟩ := opposite_edge_exists H huv
    obtain ⟨l, l1, l2⟩ := hh x hx
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun _ => l, modes_online_const _, fun _ => l1, ?_⟩
      rintro w rfl
      exact l2.trans (hφ x hx).ge
    · refine ⟨fun _ => l.reverse, modes_online_const _, fun _ => ladders_reverse l1, ?_⟩
      rintro w rfl
      rw [looks_reverse, Sym2.eq_swap]
      exact l2.trans (hφ x hx).ge
  have hZ' := hZ
  obtain ⟨hh', hl, hc, hm⟩ := hZ
  cases Z with
  | nil => simp at hh'
  | cons x l =>
    obtain rfl : x = g := by simpa using hh'
    obtain ⟨W, -, k2, k3, k4⟩ := longRungs_swap (Ok := fun w => w = lo) (g := fun _ => φ) hloc e l x ((hm x).1 (by simp)) hl hc
    refine ⟨W lo, (k2 lo).tour fun v hv => k3 lo v ((hm v).2 hv), (k4 lo rfl).trans (le_of_eq ?_)⟩
    show walkWeight φ (x :: l) = _
    rw [longRungs_weight H φ hZ']
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
    · exact congrArg _ (hφ (none, i) (opposite_links.2 ⟨Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), Or.inl rfl⟩))
    · have hi := Finset.mem_range.1 hi
      exact congrArg₂ (· + ·) (congrArg _ (hφ (some false, i) (opposite_links.2 ⟨hi.le, Or.inr hi⟩))) (congrArg _ (hφ (some true, i) (opposite_links.2 ⟨hi.le, Or.inr hi⟩)))

/-- **A rung between two gaps that are crossed on one side only**, however many columns lie between them; the ends of the ladder count as such gaps. -/
theorem unevenSides_between (H : RungsLadder G B K c) (hZ : ModesTour G B g e Z) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ K) {a b : Bool} (ha : v < K → longRungsUse c Z (some a, v) = 0)
    (hb : ∀ i, i + 1 = u → longRungsUse c Z (some b, i) = 0) : ∃ k, u ≤ k ∧ k ≤ v ∧ longRungsUse c Z (none, k) ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨Q, q1, q2, q3⟩ : ∃ Q : Bool → ℕ → Prop, (∀ f x, x < u → (Q f x ↔ b ≠ a)) ∧ (∀ f x, u ≤ x → x ≤ v → (Q f x ↔ f = a)) ∧ ∀ f x, v < x → ¬ Q f x :=
    ⟨fun f x => (x < u ∧ b ≠ a) ∨ (u ≤ x ∧ x ≤ v ∧ f = a), fun f x hx => ⟨fun h => h.elim (fun h => h.2) fun h => by have := h.1; omega, fun h => Or.inl ⟨hx, h⟩⟩,
      fun f x h1 h2 => ⟨fun h => h.elim (fun h => by have := h.1; omega) fun h => h.2.2, fun h => Or.inr ⟨h1, h2, h⟩⟩, fun f x hx h => h.elim (fun h => by have := h.1; omega) fun h => by have := h.2.1; omega⟩
  have := longRungs_cut H Q hZ (fun x hx => by
    obtain ⟨x, i⟩ := x
    obtain ⟨h1, h2⟩ := opposite_mem_cut.1 hx
    rw [opposite_links] at h1
    rcases x with _ | f
    · simp only [oppositeTail, oppositeHead] at h2
      by_cases h3 : i < u
      · exact absurd ((q1 _ _ h3).trans (q1 _ _ h3).symm) h2
      · by_cases h4 : i ≤ v
        · exact hc i (by omega) h4
        · exact absurd ⟨fun h => absurd h (q3 _ _ (by omega)), fun h => absurd h (q3 _ _ (by omega))⟩ h2
    · simp only [oppositeTail, oppositeHead] at h2
      have hi : i < K := by simpa using h1.2
      rcases Nat.lt_trichotomy (i + 1) u with h3 | h3 | h3
      · exact absurd ((q1 _ _ (by omega)).trans (q1 _ _ h3).symm) h2
      · rw [q1 f i (by omega), q2 f (i + 1) (by omega) (by omega)] at h2
        have hf : f = b := by revert h2; cases f <;> cases a <;> cases b <;> simp
        rw [hf]; exact hb i h3
      · by_cases h4 : i < v
        · exact absurd ((q2 _ _ (by omega) h4.le).trans (q2 _ _ (by omega) h4).symm) h2
        · by_cases h5 : i = v
          · rw [q2 f i (by omega) h5.le] at h2
            have hf : f = a := by
              by_contra hf
              exact h2 ⟨fun h => absurd h hf, fun h => absurd h (q3 _ _ (by omega))⟩
            rw [hf, h5]; exact ha (h5 ▸ hi)
          · exact absurd ⟨fun h => absurd h (q3 _ _ (by omega)), fun h => absurd h (q3 _ _ (by omega))⟩ h2) (a := a) (b := !a) (i := u) (k := u) (huv.trans hv) (huv.trans hv)
  rw [q2 _ _ le_rfl huv, q2 _ _ le_rfl huv] at this
  simp at this

end Offline

/-! ## Charging the gaps to the regions next to them -/

section Charge

open Classical in
/-- What has been collected since the last marked gap, from the left. -/
noncomputable def unevenSidesLeft (O : ℕ → Prop) (A C : ℕ → ℝ) : ℕ → ℝ
  | 0 => C 0
  | j + 1 => (if O j then 0 else unevenSidesLeft O A C j + A j) + C (j + 1)

open Classical in
/-- What will be collected up to the next marked gap, in the next `d` gaps. -/
noncomputable def unevenSidesRight (O : ℕ → Prop) (A C : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => C j
  | d + 1, j => C j + if O j then 0 else A j + unevenSidesRight O A C d (j + 1)

/-- **Every marked gap is paid by the region on its left or on its right**, so nothing is charged more than three times. -/
theorem unevenSides_charge {O : ℕ → Prop} {A C m : ℕ → ℝ} {K : ℕ} {q : ℝ} (hA : ∀ j < K, 0 ≤ A j) (hC : ∀ i ≤ K, 0 ≤ C i)
    (h : ∀ j < K, q * m j ≤ A j ∨ O j ∧ ((∃ u ≤ j, (∀ i, u ≤ i → i < j → ¬ O i) ∧ q * m j ≤ ∑ i ∈ Finset.Ico u j, A i + ∑ i ∈ Finset.Ico u (j + 1), C i) ∨
      ∃ v, j + 1 ≤ v ∧ v ≤ K ∧ (∀ i, j + 1 ≤ i → i < v → ¬ O i) ∧ q * m j ≤ ∑ i ∈ Finset.Ico (j + 1) v, A i + ∑ i ∈ Finset.Ico (j + 1) (v + 1), C i)) :
    q * ∑ j ∈ Finset.range K, m j ≤ 3 * (∑ j ∈ Finset.range K, A j + ∑ i ∈ Finset.range (K + 1), C i) := by
  classical
  have l0 : ∀ j ≤ K, 0 ≤ unevenSidesLeft O A C j := fun j => by
    induction j with
    | zero => exact fun hj => hC 0 hj
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hA j (by omega)
      have h3 := hC (j + 1) hj
      rw [unevenSidesLeft]
      split_ifs <;> linarith
  have l1 : ∀ N ≤ K, ∑ j ∈ Finset.range N, (if O j then unevenSidesLeft O A C j else 0) + unevenSidesLeft O A C N ≤ ∑ j ∈ Finset.range N, A j + ∑ i ∈ Finset.range (N + 1), C i := fun N => by
    induction N with
    | zero => intro _; simp [unevenSidesLeft]
    | succ N ih =>
      intro hN
      have h1 := ih (by omega)
      have h2 := hA N (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ A, Finset.sum_range_succ C, unevenSidesLeft]
      split_ifs <;> linarith
  have l2 : ∀ u j, u ≤ j → j ≤ K → (∀ i, u ≤ i → i < j → ¬ O i) → ∑ i ∈ Finset.Ico u j, A i + ∑ i ∈ Finset.Ico u (j + 1), C i ≤ unevenSidesLeft O A C j := fun u j huj => by
    induction j, huj using Nat.le_induction with
    | base =>
      intro hj _
      rw [Finset.Ico_self, Finset.sum_empty, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty]
      cases u with
      | zero => simp [unevenSidesLeft]
      | succ u =>
        have h1 := l0 u (by omega)
        have h2 := hA u (by omega)
        rw [unevenSidesLeft]
        split_ifs <;> linarith
    | succ j huj ih =>
      intro hj hO
      have h1 := ih (by omega) fun i i1 i2 => hO i i1 (by omega)
      rw [Finset.sum_Ico_succ_top huj, Finset.sum_Ico_succ_top (show u ≤ j + 1 by omega), unevenSidesLeft, ite_eq_right (hO j huj (Nat.lt_succ_self j))]
      linarith
  have r0 : ∀ d j, j + d = K → 0 ≤ unevenSidesRight O A C d j := fun d => by
    induction d with
    | zero => exact fun j hj => hC j (by omega)
    | succ d ih =>
      intro j hj
      have h1 := ih (j + 1) (by omega)
      have h2 := hA j (by omega)
      have h3 := hC j (by omega)
      rw [unevenSidesRight]
      split_ifs <;> linarith
  have r1 : ∀ d j, j + d = K → ∑ i ∈ Finset.Ico j K, (if O i then unevenSidesRight O A C (K - (i + 1)) (i + 1) else 0) + unevenSidesRight O A C d j ≤
      ∑ i ∈ Finset.Ico j K, A i + ∑ i ∈ Finset.Ico j (K + 1), C i := fun d => by
    induction d with
    | zero => intro j hj; obtain rfl : j = K := by omega
              simp [unevenSidesRight]
    | succ d ih =>
      intro j hj
      have h1 := ih (j + 1) (by omega)
      have h2 := hA j (by omega)
      rw [Finset.sum_eq_sum_Ico_succ_bot (show j < K by omega), Finset.sum_eq_sum_Ico_succ_bot (show j < K by omega) A, Finset.sum_eq_sum_Ico_succ_bot (show j < K + 1 by omega) C, unevenSidesRight,
        show K - (j + 1) = d by omega]
      split_ifs <;> linarith
  have r2 : ∀ d j, j + d = K → ∀ v, j ≤ v → v ≤ K → (∀ i, j ≤ i → i < v → ¬ O i) → ∑ i ∈ Finset.Ico j v, A i + ∑ i ∈ Finset.Ico j (v + 1), C i ≤ unevenSidesRight O A C d j := fun d => by
    induction d with
    | zero => intro j hj v h1 h2 _; obtain rfl : j = v := by omega
              simp [unevenSidesRight]
    | succ d ih =>
      intro j hj v h1 h2 h3
      rcases h1.eq_or_lt with rfl | h1
      · have k1 := r0 d (j + 1) (by omega)
        have k2 := hA j (by omega)
        rw [Finset.Ico_self, Finset.sum_empty, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, unevenSidesRight]
        split_ifs <;> linarith
      · have k1 := ih (j + 1) (by omega) v h1 h2 fun i i1 i2 => h3 i (by omega) i2
        rw [Finset.sum_eq_sum_Ico_succ_bot h1, Finset.sum_eq_sum_Ico_succ_bot (show j < v + 1 by omega), unevenSidesRight, ite_eq_right (h3 j le_rfl h1)]
        linarith
  have key : ∀ j ∈ Finset.range K, q * m j ≤ A j + (if O j then unevenSidesLeft O A C j else 0) + if O j then unevenSidesRight O A C (K - (j + 1)) (j + 1) else 0 := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have k1 := l0 j hj.le
    have k2 := r0 (K - (j + 1)) (j + 1) (by omega)
    have k3 := hA j hj
    rcases h j hj with h1 | ⟨h1, ⟨u, u1, u2, u3⟩ | ⟨v, v1, v2, v3, v4⟩⟩
    · split_ifs <;> linarith
    · have := l2 u j u1 hj.le u2
      rw [ite_eq_left h1, ite_eq_left h1]; linarith
    · have := r2 (K - (j + 1)) (j + 1) (by omega) v v1 v2 v3
      rw [ite_eq_left h1, ite_eq_left h1]; linarith
  have s := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at s
  have s1 := l1 K le_rfl
  have s2 := r1 K 0 (by omega)
  have s3 := l0 K le_rfl
  have s4 := r0 K 0 (by omega)
  have s5 := Finset.sum_nonneg fun i hi => hC i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at s2
  linarith

/-- The last marked place before `k`. -/
theorem unevenSides_before (Q : ℕ → Prop) {u k : ℕ} (huk : u ≤ k) (h : u = 0 ∨ ∃ i, i + 1 = u ∧ Q i) :
    ∃ u', u ≤ u' ∧ u' ≤ k ∧ (u' = 0 ∨ ∃ i, i + 1 = u' ∧ Q i) ∧ ∀ i, u' ≤ i → i < k → ¬ Q i := by
  induction k, huk using Nat.le_induction with
  | base => exact ⟨u, le_rfl, le_rfl, h, fun i h1 h2 => by omega⟩
  | succ k hk ih =>
    by_cases hq : Q k
    · exact ⟨k + 1, by omega, le_rfl, Or.inr ⟨k, rfl, hq⟩, fun i h1 h2 => by omega⟩
    · obtain ⟨u', a1, a2, a3, a4⟩ := ih
      refine ⟨u', a1, by omega, a3, fun i h1 h2 => ?_⟩
      rcases Nat.lt_or_ge i k with h' | h'
      · exact a4 i h1 h'
      · obtain rfl : i = k := by omega
        exact hq

/-- The next marked place from `k` on. -/
theorem unevenSides_after (Q : ℕ → Prop) {K v : ℕ} (h : v = K ∨ Q v) : ∀ d k, k + d = v → ∃ v', k ≤ v' ∧ v' ≤ v ∧ (v' = K ∨ Q v') ∧ ∀ i, k ≤ i → i < v' → ¬ Q i
  | 0, k, hk => ⟨k, le_rfl, by omega, by rw [show k = v by omega]; exact h, fun i h1 h2 => by omega⟩
  | d + 1, k, hk => by
    by_cases hq : Q k
    · exact ⟨k, le_rfl, by omega, Or.inr hq, fun i h1 h2 => by omega⟩
    · obtain ⟨v', a1, a2, a3, a4⟩ := unevenSides_after Q h d (k + 1) (by omega)
      refine ⟨v', by omega, a2, a3, fun i h1 h2 => ?_⟩
      rcases h1.eq_or_lt with rfl | h1
      · exact hq
      · exact a4 i h1 h2

end Charge

/-! ## The gain of the plan -/

section Gain

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ ρ : ℝ} {p q : Bool} {P : List V}

/-- The shorter side link of gap `j`, lower ends. -/
noncomputable def unevenSidesMin (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (j : ℕ) : ℝ := min (rungsSide c lo false j) (rungsSide c lo true j)

/-- A way across is short if its lower weight is at most this part of the shorter side link: `(θ - 1)/(4 θ (θ + 2))`. -/
noncomputable def unevenSidesShort (θ : ℝ) : ℝ := (θ - 1) / (4 * θ * (θ + 2))

/-- The gain per unit of the shorter side links: `(θ - 1)³/(480 θ² (θ + 2) (1 + ρ))`. -/
noncomputable def unevenSidesUnit (θ ρ : ℝ) : ℝ := (θ - 1) ^ 2 * unevenSidesShort θ / (120 * θ * (1 + ρ))

/-- **The gain of a plan that is given by link counts and savings** (`UnevenSidesPart` for all columns), for walks between any two nodes `g` and `e`.  In every gap the longer side link has at most `ρ` times
the lower end of the shorter one; nothing is asked of different gaps or of the rungs.  Against every offline walk the plan gains `unevenSidesUnit θ ρ` times the sum of the shorter side links. -/
theorem unevenSides_gain_of_part {g e : V} (H : RungsLadder G B K c) (hθ : 1 < θ) (hρ : 1 ≤ ρ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b))
    (hside : ∀ f, ∀ j < K, rungsSide c lo f j ≤ ρ * rungsSide c lo (!f) j) (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q)
    (hpart : ∀ (S : ℕ → Prop) (D : ℕ → ℝ), (∀ j < K, S j → ∀ i, i = j ∨ i = j + 1 → ∀ f, ∃ l, LooksWay G B (c f i) (c (!f) i) l ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ D j) →
      ∃ n W T, UnevenSidesPart G B c lo θ S D 0 K g e (walkWeight lo P) n W T) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z →
      walkWeight w (W w) + unevenSidesUnit θ ρ * ∑ j ∈ Finset.range K, unevenSidesMin c lo j ≤ θ * walkWeight w Z := by
  classical
  have hθ1 : 1 ≤ θ := hθ.le
  have hθ0 : 0 < θ := by linarith
  have ht : 0 < θ - 1 := by linarith
  set m := unevenSidesMin c lo with hm
  set κ := unevenSidesShort θ with hκ
  have hκ0 : 0 < κ := div_pos ht (by positivity)
  have hκe : κ * (4 * θ * (θ + 2)) = θ - 1 := div_mul_cancel₀ _ (by positivity)
  have s0 : ∀ f, ∀ j < K, 0 < rungsSide c lo f j := fun f j hj => hlo _ _ (H.side f hj)
  have m0 : ∀ j < K, 0 < m j := fun j hj => lt_min (s0 false j hj) (s0 true j hj)
  have mle : ∀ f j, m j ≤ rungsSide c lo f j := fun f j => by
    cases f
    · exact min_le_left _ _
    · exact min_le_right _ _
  have both : ∀ j < K, rungsBoth c lo j ≤ (1 + ρ) * m j := fun j hj => by
    have h1 := hside true j hj
    have h2 := hside false j hj
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    unfold rungsBoth
    simp only [hm, unevenSidesMin]
    rcases le_total (rungsSide c lo false j) (rungsSide c lo true j) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have both0 : ∀ j < K, 0 ≤ rungsBoth c lo j := fun j hj => add_nonneg (s0 false j hj).le (s0 true j hj).le
  set S : ℕ → Prop := fun j => rungsLeft c lo j ≤ κ * m j ∧ rungsRight c lo (K - (j + 1)) (j + 1) ≤ κ * m j with hSdef
  set D : ℕ → ℝ := fun j => θ * (κ * m j) with hD
  have hD0 : ∀ j < K, 0 ≤ D j := fun j hj => mul_nonneg hθ0.le (mul_nonneg hκ0.le (m0 j hj).le)
  have hDe : ∀ j, D j * (4 * (θ + 2)) = (θ - 1) * m j := fun j => by
    calc D j * (4 * (θ + 2)) = κ * (4 * θ * (θ + 2)) * m j := by simp only [hD]; ring
      _ = _ := by rw [hκe]
  have hκD : ∀ j < K, κ * m j ≤ D j := fun j hj => le_mul_of_one_le_left (mul_nonneg hκ0.le (m0 j hj).le) hθ1
  -- the short ways across
  have ways : ∀ j < K, S j → ∀ i, i = j ∨ i = j + 1 → ∀ f, ∃ l, LooksWay G B (c f i) (c (!f) i) l ∧ walkWeight lo l ≤ κ * m j := fun j hj hs i hi f => by
    rcases hi with rfl | rfl
    · obtain ⟨l, l1, l2⟩ := unevenSides_left H lo i hj.le f
      exact ⟨l, l1, l2.le.trans hs.1⟩
    · obtain ⟨l1, l2⟩ := H.back lo f (K - (j + 1)) (j + 1) (by omega)
      exact ⟨_, l1, l2.le.trans hs.2⟩
  obtain ⟨n, W, T, hW⟩ := hpart S D fun j hj hs i hi f => by
    obtain ⟨l, l1, l2⟩ := ways j hj hs i hi f
    exact ⟨l, l1, fun w hw => (walkWeight_le_mul (fun u v h => (hw u v h).2) l l1.chain).trans (mul_le_mul_of_nonneg_left l2 hθ0.le)⟩
  refine ⟨W, hW.online, fun w => (hW.way w).tour fun v hv => ?_, fun w hw Z hZ => ?_⟩
  · obtain ⟨f, j, hj, rfl⟩ := (H.mem v).1 hv
    exact hW.all w f j (Nat.zero_le _) hj
  obtain ⟨ws, wr⟩ := H.ok hlo hw
  -- the prices of the offline walk after the exchange
  set h : Option Bool × ℕ → ℝ := fun x => match x with
    | (none, i) => min (rungsLeft c lo i) (rungsRight c lo (K - i) i)
    | (some f, j) => if S j then min (rungsSide c lo f j) (rungsSide c lo (!f) j + 2 * (κ * m j)) else rungsSide c lo f j with hh
  obtain ⟨Q, hQ, hQw⟩ := unevenSides_exchange (lo := lo) H hZ h fun x hx => by
    obtain ⟨x, i⟩ := x
    have hi := (opposite_links.1 hx).1
    rcases x with _ | f
    · simp only [hh, oppositeTail, oppositeHead]
      rcases le_total (rungsLeft c lo i) (rungsRight c lo (K - i) i) with h1 | h1
      · obtain ⟨l, l1, l2⟩ := unevenSides_left H lo i hi false
        exact ⟨l, l1, by rw [min_eq_left h1, l2]⟩
      · obtain ⟨l1, l2⟩ := H.back lo false (K - i) i (by omega)
        exact ⟨_, l1, by rw [min_eq_right h1, l2]⟩
    · have hi' : i < K := by simpa using (opposite_links.1 hx).2
      have direct : ∃ l, LooksWay G B (c f i) (c f (i + 1)) l ∧ walkWeight lo l ≤ rungsSide c lo f i := ⟨_, rungs_pair (H.side f hi'), (rungs_pair_weight _ _ _).le⟩
      simp only [hh, oppositeTail, oppositeHead]
      split_ifs with hs
      · rcases le_total (rungsSide c lo f i) (rungsSide c lo (!f) i + 2 * (κ * m i)) with h1 | h1
        · rw [min_eq_left h1]; exact direct
        · rw [min_eq_right h1]
          obtain ⟨l, l1, l2⟩ := ways i hi' hs i (Or.inl rfl) f
          obtain ⟨l', l1', l2'⟩ := ways i hi' hs (i + 1) (Or.inr rfl) (!f)
          rw [Bool.not_not] at l1'
          obtain ⟨M, m1, m2, -⟩ := longRungs_glue l1 (rungs_pair (H.side (!f) hi'))
          obtain ⟨M', m1', m2', -⟩ := longRungs_glue m1 l1'
          refine ⟨M', m1', ?_⟩
          rw [m2', m2, rungs_pair_weight]
          unfold rungsSide
          linarith
      · exact direct
  have hcmp := hW.sum.trans ((hmin Q hQ).trans hQw)
  have hon := hW.cost w hw
  rw [longRungs_weight H w hZ]
  have hh1 : ∀ f j, h (some f, j) ≤ rungsSide c lo f j := fun f j => by
    simp only [hh]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hh2 : ∀ f, ∀ j < K, S j → h (some f, j) ≤ rungsSide c lo (!f) j + 2 * D j := fun f j hj hs => by
    simp only [hh]; rw [ite_eq_left hs]
    exact (min_le_right _ _).trans (by linarith [hκD j hj])
  have hh3 : ∀ i ≤ K, h (none, i) ≤ rungsRung c lo i := fun i hi => by
    have := unevenSides_left_le (c := c) lo (le_refl i)
    rw [Finset.Ico_self, Finset.sum_empty, add_zero] at this
    exact (min_le_left _ _).trans this
  -- the gain of a gap and of a column
  set τ : Bool → ℕ → ℝ := fun f j => θ * ((longRungsUse c Z (some f, j) : ℝ) * (rungsSide c w f j - h (some f, j))) + (n (some f) j : ℝ) * (θ * rungsSide c lo f j - rungsSide c w f j) with hτ
  set A : ℕ → ℝ := fun j => (τ false j + τ true j) + unevenSidesSave S D c w n j with hA
  set C₀ : ℕ → ℝ := fun i => θ * ((longRungsUse c Z (none, i) : ℝ) * (rungsRung c w i - h (none, i))) + (n none i : ℝ) * (θ * rungsRung c lo i - rungsRung c w i) with hC₀
  set O : ℕ → Prop := fun j => ∃ f, n (some f) j ≠ 0 ∧ n (some (!f)) j = 0 ∧ longRungsUse c Z (some (!f), j) ≠ 0 ∧ longRungsUse c Z (some f, j) = 0 with hO
  have cast1 : ∀ {n : ℕ}, n ≠ 0 → (1 : ℝ) ≤ n := fun h => by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  have τ0 : ∀ f, ∀ j < K, 0 ≤ τ f j := fun f j hj =>
    longRungs_term_nonneg hθ1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hh1 f j) (ws f j hj).2.1 (ws f j hj).2.2
  have Aτ : ∀ f j, A j = τ f j + τ (!f) j + unevenSidesSave S D c w n j := fun f j => by
    simp only [hA]
    cases f
    · rfl
    · rw [Bool.not_true, add_comm (τ true j)]
  have C0 : ∀ i ≤ K, 0 ≤ C₀ i := fun i hi => longRungs_term_nonneg hθ1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hh3 i hi) (wr i hi).2.1 (wr i hi).2.2
  have gapA : ∀ j < K, (¬ O j ∨ S j → (θ - 1) / 2 * m j ≤ A j) ∧ 0 ≤ A j := fun j hj => by
    by_cases hsv : S j ∧ ∃ f, n (some (!f)) j = 0
    · obtain ⟨hs, f, hf⟩ := hsv
      have hf' : n (some f) j ≠ 0 := by
        obtain ⟨a, ha⟩ := hW.gap j (Nat.zero_le _) hj
        by_cases h : a = f
        · rwa [← h]
        · obtain rfl : a = !f := by revert h; cases a <;> cases f <;> simp
          exact absurd hf ha
      have sv : unevenSidesSave S D c w n j = rungsSide c w f j - min (rungsSide c w f j) (rungsSide c w (!f) j) - 2 * D j := by
        unfold unevenSidesSave
        rw [ite_eq_left hs]
        cases f
        · exact ite_eq_left hf
        · exact (ite_eq_right hf').trans (ite_eq_left hf)
      have key : (θ - 1) / 2 * m j ≤ A j := by
        rw [Aτ f j, sv]
        have x1 : rungsSide c w f j ≤ θ * rungsSide c lo f j := (ws f j hj).2.2
        have x2 : θ * rungsSide c lo f j - rungsSide c w f j ≤ (n (some f) j : ℝ) * (θ * rungsSide c lo f j - rungsSide c w f j) :=
          le_mul_of_one_le_left (by linarith) (cast1 hf')
        simp only [hτ, hf, Nat.cast_zero, zero_mul, add_zero]
        by_cases hz : longRungsUse c Z (some f, j) = 0
        · have hz' : longRungsUse c Z (some (!f), j) ≠ 0 := by
            obtain ⟨a, ha⟩ := longRungs_gap H hZ hj
            by_cases h : a = f
            · exact absurd (h ▸ hz) (h ▸ ha)
            · obtain rfl : a = !f := by revert h; cases a <;> cases f <;> simp
              exact ha
          have h4 := hh2 (!f) j hj hs
          rw [Bool.not_not] at h4
          have := longRungs_look_other (k := (longRungsUse c Z (some f, j) : ℝ)) hθ1 (Nat.cast_nonneg _) (cast1 hz') (le_refl (1 : ℝ)) one_le_two (hh1 f j) (ws f j hj).2.1 (ws f j hj).2.2
            (hh1 (!f) j) (ws (!f) j hj).2.1 h4 (hD0 j hj) (hDe j) (mle (!f) j)
          linarith
        · have := longRungs_look_shared (k' := (longRungsUse c Z (some (!f), j) : ℝ)) hθ1 (cast1 hz) (Nat.cast_nonneg _) (le_refl (1 : ℝ)) one_le_two (hh1 f j) (ws f j hj).2.1 (ws f j hj).2.2
            (hh1 (!f) j) (ws (!f) j hj).2.1 (hD0 j hj) (hDe j) (mle f j)
          have := mul_le_mul_of_nonneg_left (mle f j) (by linarith : 0 ≤ (θ - 1) / 2)
          linarith
      exact ⟨fun _ => key, le_trans (mul_nonneg (by linarith) (m0 j hj).le) key⟩
    · have sv : unevenSidesSave S D c w n j = 0 := by
        unfold unevenSidesSave
        by_cases hs : S j
        · exact (ite_eq_left hs).trans ((ite_eq_right fun h => hsv ⟨hs, false, h⟩).trans (ite_eq_right fun h => hsv ⟨hs, true, h⟩))
        · exact ite_eq_right hs
      have shared : ∀ f, n (some f) j ≠ 0 → longRungsUse c Z (some f, j) ≠ 0 → (θ - 1) / 2 * m j ≤ A j := fun f h1 h2 => by
        rw [Aτ f j, sv]
        have k1 : (θ - 1) * rungsSide c lo f j ≤ τ f j := longRungs_term_shared hθ1 (cast1 h2) (cast1 h1) (hh1 f j) (ws f j hj).2.1 (ws f j hj).2.2
        have k2 := τ0 (!f) j hj
        have k3 := mul_le_mul_of_nonneg_left (mle f j) ht.le
        have k4 := mul_pos ht (m0 j hj)
        linarith
      refine ⟨fun hor => ?_, by rw [Aτ false j, sv]; have := τ0 false j hj; have := τ0 (!false) j hj; linarith⟩
      obtain ⟨f, hf⟩ := hW.gap j (Nat.zero_le _) hj
      by_cases hz : longRungsUse c Z (some f, j) = 0
      · have hz' : longRungsUse c Z (some (!f), j) ≠ 0 := by
          obtain ⟨a, ha⟩ := longRungs_gap H hZ hj
          by_cases h : a = f
          · exact absurd (h ▸ hz) (h ▸ ha)
          · obtain rfl : a = !f := by revert h; cases a <;> cases f <;> simp
            exact ha
        by_cases hf' : n (some (!f)) j = 0
        · rcases hor with hor | hor
          · exact absurd ⟨f, hf, hf', hz', hz⟩ hor
          · exact absurd ⟨hor, f, hf'⟩ hsv
        · exact shared _ hf' hz'
      · exact shared f hf hz
  set ε := (θ - 1) * κ / (20 * θ * (1 + ρ)) with hε
  have hρ0 : 0 < 1 + ρ := by linarith
  have hε0 : 0 < ε := by positivity
  have hεe : ε * (20 * θ * (1 + ρ)) = (θ - 1) * κ := div_mul_cancel₀ _ (by positivity)
  have hκ1 : κ ≤ 1 := by
    rw [hκ, unevenSidesShort, div_le_one (by positivity)]; nlinarith
  have hε1 : ε ≤ κ / 20 := by
    have : ε * (20 * θ * (1 + ρ)) ≤ κ / 20 * (20 * θ * (1 + ρ)) := by
      rw [hεe]
      have : (θ - 1) * κ ≤ θ * κ := by linarith
      have : θ * κ ≤ θ * κ * (1 + ρ) := le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have unit : 3 * unevenSidesUnit θ ρ = (θ - 1) / 2 * ε := by
    rw [unevenSidesUnit, hε, ← hκ]; field_simp; ring
  -- a region between two gaps with opposite sides
  have region : ∀ u v, u ≤ v → v ≤ K → (∀ i, u ≤ i → i < v → ¬ O i) → (u = 0 ∨ ∃ i, i + 1 = u ∧ O i) → (v = K ∨ O v) → ∀ M, 0 ≤ M →
      (∀ i, u ≤ i → i ≤ v → κ * M < rungsRung c lo i + ∑ j ∈ Finset.Ico u v, rungsBoth c lo j) →
        3 * unevenSidesUnit θ ρ * M ≤ ∑ j ∈ Finset.Ico u v, A j + ∑ i ∈ Finset.Ico u (v + 1), (C₀ i + T w i) := by
    intro u v huv hv hnO hu hvO M hM hfar
    have a1 : (θ - 1) / 2 * ∑ j ∈ Finset.Ico u v, m j ≤ ∑ j ∈ Finset.Ico u v, A j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by have := Finset.mem_Ico.1 hj; exact (gapA j (by omega)).1 (Or.inl (hnO j this.1 this.2))
    have c1 : 0 ≤ ∑ i ∈ Finset.Ico u (v + 1), (C₀ i + T w i) :=
      Finset.sum_nonneg fun i hi => add_nonneg (C0 i (by have := Finset.mem_Ico.1 hi; omega)) (hW.nonneg w i)
    rw [unit]
    set X := ∑ j ∈ Finset.Ico u v, rungsBoth c lo j with hX
    have hX1 : X ≤ (1 + ρ) * ∑ j ∈ Finset.Ico u v, m j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => both j (by have := Finset.mem_Ico.1 hj; omega)
    rcases le_or_gt (ε * M) (∑ j ∈ Finset.Ico u v, m j) with hheavy | hlight
    · have := mul_le_mul_of_nonneg_left hheavy (by linarith : 0 ≤ (θ - 1) / 2)
      linarith
    have a0 : 0 ≤ ∑ j ∈ Finset.Ico u v, A j := Finset.sum_nonneg fun j hj => (gapA j (by have := Finset.mem_Ico.1 hj; omega)).2
    have hX2 : 20 * θ * X ≤ (θ - 1) * κ * M := by
      calc 20 * θ * X ≤ 20 * θ * ((1 + ρ) * (ε * M)) := mul_le_mul_of_nonneg_left (hX1.trans (mul_le_mul_of_nonneg_left hlight.le hρ0.le)) (by positivity)
        _ = ε * (20 * θ * (1 + ρ)) * M := by ring
        _ = _ := by rw [hεe]
    have subX : ∀ a b, u ≤ a → b ≤ v → ∑ j ∈ Finset.Ico a b, rungsBoth c lo j ≤ X := fun a b h1 h2 =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h1 h2) fun j hj _ => both0 j (by have := Finset.mem_Ico.1 hj; omega)
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun j hj => both0 j (by have := Finset.mem_Ico.1 hj; omega)
    have hκM : 0 ≤ κ * M := mul_nonneg hκ0.le hM
    have hX3 : 20 * X ≤ κ * M := by
      have h1 : θ * (20 * X) ≤ θ * (κ * M) := by linarith
      exact le_of_mul_le_mul_left h1 hθ0
    -- the offline walk uses a rung in the region
    obtain ⟨k, k1, k2, k3⟩ : ∃ k, u ≤ k ∧ k ≤ v ∧ longRungsUse c Z (none, k) ≠ 0 := by
      obtain ⟨a, ha⟩ : ∃ a, v < K → longRungsUse c Z (some a, v) = 0 := by
        rcases hvO with h | ⟨f, -, -, -, h⟩
        · exact ⟨false, fun h' => by omega⟩
        · exact ⟨f, fun _ => h⟩
      obtain ⟨b, hb⟩ : ∃ b, ∀ i, i + 1 = u → longRungsUse c Z (some b, i) = 0 := by
        rcases hu with h | ⟨i, hi, f, -, -, -, h⟩
        · exact ⟨false, fun i hi => by omega⟩
        · exact ⟨f, fun i' hi' => by rw [show i' = i by omega]; exact h⟩
      exact unevenSides_between H hZ huv hv ha hb
    -- the piece of the plan that contains it
    have OQ : ∀ j, O j → ∃ a, n (some a) j = 0 := fun j ⟨f, _, h, _⟩ => ⟨_, h⟩
    obtain ⟨u', b1, b2, b3, b4⟩ := unevenSides_before (fun j => ∃ a, n (some a) j = 0) k1 (hu.imp id fun ⟨i, h1, h2⟩ => ⟨i, h1, OQ i h2⟩)
    obtain ⟨v', d1, d2, d3, d4⟩ := unevenSides_after (fun j => ∃ a, n (some a) j = 0) (hvO.imp id (OQ v)) (v - k) k (by omega)
    have hpiece := hW.piece u' v' (Nat.zero_le _) (b2.trans d1) (d2.trans hv) b3 d3 fun i i1 i2 a ha => by
      rcases Nat.lt_or_ge i k with h | h
      · exact b4 i i1 h ⟨a, ha⟩
      · exact d4 i h i2 ⟨a, ha⟩
    have hblock := subX u' v' b1 d2
    rcases hpiece with ⟨i, i1, i2, i3⟩ | ⟨i, i1, i2, i3, i4⟩
    · have := hfar i (by omega) (by omega)
      linarith
    have hT := i4 w k b2 d1
    have hkK : k ≤ K := k2.trans hv
    have hiK : i ≤ K := by omega
    have T1 : T w v' ≤ ∑ i ∈ Finset.Ico u (v + 1), T w i := Finset.single_le_sum (fun i _ => hW.nonneg w i) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    have hmem : ∀ i, u ≤ i → i ≤ v → i ∈ Finset.Ico u (v + 1) := fun i h1 h2 => Finset.mem_Ico.2 ⟨h1, by omega⟩
    have C0' : ∀ i ∈ Finset.Ico u (v + 1), 0 ≤ C₀ i := fun i hi => C0 i (by have := Finset.mem_Ico.1 hi; omega)
    have hfark := hfar k k1 k2
    have q1 : (θ - 1) * κ * M ≤ (θ - 1) * rungsRung c lo k + (θ - 1) * X := by
      have := mul_le_mul_of_nonneg_left hfark.le ht.le
      linarith
    have hblock' : 2 * θ * ∑ j ∈ Finset.Ico u' v', rungsBoth c lo j ≤ 2 * θ * X := mul_le_mul_of_nonneg_left hblock (by positivity)
    have goal : (θ - 1) * rungsRung c lo k - 3 * θ * X ≤ ∑ i ∈ Finset.Ico u (v + 1), C₀ i + ∑ i ∈ Finset.Ico u (v + 1), T w i := by
      by_cases hik : i = k
      · subst hik
        have h1 : (θ - 1) * rungsRung c lo i ≤ C₀ i := longRungs_term_shared hθ1 (cast1 k3) (cast1 i3) (hh3 i hiK) (wr i hiK).2.1 (wr i hiK).2.2
        have h2 := Finset.single_le_sum C0' (hmem i k1 k2)
        have h3 := hW.nonneg w v'
        have h4 : 0 ≤ 3 * θ * X := by positivity
        linarith
      · have h2 := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, k}) (t := Finset.Ico u (v + 1)) (f := C₀) (fun x hx => by
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hmem _ (by omega) (by omega)
          · exact hmem _ k1 k2) fun x hx _ => C0' x hx
        rw [Finset.sum_pair hik] at h2
        have h3 : θ * rungsRung c lo i - rungsRung c w i ≤ C₀ i := by
          have y1 : θ * rungsRung c lo i - rungsRung c w i ≤ (n none i : ℝ) * (θ * rungsRung c lo i - rungsRung c w i) :=
            le_mul_of_one_le_left (by linarith [(wr i hiK).2.2]) (cast1 i3)
          have y2 : 0 ≤ θ * ((longRungsUse c Z (none, i) : ℝ) * (rungsRung c w i - h (none, i))) :=
            mul_nonneg hθ0.le (mul_nonneg (Nat.cast_nonneg _) (by linarith [hh3 i hiK, (wr i hiK).2.1]))
          simp only [hC₀]; linarith
        have h4 : θ * (rungsRung c w k - h (none, k)) ≤ C₀ k := by
          have y0 : 0 ≤ rungsRung c w k - h (none, k) := by linarith [hh3 k hkK, (wr k hkK).2.1]
          have y1 : θ * (rungsRung c w k - h (none, k)) ≤ θ * ((longRungsUse c Z (none, k) : ℝ) * (rungsRung c w k - h (none, k))) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left y0 (cast1 k3)) hθ0.le
          have y2 : 0 ≤ (n none k : ℝ) * (θ * rungsRung c lo k - rungsRung c w k) := mul_nonneg (Nat.cast_nonneg _) (by linarith [(wr k hkK).2.2])
          simp only [hC₀]; linarith
        have h5 : h (none, k) ≤ rungsRung c lo i + X := by
          rcases Nat.le_total i k with hle | hle
          · exact (min_le_left _ _).trans ((unevenSides_left_le lo hle).trans (by linarith [subX i k (by omega) k2]))
          · have := unevenSides_right_le (c := c) lo (K - k) k (i - k) (by omega)
            rw [Nat.add_sub_cancel' hle] at this
            exact (min_le_right _ _).trans (this.trans (by linarith [subX k i k1 (by omega)]))
        have h6 := mul_le_mul_of_nonneg_left h5 hθ0.le
        have h7 := mul_le_mul_of_nonneg_left (wr k hkK).2.1 ht.le
        clear_value C₀ X h
        linarith
    have split : ∑ i ∈ Finset.Ico u (v + 1), (C₀ i + T w i) = ∑ i ∈ Finset.Ico u (v + 1), C₀ i + ∑ i ∈ Finset.Ico u (v + 1), T w i := Finset.sum_add_distrib
    rw [split]
    have q2 : (θ - 1) / 2 * ε * M ≤ (θ - 1) * κ * M / 40 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε1 hM) (by linarith : 0 ≤ (θ - 1) / 2)
      linarith
    have q3 : 0 ≤ (θ - 1) * κ * M := by positivity
    linarith
  -- every gap is paid
  have pay := unevenSides_charge (O := O) (A := A) (C := fun i => C₀ i + T w i) (m := m) (K := K) (q := 3 * unevenSidesUnit θ ρ) (fun j hj => (gapA j hj).2)
    (fun i hi => add_nonneg (C0 i hi) (hW.nonneg w i)) fun j hj => by
      have small : 3 * unevenSidesUnit θ ρ * m j ≤ (θ - 1) / 2 * m j := by
        rw [unit]
        refine mul_le_mul_of_nonneg_right ?_ (m0 j hj).le
        exact mul_le_of_le_one_right (by linarith) (by linarith)
      by_cases hOj : O j
      swap
      · exact Or.inl (small.trans ((gapA j hj).1 (Or.inl hOj)))
      by_cases hs : S j
      · exact Or.inl (small.trans ((gapA j hj).1 (Or.inr hs)))
      refine Or.inr ⟨hOj, ?_⟩
      by_cases hl : rungsLeft c lo j ≤ κ * m j
      · right
        have hr : κ * m j < rungsRight c lo (K - (j + 1)) (j + 1) := not_le.1 fun h => hs ⟨hl, h⟩
        obtain ⟨v, v1, v2, v3, v4⟩ := unevenSides_after O (K := K) (v := K) (Or.inl rfl) (K - (j + 1)) (j + 1) (by omega)
        refine ⟨v, v1, v2, v4, region (j + 1) v v1 v2 v4 (Or.inr ⟨j, rfl, hOj⟩) v3 (m j) (m0 j hj).le fun i i1 i2 => hr.trans_le ?_⟩
        have := unevenSides_right_le (c := c) lo (K - (j + 1)) (j + 1) (i - (j + 1)) (by omega)
        rw [Nat.add_sub_cancel' i1] at this
        refine this.trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl i2) fun x hx _ => both0 x (by have := Finset.mem_Ico.1 hx; omega)))
      · left
        obtain ⟨u, u1, u2, u3, u4⟩ := unevenSides_before O (Nat.zero_le j) (Or.inl rfl)
        refine ⟨u, u2, u4, region u j u2 hj.le u4 u3 (Or.inr hOj) (m j) (m0 j hj).le fun i i1 i2 => (not_le.1 hl).trans_le ?_⟩
        refine (unevenSides_left_le lo i2).trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico i1 le_rfl) fun x hx _ => both0 x (by have := Finset.mem_Ico.1 hx; omega)))
  -- the sums
  have t1 : ∑ j ∈ Finset.range K, (τ false j + τ true j) =
      θ * ∑ j ∈ Finset.range K, ((longRungsUse c Z (some false, j) : ℝ) * rungsSide c w false j + (longRungsUse c Z (some true, j) : ℝ) * rungsSide c w true j) -
      θ * ∑ j ∈ Finset.range K, ((longRungsUse c Z (some false, j) : ℝ) * h (some false, j) + (longRungsUse c Z (some true, j) : ℝ) * h (some true, j)) +
      θ * ∑ j ∈ Finset.range K, ((n (some false) j : ℝ) * rungsSide c lo false j + (n (some true) j : ℝ) * rungsSide c lo true j) -
      ∑ j ∈ Finset.range K, ((n (some false) j : ℝ) * rungsSide c w false j + (n (some true) j : ℝ) * rungsSide c w true j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hτ]; ring
  have t2 : ∑ i ∈ Finset.range (K + 1), C₀ i = θ * ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * rungsRung c w i -
      θ * ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * h (none, i) + θ * ∑ i ∈ Finset.range (K + 1), (n none i : ℝ) * rungsRung c lo i -
      ∑ i ∈ Finset.range (K + 1), (n none i : ℝ) * rungsRung c w i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hC₀]; ring
  have t3 : ∑ j ∈ Finset.range K, A j = ∑ j ∈ Finset.range K, (τ false j + τ true j) + ∑ j ∈ Finset.range K, unevenSidesSave S D c w n j := Finset.sum_add_distrib
  have t4 : ∑ i ∈ Finset.range (K + 1), (C₀ i + T w i) = ∑ i ∈ Finset.range (K + 1), C₀ i + ∑ i ∈ Finset.range (K + 1), T w i := Finset.sum_add_distrib
  rw [t3, t4, t1, t2] at pay
  unfold unevenSidesSum at hcmp hon
  simp only [← Finset.range_eq_Ico] at hcmp hon
  have hcmp' := mul_le_mul_of_nonneg_left hcmp hθ0.le
  linarith

/-- **The gain of the plan.**  In every gap the longer side link has at most `ρ` times the lower end of the shorter one; nothing is asked of different gaps or of the rungs.  Against every offline walk the
plan gains `unevenSidesUnit θ ρ` times the sum of the shorter side links. -/
theorem unevenSides_gain (H : RungsLadder G B K c) (hθ : 1 < θ) (hρ : 1 ≤ ρ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b))
    (hside : ∀ f, ∀ j < K, rungsSide c lo f j ≤ ρ * rungsSide c lo (!f) j) (hP : ModesTour G B (c p 0) (c q K) P)
    (hmin : ∀ Q, ModesTour G B (c p 0) (c q K) Q → walkWeight lo P ≤ walkWeight lo Q) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c p 0) (c q K) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c p 0) (c q K) Z →
      walkWeight w (W w) + unevenSidesUnit θ ρ * ∑ j ∈ Finset.range K, unevenSidesMin c lo j ≤ θ * walkWeight w Z := by
  classical
  have hB : unevenSidesCols c 0 K = B := by
    ext x
    rw [unevenSides_mem, H.mem]
    exact ⟨fun ⟨a, i, _, h, h'⟩ => ⟨a, i, h, h'⟩, fun ⟨a, i, h, h'⟩ => ⟨a, i, Nat.zero_le _, h, h'⟩⟩
  exact unevenSides_gain_of_part H hθ hρ hlo hside hmin fun S D hS =>
    unevenSides_part H hθ.le hlo hS K 0 K (Nat.sub_zero K) (Nat.zero_le K) le_rfl p q P (by rw [hB]; exact hP) (by rw [hB]; exact hmin)

end Gain

/-! ## Ladders whose two side links are comparable in every gap -/

section Plan

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ ρ : ℝ} {g e : V}

/-- **A ladder from one end column to the other in which the two side links of every gap have lower ends within the factor `ρ`.**  Nothing is asked of different gaps, of the rungs, of the number of columns,
or of the upper ends. -/
def UnevenSides (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (ρ : ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (p q : Bool), RungsLadder G B K c ∧ g = c p 0 ∧ e = c q K ∧ ∀ f, ∀ j < K, rungsSide c lo f j ≤ ρ * rungsSide c lo (!f) j

/-- **The gain**; it depends on `θ` and on the factor `ρ` inside a gap only. -/
noncomputable def unevenSidesGain (θ ρ : ℝ) : ℝ := unevenSidesUnit θ ρ / (θ * (2 * (8 * θ * (1 + ρ) / (θ - 1)) + 4 * (1 + ρ)))

/-- The gain is positive. -/
theorem unevenSidesGain_pos (hθ : 1 < θ) (hρ : 1 ≤ ρ) : 0 < unevenSidesGain θ ρ := by
  have : 0 < θ - 1 := by linarith
  unfold unevenSidesGain unevenSidesUnit unevenSidesShort
  positivity

/-- The gain is at most half of `θ - 1`. -/
theorem unevenSidesGain_le (hθ : 1 < θ) (hρ : 1 ≤ ρ) : unevenSidesGain θ ρ ≤ (θ - 1) / 2 := by
  have h1 : 0 < θ - 1 := by linarith
  have k1 : unevenSidesShort θ ≤ 1 := by
    rw [unevenSidesShort, div_le_one (by positivity)]; nlinarith
  have k0 : 0 < unevenSidesShort θ := div_pos h1 (by positivity)
  have k2 : unevenSidesUnit θ ρ ≤ (θ - 1) / 2 := by
    rw [unevenSidesUnit, div_le_iff₀ (by positivity)]
    have a1 : (θ - 1) ^ 2 * unevenSidesShort θ ≤ (θ - 1) ^ 2 := mul_le_of_le_one_right (by positivity) k1
    have a2 : (θ - 1) ^ 2 ≤ (θ - 1) * θ := by nlinarith
    have a3 : (θ - 1) * θ ≤ (θ - 1) * θ * (1 + ρ) := le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith
  have k3 : 0 ≤ 8 * θ * (1 + ρ) / (θ - 1) := by positivity
  have k4 : 1 ≤ θ * (2 * (8 * θ * (1 + ρ) / (θ - 1)) + 4 * (1 + ρ)) := by nlinarith
  exact (div_le_self (by unfold unevenSidesUnit; positivity) k4).trans k2

/-- **From the gain to the ratio**, for `g` and `e` in any two columns: if every walk of least lower weight has a plan that gains `unevenSidesUnit θ ρ` times the sum of the shorter side links, there is a
plan with ratio `θ - unevenSidesGain θ ρ`. -/
theorem unevenSides_plan_of_gain [Fintype V] [DecidableEq V] {K : ℕ} {c : Bool → ℕ → V} (H : RungsLadder G B K c) {a b : Bool} {k l : ℕ} (hk : k ≤ K) (hl : l ≤ K) (hθ : 1 < θ) (hρ : 1 ≤ ρ)
    (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hside : ∀ f, ∀ j < K, rungsSide c lo f j ≤ ρ * rungsSide c lo (!f) j)
    (hgain : ∀ P, ModesTour G B (c a k) (c b l) P → (∀ Q, ModesTour G B (c a k) (c b l) Q → walkWeight lo P ≤ walkWeight lo Q) →
      ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c a k) (c b l) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a k) (c b l) Z →
        walkWeight w (W w) + unevenSidesUnit θ ρ * ∑ j ∈ Finset.range K, unevenSidesMin c lo j ≤ θ * walkWeight w Z) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c a k) (c b l) (θ - unevenSidesGain θ ρ) W := by
  obtain ⟨L, L1, L2, L3⟩ := longRungs_through H a b hk hl
  have hθ0 : 0 < θ := by linarith
  have ht : 0 < θ - 1 := by linarith
  have hc0 := unevenSidesGain_pos hθ hρ
  have hc1 := unevenSidesGain_le hθ hρ
  set Λ := 1 + ρ with hΛ
  have hΛ0 : 0 < Λ := by linarith
  set M := ∑ j ∈ Finset.range K, unevenSidesMin c lo j with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun j hj => (lt_min (hlo _ _ (H.side false (Finset.mem_range.1 hj))) (hlo _ _ (H.side true (Finset.mem_range.1 hj)))).le
  have hsum : ∑ j ∈ Finset.range K, rungsBoth c lo j ≤ Λ * M := by
    rw [hMdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have h1 := hside true j (Finset.mem_range.1 hj)
    have h2 := hside false j (Finset.mem_range.1 hj)
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    unfold rungsBoth unevenSidesMin
    rcases le_total (rungsSide c lo false j) (rungsSide c lo true j) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  set D := 8 * θ * Λ / (θ - 1) with hD
  have hD0 : 0 < D := by positivity
  have hDe : D * (θ - 1) = 8 * θ * Λ := div_mul_cancel₀ _ ht.ne'
  have tour : ∀ {N : List V}, LooksWay G B (c a K) (c b l) N → (∀ m ≤ K, c (!a) m ∈ N) → ModesTour G B (c a k) (c b l) (L.dropLast ++ N) := fun hN hN' =>
    (L1.glue hN).tour fun v hv => by
      obtain ⟨f, m, hm, rfl⟩ := (H.mem v).1 hv
      rw [looks_glue_mem L1.last hN.head]
      rcases opposite_two c a f m with h | h <;> rw [h]
      · exact Or.inl (L2 m hm)
      · exact Or.inr (hN' m hm)
  by_cases hr : ∃ i ≤ K, rungsRung c lo i ≤ D * M
  · -- some rung is not very long: the optimum is at most a multiple of `M`
    obtain ⟨i, hi, hr⟩ := hr
    obtain ⟨N, N1, N2, N3⟩ := L3 i hi
    have hT := tour N1 N2
    obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨_, hT⟩ hlo
    obtain ⟨W, w1, w2, w3⟩ := hgain P hP hmin
    refine ⟨W, w1, w2, fun w hw Q hQ => ?_⟩
    obtain ⟨Z, hZ, hZmin⟩ := chords_shortest ⟨_, hT⟩ (u := w) fun u v h => (hlo u v h).trans_le (hw u v h).1
    have k1 := w3 w hw Z hZ
    have k3 : walkWeight w Z ≤ θ * walkWeight lo (L.dropLast ++ N) := (hZmin _ hT).trans (walkWeight_le_mul (fun u v h => (hw u v h).2) _ hT.chain)
    have k4 : walkWeight lo (L.dropLast ++ N) ≤ (2 * D + 4 * Λ) * M := by
      rw [looks_glue_weight lo L1.last N1.head]
      refine (N3 lo fun u v h => (hlo u v h).le).trans ?_
      have x2 : ((if b = a then 2 else 1 : ℕ) : ℝ) ≤ 2 := by split_ifs <;> norm_num
      have x3 := mul_le_mul_of_nonneg_right x2 (hlo _ _ (H.rung false hi)).le
      have x4 : rungsRung c lo i = lo s(c false i, c true i) := rfl
      simp only [Bool.not_false, ← x4] at x3
      linarith
    have k5 : unevenSidesGain θ ρ * walkWeight w Z ≤ unevenSidesUnit θ ρ * M := by
      calc unevenSidesGain θ ρ * walkWeight w Z ≤ unevenSidesGain θ ρ * (θ * ((2 * D + 4 * Λ) * M)) :=
            mul_le_mul_of_nonneg_left (k3.trans (mul_le_mul_of_nonneg_left k4 hθ0.le)) hc0.le
        _ = unevenSidesUnit θ ρ / (θ * (2 * D + 4 * Λ)) * (θ * (2 * D + 4 * Λ)) * M := by rw [unevenSidesGain]; ring
        _ = _ := by rw [div_mul_cancel₀ _ (by positivity)]
    calc walkWeight w (W w) ≤ (θ - unevenSidesGain θ ρ) * walkWeight w Z := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (hZmin Q hQ) (by linarith)
  · -- all rungs are very long: see all of them, then use the cheapest one
    push Not at hr
    choose! N N1 N2 N3 using L3
    have hex : ∀ ν : Sym2 V → ℝ, ∃ i ≤ K, ∀ j ≤ K, rungsRung c ν i ≤ rungsRung c ν j := fun ν => by
      obtain ⟨i, hi, h⟩ := Finset.exists_min_image (Finset.range (K + 1)) (rungsRung c ν) ⟨0, by simp⟩
      exact ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), fun j hj => h j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
    choose i hi himin using hex
    refine ⟨_, looks_online L1.last (fun _ => 0) (W := fun ν _ => N (i ν)) (fun _ => modes_online_const _) fun ν _ => (N1 _ (hi ν)).head, fun w => tour (N1 _ (hi _)) (N2 _ (hi _)), fun w hw Q hQ => ?_⟩
    set ν := chordsSeen L (fun _ => 0) w with hν
    have hw0 : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v) := fun u v h => (hlo u v h).le.trans (hw u v h).1
    obtain ⟨ws, wr⟩ := H.ok hlo hw
    have hmin : ∀ j ≤ K, rungsRung c w (i ν) ≤ rungsRung c w j := fun j hj => by
      have seen : ∀ j ≤ K, rungsRung c ν j = rungsRung c w j := fun j hj => by
        have h : chordsSeen L (fun _ => 0) w s(c false j, c true j) = w s(c false j, c true j) := looks_seen (L2 j hj) (by cases a <;> simp)
        exact h
      rw [← seen j hj, ← seen _ (hi ν)]; exact himin ν j hj
    have r1 := wr _ (hi ν)
    rw [looks_glue_weight w L1.last (N1 _ (hi ν)).head]
    have c1 := N3 _ (hi ν) w hw0
    have r0 : 0 ≤ rungsRung c w (i ν) := by linarith
    have c2 : ((if b = a then 2 else 1 : ℕ) : ℝ) * rungsRung c w (i ν) ≤ walkWeight w Q := by
      rw [longRungs_weight H w hQ]
      have x1 : ((if b = a then 2 else 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range (K + 1), (longRungsUse c Q (none, j) : ℝ) := by exact_mod_cast longRungs_rungs H hk hl hQ
      have x2 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (K + 1)) => mul_le_mul_of_nonneg_left (hmin j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (Nat.cast_nonneg (α := ℝ) (longRungsUse c Q (none, j)))
      rw [← Finset.sum_mul] at x2
      have x3 := Finset.sum_nonneg fun j (hj : j ∈ Finset.range K) => add_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (longRungsUse c Q (some false, j))) (hw0 _ _ (H.side false (Finset.mem_range.1 hj))))
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) (longRungsUse c Q (some true, j))) (hw0 _ _ (H.side true (Finset.mem_range.1 hj))))
      have x4 := mul_le_mul_of_nonneg_right x1 r0
      unfold rungsSide
      linarith
    have c3 : rungsRung c w (i ν) ≤ walkWeight w Q := by
      refine le_trans (le_mul_of_one_le_left r0 ?_) c2
      split_ifs <;> norm_num
    have c4 : ∑ j ∈ Finset.range K, rungsBoth c w j ≤ θ * (Λ * M) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hθ0.le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have y1 := (ws false j (Finset.mem_range.1 hj)).2.2
      have y2 := (ws true j (Finset.mem_range.1 hj)).2.2
      unfold rungsBoth
      linarith
    have c5 : 4 * (θ * (Λ * M)) ≤ (θ - 1) / 2 * walkWeight w Q := by
      have y2 := mul_le_mul_of_nonneg_left (((hr _ (hi ν)).le.trans r1.2.1).trans c3) (by linarith : 0 ≤ (θ - 1) / 2)
      have y3 : (θ - 1) / 2 * (D * M) = 4 * (θ * (Λ * M)) := by
        calc (θ - 1) / 2 * (D * M) = D * (θ - 1) * M / 2 := by ring
          _ = _ := by rw [hDe]; ring
      linarith
    have c7 := mul_le_mul_of_nonneg_right hc1 (r0.trans c3)
    linarith

/-- **These ladders have a plan with ratio `θ - c(θ, ρ)`**, whatever the lengths of different gaps and of the rungs are, for every number of rungs. -/
theorem UnevenSides.plan [Fintype V] [DecidableEq V] (h : UnevenSides G B lo ρ g e) (hθ : 1 < θ) (hρ : 1 ≤ ρ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - unevenSidesGain θ ρ) W := by
  obtain ⟨K, c, a, b, H, rfl, rfl, hside⟩ := h
  exact unevenSides_plan_of_gain H (Nat.zero_le K) le_rfl hθ hρ hlo hside fun P hP hmin => unevenSides_gain H hθ hρ hlo hside hP hmin

end Plan

/-! ## One rule for all instances -/

section Rule

open Classical in
/-- **The rule** for the factor `ρ`: follow a plan with ratio `ϑ - c(ϑ, ρ)` if there is one, otherwise `oppositeRule`. -/
noncomputable def unevenSidesRule (ρ : ℝ) : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K (K.vartheta - unevenSidesGain K.vartheta ρ) W then modesFollow K (Classical.choose h) v else oppositeRule.next K v

variable {I : Instance} {ρ : ℝ}

/-- **The ratio of the rule** on ladders whose two side links are within the factor `ρ` in every gap: at most `ϑ - c(ϑ, ρ)`, for every number of rungs, rungs of any length, and any lengths of different gaps. -/
theorem unevenSidesRule_ladder (h : UnevenSides I.known.G Finset.univ I.known.lo ρ I.known.s I.known.t) (hρ : 1 ≤ ρ) (hθ : 1 < I.known.vartheta) :
    Solves (unevenSidesRule ρ) I ∧ ratio (unevenSidesRule ρ) I ≤ I.known.vartheta - unevenSidesGain I.known.vartheta ρ := by
  have hex : ∃ W, ModesGlobal I.known (I.known.vartheta - unevenSidesGain I.known.vartheta ρ) W := by
    obtain ⟨W, hW⟩ := h.plan hθ hρ fun a b hab => I.known.lo_pos _ hab.1
    exact ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩
  have hW := Classical.choose_spec hex
  obtain ⟨h1, h2⟩ := modes_follow (A := unevenSidesRule ρ) hW.online (hW.tour I.w) fun v => by
    simp only [unevenSidesRule]; exact dite_eq_left hex
  exact ⟨h1, lowTheta_ratio_of_tours (by linarith [unevenSidesGain_le hθ hρ]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **On every instance** the rule explores the graph and has ratio at most `ϑ`. -/
theorem unevenSidesRule_solves (hρ : 1 ≤ ρ) (I : Instance) : Solves (unevenSidesRule ρ) I ∧ ratio (unevenSidesRule ρ) I ≤ I.known.vartheta := by
  have h0 := chords_one_le I.known
  by_cases h : ∃ W, ModesGlobal I.known (I.known.vartheta - unevenSidesGain I.known.vartheta ρ) W
  · have hW := Classical.choose_spec h
    obtain ⟨h1, h2⟩ := modes_follow (A := unevenSidesRule ρ) hW.online (hW.tour I.w) fun v => by
      simp only [unevenSidesRule]; exact dite_eq_left h
    have hg : 0 ≤ unevenSidesGain I.known.vartheta ρ ∧ 1 ≤ I.known.vartheta - unevenSidesGain I.known.vartheta ρ := by
      rcases h0.eq_or_lt with h3 | h3
      · have : unevenSidesGain I.known.vartheta ρ = 0 := by unfold unevenSidesGain unevenSidesUnit; rw [← h3]; norm_num
        rw [this, ← h3]; norm_num
      · exact ⟨(unevenSidesGain_pos h3 hρ).le, by linarith [unevenSidesGain_le h3 hρ]⟩
    exact ⟨h1, (lowTheta_ratio_of_tours (by linarith [hg.2]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)).trans (by linarith [hg.1])⟩
  · have hr : run (unevenSidesRule ρ) I = run oppositeRule I := lowTheta_run_eq fun v => by
      simp only [unevenSidesRule]; exact dite_eq_right h
    exact ⟨(lowTheta_same hr).1.2 (oppositeRule_solves I).1, by rw [(lowTheta_same hr).2]; exact (oppositeRule_solves I).2⟩

/-- **Below `min(ϑ, 2)` by `1/(2700000 (1 + ρ)²)` for `5/3 ≤ ϑ ≤ 2`**, whatever the number of rungs, their lengths and the lengths of different gaps. -/
theorem unevenSidesRule_gain (h : UnevenSides I.known.G Finset.univ I.known.lo ρ I.known.s I.known.t) (hρ : 1 ≤ ρ) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (unevenSidesRule ρ) I ≤ min I.known.vartheta 2 - 1 / (2700000 * (1 + ρ) ^ 2) := by
  refine (unevenSidesRule_ladder h hρ (by linarith)).2.trans ?_
  rw [min_eq_left h2]
  set θ := I.known.vartheta
  have hΛ : 0 < 1 + ρ := by linarith
  have ht : 2 / 3 ≤ θ - 1 := by linarith
  have a1 : 1 / 48 ≤ unevenSidesShort θ := by
    rw [unevenSidesShort, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have a2 : 1 / (25920 * (1 + ρ)) ≤ unevenSidesUnit θ ρ := by
    rw [unevenSidesUnit, div_le_div_iff₀ (by positivity) (by positivity)]
    have b1 : (2 / 3 : ℝ) ^ 2 ≤ (θ - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) ht 2
    have b2 : (2 / 3 : ℝ) ^ 2 * (1 / 48) ≤ (θ - 1) ^ 2 * unevenSidesShort θ := mul_le_mul b1 a1 (by norm_num) (by positivity)
    have b3 : 120 * θ ≤ 240 := by linarith
    have b4 := mul_le_mul_of_nonneg_right b3 hΛ.le
    have b5 := mul_le_mul_of_nonneg_right b2 (by positivity : 0 ≤ 25920 * (1 + ρ))
    linarith
  have a3 : θ * (2 * (8 * θ * (1 + ρ) / (θ - 1)) + 4 * (1 + ρ)) ≤ 104 * (1 + ρ) := by
    have b1 : 8 * θ * (1 + ρ) / (θ - 1) ≤ 24 * (1 + ρ) := by
      rw [div_le_iff₀ (by linarith)]
      have : 8 * θ ≤ 24 * (θ - 1) := by linarith
      nlinarith
    have b0 : 0 ≤ 8 * θ * (1 + ρ) / (θ - 1) := div_nonneg (by positivity) (by linarith)
    calc θ * (2 * (8 * θ * (1 + ρ) / (θ - 1)) + 4 * (1 + ρ)) ≤ 2 * (2 * (8 * θ * (1 + ρ) / (θ - 1)) + 4 * (1 + ρ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := by linarith
  have key : 1 / (2700000 * (1 + ρ) ^ 2) ≤ unevenSidesGain θ ρ := by
    have b0 : 0 ≤ 8 * θ * (1 + ρ) / (θ - 1) := div_nonneg (by positivity) (by linarith)
    calc 1 / (2700000 * (1 + ρ) ^ 2) ≤ 1 / (25920 * (1 + ρ)) / (104 * (1 + ρ)) := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (1 + ρ)]
      _ ≤ _ := div_le_div₀ (le_trans (by positivity) a2) a2 (by positivity) a3
  linarith

end Rule

/-! ## An example that the class of even side links does not cover with one constant -/

section Example

variable {K : ℕ}

/-- The two side links of a gap with an odd number. -/
def unevenSidesOdd (K : ℕ) (E : Sym2 (Fin (2 * (K + 1)))) : Prop := ∃ a j, j < K ∧ j % 2 = 1 ∧ E = s(rungsNode K a j, rungsNode K a (j + 1))

/-- **Gaps of length `v` and `1` in turn**, rungs `1`: for every `K ≥ 1`, `θ ≥ 1` and `v > 0` this instance has `ϑ = θ` and is in the class with `ρ = 1`.  For small `v` it has long gaps between much smaller ones with
long rungs beside them. -/
theorem unevenSides_alternating (hK : 1 ≤ K) (b : Bool) {θ v : ℝ} (hθ : 1 ≤ θ) (hv : 0 < v) :
    (oppositeKnown K hK b (unevenSidesOdd K) θ v hθ hv).vartheta = θ ∧
      UnevenSides (oppositeKnown K hK b (unevenSidesOdd K) θ v hθ hv).G Finset.univ (oppositeKnown K hK b (unevenSidesOdd K) θ v hθ hv).lo 1 (oppositeKnown K hK b (unevenSidesOdd K) θ v hθ hv).s
        (oppositeKnown K hK b (unevenSidesOdd K) θ v hθ hv).t ∧
      (∀ f, ∀ j < K, rungsSide (rungsNode K) (oppositeKnown K hK b (unevenSidesOdd K) θ v hθ hv).lo f j = if j % 2 = 1 then v else 1) ∧
      ∀ i ≤ K, rungsRung (rungsNode K) (oppositeKnown K hK b (unevenSidesOdd K) θ v hθ hv).lo i = 1 := by
  classical
  have side : ∀ f, ∀ j < K, rungsSide (rungsNode K) (oppositeKnown K hK b (unevenSidesOdd K) θ v hθ hv).lo f j = if j % 2 = 1 then v else 1 := fun f j hj => by
    have h : unevenSidesOdd K s(rungsNode K f j, rungsNode K f (j + 1)) ↔ j % 2 = 1 := by
      constructor
      · rintro ⟨a, i, hi, h1, h2⟩
        rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [(rungsNode_inj hj.le hi.le h3).2]; exact h1
        · have := (rungsNode_inj hj.le hi h3).2
          have := (rungsNode_inj hj hi.le h4).2
          omega
      · exact fun h => ⟨f, j, hj, h, rfl⟩
    simp only [oppositeKnown, rungsSide, h]
  refine ⟨oppositeKnown_vartheta hK b _ hθ _, ⟨K, rungsNode K, false, b, rungsGraph_ladder K, rfl, rfl, fun f j hj => ?_⟩, side, fun i hi => ?_⟩
  · exact le_of_eq ((side f j hj).trans ((side (!f) j hj).symm.trans (one_mul _).symm))
  · have h : ¬ unevenSidesOdd K s(rungsNode K false i, rungsNode K true i) := by
      rintro ⟨a, j, hj, -, h2⟩
      rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have := (rungsNode_inj hi hj.le h3).2
        have := (rungsNode_inj hi hj h4).2
        omega
      · have := (rungsNode_inj hi hj h3).2
        have := (rungsNode_inj hi hj.le h4).2
        omega
    simp only [oppositeKnown, rungsRung, ite_eq_right h]

/-- **The ratio on it**: at most `min(θ, 2) - 1/10800000` for `5/3 ≤ θ ≤ 2`, for every number of rungs and every `v > 0`, against all true weights. -/
theorem unevenSides_alternating_ratio (hK : 1 ≤ K) (b : Bool) {θ v : ℝ} (hθ : 1 ≤ θ) (hv : 0 < v) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (I : Instance)
    (hI : I.known = oppositeKnown K hK b (unevenSidesOdd K) θ v hθ hv) : ratio (unevenSidesRule 1) I ≤ min θ 2 - 1 / 10800000 := by
  obtain ⟨k1, k2, -⟩ := unevenSides_alternating hK b hθ hv
  rw [← hI] at k1 k2
  have := unevenSidesRule_gain k2 le_rfl (by rw [k1]; exact h1) (by rw [k1]; exact h2)
  rw [k1] at this
  norm_num at this ⊢
  exact this

end Example

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesUnevenSides
