module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesRungs

@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders between opposite end columns, two classes with a gain that does not depend on the number of rungs

Hub task #7542, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and
Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  **Item (1) of the task, all ladders with `s` and `t` in opposite end
columns, is not proved either**: this file covers two classes of them, one at each end of the scale.  A ladder (`RungsLadder`) has the columns `0, …, K`; `K` is arbitrary.

## Results

0. **The exact offline optimum** (`opposite_opt_exact`): for `s` in the first and `t` in the last column, any `K` and all weights `≥ 0`, the least price of a walk through all nodes is
   `oppositeOpt`, a shortest path over the columns with four states per column (which side is crossed an odd number of times, and whether a rung has been used since the last gap crossed by one
   link only).  This is the first half of the first step of the task; the comparison of the rule with it, column by column, is open.  It is a statement about offline walks; no online ratio is derived from it here.
1. **Short rungs** (`OppositeShort.plan`, `opposite_short_global`): `s` in the first column, `t` in the last one, and the largest weight of every rung is at most `κ` times the smallest weight
   of each side link next to it, `0 ≤ κ ≤ 1`.  The ratio is at most `(1 + 4κ)/(1 + 2κ)`: `3/2` for `κ = 1/2` and `5/3` for `κ = 1`.  It depends neither on `K` nor on `ϑ`.
2. **`s` and `t` near one corner** (`OppositeNear.plan`): `s` and `t` in any two columns, with ways from a corner `q` to `s` and to `t` whose lower weights are together at most
   `δ(ϑ) = (ϑ - √ϑ)/(2ϑ(ϑ + √ϑ + 2))` times the lower weight of every walk from `s` to `t` through all nodes.  The ratio is at most `(3ϑ + √ϑ)/4`.  `δ(2)` is about `0.027`.
3. One algorithm, `oppositeRule`, has ratio at most `(3ϑ + √ϑ)/4` on both classes (`oppositeRule_ladder`; in class 1 for all `κ` with `(1 + 4κ)/(1 + 2κ) ≤ (3ϑ + √ϑ)/4`, so for
   `κ = 1/2` from `ϑ = 5/3` on and for `κ = 1` from `ϑ = 9/5` on).  This is at least `3/32` below `min(ϑ, 2)` for `5/3 ≤ ϑ ≤ 2` (`oppositeRule_gain`), **whatever the number of rungs**.
   On every instance its ratio is at most `ϑ` (`oppositeRule_solves`).

## Proofs

*Offline, between opposite end columns* (`opposite_offline`).  Let `m j` be at most both side links of gap `j`, and `μ j` at most rung `j`, with `(μ j + μ (j + 1))/2 ≤ m j`.  Then every walk
costs at least `∑ m j + ∑ μ j`.  Each node gets the charge `μ` of its column; a step pays half the charges of its two ends, and the rest of a side link is the rise of a potential along the columns
(`opposite_charge`, for any graph).  This is a lower bound only.  It is not the exact optimum: it does not use that the walk is connected, so with long rungs it is too small
(`2 ∑ m` where the optimum is about `3 ∑ m`).

*Offline, exact.*  Lower bound (`opposite_opt_le`): count how often a walk uses each link (`opposite_weight`).  The cut between two columns shows that every gap has one side used an odd number of
times; the cut around the node `c true j` shows that rung `j` is used an odd number of times exactly if the odd side changes there; and a part of one side with no rung and no side link at its two
ends would be cut off (`opposite_cut_parity`, `opposite_cut_used`).  `opposite_count` turns these counts into a path over the columns.  Upper bound (`opposite_opt_walk`): from the last column
backwards, build one way (no rung yet) or a way and a round trip from the other node of the column (a rung was used).

*Online, short rungs* (`opposite_zigzag`).  In every column visit both nodes; both side links of the next gap are then revealed, and the robot crosses the cheaper one.  It pays every rung at most twice.

*Near one corner* (`opposite_near`, for any graph and any plan for a round trip).  Go to `q`, make the round trip of `EstimatesRungs`, go to `t`.  An offline walk with the two ways added is a round trip
from `q`, so the round trip is compared with the offline walk and the two ways.

*Numerical search* (evidence only, about 30 CPU-minutes, not part of any proof).  `oppositeOpt` agreed with a brute-force optimum on 3000 random ladders with 2 to 5 columns.  The rule "follow a
shortest walk for the revealed weights and `σ` times the lower ends, plan again at every node" was attacked by hill climbing, true weights at the ends of the intervals, `s` and `t` in opposite end
columns.  Worst ratio found for `σ = ϑ`, for 2, 3, 4, 5 columns: `1.67, 1.92, 1.90, 1.80` at `ϑ = 2` and `1.50, 1.63, 1.61, 1.61` at `ϑ = 5/3`; for `σ = √ϑ`: `1.59, 1.76, 1.71, 1.66` and
`1.45, 1.51, 1.50, 1.49`.  From 4 columns on the climb found less than for 3 columns, so it was too short there: the numbers show no growth, but they do not show that there is none.

## Status

| source | Lean | status |
|---|---|---|
| (none) charges and a potential bound every walk from below | `opposite_charge`, `opposite_charge_tour` | PROVED (hypotheses: the inequality for each link; charges `≥ 0` for the second) |
| (none) offline price between opposite end columns, lower bound | `opposite_offline` | PROVED (hypotheses: `RungsLadder`, `0 ≤ μ j ≤` rung `j`, `m j ≤` both side links, `(μ j + μ (j + 1))/2 ≤ m j`) |
| (none) the plan with short rungs and its price | `opposite_zigzag` | PROVED (hypotheses: `RungsLadder`; weights `≥ 0` for the price) |
| (none) ratio `(1 + 4κ)/(1 + 2κ)` | `OppositeShort.plan`, `opposite_short_global` | PROVED (hypotheses: `OppositeShort` with `κ`, `0 ≤ κ ≤ 1`; lower ends `> 0`) |
| (none) from a round trip to a walk between two nodes near its start | `opposite_near` | PROVED (hypotheses: a plan for the round trip with ratio `β ≥ 0`, `1 ≤ θ`, `0 ≤ δ`, the two ways are at most `δ` times every walk, lower weights) |
| (none) ratio `(3θ + √θ)/4` near one corner | `OppositeNear.plan` | PROVED (hypotheses: `OppositeNear` with `oppositeDelta θ`, `1 ≤ θ`, lower ends `> 0`) |
| (none) the same as a ratio of `oppositeRule`, both classes | `oppositeRule_ladder` | PROVED (hypothesis: `OppositeLadder`) |
| (none) ratio at most `min(ϑ, 2) - 3/32` | `oppositeRule_gain` | PROVED (hypotheses: `OppositeLadder`, `5/3 ≤ ϑ ≤ 2`) |
| (none) `κ = 1/2` and `κ = 1` belong to the class | `opposite_half`, `opposite_full` | PROVED (hypotheses: `OppositeShort`, and `ϑ ≥ 5/3` or `ϑ ≥ 9/5`) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `oppositeRule` | `oppositeRule_solves` | PROVED (no hypothesis: every instance) |
| (none) such instances exist between opposite end columns | `opposite_short_exists`, `opposite_near_exists`, `opposite_near_large` | PROVED (hypotheses: `K ≥ 1`, `θ ≥ 1`, `κ > 0`; for the second `θ > 1` and `K` large) |
| (none) the exact offline optimum as a shortest path over the columns (first half of the first step of the task) | `opposite_opt_exact` | PROVED (hypotheses: `RungsLadder`, weights `≥ 0`; `s` in the first and `t` in the last column) |
| (none) its two halves: every walk pays it, some walk has this price | `opposite_opt_le`, `opposite_opt_walk` | PROVED (the same hypotheses) |
| (none) comparison of an online rule with it, column by column | none | NOT STATED: open |
| (none) **all** ladders between opposite end columns, a gain that depends on `ϑ` only (item (1)) | none | NOT STATED: open |
| (none) the same for `s` and `t` in any two columns (item (2)) | none | NOT STATED: open, except near one corner |
| (none) ladders that force `min(ϑ, 2)` (item (3)) | none | NOT STATED: none found |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Ladders between opposite end columns that have a long rung and whose ends are not near each other: the distance from `s` to `t` is more than a fixed small part of the offline walk, and the
  upper end of some rung is above the lower end of a side link next to it.  For `ϑ < 9/5` class 1 stops earlier: `OppositeLadder` needs `(1 + 4κ)/(1 + 2κ) ≤ (3ϑ + √ϑ)/4`, so `κ < 1`.  Mixed ladders, with both kinds of parts, are not covered either.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesOpposite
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

/-! ## Offline: node charges and a potential -/

section Offline

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ}

/-- **Charges and a potential.**  If every step pays half the charges of its two ends and the rise of the potential `F`, then a walk pays the charges of all its places, but only
half of the first and of the last one, and the rise of `F` from its start to its end. -/
theorem opposite_charge {R : V → V → Prop} {ν F : V → ℝ} (h : ∀ a b, R a b → (ν a + ν b) / 2 + (F b - F a) ≤ w s(a, b)) (y : V) : ∀ (l : List V) (x : V),
    (x :: l).getLast? = some y → (x :: l).IsChain R → ((x :: l).map ν).sum - (ν x + ν y) / 2 + (F y - F x) ≤ walkWeight w (x :: l)
  | [], x, hy, _ => by
    obtain rfl : x = y := by simpa using hy
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, walkWeight]
    linarith
  | b :: l, x, hy, hc => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hy
    have h1 := opposite_charge h y l b hy hc.2
    have h2 := h x b hc.1
    rw [List.map_cons, List.sum_cons]
    simp only [walkWeight]
    linarith

/-- The same for a walk through all nodes of a block, in any graph. -/
theorem opposite_charge_tour {ν F : V → ℝ} (h0 : ∀ v, 0 ≤ ν v) (h : ∀ a b, BranchLink G B a b → (ν a + ν b) / 2 + (F b - F a) ≤ w s(a, b)) {g e : V} {P : List V}
    (hP : ModesTour G B g e P) : ∑ v ∈ B, ν v - (ν g + ν e) / 2 + (F e - F g) ≤ walkWeight w P := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l, P = g :: l := by
    cases P with
    | nil => have := hP.head; simp at this
    | cons a l => obtain rfl : a = g := by simpa using hP.head
                  exact ⟨l, rfl⟩
  have h1 := opposite_charge h e l g hP.last hP.chain
  have h2 := lowTheta_sum_le h0 (g :: l)
  rw [show (g :: l).toFinset = B from Finset.ext fun v => List.mem_toFinset.trans (hP.mem v)] at h2
  linarith

/-- Values given by side and column are values on the nodes. -/
theorem opposite_extend (H : RungsLadder G B K c) (g : Bool → ℕ → ℝ) : ∃ f : V → ℝ, (∀ a, ∀ j ≤ K, f (c a j) = g a j) ∧ ∀ v, (∃ a, ∃ j ≤ K, f v = g a j) ∨ f v = 0 := by
  classical
  refine ⟨fun v => if h : ∃ p : Bool × ℕ, p.2 ≤ K ∧ c p.1 p.2 = v then g h.choose.1 h.choose.2 else 0, fun a j hj => ?_, fun v => ?_⟩
  · have h : ∃ p : Bool × ℕ, p.2 ≤ K ∧ c p.1 p.2 = c a j := ⟨(a, j), hj, rfl⟩
    obtain ⟨h1, h2⟩ := H.inj _ _ _ _ h.choose_spec.1 hj h.choose_spec.2
    simp only [dite_eq_left h]
    rw [h1, h2]
  · by_cases h : ∃ p : Bool × ℕ, p.2 ≤ K ∧ c p.1 p.2 = v
    · exact Or.inl ⟨h.choose.1, h.choose.2, h.choose_spec.1, by simp only [dite_eq_left h]⟩
    · exact Or.inr (by simp only [dite_eq_right h])

/-- A sum over the nodes of a ladder, column by column. -/
theorem opposite_sum (H : RungsLadder G B K c) (f : V → ℝ) : ∑ v ∈ B, f v = ∑ j ∈ Finset.range (K + 1), (f (c false j) + f (c true j)) := by
  classical
  have hB : B = (Finset.range (K + 1) ×ˢ (Finset.univ : Finset Bool)).image fun p => c p.2 p.1 := by
    ext v
    rw [H.mem, Finset.mem_image]
    constructor
    · rintro ⟨a, j, hj, rfl⟩; exact ⟨(j, a), by simp; omega, rfl⟩
    · rintro ⟨⟨j, a⟩, h, rfl⟩; exact ⟨a, j, by simp at h; omega, rfl⟩
  rw [hB, Finset.sum_image, Finset.sum_product]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool, add_comm]
  · rintro ⟨i, a⟩ hi ⟨j, b⟩ hj h
    simp at hi hj
    obtain ⟨h1, h2⟩ := H.inj _ _ _ _ (by omega) (by omega) h
    exact Prod.ext h2 h1

/-- The two ends of all gaps. -/
theorem opposite_ends (μ : ℕ → ℝ) : ∀ K, ∑ j ∈ Finset.range K, (μ j + μ (j + 1)) = 2 * ∑ j ∈ Finset.range (K + 1), μ j - μ 0 - μ K
  | 0 => by simp; ring
  | K + 1 => by rw [Finset.sum_range_succ, opposite_ends μ K, Finset.sum_range_succ _ (K + 1)]; ring

/-- **The offline price between opposite end columns.**  Let `m j` be at most both side links of the gap `j`, and `μ j` at most the rung `j`, with
`(μ j + μ (j + 1)) / 2 ≤ m j`.  Then every walk through all nodes from the first to the last column costs at least the sum of all `m j` and all `μ j`: it crosses every gap, and in
every column it uses the rung or crosses a neighbouring gap twice more. -/
theorem opposite_offline (H : RungsLadder G B K c) {m μ : ℕ → ℝ} (h0 : ∀ j ≤ K, 0 ≤ μ j) (h1 : ∀ j ≤ K, μ j ≤ rungsRung c w j)
    (h2 : ∀ a, ∀ j < K, m j ≤ rungsSide c w a j) (h3 : ∀ j < K, (μ j + μ (j + 1)) / 2 ≤ m j) {a b : Bool} {P : List V} (hP : ModesTour G B (c a 0) (c b K) P) :
    ∑ j ∈ Finset.range K, m j + ∑ j ∈ Finset.range (K + 1), μ j ≤ walkWeight w P := by
  obtain ⟨ν, n1, n2⟩ := opposite_extend H fun _ j => μ j
  obtain ⟨F, f1, -⟩ := opposite_extend H fun _ j => ∑ i ∈ Finset.range j, (m i - (μ i + μ (i + 1)) / 2)
  have hstep : ∀ x y, BranchLink G B x y → (ν x + ν y) / 2 + (F y - F x) ≤ w s(x, y) := fun x y hxy => by
    rcases (H.link x y).1 hxy with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [n1 _ _ hj, n1 _ _ hj, f1 _ _ hj, f1 _ _ hj, rungs_rung w]; linarith [h1 j hj]
    · rw [n1 _ _ hj.le, n1 _ _ hj, f1 _ _ hj.le, f1 _ _ hj, Finset.sum_range_succ]
      have := h2 a j hj; unfold rungsSide at this; linarith
    · rw [n1 _ _ hj.le, n1 _ _ hj, f1 _ _ hj.le, f1 _ _ hj, Finset.sum_range_succ, Sym2.eq_swap]
      have := h2 a j hj; unfold rungsSide at this; linarith [h3 j hj]
  have key := opposite_charge_tour (fun v => by
    rcases n2 v with ⟨_, j, hj, h⟩ | h <;> rw [h]
    exact h0 j hj) hstep hP
  rw [opposite_sum H, n1 _ _ (Nat.zero_le _), n1 _ _ le_rfl, f1 _ _ (Nat.zero_le _), f1 _ _ le_rfl, Finset.sum_range_zero, Finset.sum_sub_distrib, ← Finset.sum_div,
    opposite_ends, Finset.sum_congr rfl fun j hj => by rw [n1 _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), n1 _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))],
    Finset.sum_add_distrib] at key
  linarith

end Offline

/-! ## The exact offline optimum between opposite end columns: a shortest path over the columns -/

section Exact

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {a b : Bool}

/-- The price of gap `j` if its side link on the side `q` is used once.  The other one is used twice or not at all; it may be left out only if the part of the walk on the left holds
together, that is, if a rung has been used since the last gap with one link (`g`).  `T q f` is the price from the next column on. -/
noncomputable def oppositeNext (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (j : ℕ) (T : Bool → Bool → ℝ) (q g : Bool) : ℝ :=
  rungsSide c w q j + if g = true then min (T q false) (2 * rungsSide c w (!q) j + T q true) else 2 * rungsSide c w (!q) j + T q false

/-- **The offline optimum as a shortest path over the columns** `j, …, j + d`; the walk ends in `c b (j + d)`.  The state is `(p, f)`: `p` is the side whose link was used an odd number of
times in the gap before column `j`, and `f` says whether a rung has been used since the last gap that was crossed by one link only.  In a column the rung is used not at all, twice (the odd
side stays) or once (the odd side changes). -/
noncomputable def oppositeOpt (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (b : Bool) : ℕ → ℕ → Bool → Bool → ℝ
  | 0, j, p, f => if p = b then (if f = true then 0 else 2 * rungsRung c w j) else rungsRung c w j
  | d + 1, j, p, f => min (min (oppositeNext c w j (oppositeOpt c w b d (j + 1)) p f) (2 * rungsRung c w j + oppositeNext c w j (oppositeOpt c w b d (j + 1)) p true))
      (rungsRung c w j + oppositeNext c w j (oppositeOpt c w b d (j + 1)) (!p) true)

/-! ### Every walk pays at least this price -/

/-- **From link counts to the shortest path.**  `n none j` counts the uses of rung `j` and `n (some e) j` those of the side link of gap `j` on the side `e`; `p (j + 1)` is the odd side of
gap `j`.  Hypotheses: the parities, and that no part of one side is cut off (`hC`). -/
theorem opposite_count {n : Option Bool → ℕ → ℕ} {p : ℕ → Bool} (hR : ∀ j ≤ K, 0 ≤ rungsRung c w j) (hS : ∀ e, ∀ j < K, 0 ≤ rungsSide c w e j) (hb : p (K + 1) = b)
    (h1 : ∀ j ≤ K, (n none j % 2 = 0 ↔ p j = p (j + 1))) (h2 : ∀ j < K, n (some (p (j + 1))) j % 2 = 1 ∧ n (some (!p (j + 1))) j % 2 = 0)
    (hC : ∀ i j q, i ≤ j → j ≤ K → (∀ k, i ≤ k → k ≤ j + 1 → p k = q) → (∀ k, i ≤ k → k ≤ j → n none k = 0) → (0 < i → n (some (!q)) (i - 1) = 0) →
      (j < K → n (some (!q)) j = 0) → False) : ∀ d j, j + d = K → ∀ f : Bool,
    (f = false → ∃ i ≤ j, (∀ k, i ≤ k → k ≤ j → p k = p j) ∧ (∀ k, i ≤ k → k < j → n none k = 0) ∧ (0 < i → n (some (!p j)) (i - 1) = 0)) →
    oppositeOpt c w b d j (p j) f ≤ ∑ i ∈ Finset.Ico j (K + 1), (n none i : ℝ) * rungsRung c w i +
      ∑ i ∈ Finset.Ico j K, ((n (some false) i : ℝ) * rungsSide c w false i + (n (some true) i : ℝ) * rungsSide c w true i) := by
  have mul : ∀ {k m : ℕ} {x : ℝ}, k ≤ m → 0 ≤ x → (k : ℝ) * x ≤ m * x := fun h hx => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hx
  have other : ∀ x y : Bool, ¬ x = y → (!x) = y := by decide
  intro d
  induction d with
  | zero =>
    intro j hj f hf
    obtain rfl : j = K := by omega
    have r0 := hR j le_rfl
    have h := h1 j le_rfl
    rw [hb] at h
    have es : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.Ico j (j + 1), g i = g j := fun g => by simp
    rw [es, Finset.Ico_self, Finset.sum_empty, add_zero, oppositeOpt]
    by_cases hp : p j = b
    · rw [ite_eq_left hp]
      cases f with
      | true => rw [ite_eq_left rfl]; exact mul_nonneg (Nat.cast_nonneg _) r0
      | false =>
        have h0 : n none j ≠ 0 := fun h0 => by
          obtain ⟨i, hi, e1, e2, e3⟩ := hf rfl
          refine hC i j (p j) hi le_rfl (fun k k1 k2 => ?_) (fun k k1 k2 => ?_) e3 (fun h => absurd h (lt_irrefl _))
          · rcases Nat.lt_or_ge j k with hk | hk
            · obtain rfl : k = j + 1 := by omega
              rw [hb, hp]
            · exact e1 k k1 hk
          · rcases Nat.lt_or_ge k j with hk | hk
            · exact e2 k k1 hk
            · rw [show k = j by omega]; exact h0
        have := mul (show 2 ≤ n none j by have := h.2 hp; omega) r0
        rw [ite_eq_right (by simp)]
        push_cast at this
        exact this
    · rw [ite_eq_right hp]
      have := mul (show 1 ≤ n none j by have := mt h.1 hp; omega) r0
      rwa [Nat.cast_one, one_mul] at this
  | succ d ih =>
    intro j hj f hf
    have hjK : j < K := by omega
    have r0 := hR j hjK.le
    obtain ⟨o1, o2⟩ := h2 j hjK
    have h := h1 j hjK.le
    obtain ⟨q, hq⟩ : ∃ q, p (j + 1) = q := ⟨_, rfl⟩
    have ih' := ih (j + 1) (by omega)
    rw [hq] at o1 o2 h ih'
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < K + 1), Finset.sum_eq_sum_Ico_succ_bot hjK]
    set rest1 := ∑ i ∈ Finset.Ico (j + 1) (K + 1), (n none i : ℝ) * rungsRung c w i
    set rest2 := ∑ i ∈ Finset.Ico (j + 1) K, ((n (some false) i : ℝ) * rungsSide c w false i + (n (some true) i : ℝ) * rungsSide c w true i)
    have hsw : (n (some false) j : ℝ) * rungsSide c w false j + (n (some true) j : ℝ) * rungsSide c w true j =
        (n (some q) j : ℝ) * rungsSide c w q j + (n (some (!q)) j : ℝ) * rungsSide c w (!q) j := by
      cases q
      · rfl
      · exact add_comm _ _
    rw [hsw]
    have hN : ∀ g : Bool, (g = false → ∃ i ≤ j, (∀ k, i ≤ k → k ≤ j + 1 → p k = q) ∧ (∀ k, i ≤ k → k ≤ j → n none k = 0) ∧ (0 < i → n (some (!q)) (i - 1) = 0)) →
        oppositeNext c w j (oppositeOpt c w b d (j + 1)) q g ≤ (n (some q) j : ℝ) * rungsSide c w q j + (n (some (!q)) j : ℝ) * rungsSide c w (!q) j + (rest1 + rest2) := by
      intro g hg
      have s1 := mul (show 1 ≤ n (some q) j by omega) (hS q j hjK)
      rw [Nat.cast_one, one_mul] at s1
      unfold oppositeNext
      by_cases h0 : n (some (!q)) j = 0
      · have t1 := ih' false fun _ => ⟨j + 1, le_rfl, fun k k1 k2 => by rw [show k = j + 1 by omega, hq], fun k k1 k2 => by omega, fun _ => h0⟩
        cases g with
        | false =>
          obtain ⟨i, hi, e1, e2, e3⟩ := hg rfl
          exact (hC i j q hi hjK.le e1 e2 e3 fun _ => h0).elim
        | true =>
          have := min_le_left (oppositeOpt c w b d (j + 1) q false) (2 * rungsSide c w (!q) j + oppositeOpt c w b d (j + 1) q true)
          rw [ite_eq_left rfl, h0, Nat.cast_zero, zero_mul]
          linarith
      · have s2 := mul (show 2 ≤ n (some (!q)) j by omega) (hS (!q) j hjK)
        push_cast at s2
        cases g with
        | false =>
          obtain ⟨i, hi, e1, e2, e3⟩ := hg rfl
          have t1 := ih' false fun _ => ⟨i, by omega, e1, fun k k1 k2 => e2 k k1 (by omega), e3⟩
          rw [ite_eq_right (by simp)]
          linarith
        | true =>
          have t1 := ih' true fun h => by simp at h
          have := min_le_right (oppositeOpt c w b d (j + 1) q false) (2 * rungsSide c w (!q) j + oppositeOpt c w b d (j + 1) q true)
          rw [ite_eq_left rfl]
          linarith
    have hT := hN true fun h => by simp at h
    rw [oppositeOpt]
    by_cases hp : p j = q
    · by_cases h0 : n none j = 0
      · have := hN f fun hf' => by
          obtain ⟨i, hi, e1, e2, e3⟩ := hf hf'
          refine ⟨i, hi, fun k k1 k2 => ?_, fun k k1 k2 => ?_, by rwa [hp] at e3⟩
          · rcases Nat.lt_or_ge j k with hk | hk
            · rw [show k = j + 1 by omega, hq]
            · rw [e1 k k1 hk, hp]
          · rcases Nat.lt_or_ge k j with hk | hk
            · exact e2 k k1 hk
            · rw [show k = j by omega]; exact h0
        refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
        rw [hp, h0, Nat.cast_zero, zero_mul]; linarith
      · have s := mul (show 2 ≤ n none j by have := h.2 hp; omega) r0
        push_cast at s
        refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
        rw [hp]
        linarith
    · have s := mul (show 1 ≤ n none j by have := mt h.1 hp; omega) r0
      rw [Nat.cast_one, one_mul] at s
      refine (min_le_right _ _).trans ?_
      rw [other _ _ hp]
      linarith

/-! ### The links of a ladder, by number -/

/-- The left (or `false`) end of a link: `(none, j)` is rung `j`, `(some e, j)` the side link of gap `j` on the side `e`. -/
def oppositeTail (x : Option Bool × ℕ) : Bool × ℕ := match x.1 with
  | none => (false, x.2)
  | some e => (e, x.2)

/-- The other end. -/
def oppositeHead (x : Option Bool × ℕ) : Bool × ℕ := match x.1 with
  | none => (true, x.2)
  | some e => (e, x.2 + 1)

/-- The link itself. -/
def oppositeEdge (c : Bool → ℕ → V) (x : Option Bool × ℕ) : Sym2 V := s(c (oppositeTail x).1 (oppositeTail x).2, c (oppositeHead x).1 (oppositeHead x).2)

/-- The numbers of all links of a ladder with the columns `0, …, K`. -/
def oppositeLinks (K : ℕ) : Finset (Option Bool × ℕ) := (Finset.univ ×ˢ Finset.range (K + 1)).filter fun x => x.1 = none ∨ x.2 < K

/-- Membership. -/
theorem opposite_links {x : Option Bool} {j : ℕ} : (x, j) ∈ oppositeLinks K ↔ j ≤ K ∧ (x = none ∨ j < K) := by
  simp [oppositeLinks]

/-- The ends lie in the ladder. -/
theorem opposite_links_le {x : Option Bool × ℕ} (hx : x ∈ oppositeLinks K) : (oppositeTail x).2 ≤ K ∧ (oppositeHead x).2 ≤ K := by
  obtain ⟨x, j⟩ := x
  rw [opposite_links] at hx
  rcases x with _ | e <;> simp [oppositeTail, oppositeHead] at hx ⊢ <;> omega

/-- Different numbers, different links. -/
theorem opposite_edge_inj (H : RungsLadder G B K c) : Set.InjOn (oppositeEdge c) (oppositeLinks K : Set (Option Bool × ℕ)) := by
  intro x hx y hy h
  obtain ⟨x1, x2⟩ := opposite_links_le (Finset.mem_coe.1 hx)
  obtain ⟨y1, y2⟩ := opposite_links_le (Finset.mem_coe.1 hy)
  have key : (oppositeTail x = oppositeTail y ∧ oppositeHead x = oppositeHead y) ∨ (oppositeTail x = oppositeHead y ∧ oppositeHead x = oppositeTail y) := by
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Prod.ext_iff.2 (H.inj _ _ _ _ x1 y1 h1), Prod.ext_iff.2 (H.inj _ _ _ _ x2 y2 h2)⟩
    · exact Or.inr ⟨Prod.ext_iff.2 (H.inj _ _ _ _ x1 y2 h1), Prod.ext_iff.2 (H.inj _ _ _ _ x2 y1 h2)⟩
  obtain ⟨x, i⟩ := x
  obtain ⟨y, j⟩ := y
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [oppositeTail, oppositeHead] at key ⊢ <;> omega

/-- Every link has a number. -/
theorem opposite_edge_exists (H : RungsLadder G B K c) {u v : V} (h : BranchLink G B u v) : ∃ x ∈ oppositeLinks K,
    (u = c (oppositeTail x).1 (oppositeTail x).2 ∧ v = c (oppositeHead x).1 (oppositeHead x).2) ∨ (v = c (oppositeTail x).1 (oppositeTail x).2 ∧ u = c (oppositeHead x).1 (oppositeHead x).2) := by
  rcases (H.link _ _).1 h with ⟨e, j, hj, rfl, rfl⟩ | ⟨e, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · refine ⟨(none, j), opposite_links.2 ⟨hj, Or.inl rfl⟩, ?_⟩
    cases e
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · exact ⟨(some e, j), opposite_links.2 ⟨hj.le, Or.inr hj⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(some e, j), opposite_links.2 ⟨hj.le, Or.inr hj⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- A set of nodes, given by side and column. -/
def OppositeSet (K : ℕ) (c : Bool → ℕ → V) (Q : Bool → ℕ → Prop) (v : V) : Prop := ∃ e k, k ≤ K ∧ c e k = v ∧ Q e k

/-- Membership of a node. -/
theorem opposite_set (H : RungsLadder G B K c) {Q : Bool → ℕ → Prop} {e : Bool} {k : ℕ} (hk : k ≤ K) : OppositeSet K c Q (c e k) ↔ Q e k := by
  constructor
  · rintro ⟨e', i, hi, h, hQ⟩
    obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hi hk h
    exact hQ
  · exact fun h => ⟨e, k, hk, rfl, h⟩

open Classical in
/-- The numbers of the links that lead out of such a set. -/
noncomputable def oppositeCut (K : ℕ) (Q : Bool → ℕ → Prop) : Finset (Option Bool × ℕ) :=
  (oppositeLinks K).filter fun x => ¬ (Q (oppositeTail x).1 (oppositeTail x).2 ↔ Q (oppositeHead x).1 (oppositeHead x).2)

/-- Membership. -/
theorem opposite_mem_cut {Q : Bool → ℕ → Prop} {x : Option Bool × ℕ} :
    x ∈ oppositeCut K Q ↔ x ∈ oppositeLinks K ∧ ¬ (Q (oppositeTail x).1 (oppositeTail x).2 ↔ Q (oppositeHead x).1 (oppositeHead x).2) := by
  classical
  unfold oppositeCut
  exact Finset.mem_filter

variable [DecidableEq V]

/-- These links are the cut of the set. -/
theorem opposite_cut (H : RungsLadder G B K c) (Q : Bool → ℕ → Prop) (u v : V) (h : BranchLink G B u v) :
    (OppositeSet K c Q u ↔ OppositeSet K c Q v) ↔ s(u, v) ∉ (oppositeCut K Q).image (oppositeEdge c) := by
  obtain ⟨x, hx, hx'⟩ := opposite_edge_exists H h
  obtain ⟨x1, x2⟩ := opposite_links_le hx
  have key : (Q (oppositeTail x).1 (oppositeTail x).2 ↔ Q (oppositeHead x).1 (oppositeHead x).2) ↔ oppositeEdge c x ∉ (oppositeCut K Q).image (oppositeEdge c) := by
    rw [Finset.mem_image]
    constructor
    · rintro h1 ⟨y, hy, h2⟩
      have hy' := opposite_mem_cut.1 hy
      have h3 := opposite_edge_inj H (Finset.mem_coe.2 hy'.1) (Finset.mem_coe.2 hx) h2
      rw [h3] at hy'
      exact hy'.2 h1
    · exact fun h1 => by_contra fun h2 => h1 ⟨x, opposite_mem_cut.2 ⟨hx, h2⟩, rfl⟩
  rcases hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [opposite_set H x1, opposite_set H x2]; exact key
  · rw [opposite_set H x1, opposite_set H x2, Sym2.eq_swap, Iff.comm (a := Q (oppositeHead x).1 (oppositeHead x).2)]; exact key

/-- The parity of a cut. -/
theorem opposite_cut_parity (H : RungsLadder G B K c) (Q : Bool → ℕ → Prop) {P : List V} (hP : ModesTour G B (c a 0) (c b K) P) :
    (∑ x ∈ oppositeCut K Q, modesUse (oppositeEdge c x) P) % 2 = 0 ↔ (Q a 0 ↔ Q b K) := by
  obtain ⟨hh, hl, hc, -⟩ := hP
  cases P with
  | nil => simp at hh
  | cons x l =>
    obtain rfl : x = c a 0 := by simpa using hh
    have h := ladders_parity (opposite_cut H Q) (c b K) l _ hl hc
    rw [Finset.sum_image (s := oppositeCut K Q) ((opposite_edge_inj H).mono fun x hx => Finset.mem_coe.2 (opposite_mem_cut.1 (Finset.mem_coe.1 hx)).1), opposite_set H (Nat.zero_le _), opposite_set H le_rfl] at h
    exact h

/-- A walk through all nodes that uses no link of a cut stays on one side of it. -/
theorem opposite_cut_used (H : RungsLadder G B K c) (Q : Bool → ℕ → Prop) {P : List V} (hP : ModesTour G B (c a 0) (c b K) P) (h0 : ∀ x ∈ oppositeCut K Q, modesUse (oppositeEdge c x) P = 0)
    {e : Bool} {k : ℕ} (hk : k ≤ K) : Q a 0 ↔ Q e k := by
  obtain ⟨hh, hl, hc, hm⟩ := hP
  cases P with
  | nil => simp at hh
  | cons x l =>
    obtain rfl : x = c a 0 := by simpa using hh
    have h := ladders_side (opposite_cut H Q) l _ hc (fun E hE => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hE
      exact h0 y hy) (c e k) ((hm _).2 (H.node e hk))
    rwa [opposite_set H (Nat.zero_le _), opposite_set H hk] at h

/-- The price of a walk, link by link. -/
theorem opposite_weight (H : RungsLadder G B K c) {P : List V} (hP : P.IsChain (BranchLink G B)) : walkWeight w P =
    ∑ i ∈ Finset.Ico 0 (K + 1), (modesUse (oppositeEdge c (none, i)) P : ℝ) * rungsRung c w i +
      ∑ i ∈ Finset.Ico 0 K, ((modesUse (oppositeEdge c (some false, i)) P : ℝ) * rungsSide c w false i + (modesUse (oppositeEdge c (some true, i)) P : ℝ) * rungsSide c w true i) := by
  have hsub : chordsUsed P ⊆ (oppositeLinks K).image (oppositeEdge c) := fun E hE => by
    have h := chordsUsed_sub P hP hE
    induction E with
    | _ u v =>
      obtain ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := opposite_edge_exists H (chordsLinks_mk.1 h)
      · exact Finset.mem_image.2 ⟨x, hx, rfl⟩
      · exact Finset.mem_image.2 ⟨x, hx, Sym2.eq_swap⟩
  have e : ∀ s : Bool, ∑ i ∈ Finset.range (K + 1), (if ((some s : Option Bool) = none ∨ i < K) then (modesUse (oppositeEdge c (some s, i)) P : ℝ) * w (oppositeEdge c (some s, i)) else 0) =
      ∑ i ∈ Finset.range K, (modesUse (oppositeEdge c (some s, i)) P : ℝ) * rungsSide c w s i := fun s => by
    rw [Finset.sum_range_succ, ite_eq_right (by simp), add_zero]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (Or.inr (Finset.mem_range.1 hi))
  have e0 : ∑ i ∈ Finset.range (K + 1), (if ((none : Option Bool) = none ∨ i < K) then (modesUse (oppositeEdge c (none, i)) P : ℝ) * w (oppositeEdge c (none, i)) else 0) =
      ∑ i ∈ Finset.range (K + 1), (modesUse (oppositeEdge c (none, i)) P : ℝ) * rungsRung c w i :=
    Finset.sum_congr rfl fun i _ => ite_eq_left (Or.inl rfl)
  rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico, Finset.sum_add_distrib, ladders_weight w P hsub, Finset.sum_image (opposite_edge_inj H), oppositeLinks, Finset.sum_filter, Finset.sum_product,
    Fintype.sum_option, Fintype.sum_bool]
  refine (congrArg₂ (· + ·) e0 (congrArg₂ (· + ·) (e true) (e false))).trans ?_
  ring

/-- **Every walk through all nodes between opposite end columns pays at least the shortest path over the columns.** -/
theorem opposite_opt_le (H : RungsLadder G B K c) (hw : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) {P : List V} (hP : ModesTour G B (c a 0) (c b K) P) :
    oppositeOpt c w b K 0 a false ≤ walkWeight w P := by
  let n : Option Bool → ℕ → ℕ := fun x j => modesUse (oppositeEdge c (x, j)) P
  let p : ℕ → Bool := fun j => if j = 0 then a else if j = K + 1 then b else decide (n (some true) (j - 1) % 2 = 1)
  have hp0 : p 0 = a := ite_eq_left rfl
  have hp1 : ∀ j < K, p (j + 1) = decide (n (some true) j % 2 = 1) := fun j hj => by
    show (if j + 1 = 0 then a else if j + 1 = K + 1 then b else decide (n (some true) j % 2 = 1)) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hpK : p (K + 1) = b := by
    show (if K + 1 = 0 then a else if K + 1 = K + 1 then b else _) = _
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  -- a gap is crossed an odd number of times
  have gap : ∀ j < K, (n (some false) j + n (some true) j) % 2 = 1 := fun j hj => by
    have h := opposite_cut_parity H (fun _ k => k ≤ j) hP
    have e : oppositeCut K (fun _ k => k ≤ j) = {(some false, j), (some true, j)} := by
      ext ⟨x, k⟩
      rw [opposite_mem_cut, opposite_links]
      rcases x with _ | _ | _ <;> simp [oppositeTail, oppositeHead] <;> omega
    rw [e, Finset.sum_pair (by simp)] at h
    have h3 : ¬ (0 ≤ j ↔ K ≤ j) := by omega
    have h4 := mt h.1 h3
    change ¬ (n (some false) j + n (some true) j) % 2 = 0 at h4
    omega
  have key := opposite_count (n := n) (p := p) (b := b) (c := c) (w := w) (K := K) (fun j hj => hw _ _ (H.rung false hj)) (fun e j hj => hw _ _ (H.side e hj)) hpK ?_ ?_ ?_ K 0 (Nat.zero_add _) false
    fun _ => ⟨0, le_rfl, fun k _ h => by rw [Nat.le_zero.1 h], fun k _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (lt_irrefl _)⟩
  · rw [hp0] at key
    rw [opposite_weight H hP.chain]
    exact key
  · -- the uses at the node `c true j`
    intro j hj
    have h := opposite_cut_parity H (fun e k => e = true ∧ k = j) hP
    rcases Nat.eq_zero_or_pos j with rfl | h0 <;> rcases hj.eq_or_lt with h1 | h1
    · have e : oppositeCut K (fun e k => e = true ∧ k = 0) = {(none, 0)} := by
        ext ⟨x, k⟩
        rw [opposite_mem_cut, opposite_links]
        rcases x with _ | _ | _ <;> simp [oppositeTail, oppositeHead] <;> omega
      rw [e, Finset.sum_singleton] at h
      have e1 : p (0 + 1) = b := by rw [← hpK, ← h1]
      rw [e1, hp0]
      refine h.trans ?_
      by_cases ha : a = true <;> by_cases hb : b = true <;> simp [ha, hb, ← h1]
    · have e : oppositeCut K (fun e k => e = true ∧ k = 0) = {(none, 0), (some true, 0)} := by
        ext ⟨x, k⟩
        rw [opposite_mem_cut, opposite_links]
        rcases x with _ | _ | _ <;> simp [oppositeTail, oppositeHead] <;> omega
      rw [e, Finset.sum_pair (by simp)] at h
      change (n none 0 + n (some true) 0) % 2 = 0 ↔ _ at h
      rw [hp1 0 h1, hp0]
      have hK : K ≠ 0 := by omega
      by_cases ha : a = true <;> simp [ha, hK] at h ⊢ <;> omega
    · have e : oppositeCut K (fun e k => e = true ∧ k = j) = {(none, j), (some true, j - 1)} := by
        ext ⟨x, k⟩
        rw [opposite_mem_cut, opposite_links]
        rcases x with _ | _ | _ <;> simp [oppositeTail, oppositeHead] <;> omega
      rw [e, Finset.sum_pair (by simp)] at h
      change (n none j + n (some true) (j - 1)) % 2 = 0 ↔ _ at h
      have e1 := hp1 (j - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at e1
      have e2 : p (j + 1) = b := by rw [← hpK, ← h1]
      rw [e1, e2]
      have hK : ¬ 0 = j := by omega
      by_cases hb : b = true <;> simp [hb, hK, h1.symm] at h ⊢ <;> omega
    · have e : oppositeCut K (fun e k => e = true ∧ k = j) = {(none, j), (some true, j), (some true, j - 1)} := by
        ext ⟨x, k⟩
        rw [opposite_mem_cut, opposite_links]
        rcases x with _ | _ | _ <;> simp [oppositeTail, oppositeHead] <;> omega
      rw [e, Finset.sum_insert (by simp), Finset.sum_pair (by intro h; have := (Prod.mk.inj h).2; omega)] at h
      change (n none j + (n (some true) j + n (some true) (j - 1))) % 2 = 0 ↔ _ at h
      have e1 := hp1 (j - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at e1
      rw [e1, hp1 j h1, decide_eq_decide]
      have h2 := h.2 ⟨fun h => absurd h.2 (by omega), fun h => absurd h.2 (by omega)⟩
      omega
  · intro j hj
    have h := gap j hj
    by_cases h1 : n (some true) j % 2 = 1
    · rw [hp1 j hj, decide_eq_true h1]
      refine ⟨h1, ?_⟩
      show n (some false) j % 2 = 0
      omega
    · rw [hp1 j hj, decide_eq_false h1]
      constructor
      · omega
      · show n (some true) j % 2 = 0
        omega
  · -- a part of one side cannot be cut off
    intro i j q hij hj e1 e2 e3 e4
    have h := opposite_cut_used H (fun e k => e = !q ∧ i ≤ k ∧ k ≤ j) hP (fun x hx => ?_) (e := !q) hj
    · have h' := h.2 ⟨rfl, hij, le_rfl⟩
      have h3 := e1 0 h'.2.1 (Nat.zero_le _)
      rw [hp0, h'.1] at h3
      exact absurd h3 (by cases q <;> decide)
    · obtain ⟨x, k⟩ := x
      rw [opposite_mem_cut, opposite_links] at hx
      obtain ⟨⟨k1, k2⟩, k3⟩ := hx
      rcases x with _ | e
      · refine e2 k ?_ ?_ <;> by_contra hk <;> refine k3 ?_ <;> simp only [oppositeTail, oppositeHead] <;> constructor <;> rintro ⟨-, h1, h2⟩ <;> omega
      · by_cases he : e = !q
        · subst he
          simp only [oppositeTail, oppositeHead, true_and, reduceCtorEq, false_or] at k2 k3
          rcases (show k = j ∨ k + 1 = i by omega) with h5 | h5
          · rw [h5] at k2 ⊢; exact e4 k2
          · subst h5; exact e3 (Nat.succ_pos _)
        · exact (k3 ⟨fun h => absurd h.1 he, fun h => absurd h.1 he⟩).elim

/-! ### A walk with this price -/

omit [DecidableEq V] in
/-- Two ways one after the other, with price and nodes. -/
theorem opposite_glue {x y z : V} {l T : List V} (h1 : LooksWay G B x y l) (h2 : LooksWay G B y z T) :
    ∃ M, LooksWay G B x z M ∧ walkWeight w M = walkWeight w l + walkWeight w T ∧ ∀ v, v ∈ M ↔ v ∈ l ∨ v ∈ T :=
  ⟨_, h1.glue h2, looks_glue_weight w h1.last h2.head, looks_glue_mem h1.last h2.head⟩

omit [DecidableEq V] in
/-- A detour from a node `r` of a way to a neighbour `u` and back. -/
theorem opposite_detour {x y r u : V} {l : List V} (h : LooksWay G B x y l) (hr : r ∈ l) (hu : BranchLink G B r u) :
    ∃ M, LooksWay G B x y M ∧ walkWeight w M = walkWeight w l + 2 * w s(r, u) ∧ (∀ v ∈ l, v ∈ M) ∧ u ∈ M := by
  obtain ⟨A, T, rfl⟩ := List.append_of_mem hr
  have hc := (modes_chain_mid _ _ _).1 h.chain
  have h1 : LooksWay G B x r (A ++ [r]) := ⟨by rw [← modes_head_mid A T [] r]; exact h.head, by simp, hc.1, fun v hv => h.sub v (by simp at hv ⊢; tauto)⟩
  have h2 : LooksWay G B r y (r :: T) := ⟨rfl, by rw [← modes_last_mid A]; exact h.last, hc.2, fun v hv => h.sub v (List.mem_append_right _ hv)⟩
  obtain ⟨M1, a1, a2, a3⟩ := opposite_glue (w := w) (rungs_pair (looks_symm hu)) h2
  obtain ⟨M2, b1, b2, b3⟩ := opposite_glue (w := w) (rungs_pair hu) a1
  obtain ⟨M3, c1, c2, c3⟩ := opposite_glue (w := w) h1 b1
  refine ⟨M3, c1, ?_, fun v hv => ?_, by rw [c3, b3]; simp⟩
  · rw [c2, b2, a2, modes_append_weight w A T r, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := u)]; ring
  · rw [c3, b3, a3]; simp at hv ⊢; tauto

omit [DecidableEq V] in
/-- The way that stays in one node. -/
theorem opposite_stay (H : RungsLadder G B K c) (e : Bool) (j : ℕ) (hj : j ≤ K) : LooksWay G B (c e j) (c e j) [c e j] :=
  ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node e hj⟩

/-- A column has two nodes. -/
theorem opposite_two {V : Type} (c : Bool → ℕ → V) (p e : Bool) (j : ℕ) : c e j = c p j ∨ c e j = c (!p) j := by cases p <;> cases e <;> simp

/-- One way of price at most `x` from `c p j` to the end `c b K` through all nodes from column `j` on. -/
abbrev OppositeOne (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (b : Bool) (j : ℕ) (p : Bool) (x : ℝ) : Prop :=
  ∃ M, LooksWay G B (c p j) (c b K) M ∧ (∀ e i, j ≤ i → i ≤ K → c e i ∈ M) ∧ walkWeight w M ≤ x

/-- A way from `c p j` to the end `c b K` and a round trip from the other node of column `j`, together of price at most `x`, which together visit all nodes from column `j` on. -/
abbrev OppositeTwo (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (b : Bool) (j : ℕ) (p : Bool) (x : ℝ) : Prop :=
  ∃ M L, LooksWay G B (c p j) (c b K) M ∧ LooksWay G B (c (!p) j) (c (!p) j) L ∧ (∀ e i, j ≤ i → i ≤ K → c e i ∈ M ∨ c e i ∈ L) ∧ walkWeight w M + walkWeight w L ≤ x

omit [DecidableEq V] in
/-- With its rung, a column joins the way and the round trip after it. -/
theorem opposite_column (H : RungsLadder G B K c) {j : ℕ} (hj : j ≤ K) {N : Bool → Bool → ℝ} (hN : ∀ q, OppositeTwo G B K c w b j q (N q true)) (p : Bool) :
    OppositeOne G B K c w b j p (2 * rungsRung c w j + N p true) ∧ OppositeOne G B K c w b j p (rungsRung c w j + N (!p) true) := by
    have hr : ∀ e j, w s(c e j, c (!e) j) = rungsRung c w j := fun e j => rungs_rung w e j
    constructor
    · obtain ⟨M, L, m1, m2, m3, m4⟩ := hN p
      obtain ⟨A, a1, a2, a3⟩ := opposite_glue (w := w) (rungs_pair (H.rung p hj)) m2
      obtain ⟨A', b1, b2, b3⟩ := opposite_glue (w := w) a1 (rungs_pair (looks_symm (H.rung p hj)))
      obtain ⟨A'', d1, d2, d3⟩ := opposite_glue (w := w) b1 m1
      refine ⟨A'', d1, fun e i h1 h2 => ?_, ?_⟩
      · rw [d3, b3, a3]; rcases m3 e i h1 h2 with h | h <;> simp [h]
      · rw [d2, b2, a2, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := c (!p) j), hr]; linarith
    · obtain ⟨M, L, m1, m2, m3, m4⟩ := hN (!p)
      rw [Bool.not_not] at m2
      obtain ⟨A, a1, a2, a3⟩ := opposite_glue (w := w) (rungs_pair (H.rung p hj)) m1
      obtain ⟨A', b1, b2, b3⟩ := opposite_glue (w := w) m2 a1
      refine ⟨A', b1, fun e i h1 h2 => ?_, ?_⟩
      · rw [b3, a3]; rcases m3 e i h1 h2 with h | h <;> simp [h]
      · rw [b2, a2, rungs_pair_weight, hr]; linarith

omit [DecidableEq V] in
/-- The last column. -/
theorem opposite_last (H : RungsLadder G B K c) (b : Bool) {j : ℕ} (hj : j = K) (p : Bool) :
    OppositeOne G B K c w b j p (oppositeOpt c w b 0 j p false) ∧ OppositeTwo G B K c w b j p (oppositeOpt c w b 0 j p true) := by
    have one := opposite_stay H
    have one0 : ∀ v : V, walkWeight w [v] = 0 := fun v => rfl
    have two := opposite_two c
    have hr : ∀ e j, w s(c e j, c (!e) j) = rungsRung c w j := fun e j => rungs_rung w e j
    subst hj
    rw [oppositeOpt, oppositeOpt]
    by_cases hp : p = b
    · subst hp
      refine ⟨?_, [c p j], [c (!p) j], one p j le_rfl, one _ j le_rfl, fun e i h1 h2 => ?_, by simp [one0]⟩
      · obtain ⟨M, m1, m2, m3⟩ := opposite_detour (w := w) (one p j le_rfl) (List.mem_singleton_self _) (H.rung p le_rfl)
        refine ⟨M, m1, fun e i h1 h2 => ?_, by rw [m2, one0, hr]; simp⟩
        obtain rfl : i = j := by omega
        rcases two p e i with h | h <;> rw [h]
        · exact m3.1 _ (List.mem_singleton_self _)
        · exact m3.2
      · obtain rfl : i = j := by omega
        rcases two p e i with h | h <;> rw [h] <;> simp
    · obtain rfl : b = !p := by cases p <;> cases b <;> simp_all
      have hm : ∀ e i, j ≤ i → i ≤ j → c e i ∈ [c p j, c (!p) j] := fun e i h1 h2 => by
        obtain rfl : i = j := by omega
        rcases two p e i with h | h <;> rw [h] <;> simp
      rw [ite_eq_right hp, ite_eq_right hp]
      exact ⟨⟨_, rungs_pair (H.rung p le_rfl), hm, by rw [rungs_pair_weight, hr]⟩, _, _, rungs_pair (H.rung p le_rfl), one _ j le_rfl, fun e i h1 h2 => Or.inl (hm e i h1 h2), by
        rw [rungs_pair_weight, hr, one0, add_zero]⟩

omit [DecidableEq V] in
/-- A gap, when everything after it is known. -/
theorem opposite_gaps (H : RungsLadder G B K c) {d j : ℕ} (hjK : j < K)
    (ih' : ∀ q, OppositeOne G B K c w b (j + 1) q (oppositeOpt c w b d (j + 1) q false) ∧ OppositeTwo G B K c w b (j + 1) q (oppositeOpt c w b d (j + 1) q true)) :
    (∀ q, OppositeTwo G B K c w b j q (oppositeNext c w j (oppositeOpt c w b d (j + 1)) q true)) ∧
      ∀ q, OppositeOne G B K c w b j q (oppositeNext c w j (oppositeOpt c w b d (j + 1)) q false) := by
    have one := opposite_stay H
    have one0 : ∀ v : V, walkWeight w [v] = 0 := fun v => rfl
    have two := opposite_two c
    have hs : ∀ e, w s(c e j, c e (j + 1)) = rungsSide c w e j := fun _ => rfl
    -- the gap in a state with a rung
    have gapT : ∀ q, ∃ M L, LooksWay G B (c q j) (c b K) M ∧ LooksWay G B (c (!q) j) (c (!q) j) L ∧ (∀ e i, j ≤ i → i ≤ K → c e i ∈ M ∨ c e i ∈ L) ∧
        walkWeight w M + walkWeight w L ≤ oppositeNext c w j (oppositeOpt c w b d (j + 1)) q true := fun q => by
      unfold oppositeNext
      rw [ite_eq_left rfl]
      rcases min_choice (oppositeOpt c w b d (j + 1) q false) (2 * rungsSide c w (!q) j + oppositeOpt c w b d (j + 1) q true) with h | h <;> rw [h]
      · obtain ⟨⟨M, m1, m2, m3⟩, -⟩ := ih' q
        obtain ⟨A, a1, a2, a3⟩ := opposite_glue (w := w) (rungs_pair (H.side q hjK)) m1
        refine ⟨A, _, a1, one (!q) j hjK.le, fun e i h1 h2 => ?_, by rw [a2, rungs_pair_weight, hs, one0]; linarith⟩
        rcases h1.eq_or_lt with rfl | h1
        · rcases two q e j with h | h <;> rw [h]
          · left; rw [a3]; simp
          · right; simp
        · left; rw [a3]; exact Or.inr (m2 e i h1 h2)
      · obtain ⟨-, M, L, m1, m2, m3, m4⟩ := ih' q
        obtain ⟨A, a1, a2, a3⟩ := opposite_glue (w := w) (rungs_pair (H.side q hjK)) m1
        obtain ⟨D, b1, b2, b3⟩ := opposite_glue (w := w) (rungs_pair (H.side (!q) hjK)) m2
        obtain ⟨D', d1, d2, d3⟩ := opposite_glue (w := w) b1 (rungs_pair (looks_symm (H.side (!q) hjK)))
        refine ⟨A, D', a1, d1, fun e i h1 h2 => ?_, ?_⟩
        · rw [a3, d3, b3]
          rcases h1.eq_or_lt with rfl | h1
          · rcases two q e j with h | h <;> rw [h] <;> simp
          · rcases m3 e i h1 h2 with h | h <;> simp [h]
        · rw [a2, d2, b2, rungs_pair_weight, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := c (!q) (j + 1)), hs, hs]; linarith
    -- the gap in a state without a rung
    have gapF : ∀ q, ∃ M, LooksWay G B (c q j) (c b K) M ∧ (∀ e i, j ≤ i → i ≤ K → c e i ∈ M) ∧ walkWeight w M ≤ oppositeNext c w j (oppositeOpt c w b d (j + 1)) q false := fun q => by
      obtain ⟨⟨M, m1, m2, m3⟩, -⟩ := ih' q
      obtain ⟨A, a1, a2, a3⟩ := opposite_glue (w := w) (rungs_pair (H.side q hjK)) m1
      obtain ⟨A', b1, b2, b3, b4⟩ := opposite_detour (w := w) a1 ((a3 _).2 (Or.inr (m2 (!q) (j + 1) le_rfl hjK))) (looks_symm (H.side (!q) hjK))
      refine ⟨A', b1, fun e i h1 h2 => ?_, ?_⟩
      · rcases h1.eq_or_lt with rfl | h1
        · rcases two q e j with h | h <;> rw [h]
          · exact b3 _ ((a3 _).2 (Or.inl (by simp)))
          · exact b4
        · exact b3 _ ((a3 _).2 (Or.inr (m2 e i h1 h2)))
      · unfold oppositeNext
        rw [ite_eq_right (by simp), b2, a2, rungs_pair_weight, Sym2.eq_swap (a := c (!q) (j + 1)), hs, hs]; linarith
    exact ⟨gapT, gapF⟩

omit [DecidableEq V] in
/-- **The shortest path over the columns is the price of walks.**  From column `j` on: in a state without a rung, one way from `c p j` to the end through all nodes; in a state with a rung, such a way
and a round trip from the other node of the column, which together visit all nodes. -/
theorem opposite_opt_walk (H : RungsLadder G B K c) (hw : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (b : Bool) : ∀ d j, j + d = K → ∀ p,
    OppositeOne G B K c w b j p (oppositeOpt c w b d j p false) ∧ OppositeTwo G B K c w b j p (oppositeOpt c w b d j p true)
  | 0, j, hj, p => opposite_last H b hj p
  | d + 1, j, hj, p => by
    have hjK : j < K := by omega
    have r0 : 0 ≤ rungsRung c w j := hw _ _ (H.rung false hjK.le)
    have one0 : ∀ v : V, walkWeight w [v] = 0 := fun v => rfl
    obtain ⟨gapT, gapF⟩ := opposite_gaps H hjK (opposite_opt_walk H hw b d (j + 1) (by omega))
    obtain ⟨⟨M1, x1, x2, x3⟩, M2, y1, y2, y3⟩ := opposite_column H hjK.le gapT p
    constructor
    · rw [oppositeOpt]
      rcases min_choice (min (oppositeNext c w j (oppositeOpt c w b d (j + 1)) p false) (2 * rungsRung c w j + oppositeNext c w j (oppositeOpt c w b d (j + 1)) p true))
        (rungsRung c w j + oppositeNext c w j (oppositeOpt c w b d (j + 1)) (!p) true) with h | h <;> rw [h]
      · rcases min_choice (oppositeNext c w j (oppositeOpt c w b d (j + 1)) p false) (2 * rungsRung c w j + oppositeNext c w j (oppositeOpt c w b d (j + 1)) p true) with h | h <;> rw [h]
        · exact gapF p
        · exact ⟨M1, x1, x2, x3⟩
      · exact ⟨M2, y1, y2, y3⟩
    · rw [oppositeOpt, min_eq_left (by linarith : oppositeNext c w j (oppositeOpt c w b d (j + 1)) p true ≤ 2 * rungsRung c w j + oppositeNext c w j (oppositeOpt c w b d (j + 1)) p true)]
      rcases min_choice (oppositeNext c w j (oppositeOpt c w b d (j + 1)) p true) (rungsRung c w j + oppositeNext c w j (oppositeOpt c w b d (j + 1)) (!p) true) with h | h <;> rw [h]
      · exact gapT p
      · exact ⟨M2, _, y1, opposite_stay H (!p) j hjK.le, fun e i h1 h2 => Or.inl (y2 e i h1 h2), by rw [one0, add_zero]; exact y3⟩

/-- **The exact offline optimum between opposite end columns**, for every number of rungs and all weights `≥ 0`: the shortest path over the columns is the least price of a walk from `c a 0` to `c b K`
through all nodes, and some walk has this price. -/
theorem opposite_opt_exact (H : RungsLadder G B K c) (hw : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (a b : Bool) :
    IsLeast {x | ∃ P, ModesTour G B (c a 0) (c b K) P ∧ walkWeight w P = x} (oppositeOpt c w b K 0 a false) := by
  obtain ⟨⟨M, m1, m2, m3⟩, -⟩ := opposite_opt_walk H hw b K 0 (Nat.zero_add _) a
  have hM : ModesTour G B (c a 0) (c b K) M := m1.tour fun v hv => by
    obtain ⟨e, i, hi, rfl⟩ := (H.mem v).1 hv
    exact m2 e i (Nat.zero_le _) hi
  exact ⟨⟨M, hM, le_antisymm m3 (opposite_opt_le H hw hM)⟩, by rintro x ⟨P, hP, rfl⟩; exact opposite_opt_le H hw hP⟩

end Exact

/-! ## Online: see both side links of a gap, then cross the cheaper one -/

section Zigzag

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V}

/-- The cheaper side link of a gap. -/
noncomputable def oppositeSide (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (j : ℕ) : ℝ := min (rungsSide c w false j) (rungsSide c w true j)

omit [DecidableEq V] in
/-- It is the same for both names of the sides. -/
theorem oppositeSide_eq (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : oppositeSide c w j = min (rungsSide c w a j) (rungsSide c w (!a) j) := by
  cases a
  · rfl
  · exact min_comm _ _

omit [DecidableEq V] in
/-- It is at most each side link. -/
theorem oppositeSide_le (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : oppositeSide c w j ≤ rungsSide c w a j := by
  rw [oppositeSide_eq w a]; exact min_le_left _ _

/-- **The plan**: in every column visit both nodes, then cross the cheaper side link.  From any column on, it pays the cheaper side links and every rung at most twice. -/
theorem opposite_zigzag (H : RungsLadder G B K c) (b : Bool) : ∀ d j, j + d = K → ∀ a, ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B (c a j) (c b K) (W w)) ∧
    ∀ w, (∀ e i, j ≤ i → i ≤ K → c e i ∈ W w) ∧ ((∀ p q, BranchLink G B p q → 0 ≤ w s(p, q)) →
      walkWeight w (W w) ≤ ∑ i ∈ Finset.Ico j K, oppositeSide c w i + 2 * ∑ i ∈ Finset.Ico j (K + 1), rungsRung c w i)
  | 0, j, hj, a => by
    obtain rfl : j = K := by omega
    have r := rungs_pair (H.rung a (le_refl j))
    have r' := rungs_pair (looks_symm (H.rung a (le_refl j)))
    have hs : ∀ w : Sym2 V → ℝ, ∑ i ∈ Finset.Ico j j, oppositeSide c w i + 2 * ∑ i ∈ Finset.Ico j (j + 1), rungsRung c w i = 2 * rungsRung c w j := fun w => by simp
    have h0 : ∀ w : Sym2 V → ℝ, (∀ p q, BranchLink G B p q → 0 ≤ w s(p, q)) → 0 ≤ rungsRung c w j := fun w hw => hw _ _ (H.rung false le_rfl)
    have hm : ∀ e i, j ≤ i → i ≤ j → c e i = c a j ∨ c e i = c (!a) j := fun e i h1 h2 => by
      obtain rfl : i = j := by omega
      cases a <;> cases e <;> simp
    by_cases hab : b = a
    · subst hab
      refine ⟨fun _ => [c b j, c (!b) j].dropLast ++ [c (!b) j, c b j], modes_online_const _, fun _ => r.glue r', fun w => ⟨fun e i h1 h2 => ?_, fun hw => ?_⟩⟩
      · rcases hm e i h1 h2 with h | h <;> rw [h] <;> simp
      · rw [looks_glue_weight w r.last r'.head, rungs_pair_weight, rungs_pair_weight, hs, Sym2.eq_swap (a := c (!b) j), rungs_rung w]; linarith
    · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      refine ⟨fun _ => [c a j, c (!a) j], modes_online_const _, fun _ => r, fun w => ⟨fun e i h1 h2 => ?_, fun hw => ?_⟩⟩
      · rcases hm e i h1 h2 with h | h <;> rw [h] <;> simp
      · rw [rungs_pair_weight, hs, rungs_rung w]; linarith [h0 w hw]
  | d + 1, j, hj, a => by
    have hjK : j < K := by omega
    have r := rungs_pair (H.rung a hjK.le)
    have r' := rungs_pair (looks_symm (H.rung a hjK.le))
    refine looks_step (Good := fun w L => (∀ e i, j ≤ i → i ≤ K → c e i ∈ L) ∧ ((∀ p q, BranchLink G B p q → 0 ≤ w s(p, q)) →
      walkWeight w L ≤ ∑ i ∈ Finset.Ico j K, oppositeSide c w i + 2 * ∑ i ∈ Finset.Ico j (K + 1), rungsRung c w i)) r (fun _ => 0) fun ν => ?_
    -- the way to the next column
    obtain ⟨e, l, hl, hc⟩ : ∃ e l, LooksWay G B (c (!a) j) (c e (j + 1)) l ∧ ∀ w : Sym2 V → ℝ, (∀ p q, BranchLink G B p q → 0 ≤ w s(p, q)) →
        chordsSeen [c a j, c (!a) j] (fun _ => 0) w = ν → walkWeight w l ≤ oppositeSide c w j + rungsRung c w j := by
      have q : ∀ w : Sym2 V → ℝ, chordsSeen [c a j, c (!a) j] (fun _ => 0) w = ν → rungsSide c w a j = rungsSide c ν a j ∧ rungsSide c w (!a) j = rungsSide c ν (!a) j := fun w h => by
        rw [← h]
        exact ⟨(looks_seen (x := c a j) (by simp) (by simp)).symm, (looks_seen (x := c (!a) j) (by simp) (by simp)).symm⟩
      by_cases hs : rungsSide c ν (!a) j ≤ rungsSide c ν a j
      · refine ⟨!a, _, rungs_pair (H.side (!a) hjK), fun w hw h => ?_⟩
        have hr : 0 ≤ rungsRung c w j := hw _ _ (H.rung false hjK.le)
        obtain ⟨q1, q2⟩ := q w h
        rw [rungs_pair_weight, oppositeSide_eq w a, q1, q2, min_eq_right hs, ← q2]
        unfold rungsSide; linarith
      · have s1 := rungs_pair (H.side a hjK)
        refine ⟨a, _, r'.glue s1, fun w hw h => ?_⟩
        obtain ⟨q1, q2⟩ := q w h
        rw [looks_glue_weight w r'.last s1.head, rungs_pair_weight, rungs_pair_weight, oppositeSide_eq w a, q1, q2, min_eq_left (not_le.1 hs).le, ← q1, Sym2.eq_swap (a := c (!a) j), rungs_rung w]
        unfold rungsSide; linarith
    obtain ⟨W, k1, k2, k3⟩ := opposite_zigzag H b d (j + 1) (by omega) e
    refine ⟨_, looks_online hl.last (fun _ => 0) (fun _ => k1) fun _ w => (k2 w).head, fun w => hl.glue (k2 w), fun w hν => ⟨fun f i h1 h2 => ?_, fun hw => ?_⟩⟩
    · rw [looks_glue_mem r.last (hl.glue (k2 w)).head, looks_glue_mem hl.last (k2 w).head]
      rcases h1.eq_or_lt with rfl | h1
      · left; cases a <;> cases f <;> simp
      · exact Or.inr (Or.inr ((k3 w).1 f i h1 h2))
    · have h1 := (k3 w).2 hw
      have h2 := hc w hw hν
      rw [looks_glue_weight w r.last (hl.glue (k2 w)).head, looks_glue_weight w hl.last (k2 w).head, rungs_pair_weight, rungs_rung w,
        Finset.sum_eq_sum_Ico_succ_bot hjK, Finset.sum_eq_sum_Ico_succ_bot (by omega : j < K + 1)]
      linarith

/-! ### Rungs that are not longer than their side links -/

/-- **A ladder between opposite end columns whose rungs are at most `κ` times the side links next to them**: the largest announced weight of each rung is at most `κ` times the smallest
announced weight of each side link at its ends.  `g` is a node of the first column and `e` a node of the last one; there are at least two columns. -/
def OppositeShort (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (κ : ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (a b : Bool), RungsLadder G B K c ∧ 1 ≤ K ∧ g = c a 0 ∧ e = c b K ∧
    ∀ f j, j < K → rungsRung c hi j ≤ κ * rungsSide c lo f j ∧ rungsRung c hi (j + 1) ≤ κ * rungsSide c lo f j

/-- The ratio for short rungs: `(1 + 4κ)/(1 + 2κ)`. -/
noncomputable def oppositeShortRatio (κ : ℝ) : ℝ := (1 + 4 * κ) / (1 + 2 * κ)

/-- **Short rungs, opposite end columns, every number of rungs**: a plan with ratio `(1 + 4κ)/(1 + 2κ)`, for `0 ≤ κ ≤ 1`. -/
theorem OppositeShort.plan {lo hi : Sym2 V → ℝ} {κ : ℝ} {g e : V} (h : OppositeShort G B lo hi κ g e) (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (fun w => ∀ a b, BranchLink G B a b → lo s(a, b) ≤ w s(a, b) ∧ w s(a, b) ≤ hi s(a, b)) B g e (oppositeShortRatio κ) W := by
  obtain ⟨K, c, a, b, H, hK, rfl, rfl, hs⟩ := h
  obtain ⟨W, k1, k2, k3⟩ := opposite_zigzag H b K 0 (by omega) a
  refine ⟨W, k1, fun w => (k2 w).tour fun v hv => ?_, fun w hw P hP => ?_⟩
  · obtain ⟨f, j, hj, rfl⟩ := (H.mem v).1 hv
    exact (k3 w).1 f j (Nat.zero_le _) hj
  have hw0 : ∀ p q, BranchLink G B p q → 0 ≤ w s(p, q) := fun p q h => (hlo p q h).le.trans (hw p q h).1
  have hr0 : ∀ j ≤ K, 0 ≤ rungsRung c w j := fun j hj => hw0 _ _ (H.rung false hj)
  have hside : ∀ f, ∀ j < K, 0 ≤ rungsSide c w f j := fun f j hj => hw0 _ _ (H.side f hj)
  have hsh : ∀ j < K, rungsRung c w j ≤ κ * oppositeSide c w j ∧ rungsRung c w (j + 1) ≤ κ * oppositeSide c w j := fun j hj => by
    have : ∀ f, rungsRung c w j ≤ κ * rungsSide c w f j ∧ rungsRung c w (j + 1) ≤ κ * rungsSide c w f j := fun f => by
      have e1 := mul_le_mul_of_nonneg_left (hw _ _ (H.side f hj)).1 h0
      exact ⟨((hw _ _ (H.rung false hj.le)).2.trans (hs f j hj).1).trans e1, ((hw _ _ (H.rung false hj)).2.trans (hs f j hj).2).trans e1⟩
    rcases min_choice (rungsSide c w false j) (rungsSide c w true j) with h | h <;> unfold oppositeSide <;> rw [h] <;> exact this _
  have hm0 : ∀ j < K, 0 ≤ oppositeSide c w j := fun j hj => le_min (hside _ j hj) (hside _ j hj)
  have hoff := opposite_offline H (w := w) (m := oppositeSide c w) (μ := rungsRung c w) hr0 (fun _ _ => le_rfl) (fun f j _ => oppositeSide_le w f j)
    (fun j hj => by nlinarith [hsh j hj, mul_nonneg (sub_nonneg.2 h1) (hm0 j hj)]) hP
  have hon := (k3 w).2 hw0
  rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at hon
  -- the rungs are at most `2 κ` times the side links
  have hR : ∑ j ∈ Finset.range (K + 1), rungsRung c w j ≤ 2 * κ * ∑ j ∈ Finset.range K, oppositeSide c w j := by
    rw [Finset.sum_range_succ]
    have e1 : ∑ j ∈ Finset.range K, rungsRung c w j ≤ κ * ∑ j ∈ Finset.range K, oppositeSide c w j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj => (hsh j (Finset.mem_range.1 hj)).1
    have e2 : oppositeSide c w (K - 1) ≤ ∑ j ∈ Finset.range K, oppositeSide c w j :=
      Finset.single_le_sum (f := oppositeSide c w) (fun j hj => hm0 j (Finset.mem_range.1 hj)) (Finset.mem_range.2 (by omega))
    have e3 := (hsh (K - 1) (by omega)).2
    rw [Nat.sub_add_cancel hK] at e3
    linarith [mul_le_mul_of_nonneg_left e2 h0]
  have hκ : 0 < 1 + 2 * κ := by linarith
  refine hon.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hoff (div_nonneg (by linarith) hκ.le)))
  unfold oppositeShortRatio
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  nlinarith

end Zigzag

/-! ## `s` and `t` near a node with a good round trip -/

section Near

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- **From a round trip to a walk between two other nodes**, in any graph.  Let `L₁` and `L₂` be ways from `q` to `g` and to `e` whose lower weights are together at most `δ` times the lower
weight of every walk from `g` to `e` through all nodes.  Go to `q`, make the round trip of a plan with ratio `β`, then go to `e`: the ratio is at most `β + (β + 1) θ δ`. -/
theorem opposite_near {q g e : V} {β δ : ℝ} (hβ : 0 ≤ β) (hθ : 1 ≤ θ) (hδ : 0 ≤ δ) {W : (Sym2 V → ℝ) → List V} (hW : ModesPlan G (ChordsOk G B lo θ) B q q β W) {L₁ L₂ : List V}
    (h1 : LooksWay G B q g L₁) (h2 : LooksWay G B q e L₂) (hδ' : ∀ Q, ModesTour G B g e Q → walkWeight lo L₁ + walkWeight lo L₂ ≤ δ * walkWeight lo Q) :
    ∃ W', ModesPlan G (ChordsOk G B lo θ) B g e (β + (β + 1) * (θ * δ)) W' := by
  have r1 := ladders_reverse h1
  have t := fun w => looks_way (hW.tour w)
  have on1 := rungs_after (T := fun _ => L₂) hW.online (fun w => (t w).last) (fun _ => h2.head) fun _ _ _ _ => rfl
  refine ⟨_, looks_online r1.last (fun _ => 0) (fun _ => on1) fun _ w => ((t w).glue h2).head, fun w => (r1.glue ((t w).glue h2)).tour fun v hv => ?_, fun w hw Q hQ => ?_⟩
  · rw [looks_glue_mem r1.last ((t w).glue h2).head, looks_glue_mem (t w).last h2.head]
    exact Or.inr (Or.inl (((hW.tour w).mem v).2 hv))
  · have hQ' := looks_way hQ
    have r2 := ladders_reverse h2
    have hround : ModesTour G B q q (L₁.dropLast ++ (Q.dropLast ++ L₂.reverse)) := (h1.glue (hQ'.glue r2)).tour fun v hv => by
      rw [looks_glue_mem h1.last (hQ'.glue r2).head, looks_glue_mem hQ'.last r2.head]
      exact Or.inr (Or.inl ((hQ.mem v).2 hv))
    have c1 := hW.cost w hw _ hround
    rw [looks_glue_weight w h1.last (hQ'.glue r2).head, looks_glue_weight w hQ'.last r2.head, looks_reverse] at c1
    rw [looks_glue_weight w r1.last ((t w).glue h2).head, looks_glue_weight w (t w).last h2.head, looks_reverse]
    have up : ∀ l : List V, l.IsChain (BranchLink G B) → walkWeight w l ≤ θ * walkWeight lo l := walkWeight_le_mul fun x y h => (hw x y h).2
    have dn := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun x y h => by rw [one_mul]; exact (hw x y h).1) Q hQ.chain
    rw [one_mul] at dn
    have hE : walkWeight w L₁ + walkWeight w L₂ ≤ θ * δ * walkWeight w Q := by
      calc walkWeight w L₁ + walkWeight w L₂ ≤ θ * (walkWeight lo L₁ + walkWeight lo L₂) := by linarith [up _ h1.chain, up _ h2.chain]
        _ ≤ θ * (δ * walkWeight lo Q) := mul_le_mul_of_nonneg_left (hδ' Q hQ) (by linarith)
        _ ≤ θ * (δ * walkWeight w Q) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dn hδ) (by linarith)
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ β + 1)
    linarith

/-- The common ratio of this file: `(3θ + √θ)/4`, half way between the ratio `(θ + √θ)/2` of a round trip and `θ`. -/
noncomputable def oppositeRatio (θ : ℝ) : ℝ := (3 * θ + √θ) / 4

/-- How near `s` and `t` have to be, as a part of the offline walk: `(θ - √θ)/(2θ(θ + √θ + 2))`; this is `0.027` at `θ = 2`. -/
noncomputable def oppositeDelta (θ : ℝ) : ℝ := (θ - √θ) / (2 * θ * (θ + √θ + 2))

omit [DecidableEq V] in
/-- The square root of `θ ≥ 1` lies between `1` and `θ`. -/
theorem opposite_sqrt (hθ : 1 ≤ θ) : 1 ≤ √θ ∧ √θ ≤ θ := ⟨Real.one_le_sqrt.2 hθ, Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩⟩

/-- **A ladder of any length with `s` and `t` near one corner `q`**, in any two columns: there are ways from `q` to `s` and to `t` whose lower weights are together at most `δ` times the lower
weight of every walk from `s` to `t` through all nodes. -/
def OppositeNear (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (δ : ℝ) (g e : V) : Prop :=
  ∃ q, RungsEnds G B q q ∧ ∃ L₁ L₂, LooksWay G B q g L₁ ∧ LooksWay G B q e L₂ ∧ ∀ Q, ModesTour G B g e Q → walkWeight lo L₁ + walkWeight lo L₂ ≤ δ * walkWeight lo Q

/-- **`s` and `t` in any two columns, near one corner, every number of rungs**: a plan with ratio `(3θ + √θ)/4`. -/
theorem OppositeNear.plan {g e : V} (h : OppositeNear G B lo (oppositeDelta θ) g e) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (oppositeRatio θ) W := by
  obtain ⟨q, hq, L₁, L₂, h1, h2, h3⟩ := h
  obtain ⟨W, hW⟩ := hq.plan hθ hlo
  obtain ⟨s1, s2⟩ := opposite_sqrt hθ
  have hδ : 0 ≤ oppositeDelta θ := div_nonneg (by linarith) (by positivity)
  have := opposite_near (by linarith [rungsRatio_ge hθ]) hθ hδ hW h1 h2 h3
  have e : rungsRatio θ + (rungsRatio θ + 1) * (θ * oppositeDelta θ) = oppositeRatio θ := by
    unfold rungsRatio oppositeDelta oppositeRatio
    have : θ ≠ 0 := by linarith
    have : θ + √θ + 2 ≠ 0 := by linarith
    field_simp
    ring
  rwa [e] at this

end Near

/-! ## All instances: one rule -/

section Rule

variable {K : Known}

/-- **The ladders of this file**: `s` and `t` near one corner, or opposite end columns with short rungs. -/
def OppositeLadder (K : Known) : Prop :=
  OppositeNear K.G Finset.univ K.lo (oppositeDelta K.vartheta) K.s K.t ∨
    ∃ κ, 0 ≤ κ ∧ κ ≤ 1 ∧ oppositeShortRatio κ ≤ oppositeRatio K.vartheta ∧ OppositeShort K.G Finset.univ K.lo K.hi κ K.s K.t

/-- A plan for the block of all nodes is a plan for the instance. -/
theorem opposite_global {Ok : (Sym2 (Fin K.n) → ℝ) → Prop} {β β' : ℝ} (hβ : β ≤ β') {W : (Sym2 (Fin K.n) → ℝ) → List (Fin K.n)} (hW : ModesPlan K.G Ok Finset.univ K.s K.t β W)
    (hOk : ∀ w, (∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) → Ok w) : ModesGlobal K β' W := by
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  refine ⟨hW.online, fun w => ?_, fun w hw P hP => ?_⟩
  · have := hW.tour w
    exact ⟨this.head, this.last, hR ▸ this.chain, fun v => (this.mem v).2 (Finset.mem_univ v)⟩
  · refine (hW.cost w (hOk w hw) P ⟨hP.1, hP.2.1, by rw [hR]; exact hP.2.2.1, fun v => by simp [hP.2.2.2 v]⟩).trans (mul_le_mul_of_nonneg_right hβ ?_)
    exact walkWeight_nonneg (fun x y h => (K.lo_pos _ h).le.trans (hw _ h).1) P hP.2.2.1

/-- **Short rungs**: the instance has a plan with ratio `(1 + 4κ)/(1 + 2κ)`, whatever `ϑ` is. -/
theorem opposite_short_global {κ : ℝ} (h : OppositeShort K.G Finset.univ K.lo K.hi κ K.s K.t) (h0 : 0 ≤ κ) (h1 : κ ≤ 1) : ∃ W, ModesGlobal K (oppositeShortRatio κ) W := by
  obtain ⟨W, hW⟩ := h.plan h0 h1 fun a b hab => K.lo_pos _ hab.1
  exact ⟨W, opposite_global le_rfl hW fun w hw a b hab => hw _ hab.1⟩

/-- **The ladders of this file have a plan with ratio `(3ϑ + √ϑ)/4`.** -/
theorem OppositeLadder.global (h : OppositeLadder K) : ∃ W, ModesGlobal K (oppositeRatio K.vartheta) W := by
  rcases h with h | ⟨κ, h0, h1, h2, h⟩
  · obtain ⟨W, hW⟩ := h.plan (chords_one_le K) fun a b hab => K.lo_pos _ hab.1
    exact ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul K hab.1)⟩⟩
  · obtain ⟨W, hW⟩ := h.plan h0 h1 fun a b hab => K.lo_pos _ hab.1
    exact ⟨W, opposite_global h2 hW fun w hw a b hab => hw _ hab.1⟩

open Classical in
/-- **The rule**: follow a plan with ratio `(3ϑ + √ϑ)/4` if there is one, otherwise `rungsRule`. -/
noncomputable def oppositeRule : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K (oppositeRatio K.vartheta) W then modesFollow K (Classical.choose h) v else rungsRule.next K v

variable {I : Instance}

/-- With such a plan the rule has at most its ratio. -/
theorem oppositeRule_of_plan (h : ∃ W, ModesGlobal I.known (oppositeRatio I.known.vartheta) W) : Solves oppositeRule I ∧ ratio oppositeRule I ≤ oppositeRatio I.known.vartheta := by
  have hW := Classical.choose_spec h
  obtain ⟨h1, h2⟩ := modes_follow (A := oppositeRule) hW.online (hW.tour I.w) fun v => by
    simp only [oppositeRule]; exact dite_eq_left h
  have h3 := chords_one_le I.known
  exact ⟨h1, lowTheta_ratio_of_tours (by unfold oppositeRatio; linarith [opposite_sqrt h3]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **The rule explores every instance, with ratio at most `ϑ`.** -/
theorem oppositeRule_solves (I : Instance) : Solves oppositeRule I ∧ ratio oppositeRule I ≤ I.known.vartheta := by
  by_cases h : ∃ W, ModesGlobal I.known (oppositeRatio I.known.vartheta) W
  · refine ⟨(oppositeRule_of_plan h).1, (oppositeRule_of_plan h).2.trans ?_⟩
    unfold oppositeRatio; linarith [opposite_sqrt (chords_one_le I.known)]
  · have hr : run oppositeRule I = run rungsRule I := lowTheta_run_eq fun v => by
      simp only [oppositeRule]; exact dite_eq_right h
    exact ⟨(lowTheta_same hr).1.2 (rungsRule_solves I).1, by rw [(lowTheta_same hr).2]; exact (rungsRule_solves I).2⟩

/-- **The ladders of this file, with any number of rungs**: the ratio is at most `(3ϑ + √ϑ)/4`. -/
theorem oppositeRule_ladder (h : OppositeLadder I.known) : ratio oppositeRule I ≤ (3 * I.known.vartheta + √I.known.vartheta) / 4 := (oppositeRule_of_plan h.global).2

/-- **The gain depends on `ϑ` only**: `(ϑ - √ϑ)/4 ≥ 3/32` below `min(ϑ, 2)` for `5/3 ≤ ϑ ≤ 2`, whatever the number of rungs. -/
theorem oppositeRule_gain (h : OppositeLadder I.known) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio oppositeRule I ≤ min I.known.vartheta 2 - 3 / 32 := by
  have h3 : √I.known.vartheta ≤ I.known.vartheta - 3 / 8 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [min_eq_left h2]
  linarith [oppositeRule_ladder h]

/-- Rungs at most half as long as the side links are short enough for every `ϑ ≥ 5/3`. -/
theorem opposite_half (h1 : 5 / 3 ≤ K.vartheta) (h : OppositeShort K.G Finset.univ K.lo K.hi (1 / 2) K.s K.t) : OppositeLadder K := by
  refine Or.inr ⟨1 / 2, by norm_num, by norm_num, ?_, h⟩
  have := (opposite_sqrt (by linarith : 1 ≤ K.vartheta)).1
  unfold oppositeShortRatio oppositeRatio; norm_num; linarith

/-- Rungs at most as long as the side links are short enough for every `ϑ ≥ 9/5`. -/
theorem opposite_full (h1 : 9 / 5 ≤ K.vartheta) (h : OppositeShort K.G Finset.univ K.lo K.hi 1 K.s K.t) : OppositeLadder K := by
  refine Or.inr ⟨1, by norm_num, le_rfl, ?_, h⟩
  have : 13 / 10 ≤ √K.vartheta := Real.le_sqrt_of_sq_le (by linarith)
  unfold oppositeShortRatio oppositeRatio; norm_num; linarith

end Rule

/-! ## The instances exist, for every number of rungs -/

section Book

variable (K : ℕ)

open Classical in
/-- **The ladder with `K + 1` rungs between opposite end columns**: the links with the property `S` have the interval `[v, θ v]`, all others `[1, θ]`. -/
noncomputable def oppositeKnown (hK : 1 ≤ K) (b : Bool) (S : Sym2 (Fin (2 * (K + 1))) → Prop) (θ v : ℝ) (hθ : 1 ≤ θ) (hv : 0 < v) : Known where
  n := 2 * (K + 1)
  G := rungsGraph K
  connected := rungsGraph_connected K
  lo := fun e => if S e then v else 1
  hi := fun e => θ * if S e then v else 1
  lo_pos := fun e _ => by split_ifs <;> linarith
  lo_le_hi := fun e _ => by split_ifs <;> nlinarith
  s := rungsNode K false 0
  t := rungsNode K b K
  s_ne_t := fun h => by have := (rungsNode_inj (Nat.zero_le _) le_rfl h).2; omega

variable {K}

/-- Its ratio `ϑ` is `θ`. -/
theorem oppositeKnown_vartheta (hK : 1 ≤ K) (b : Bool) (S : Sym2 (Fin (2 * (K + 1))) → Prop) {θ v : ℝ} (hθ : 1 ≤ θ) (hv : 0 < v) : (oppositeKnown K hK b S θ v hθ hv).vartheta = θ := by
  have : Nonempty (oppositeKnown K hK b S θ v hθ hv).G.edgeSet := ⟨⟨s(_, _), ((rungsGraph_ladder K).rung false (Nat.zero_le _)).1⟩⟩
  have h1 : ∀ e : (oppositeKnown K hK b S θ v hθ hv).G.edgeSet, (oppositeKnown K hK b S θ v hθ hv).hi e / (oppositeKnown K hK b S θ v hθ hv).lo e = θ := fun e =>
    mul_div_cancel_right₀ θ ((oppositeKnown K hK b S θ v hθ hv).lo_pos _ e.2).ne'
  simp only [Known.vartheta, h1, ciSup_const]

/-- **Short rungs exist**: for all `K ≥ 1`, `θ ≥ 1` and `κ > 0`, with rungs `[κ/θ, κ]` and side links `[1, θ]`. -/
theorem opposite_short_exists (hK : 1 ≤ K) (b : Bool) {θ κ : ℝ} (hθ : 1 ≤ θ) (hκ : 0 < κ) :
    ∃ I : Known, I = oppositeKnown K hK b (fun e => ∃ j, ∀ x ∈ e, x.val / 2 = j) θ (κ / θ) hθ (div_pos hκ (by linarith)) ∧ I.vartheta = θ ∧
      OppositeShort I.G Finset.univ I.lo I.hi κ I.s I.t := by
  have hθ0 : 0 < θ := by linarith
  refine ⟨_, rfl, oppositeKnown_vartheta hK b _ hθ _, K, rungsNode K, false, b, rungsGraph_ladder K, hK, rfl, rfl, fun f j hj => ?_⟩
  have hr : ∀ i ≤ K, ∃ j, ∀ x ∈ s(rungsNode K false i, rungsNode K true i), x.val / 2 = j := fun i hi => ⟨i, fun x hx => by
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rw [rungsNode_val _ hi] <;> simp; omega⟩
  have hs : ¬ ∃ i, ∀ x ∈ s(rungsNode K f j, rungsNode K f (j + 1)), x.val / 2 = i := fun ⟨i, h⟩ => by
    have h1 := h _ (Sym2.mem_mk_left _ _)
    have h2 := h _ (Sym2.mem_mk_right _ _)
    rw [rungsNode_val _ hj.le] at h1
    rw [rungsNode_val _ hj] at h2
    cases f <;> simp at h1 h2 <;> omega
  simp only [oppositeKnown, rungsRung, rungsSide, ite_eq_left (hr j hj.le), ite_eq_left (hr (j + 1) hj), ite_eq_right hs]
  rw [mul_div_cancel₀ _ hθ0.ne', mul_one]
  exact ⟨le_rfl, le_rfl⟩

/-- The way along one side, from the first column. -/
theorem opposite_along {V : Type} {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V} (H : RungsLadder G B K c) (a : Bool) (w : Sym2 V → ℝ) : ∀ j ≤ K,
    ∃ l, LooksWay G B (c a 0) (c a j) l ∧ walkWeight w l = ∑ i ∈ Finset.range j, rungsSide c w a i
  | 0, _ => ⟨[c a 0], ⟨rfl, rfl, List.isChain_singleton _, fun x hx => by rw [List.mem_singleton.1 hx]; exact H.node a (Nat.zero_le _)⟩, by simp [walkWeight]⟩
  | j + 1, hj => by
    obtain ⟨l, h1, h2⟩ := opposite_along H a w j (by omega)
    have s1 := rungs_pair (H.side a (show j < K by omega))
    exact ⟨_, h1.glue s1, by rw [looks_glue_weight w h1.last s1.head, h2, rungs_pair_weight, Finset.sum_range_succ]; rfl⟩

/-- The side links of one side `1/K`, all other links `1`: the opposite end columns are near the first corner, for all large `K`. -/
theorem opposite_near_links (hK : 1 ≤ K) (b : Bool) {δ : ℝ} (hbig : 2 ≤ δ * K) {lo : Sym2 (Fin (2 * (K + 1))) → ℝ}
    (h0 : ∀ e, (∀ x ∈ e, x.val % 2 = 0) → lo e = 1 / K) (h1 : ∀ e, ∀ x ∈ e, x.val % 2 = 1 → lo e = 1) :
    OppositeNear (rungsGraph K) Finset.univ lo δ (rungsNode K false 0) (rungsNode K b K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hδ : 0 ≤ δ := by
    by_contra h; nlinarith
  have H := rungsGraph_ladder K
  have vf : ∀ j ≤ K, (rungsNode K false j).val % 2 = 0 := fun j hj => by rw [rungsNode_val _ hj]; simp
  have vt : ∀ j ≤ K, (rungsNode K true j).val % 2 = 1 := fun j hj => by rw [rungsNode_val _ hj]; simp
  -- the way along the cheap side
  obtain ⟨l, l1, l2⟩ := opposite_along H false lo K le_rfl
  have hl : walkWeight lo l = 1 := by
    rw [l2, Finset.sum_congr rfl fun j hj => show rungsSide (rungsNode K) lo false j = 1 / (K : ℝ) from by
      have hj := Finset.mem_range.1 hj
      unfold rungsSide
      rw [h0 _ fun x hx => by rcases Sym2.mem_iff.1 hx with rfl | rfl; exacts [vf _ hj.le, vf _ hj]], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  obtain ⟨L, hL, hL2⟩ : ∃ L, LooksWay (rungsGraph K) Finset.univ (rungsNode K false 0) (rungsNode K b K) L ∧ walkWeight lo L ≤ 2 := by
    cases b
    · exact ⟨l, l1, by rw [hl]; norm_num⟩
    · have r := rungs_pair (H.rung false (le_refl K))
      exact ⟨_, l1.glue r, by rw [looks_glue_weight _ l1.last r.head, hl, rungs_pair_weight, h1 s(rungsNode K false K, rungsNode K (!false) K) _ (Sym2.mem_mk_right _ _) (vt K le_rfl)]; norm_num⟩
  refine ⟨rungsNode K false 0, ⟨K, rungsNode K, false, H, Or.inl ⟨rfl, Or.inl rfl⟩⟩, [rungsNode K false 0], L,
    ⟨rfl, rfl, List.isChain_singleton _, fun _ _ => Finset.mem_univ _⟩, hL, fun Q hQ => ?_⟩
  -- every node of the dear side costs `1`
  have key := opposite_charge_tour (w := lo) (ν := fun x : Fin (2 * (K + 1)) => if x.val % 2 = 1 then 1 else 0) (F := fun _ => 0) (fun x => by split_ifs <;> norm_num) (fun x y _ => by
    by_cases hx : x.val % 2 = 1
    · rw [h1 _ x (Sym2.mem_mk_left _ _) hx, ite_eq_left hx]; split_ifs <;> norm_num
    · by_cases hy : y.val % 2 = 1
      · rw [h1 _ y (Sym2.mem_mk_right _ _) hy, ite_eq_right hx, ite_eq_left hy]; norm_num
      · rw [ite_eq_right hx, ite_eq_right hy, h0 _ fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> omega]; norm_num) hQ
  rw [opposite_sum H, Finset.sum_congr rfl fun j hj => show _ = (1 : ℝ) from by
    have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [vf j hj, vt j hj]; norm_num] at key
  have e1 : (if (rungsNode K false 0).val % 2 = 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have e2 : (if (rungsNode K b K).val % 2 = 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have e3 : (K : ℝ) ≤ walkWeight lo Q := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one, sub_self, add_zero] at key
    linarith
  have e4 : walkWeight lo [rungsNode K false 0] = 0 := rfl
  rw [e4]
  linarith [mul_le_mul_of_nonneg_left e3 hδ]

/-- **Opposite end columns near one corner exist**: for `θ > 1` and all large `K`, with the side links of one side `[1/K, θ/K]` and all other links `[1, θ]`. -/
theorem opposite_near_exists (hK : 1 ≤ K) (b : Bool) {θ : ℝ} (hθ : 1 < θ) (hbig : 2 ≤ oppositeDelta θ * K) :
    ∃ I : Known, I = oppositeKnown K hK b (fun e => ∀ x ∈ e, x.val % 2 = 0) θ (1 / K) hθ.le (one_div_pos.2 (by exact_mod_cast hK)) ∧ I.vartheta = θ ∧
      OppositeNear I.G Finset.univ I.lo (oppositeDelta θ) I.s I.t := by
  refine ⟨_, rfl, oppositeKnown_vartheta hK b _ hθ.le _, opposite_near_links hK b hbig (fun e h => ?_) fun e x hx h => ?_⟩
  · simp only [oppositeKnown]; exact ite_eq_left h
  · simp only [oppositeKnown]; exact ite_eq_right fun h' => by have := h' x hx; omega

/-- For every `θ > 1` this holds for all large numbers of rungs. -/
theorem opposite_near_large {θ : ℝ} (hθ : 1 < θ) : ∃ K₀ : ℕ, ∀ K ≥ K₀, 2 ≤ oppositeDelta θ * K := by
  have h1 : √θ < θ := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have hδ : 0 < oppositeDelta θ := div_pos (by linarith) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / oppositeDelta θ)
  refine ⟨n, fun K hK => ?_⟩
  have : (n : ℝ) ≤ K := by exact_mod_cast hK
  rw [div_le_iff₀ hδ] at hn
  nlinarith

end Book

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesOpposite
