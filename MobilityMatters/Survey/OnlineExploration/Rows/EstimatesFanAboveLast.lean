module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAbove
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links and rungs `2 ^ j`, `s` and `t` any two nodes, `5/3 < ϑ < 3`

Hub task #7814 (continues `EstimatesFanAboveEnd`, #7807), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is proved for `2 < ϑ < 3`**: `q = 2`, rungs `2 ^ i`, `t` in any column, so also in the last `13`, and `s` anywhere.  **For `3 ≤ ϑ < 941/251` it is open with rungs `2 ^ i`**; it is proved up to `ϑ = 4` if the rungs are at least `3/2 · 2 ^ i`.
**Items (2) and (3) are not treated.**

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.

1. **Links and rungs `2 ^ i`** (`fanAboveLast_two`), `5/3 < ϑ < 3`, `s` and `t` any two nodes: ratio at most `max (7 ϑ / (2 + 3 ϑ)) (4 ϑ / (3 + ϑ))` (`fanAboveLastWorth`), for every length, all changes of the short side and all shorter links.
   This is below `min(ϑ, 2)` on the whole range (`fanAboveLast_worth_lt`), by at least `1/12` for `2 < ϑ ≤ 11/4` (`fanAboveLast_worth_le`).  It is `7/4` at `ϑ = 2`, and it tends to `2` as `ϑ` tends to `3`.
2. **Longer rungs, `2 < ϑ ≤ 4`** (`fanAboveLast_rungs`): if rung `i ≥ 1` is at least `3/2 · 2 ^ i` and rung `0` at most `1`, the ratio is at most `min(ϑ, 2) - 1/10`, for `s` and `t` any two nodes.
3. **Links up to `q ^ j`, `q ≥ 2`** (`fanAboveLast_ratio`): rung `i + 1` at least `2 v q ^ i`, rung `0` at most `1`, `ϑ ≤ M v`, `1 ≤ M ≤ 3`: the ratio is at most `fanAboveLastWorth M`.  There is no upper bound on the rungs `1, …, K`, and no lower bound on the side links.
   `fanAboveLast_plan` is the same for walks, with sizes that at least double from gap to gap.

## Proof

*The walk is fixed* (`fanAboveLast_walk`).  It uses the side links and rung `0` only: from `s` along the sides and over rung `0`, to both nodes of the last column and to `t`.  It passes each side link once or twice (`fanAboveLastPass`) and no other rung.  Nothing depends on the weights, so the plan is online.

*Against a tour* (`FanAboveLastAt`, `fanAboveLast_step`).  Both walks lead from `s` to `t`, so at each node their passages have the same parity, wherever `s` and `t` are.  Hence in each gap the numbers of passages of the two walks differ by an even number on both sides, or by an odd number on both sides, and this changes only at a rung that the tour passes an odd number of times.
Let `β` be the ratio and `l` the size of the gap.  From the last column to column `0`, the price of the walk less `β` times that of the tour, for everything behind the gap, is at most `-k l`, with four values of `k`:
`0` if the parities agree, `2 β - M - (2 - β) M` if not, and `2 M` or `2 β - 2 (2 - β) M` if in addition the tour uses both sides of the gap and joins them behind it.
A link that the tour leaves out costs the walk at most `2 M l`.  Then the columns behind the gap are joined, by a rung that the tour pays or by the next gap, whose reserve has twice the size.
The potential of `EstimatesFanAboveEnd` follows the robot and the parity of the tour; here only the difference of the parities matters, and so no case for the places of `s` and `t` is needed.

*Joined* (`fanAboveLastJoined`) is stated with closed sets of nodes and not with `fanAboveOpen`, because column `0` is a case of the same lemma (`fanAboveLast_joined`).

## By computation (no theorem rests on this)

* **The constant is exact for this walk**: a dynamic program over all pairs `s`, `t`, up to `8` gaps, with rungs `2 ^ i`, gives the worst ratios `1.667`, `1.750`, `1.857`, `1.966`, `1.996` for `ϑ = 5/3`, `2`, `2.6`, `2.9`, `2.99`; the formula gives the same up to `0.001`.  So for `ϑ ≥ 3` and rungs `2 ^ i` a walk that looks at the rungs is needed.
* **Game values for `t` in the last column, `s` at the light end** (columns before the last gaps contracted, rungs `2 ^ i`, shorter links `0.001`, `0.5`, `1` times the longer ones, each weight at an end of its interval, `ϑ = 4`): `1.21`, `1.46`, `1.58`, `1.62` for one to four gaps.  They are not upper bounds.
* **A small class of rules reaches these values** (up to four gaps): the robot goes on along one side and leaves the other side open, or it goes back and visits all open nodes, and then may change the side.  Finishing each column before the next gives at least `2.78` on four gaps, leaving at most one column open about `2.0`.
* No bound per column was found for this class at `ϑ = 4` and ratio `1.95`: a random search over four numbers, for one or two gaps at a time and a last part of up to three gaps, left an excess of at least `0.86` in units of the first gap.
* The walk around the ladder does not help for links `q ^ min(j, n - j)`: ratio above `3` for `q = 2`, `ϑ = 2`.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "sizes" means `FanAboveLastSizes`.

| source | Lean | status |
|---|---|---|
| (none) the bound behind a gap | `FanAboveLastAt` | DEFINED |
| (none) one side link; **one gap and its rung**; column `0`; a larger gap | `fanAboveLast_side`, `fanAboveLast_step`, `fanAboveLast_end`, `FanAboveLastAt.mono` | PROVED (hypotheses: about numbers only, as stated there) |
| (none) both sides used and joined behind a gap; passages of a tour | `fanAboveLastJoined`, `FanAboveLastUse` | DEFINED |
| (none) how two nodes of a column are joined | `fanAboveLast_joined` | PROVED (hypothesis: no closed set of nodes from this column on separates them) |
| (none) every tour has such passages, with its price | `fanAboveLast_use` | PROVED (hypotheses: ladder, `x, y ≤ K`, a tour) |
| (none) the passages of the walk, its price | `fanAboveLastPass`, `fanAboveLastOver`, `fanAboveLastPrice` | DEFINED |
| (none) they are `1` or `2`; parity; exchange of `s` and `t`; sums | `fanAboveLast_pass`, `fanAboveLast_pass_even`, `fanAboveLast_pass_first`, `fanAboveLast_pass_comm`, `fanAboveLast_sum`, `fanAboveLast_price` | PROVED |
| (none) **the walk** | `fanAboveLast_walk_same`, `fanAboveLast_walk_other`, `fanAboveLast_walk` | PROVED (hypotheses: ladder, `x, y ≤ K`) |
| (none) sizes; the conditions on `β` | `FanAboveLastSizes`, `FanAboveLastRatio` | DEFINED |
| (none) **the walk against a tour** | `fanAboveLast_behind`, `fanAboveLast_compare` | PROVED (hypotheses: ladder, positive, sizes, `FanAboveLastRatio`, weights in the intervals, a tour) |
| (none) **the plan** | `fanAboveLast_plan` | PROVED (hypotheses: ladder, positive, sizes, `FanAboveLastRatio`) |
| (none) the ratio as a function of `M` | `fanAboveLastWorth`; `fanAboveLast_worth`, `fanAboveLast_worth_lt`, `fanAboveLast_worth_le` | DEFINED; PROVED (hypotheses: `1 ≤ M ≤ 3`; `5/3 < M < 3`; `2 < M ≤ 11/4`) |
| (none) the rule; its ratio where a plan exists | `fanAboveLastRule`; `fanAboveLast_rule` | DEFINED; PROVED (hypothesis: a plan with ratio `β > 0`) |
| (none) **links up to `q ^ j`** | `fanAboveLast_ratio` | PROVED (hypotheses: `q ≥ 2`, `0 < r 0 ≤ 1`, `r (i + 1) ≥ 2 v q ^ i`, side links in `(0, q ^ j]`, `1 ≤ θ ≤ M v`, `1 ≤ M ≤ 3`, two different nodes) |
| (none) **links and rungs `2 ^ i`, any `s`, `t`** (item (1) for `ϑ < 3`) | `fanAboveLast_two` | PROVED (hypotheses: shorter links in `(0, 2 ^ j]`, rungs exactly `2 ^ i`, `5/3 < θ < 3`, two different nodes) |
| (none) **`2 < ϑ ≤ 4`, longer rungs, any `s`, `t`** | `fanAboveLast_rungs` | PROVED (hypotheses: `0 < r 0 ≤ 1`, `r (i + 1) ≥ 3/2 · 2 ^ (i + 1)`, side links in `(0, 2 ^ j]`, two different nodes) |
| (none) rungs `2 ^ i`, `3 ≤ ϑ < 941/251`, `t` in one of the last columns (rest of item (1)) | none | NOT STATED: no rule proved, and no lower bound |
| (none) links `q ^ min(j, n - j)` for `ϑ > 2` (item (2)); item (2) of #7800 (item (3)) | none | NOT STATED: not treated here |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Rungs `2 ^ i` with `3 ≤ ϑ < 941/251` and `t` in the columns `n - 11, …, n + 1`.**  For `t` before them see `fanAboveEnd_two`.
2. A rung `0` above `1` (in units of the first gap).
3. **Items (2) and (3)** of the task.
4. Growing links with `q < 2`; graphs that are not ladders; randomised algorithms; lower bounds; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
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

/-! ## One gap: the fixed walk against a tour -/

section Numbers

/-- **The bound behind a gap.**  `X` is what the robot pays on the gaps and rungs behind column `j`, less `β` times what the tour pays there; `A`, `B`, `E` are `M`, `β` and `(2 - β) M` times the size of the gap.
`d` is the number of passages of one side of the gap by the robot and by the tour together; `Z` says that the tour uses both sides of the gap and joins them behind it. -/
structure FanAboveLastAt (A B E X : ℝ) (d : ℕ) (Z : Prop) : Prop where
  even : d % 2 = 0 → X ≤ 0
  even_joined : d % 2 = 0 → Z → X ≤ -(2 * A)
  odd : d % 2 = 1 → X ≤ -(2 * B - A - E)
  odd_joined : d % 2 = 1 → Z → X ≤ -(2 * B - 2 * E)

variable {A B E X a a' b b' r R R' : ℝ} {p q α γ n d d' : ℕ} {Z Z' : Prop}

/-- One link, passed `α` times by the robot (once or twice) and `p` times by the tour; `a'` is `β` times its weight. -/
theorem fanAboveLast_side (hα : α = 1 ∨ α = 2) (a0 : 0 ≤ a) (a1 : a ≤ A) (a2 : a ≤ a') (a3 : 2 * a - a' ≤ E) :
    ((p + α) % 2 = 0 → (p ≠ 0 → α * a - p * a' ≤ 0) ∧ α * a - p * a' ≤ 2 * A) ∧ ((p + α) % 2 = 1 → (p ≠ 0 → α * a - p * a' ≤ E) ∧ α * a - p * a' ≤ A) := by
  have mul : ∀ i : ℕ, i ≤ p → (i : ℝ) * a' ≤ p * a' := fun i h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (a0.trans a2)
  have p0 := mul 0 (Nat.zero_le _)
  push_cast at p0
  rcases hα with rfl | rfl
  · refine ⟨fun h => ?_, fun h => ⟨fun h0 => ?_, by push_cast; linarith⟩⟩
    · have := mul 1 (by omega)
      push_cast at this ⊢
      exact ⟨fun _ => by linarith, by linarith⟩
    · have := mul 2 (by omega)
      push_cast at this ⊢
      linarith
  · refine ⟨fun h => ⟨fun h0 => ?_, by push_cast; linarith⟩, fun h => ?_⟩
    · have := mul 2 (by omega)
      push_cast at this ⊢
      linarith
    · have := mul 1 (by omega)
      push_cast at this ⊢
      exact ⟨fun _ => by linarith, by linarith⟩

/-- **One gap and the rung behind it.**  `S` and `T` are the robot less `β` times the tour on the two side links, `r` is `β` times the rung. -/
theorem fanAboveLast_step {S T : ℝ} (E0 : 0 ≤ E) (EA : E ≤ A) (c1 : 2 * A + E ≤ 3 * B) (c2 : A + 3 * E ≤ 2 * B) (h : FanAboveLastAt (2 * A) (2 * B) (2 * E) X d Z) (hr : 2 * B ≤ r) (hd : (d + n + d') % 2 = 0)
    (hS : (d' % 2 = 0 → (p ≠ 0 → S ≤ 0) ∧ S ≤ 2 * A) ∧ (d' % 2 = 1 → (p ≠ 0 → S ≤ E) ∧ S ≤ A)) (hT : (d' % 2 = 0 → (q ≠ 0 → T ≤ 0) ∧ T ≤ 2 * A) ∧ (d' % 2 = 1 → (q ≠ 0 → T ≤ E) ∧ T ≤ A))
    (used : ¬ (p = 0 ∧ q = 0)) (j1 : p = 0 ∨ q = 0 → n ≠ 0 ∨ Z) (j2 : Z' → p ≠ 0 ∧ q ≠ 0 ∧ (n ≠ 0 ∨ Z)) : FanAboveLastAt A B E (S + T - n * r + X) d' Z' := by
  have mul : ∀ i : ℕ, i ≤ n → (i : ℝ) * r ≤ n * r := fun i h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  -- the rung, and what is behind it
  have even : d' % 2 = 0 → X - n * r ≤ 0 ∧ (n ≠ 0 ∨ Z → X - n * r ≤ -(2 * A)) := fun e => by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · have := h.even (by omega)
        refine ⟨by push_cast; linarith, fun z => ?_⟩
        have := h.even_joined (by omega) (z.resolve_left fun h => h rfl)
        push_cast; linarith
      · have := h.odd (by omega)
        exact ⟨by push_cast; linarith, fun _ => by push_cast; linarith⟩
    · have m2 := mul 2 h2
      push_cast at m2
      have : X ≤ 0 := by
        rcases Nat.mod_two_eq_zero_or_one d with hd | hd
        · exact h.even hd
        · linarith [h.odd hd]
      exact ⟨by linarith, fun _ => by linarith⟩
  have odd : d' % 2 = 1 → X - n * r ≤ -(2 * B - A + E) ∧ (n ≠ 0 ∨ Z → X - n * r ≤ -(2 * B)) := fun e => by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · have := h.odd (by omega)
        refine ⟨by push_cast; linarith, fun z => ?_⟩
        have := h.odd_joined (by omega) (z.resolve_left fun h => h rfl)
        push_cast; linarith
      · have := h.even (by omega)
        exact ⟨by push_cast; linarith, fun _ => by push_cast; linarith⟩
    · have m2 := mul 2 h2
      push_cast at m2
      have : X ≤ 0 := by
        rcases Nat.mod_two_eq_zero_or_one d with hd | hd
        · exact h.even hd
        · linarith [h.odd hd]
      exact ⟨by linarith, fun _ => by linarith⟩
  refine ⟨fun e => ?_, fun e z => ?_, fun e => ?_, fun e z => ?_⟩
  · obtain ⟨s1, s2⟩ := hS.1 e
    obtain ⟨t1, t2⟩ := hT.1 e
    obtain ⟨x1, x2⟩ := even e
    by_cases hp : p = 0
    · linarith [t1 fun hq => used ⟨hp, hq⟩, x2 (j1 (Or.inl hp))]
    · by_cases hq : q = 0
      · linarith [s1 hp, x2 (j1 (Or.inr hq))]
      · linarith [s1 hp, t1 hq]
  · obtain ⟨hp, hq, z⟩ := j2 z
    linarith [(hS.1 e).1 hp, (hT.1 e).1 hq, (even e).2 z]
  · obtain ⟨s1, s2⟩ := hS.2 e
    obtain ⟨t1, t2⟩ := hT.2 e
    obtain ⟨x1, x2⟩ := odd e
    by_cases hp : p = 0
    · linarith [t1 fun hq => used ⟨hp, hq⟩, x2 (j1 (Or.inl hp))]
    · by_cases hq : q = 0
      · linarith [s1 hp, x2 (j1 (Or.inr hq))]
      · linarith [s1 hp, t1 hq]
  · obtain ⟨hp, hq, z⟩ := j2 z
    linarith [(hS.2 e).1 hp, (hT.2 e).1 hq, (odd e).2 z]

/-- **Column `0`**: `S` is the robot less `β` times the tour on rung `0`, which the tour passes `n` times. -/
theorem fanAboveLast_end {S : ℝ} (c2 : A + 3 * E ≤ 2 * B) (E0 : 0 ≤ E) (h : FanAboveLastAt A B E X d Z) (hS : (d % 2 = 0 → (n ≠ 0 → S ≤ 0) ∧ S ≤ 2 * A) ∧ (d % 2 = 1 → (n ≠ 0 → S ≤ E) ∧ S ≤ A)) (hn : n ≠ 0 ∨ Z) : S + X ≤ 0 := by
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · rcases hn with hn | z
    · linarith [(hS.1 hd).1 hn, h.even hd]
    · linarith [(hS.1 hd).2, h.even_joined hd z]
  · rcases hn with hn | z
    · linarith [(hS.2 hd).1 hn, h.odd hd]
    · linarith [(hS.2 hd).2, h.odd_joined hd z]

/-- A larger gap gives a stronger bound. -/
theorem FanAboveLastAt.mono {M β l l' : ℝ} (hl : l ≤ l') (M0 : 0 ≤ M) (k1 : 0 ≤ 2 * β - M - (2 - β) * M) (k2 : 0 ≤ 2 * β - 2 * ((2 - β) * M)) (h : FanAboveLastAt (M * l') (β * l') ((2 - β) * M * l') X d Z) : FanAboveLastAt (M * l) (β * l) ((2 - β) * M * l) X d Z := by
  have m0 := mul_le_mul_of_nonneg_left hl M0
  have m1 := mul_le_mul_of_nonneg_left hl k1
  have m2 := mul_le_mul_of_nonneg_left hl k2
  exact ⟨h.even, fun e z => by linarith [h.even_joined e z], fun e => by linarith [h.odd e], fun e z => by linarith [h.odd_joined e z]⟩

end Numbers

/-! ## The passages of a tour -/

section Tour

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {x y : ℕ} {b b' : Bool}

/-- **Both sides of gap `j` are used, and joined behind it**: no set of nodes behind column `j` that is closed under the passages separates the two nodes of column `j + 1`. -/
def fanAboveLastJoined (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (j : ℕ) : Prop :=
  m false j ≠ 0 ∧ m true j ≠ 0 ∧ ∀ U : Bool → ℕ → Prop, (∀ a i, j < i → m a i ≠ 0 → (U a i ↔ U a (i + 1))) → (∀ i, j < i → n i ≠ 0 → (U false i ↔ U true i)) → (U false (j + 1) ↔ U true (j + 1))

/-- **Passages of a tour from `(b, x)` to `(b', y)`**, any two nodes: `m a j` is the number of passages of the side link `a` of gap `j`, `n i` that of rung `i`. -/
structure FanAboveLastUse (K x y : ℕ) (b b' : Bool) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : Prop where
  last : ∀ a, m a K = 0
  first_even : ∀ a, (n 0 + m a 0 + (if (a, 0) = (b, x) then 1 else 0) + if (a, 0) = (b', y) then 1 else 0) % 2 = 0
  even : ∀ a, ∀ j < K, (n (j + 1) + m a j + m a (j + 1) + (if (a, j + 1) = (b, x) then 1 else 0) + if (a, j + 1) = (b', y) then 1 else 0) % 2 = 0
  used : ∀ j < K, ¬ (m false j = 0 ∧ m true j = 0)
  joined : ∀ j < K, m false j = 0 ∨ m true j = 0 → n (j + 1) ≠ 0 ∨ fanAboveLastJoined m n (j + 1)
  behind : ∀ j, fanAboveLastJoined m n j → n (j + 1) ≠ 0 ∨ fanAboveLastJoined m n (j + 1)
  first : n 0 ≠ 0 ∨ fanAboveLastJoined m n 0

/-- If the two nodes of column `i` are joined by the columns from `i` on, then by rung `i`, or by gap `i` and the columns behind it. -/
theorem fanAboveLast_joined {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {i : ℕ} (h : ∀ U : Bool → ℕ → Prop, (∀ a k, i ≤ k → m a k ≠ 0 → (U a k ↔ U a (k + 1))) → (∀ k, i ≤ k → n k ≠ 0 → (U false k ↔ U true k)) → (U false i ↔ U true i)) :
    n i ≠ 0 ∨ fanAboveLastJoined m n i := by
  by_cases hn : n i = 0
  · refine Or.inr ⟨fun h0 => ?_, fun h0 => ?_, fun U h1 h2 => ?_⟩
    · have := h (fun a k => a = false ∧ k = i) (fun a k hk hm => ?_) fun k hk hm => ?_
      · simp at this
      · by_cases e : a = false ∧ k = i
        · obtain ⟨rfl, rfl⟩ := e
          exact absurd h0 hm
        · constructor
          · exact fun h => absurd h e
          · rintro ⟨-, h⟩; omega
      · have : k ≠ i := fun e => hm (e ▸ hn)
        simp [this]
    · have := h (fun a k => a = true ∧ k = i) (fun a k hk hm => ?_) fun k hk hm => ?_
      · simp at this
      · by_cases e : a = true ∧ k = i
        · obtain ⟨rfl, rfl⟩ := e
          exact absurd h0 hm
        · constructor
          · exact fun h => absurd h e
          · rintro ⟨-, h⟩; omega
      · have : k ≠ i := fun e => hm (e ▸ hn)
        simp [this]
    · have := h (fun a k => if k = i then U a (i + 1) else U a k) (fun a k hk hm => ?_) fun k hk hm => ?_
      · simpa using this
      · have e2 : k + 1 ≠ i := by omega
        by_cases e : k = i
        · subst e; simp
        · simpa [e, e2] using h1 a k (by omega) hm
      · have e : k ≠ i := fun e => hm (e ▸ hn)
        simpa [e] using h2 k (by omega) hm
  · exact Or.inl hn

/-- Every tour has such passages, with their price. -/
theorem fanAboveLast_use (H : RungsLadder G B K c) (hx : x ≤ K) (hy : y ≤ K) {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) :
    ∃ m n, FanAboveLastUse K x y b b' m n ∧ ∀ w, walkWeight w Q = n 0 * rungsRung c w 0 + ∑ j ∈ Finset.range K, (m false j * rungsSide c w false j + m true j * rungsSide c w true j + n (j + 1) * rungsRung c w (j + 1)) := by
  obtain ⟨m, n, h1, h2, h3, h5, -, -⟩ := fanBell_count H hx hy hQ
  -- a set of nodes with no link out of it is empty or everything
  have all : ∀ U : Bool → ℕ → Prop, FanStatesClosed m n U → ∀ a a' i i', i ≤ K → i' ≤ K → (U a i ↔ U a' i') := fun U hU a a' i i' hi hi' => by
    by_cases hs : U b x
    · have := h5 U hU hs
      exact iff_of_true (this a i hi) (this a' i' hi')
    · have := h5 (fun a i => ¬ U a i) ⟨fun a j hj => not_congr (hU.1 a j hj), fun i hi => not_congr (hU.2 i hi)⟩ hs
      exact iff_of_false (this a i hi) (this a' i' hi')
  refine ⟨m, n, ⟨fun a => ?_, fun a => ?_, fun a j hj => ?_, fun j hj hc => ?_, fun j hj hc => ?_, fun j hj => ?_, ?_⟩, fun w => ?_⟩
  · by_contra hc
    exact absurd (h1.1 a K hc) (lt_irrefl _)
  · have := h3 (a, 0)
    rw [Nat.even_iff] at this
    simpa [fanStatesDeg] using this
  · have := h3 (a, j + 1)
    rw [Nat.even_iff] at this
    simpa [fanStatesDeg] using this
  · have := all (fun _ i => i ≤ j) ⟨fun a i hi => ?_, fun i _ => Iff.rfl⟩ false false 0 K (Nat.zero_le _) le_rfl
    · simp only [Nat.zero_le, true_iff] at this; omega
    · have : i ≠ j := fun e => hi (by subst e; cases a; exacts [hc.1, hc.2])
      show i ≤ j ↔ i + 1 ≤ j
      omega
  · -- an unused side link: what is behind the gap is joined there
    obtain ⟨e, he⟩ : ∃ e, m e j = 0 := by rcases hc with h | h; exacts [⟨_, h⟩, ⟨_, h⟩]
    refine fanAboveLast_joined fun U u1 u2 => ?_
    have := all (fun a i => if j < i then U a i else U (!e) (j + 1)) ⟨fun a i hi => ?_, fun i hi => ?_⟩ false true (j + 1) (j + 1) hj hj
    · simpa using this
    · by_cases h1 : j < i
      · simpa [h1, show j < i + 1 by omega] using u1 a i h1 hi
      · by_cases h2 : i = j
        · subst h2
          have : a = !e := by
            rcases Bool.eq_or_eq_not a e with h | h
            · exact absurd (h ▸ he) hi
            · exact h
          subst this
          simp
        · simp [h1, show ¬ j < i + 1 by omega]
    · by_cases h1 : j < i
      · simpa [h1] using u2 i h1 hi
      · simp [h1]
  · exact fanAboveLast_joined hj.2.2
  · exact fanAboveLast_joined fun U u1 u2 => all U ⟨fun a i hi => u1 a i (Nat.zero_le _) hi, fun i hi => u2 i (Nat.zero_le _) hi⟩ false true 0 0 (Nat.zero_le _) (Nat.zero_le _)
  · rw [← h2 w, fanStatesCost, Finset.sum_range_succ' (fun i => (n i : ℝ) * rungsRung c w i)]
    simp only [Finset.sum_add_distrib]
    ring

end Tour

/-! ## The fixed walk -/

section Walk

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {x y : ℕ} {b b' : Bool}

/-- **How often the walk passes the side link `a` of gap `j`**: once if it lies between `s = (b, x)` and `t = (b', y)` on the way that goes along the sides and over rung `0`, otherwise twice. -/
def fanAboveLastPass (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (a : Bool) (j : ℕ) : ℕ := if (a = b ∧ j < x) ↔ (a = b' ∧ j < y) then 2 else 1

/-- How often it passes rung `0`. -/
def fanAboveLastOver (b b' : Bool) : ℕ := if b = b' then 2 else 1

/-- The walk passes each side link once or twice. -/
theorem fanAboveLast_pass (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (a : Bool) (j : ℕ) : fanAboveLastPass b x b' y a j = 1 ∨ fanAboveLastPass b x b' y a j = 2 := by
  unfold fanAboveLastPass; split_ifs <;> simp

/-- The walk passes the links of a node an even number of times, but for `s` and `t`. -/
theorem fanAboveLast_pass_even (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (a : Bool) (j : ℕ) :
    (fanAboveLastPass b x b' y a j + fanAboveLastPass b x b' y a (j + 1) + (if (a, j + 1) = (b, x) then 1 else 0) + if (a, j + 1) = (b', y) then 1 else 0) % 2 = 0 := by
  unfold fanAboveLastPass
  simp only [Prod.mk.injEq]
  cases a <;> cases b <;> cases b' <;> simp <;> split_ifs <;> omega

/-- The same at column `0`, with rung `0`. -/
theorem fanAboveLast_pass_first (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (a : Bool) :
    (fanAboveLastOver b b' + fanAboveLastPass b x b' y a 0 + (if (a, 0) = (b, x) then 1 else 0) + if (a, 0) = (b', y) then 1 else 0) % 2 = 0 := by
  unfold fanAboveLastPass fanAboveLastOver
  simp only [Prod.mk.injEq]
  cases a <;> cases b <;> cases b' <;> simp <;> split_ifs <;> omega

/-- The passages do not change if `s` and `t` are exchanged. -/
theorem fanAboveLast_pass_comm (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (a : Bool) (j : ℕ) : fanAboveLastPass b x b' y a j = fanAboveLastPass b' y b x a j := by
  unfold fanAboveLastPass; simp only [iff_comm]

/-- Passages once in the gaps `u, …, v - 1` and twice in the others. -/
theorem fanAboveLast_sum {u v : ℕ} (huv : u ≤ v) (hv : v ≤ K) {g : ℕ → ℕ} (f : ℕ → ℝ) (h : ∀ j, g j = if u ≤ j ∧ j < v then 1 else 2) :
    ∑ j ∈ Finset.range K, (g j : ℝ) * f j = 2 * ∑ j ∈ Finset.Ico 0 u, f j + ∑ j ∈ Finset.Ico u v, f j + 2 * ∑ j ∈ Finset.Ico v K, f j := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le u) (huv.trans hv), ← Finset.sum_Ico_consecutive _ huv hv, Finset.mul_sum, Finset.mul_sum, ← add_assoc]
  refine congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun j hj => ?_) (Finset.sum_congr rfl fun j hj => ?_)) (Finset.sum_congr rfl fun j hj => ?_)
  all_goals
    have := Finset.mem_Ico.1 hj
    rw [h j]
  · rw [ite_eq_right (by omega)]; norm_num
  · rw [ite_eq_left (by omega)]; norm_num
  · rw [ite_eq_right (by omega)]; norm_num

/-- The price of the walk. -/
def fanAboveLastPrice (K : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) : ℝ :=
  fanAboveLastOver b b' * rungsRung c w 0 + ∑ j ∈ Finset.range K, (fanAboveLastPass b x b' y false j * rungsSide c w false j + fanAboveLastPass b x b' y true j * rungsSide c w true j)

/-- The price by the side of `s`. -/
theorem fanAboveLast_price (w : Sym2 V → ℝ) : fanAboveLastPrice K c w b x b' y = fanAboveLastOver b b' * rungsRung c w 0 + (∑ j ∈ Finset.range K, (fanAboveLastPass b x b' y b j : ℝ) * rungsSide c w b j + ∑ j ∈ Finset.range K, (fanAboveLastPass b x b' y (!b) j : ℝ) * rungsSide c w (!b) j) := by
  unfold fanAboveLastPrice
  rw [Finset.sum_add_distrib]
  cases b
  · rfl
  · rw [add_comm (∑ j ∈ Finset.range K, _)]; rfl

/-- **The walk**, for `s` and `t` on one side, `x ≤ y`: to column `0`, over the rung, the other side out and back, over the rung, out to the last column, and back to `t`. -/
theorem fanAboveLast_walk_same (H : RungsLadder G B K c) (hxy : x ≤ y) (hy : y ≤ K) (b : Bool) : ∃ L, ModesTour G B (c b x) (c b y) L ∧ ∀ w, walkWeight w L = fanAboveLastPrice K c w b x b y := by
  obtain ⟨l1, a1, a2, -⟩ := fanAbove_up H b (Nat.zero_le x) (hxy.trans hy)
  obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H (!b) (Nat.zero_le K) le_rfl
  obtain ⟨l3, c1, c2, c3⟩ := fanAbove_up H b (Nat.zero_le K) le_rfl
  obtain ⟨l4, d1, d2, -⟩ := fanAbove_up H b hy le_rfl
  have r1 := rungs_pair (H.rung b (Nat.zero_le K))
  obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue (ladders_reverse a1) r1
  obtain ⟨M2, n1, n2, n3⟩ := longRungs_glue m1 b1
  obtain ⟨M3, o1, o2, o3⟩ := longRungs_glue n1 (ladders_reverse b1)
  obtain ⟨M4, p1, p2, p3⟩ := longRungs_glue o1 (ladders_reverse r1)
  obtain ⟨M5, q1, q2, q3⟩ := longRungs_glue p1 c1
  obtain ⟨M6, s1, s2, s3⟩ := longRungs_glue q1 (ladders_reverse d1)
  refine ⟨M6, s1.tour fun v hv => ?_, fun w => ?_⟩
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rcases Bool.eq_or_eq_not a b with rfl | rfl
    · exact (s3 _).2 (Or.inl ((q3 _).2 (Or.inr (c3 j (Nat.zero_le _) hj))))
    · exact (s3 _).2 (Or.inl ((q3 _).2 (Or.inl ((p3 _).2 (Or.inl ((o3 _).2 (Or.inl ((n3 _).2 (Or.inr (b3 j (Nat.zero_le _) hj))))))))))
  · have e1 := fanAboveLast_sum (K := K) hxy hy (g := fanAboveLastPass b x b y b) (rungsSide c w b) fun j => by
      unfold fanAboveLastPass
      simp only [true_and]
      split_ifs <;> omega
    have e2 := fanAboveLast_sum (K := K) le_rfl (Nat.zero_le K) (g := fanAboveLastPass b x b y (!b)) (rungsSide c w (!b)) fun j => by
      unfold fanAboveLastPass
      simp
    have e3 : ∑ j ∈ Finset.Ico 0 K, rungsSide c w b j = ∑ j ∈ Finset.Ico 0 x, rungsSide c w b j + ∑ j ∈ Finset.Ico x y, rungsSide c w b j + ∑ j ∈ Finset.Ico y K, rungsSide c w b j := by
      rw [Finset.sum_Ico_consecutive _ (Nat.zero_le x) hxy, Finset.sum_Ico_consecutive _ (Nat.zero_le y) hy]
    rw [s2, q2, p2, o2, n2, m2, looks_reverse, looks_reverse, looks_reverse, looks_reverse, a2, b2, c2, d2, rungs_pair_weight, rungs_rung w b 0, fanAboveLast_price, e1, e2, e3]
    simp only [Finset.Ico_self, Finset.sum_empty, fanAboveLastOver, ite_true]
    push_cast
    ring

/-- **The walk**, for `s` and `t` on different sides: out to the last column, back to column `0`, over the rung, out to the last column, and back to `t`. -/
theorem fanAboveLast_walk_other (H : RungsLadder G B K c) (hx : x ≤ K) (hy : y ≤ K) (b : Bool) : ∃ L, ModesTour G B (c b x) (c (!b) y) L ∧ ∀ w, walkWeight w L = fanAboveLastPrice K c w b x (!b) y := by
  obtain ⟨l1, a1, a2, -⟩ := fanAbove_up H b hx le_rfl
  obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H b (Nat.zero_le K) le_rfl
  obtain ⟨l3, c1, c2, c3⟩ := fanAbove_up H (!b) (Nat.zero_le K) le_rfl
  obtain ⟨l4, d1, d2, -⟩ := fanAbove_up H (!b) hy le_rfl
  obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue a1 (ladders_reverse b1)
  obtain ⟨M2, n1, n2, n3⟩ := longRungs_glue m1 (rungs_pair (H.rung b (Nat.zero_le K)))
  obtain ⟨M3, o1, o2, o3⟩ := longRungs_glue n1 c1
  obtain ⟨M4, p1, p2, p3⟩ := longRungs_glue o1 (ladders_reverse d1)
  refine ⟨M4, p1.tour fun v hv => ?_, fun w => ?_⟩
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rcases Bool.eq_or_eq_not a b with rfl | rfl
    · exact (p3 _).2 (Or.inl ((o3 _).2 (Or.inl ((n3 _).2 (Or.inl ((m3 _).2 (Or.inr (List.mem_reverse.2 (b3 j (Nat.zero_le _) hj)))))))))
    · exact (p3 _).2 (Or.inl ((o3 _).2 (Or.inr (c3 j (Nat.zero_le _) hj))))
  · have e1 := fanAboveLast_sum (K := K) (Nat.zero_le x) hx (g := fanAboveLastPass b x (!b) y b) (rungsSide c w b) fun j => by
      unfold fanAboveLastPass
      by_cases h : j < x <;> simp [h]
    have e2 := fanAboveLast_sum (K := K) (Nat.zero_le y) hy (g := fanAboveLastPass b x (!b) y (!b)) (rungsSide c w (!b)) fun j => by
      unfold fanAboveLastPass
      by_cases h : j < y <;> simp [h]
    have e3 := Finset.sum_Ico_consecutive (rungsSide c w b) (Nat.zero_le x) hx
    have e4 := Finset.sum_Ico_consecutive (rungsSide c w (!b)) (Nat.zero_le y) hy
    rw [p2, o2, n2, m2, looks_reverse, looks_reverse, a2, b2, c2, d2, rungs_pair_weight, rungs_rung w b 0, fanAboveLast_price, e1, e2, ← e3, ← e4]
    have : fanAboveLastOver b (!b) = 1 := by unfold fanAboveLastOver; simp
    rw [this]
    simp only [Finset.Ico_self, Finset.sum_empty]
    push_cast
    ring

/-- **The walk** between any two nodes. -/
theorem fanAboveLast_walk (H : RungsLadder G B K c) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) : ∃ L, ModesTour G B (c b x) (c b' y) L ∧ ∀ w, walkWeight w L = fanAboveLastPrice K c w b x b' y := by
  rcases Bool.eq_or_eq_not b' b with rfl | rfl
  · rcases Nat.le_total x y with h | h
    · exact fanAboveLast_walk_same H h hy b'
    · obtain ⟨L, h1, h2⟩ := fanAboveLast_walk_same H h hx b'
      refine ⟨L.reverse, (ladders_reverse (looks_way h1)).tour fun v hv => List.mem_reverse.2 ((h1.mem v).2 hv), fun w => ?_⟩
      rw [looks_reverse, h2]
      simp only [fanAboveLastPrice, fanAboveLast_pass_comm b' y b' x]
  · exact fanAboveLast_walk_other H hx hy b

end Walk

/-! ## The plan -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ M β : ℝ} {l : ℕ → ℝ} {x y : ℕ} {b b' : Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- **The sizes**: `l j` at least doubles from gap to gap; both side links of gap `j` weigh at most `M l j`, also at their upper ends; rung `j + 1` is at least `2 l j`; rung `0` weighs at most `M l 0`. -/
structure FanAboveLastSizes (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) (θ M : ℝ) (l : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < l j
  grow : ∀ j, 2 * l j ≤ l (j + 1)
  side : ∀ a, ∀ j < K, θ * rungsSide c lo a j ≤ M * l j
  rung : ∀ j < K, 2 * l j ≤ rungsRung c lo (j + 1)
  first : θ * rungsRung c lo 0 ≤ M * l 0

/-- What `β` has to satisfy. -/
structure FanAboveLastRatio (M β : ℝ) : Prop where
  low : 1 ≤ M
  one : 1 ≤ β
  two : β ≤ 2
  near : 7 * M ≤ β * (2 + 3 * M)
  far : 4 * M ≤ β * (3 + M)

omit [DecidableEq V] in
/-- **The walk against a tour**, for all gaps behind column `j`. -/
theorem fanAboveLast_behind (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveLastSizes c lo K θ M l) (hw : ChordsOk G B lo θ w) (r : FanAboveLastRatio M β) (u : FanAboveLastUse K x y b b' m n) (hx : x ≤ K) (hy : y ≤ K) : ∀ k j, j + k = K →
    (m false j + fanAboveLastPass b x b' y false j) % 2 = (m true j + fanAboveLastPass b x b' y true j) % 2 ∧
    FanAboveLastAt (M * l j) (β * l j) ((2 - β) * M * l j)
      (∑ i ∈ Finset.Ico j K, (fanAboveLastPass b x b' y false i * rungsSide c w false i + fanAboveLastPass b x b' y true i * rungsSide c w true i - β * (m false i * rungsSide c w false i + m true i * rungsSide c w true i + n (i + 1) * rungsRung c w (i + 1))))
      (m false j + fanAboveLastPass b x b' y false j) (fanAboveLastJoined m n j)
  | 0, j, hj => by
    obtain rfl : j = K := by omega
    have p : ∀ a, fanAboveLastPass b x b' y a j = 2 := fun a => by
      unfold fanAboveLastPass
      rw [ite_eq_left]
      constructor <;> (rintro ⟨-, h⟩; omega)
    rw [p, p, u.last, u.last, Finset.Ico_self, Finset.sum_empty]
    exact ⟨rfl, fun _ => le_rfl, fun _ z => absurd (u.last false) z.1, fun h => by omega, fun h => by omega⟩
  | k + 1, j, hj => by
    have jK : j < K := by omega
    obtain ⟨i1, i2⟩ := fanAboveLast_behind H hlo g hw r u hx hy k (j + 1) (by omega)
    have l0 := g.pos j
    have M0 : 0 ≤ M := by linarith [r.low]
    have η0 : 0 ≤ (2 - β) * M := mul_nonneg (by linarith [r.two]) M0
    have near := r.near
    have far := r.far
    have ok := H.ok hlo hw
    have side : ∀ a, 0 ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ M * l j ∧ rungsSide c w a j ≤ β * rungsSide c w a j ∧ 2 * rungsSide c w a j - β * rungsSide c w a j ≤ (2 - β) * M * l j := fun a => by
      obtain ⟨a1, a2, a3⟩ := ok.1 a j jK
      have a4 := a3.trans (g.side a j jK)
      have a5 : 0 ≤ rungsSide c w a j := by linarith
      refine ⟨a5, a4, le_mul_of_one_le_left a5 r.one, ?_⟩
      have := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 2 - β by linarith [r.two])
      linarith
    have i3 := FanAboveLastAt.mono (g.grow j) M0 (by linarith) (by nlinarith [r.one, r.low]) i2
    have scale : ∀ z : ℝ, z * (2 * l j) = 2 * (z * l j) := fun z => by ring
    rw [scale, scale, scale] at i3
    have e1 := u.even false j jK
    have e2 := u.even true j jK
    have f1 := fanAboveLast_pass_even b x b' y false j
    have f2 := fanAboveLast_pass_even b x b' y true j
    have par : (m false j + fanAboveLastPass b x b' y false j) % 2 = (m true j + fanAboveLastPass b x b' y true j) % 2 := by omega
    refine ⟨par, ?_⟩
    obtain ⟨s1, s2, s3, s4⟩ := side false
    obtain ⟨t1, t2, t3, t4⟩ := side true
    have hS := fanAboveLast_side (p := m false j) (fanAboveLast_pass b x b' y false j) s1 s2 s3 s4
    have hT := fanAboveLast_side (p := m true j) (fanAboveLast_pass b x b' y true j) t1 t2 t3 t4
    rw [← par] at hT
    have hR : 2 * (β * l j) ≤ β * rungsRung c w (j + 1) := by
      have := mul_le_mul_of_nonneg_left ((g.rung j jK).trans (ok.2 (j + 1) jK).2.1) (show 0 ≤ β by linarith [r.one])
      linarith
    have c1 := mul_le_mul_of_nonneg_right far l0.le
    have c2 := mul_le_mul_of_nonneg_right near l0.le
    have c3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 2 - β ≤ 1 by linarith [r.one]) M0) l0.le
    have key := fanAboveLast_step (mul_nonneg η0 l0.le) (by linarith) (by linarith) (by linarith) i3 hR (n := n (j + 1)) (d' := m false j + fanAboveLastPass b x b' y false j) (by omega) hS hT (u.used j jK) (u.joined j jK) (Z' := fanAboveLastJoined m n j) fun z => ⟨z.1, z.2.1, u.behind j z⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot jK]
    convert key using 1
    ring

/-- **The price of the walk** is at most `β` times that of every tour, for all weights in the intervals. -/
theorem fanAboveLast_compare (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveLastSizes c lo K θ M l) (hw : ChordsOk G B lo θ w) (r : FanAboveLastRatio M β) (hx : x ≤ K) (hy : y ≤ K)
    {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) : fanAboveLastPrice K c w b x b' y ≤ β * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  obtain ⟨-, i2⟩ := fanAboveLast_behind H hlo g hw r u hx hy K 0 (Nat.zero_add K)
  have l0 := g.pos 0
  have M0 : 0 ≤ M := by linarith [r.low]
  obtain ⟨a1, a2, a3⟩ := (H.ok hlo hw).2 0 (Nat.zero_le K)
  have a4 := a3.trans g.first
  have a5 : 0 ≤ rungsRung c w 0 := by linarith
  have a6 := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 2 - β by linarith [r.two])
  have e1 := u.first_even false
  have f1 := fanAboveLast_pass_first b x b' y false
  have hS := fanAboveLast_side (p := n 0) (α := fanAboveLastOver b b') (by unfold fanAboveLastOver; split_ifs <;> simp) a5 a4 (le_mul_of_one_le_left a5 r.one) (show 2 * rungsRung c w 0 - β * rungsRung c w 0 ≤ (2 - β) * M * l 0 by linarith)
  rw [show (n 0 + fanAboveLastOver b b') % 2 = (m false 0 + fanAboveLastPass b x b' y false 0) % 2 by omega] at hS
  have c2 := mul_le_mul_of_nonneg_right r.near l0.le
  have c3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 2 - β ≤ 1 by linarith [r.one]) M0) l0.le
  have key := fanAboveLast_end (by linarith) (mul_nonneg (mul_nonneg (by linarith [r.two]) M0) l0.le) i2 hS u.first
  rw [← Finset.range_eq_Ico, Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  rw [hu, fanAboveLastPrice]
  linarith

/-- **The plan**: the fixed walk, for `s` and `t` any two nodes. -/
theorem fanAboveLast_plan (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveLastSizes c lo K θ M l) (r : FanAboveLastRatio M β) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) β W := by
  obtain ⟨L, h1, h2⟩ := fanAboveLast_walk H hx hy b b'
  exact ⟨fun _ => L, fun _ _ => Or.inl rfl, fun _ => h1, fun w hw Q hQ => by rw [h2]; exact fanAboveLast_compare H hlo g hw r hx hy hQ⟩

end Plan

/-! ## The ratio, one rule, and the instances -/

section Rule

/-- **The ratio of the walk**, if the links weigh at most `M` times the size of their gap. -/
noncomputable def fanAboveLastWorth (M : ℝ) : ℝ := max (7 * M / (2 + 3 * M)) (4 * M / (3 + M))

/-- This ratio satisfies the conditions for `1 ≤ M ≤ 3`. -/
theorem fanAboveLast_worth {M : ℝ} (h1 : 1 ≤ M) (h3 : M ≤ 3) : FanAboveLastRatio M (fanAboveLastWorth M) := by
  have p1 : 0 < 2 + 3 * M := by linarith
  have p2 : 0 < 3 + M := by linarith
  have m1 : 7 * M / (2 + 3 * M) ≤ fanAboveLastWorth M := le_max_left _ _
  have m2 : 4 * M / (3 + M) ≤ fanAboveLastWorth M := le_max_right _ _
  refine ⟨h1, le_trans ?_ m2, max_le ?_ ?_, (div_le_iff₀ p1).1 m1, (div_le_iff₀ p2).1 m2⟩
  · rw [le_div_iff₀ p2]; linarith
  · rw [div_le_iff₀ p1]; linarith
  · rw [div_le_iff₀ p2]; linarith

/-- It is below `min(M, 2)` for `5/3 < M < 3`. -/
theorem fanAboveLast_worth_lt {M : ℝ} (h1 : 5 / 3 < M) (h3 : M < 3) : fanAboveLastWorth M < min M 2 := by
  have p1 : 0 < 2 + 3 * M := by linarith
  have p2 : 0 < 3 + M := by linarith
  refine lt_min (max_lt ?_ ?_) (max_lt ?_ ?_)
  · rw [div_lt_iff₀ p1]; nlinarith
  · rw [div_lt_iff₀ p2]; nlinarith
  · rw [div_lt_iff₀ p1]; linarith
  · rw [div_lt_iff₀ p2]; linarith

open Classical in
/-- **The rule** for the ratio `β`: follow a plan with this ratio if there is one, otherwise `oppositeRule`. -/
noncomputable def fanAboveLastRule (β : ℝ) : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K β W then modesFollow K (Classical.choose h) v else oppositeRule.next K v

/-- With such a plan the rule explores the graph and has ratio at most `β`. -/
theorem fanAboveLast_rule {I : Instance} {β : ℝ} (h0 : 0 < β) (h : ∃ W, ModesGlobal I.known β W) : Solves (fanAboveLastRule β) I ∧ ratio (fanAboveLastRule β) I ≤ β := by
  have hW := Classical.choose_spec h
  obtain ⟨h1, h2⟩ := modes_follow (A := fanAboveLastRule β) hW.online (hW.tour I.w) fun v => by
    simp only [fanAboveLastRule]; exact dite_eq_left h
  exact ⟨h1, lowTheta_ratio_of_tours h0 fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **Links up to `q ^ j`, `q ≥ 2`, `s` and `t` any two nodes**: ratio at most `max (7 M / (2 + 3 M)) (4 M / (3 + M))` if `ϑ ≤ M v`, rung `i + 1` is at least `2 v q ^ i`, and rung `0` at most `1`, with `1 ≤ M ≤ 3`.
The side links may have any lower ends in `(0, q ^ j]`.  For `q = 2` the rungs are at least `v 2 ^ i`. -/
theorem fanAboveLast_ratio {N : ℕ} {q v θ M : ℝ} {r α β : ℕ → ℝ} (hq : 2 ≤ q) (hv : 0 < v) (hr0 : 0 < r 0 ∧ r 0 ≤ 1) (hr : ∀ i, 2 * v * q ^ i ≤ r (i + 1)) (hα : ∀ j, 0 < α j ∧ α j ≤ q ^ j) (hβ : ∀ j, 0 < β j ∧ β j ≤ q ^ j)
    (h1 : 1 ≤ θ) (hM : 1 ≤ M) (hM3 : M ≤ 3) (h2 : θ ≤ M * v) {x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) {b b' : Bool} (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ N c ∧ I.vartheta = θ ∧ (∀ i ≤ N, rungsRung c I.lo i = r i) ∧ (∀ j < N, rungsSide c I.lo true j = β j) ∧ (∀ j < N, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (fanAboveLastWorth M)) J ∧ ratio (fanAboveLastRule (fanAboveLastWorth M)) J ≤ fanAboveLastWorth M := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have rp : ∀ i, 0 < r i := fun i => by
    cases i with
    | zero => exact hr0.1
    | succ i => exact lt_of_lt_of_le (by have := p i; positivity) (hr i)
  obtain ⟨I, c, H, hv', e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := N) rp (fun j => (hα j).1) (fun j => (hβ j).1) h1 hx hy hne
  refine ⟨I, c, H, hv', e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have up : ∀ (z : ℝ) (j : ℕ), 0 < z → z ≤ q ^ j → θ * z ≤ M * (v * q ^ j) := fun z j z0 hz => by
    have a1 := mul_le_mul h2 hz z0.le (by nlinarith)
    linarith
  have g : FanAboveLastSizes c I'.lo N I'.vartheta M fun j => v * q ^ j := by
    refine ⟨fun j => mul_pos hv (p j), fun j => ?_, fun a j hj => ?_, fun j hj => ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hq (mul_pos hv (p j)).le
      rw [pow_succ]; linarith
    · rw [hv']
      cases a
      · rw [e3 j hj]; exact up _ j (hα j).1 (hα j).2
      · rw [e2 j hj]; exact up _ j (hβ j).1 (hβ j).2
    · rw [e1 (j + 1) hj]; linarith [hr j]
    · rw [hv', e1 0 (Nat.zero_le _), pow_zero, mul_one]
      have := up (r 0) 0 hr0.1 (by simpa using hr0.2)
      simpa using this
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  have R := fanAboveLast_worth hM hM3
  obtain ⟨W, hW⟩ := fanAboveLast_plan H pos g R hx hy b b'
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by linarith [R.one]) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **Item (1) for `5/3 < ϑ < 3`**: links and rungs `2 ^ i`, any changes, `s` and `t` any two nodes, also both in the last columns, any length.  One bound below `min(ϑ, 2)` that depends on `ϑ` only. -/
theorem fanAboveLast_two {n : ℕ} {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 5 / 3 < θ) (h2 : θ < 3) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) (hne : (b, x) ≠ (b', y)) :
    fanAboveLastWorth θ < min θ 2 ∧ ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (fanAboveLastWorth θ)) J ∧ ratio (fanAboveLastRule (fanAboveLastWorth θ)) J ≤ fanAboveLastWorth θ := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  exact ⟨fanAboveLast_worth_lt h1 h2, fanAboveLast_ratio (q := 2) (v := 1) (r := fun i => 2 ^ i) (α := fun j => if f j then 2 ^ j else σ j) (β := fun j => if f j then σ j else 2 ^ j) le_rfl one_pos (by norm_num) (fun i => by rw [pow_succ]; linarith) (fun j => by
    split_ifs
    exacts [⟨p j, le_rfl⟩, hσ j]) (fun j => by
    split_ifs
    exacts [hσ j, ⟨p j, le_rfl⟩]) (by linarith) (by linarith) h2.le (by linarith) hx hy hne⟩

/-- The gain is at least `1/12` for `2 < ϑ ≤ 11/4`. -/
theorem fanAboveLast_worth_le {M : ℝ} (h1 : 2 < M) (h2 : M ≤ 11 / 4) : fanAboveLastWorth M ≤ min M 2 - 1 / 12 := by
  rw [min_eq_right h1.le]
  refine max_le ?_ ?_
  · rw [div_le_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- **All `2 < ϑ ≤ 4` with rungs at least `3/2 · 2 ^ i`** (rung `0` at most `1`), `s` and `t` any two nodes: ratio at most `min(ϑ, 2) - 1/10`. -/
theorem fanAboveLast_rungs {N : ℕ} {θ : ℝ} {r α β : ℕ → ℝ} (hr0 : 0 < r 0 ∧ r 0 ≤ 1) (hr : ∀ i, 3 / 2 * 2 ^ (i + 1) ≤ r (i + 1)) (hα : ∀ j, 0 < α j ∧ α j ≤ 2 ^ j) (hβ : ∀ j, 0 < β j ∧ β j ≤ 2 ^ j)
    (h1 : 2 < θ) (h2 : θ ≤ 4) {x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) {b b' : Bool} (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ N c ∧ I.vartheta = θ ∧ (∀ i ≤ N, rungsRung c I.lo i = r i) ∧ (∀ j < N, rungsSide c I.lo true j = β j) ∧ (∀ j < N, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (fanAboveLastWorth (8 / 3))) J ∧ ratio (fanAboveLastRule (fanAboveLastWorth (8 / 3))) J ≤ min θ 2 - 1 / 10 := by
  obtain ⟨I, c, H, a1, a2, a3, a4, a5, a6, a7⟩ := fanAboveLast_ratio (q := 2) (v := 3 / 2) (M := 8 / 3) (θ := θ) le_rfl (by norm_num) hr0 (fun i => by have := hr i; rw [pow_succ] at this; linarith) hα hβ (by linarith) (by norm_num) (by norm_num) (by linarith) hx hy hne
  refine ⟨I, c, H, a1, a2, a3, a4, a5, a6, fun J hJ => ⟨(a7 J hJ).1, (a7 J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]
  refine max_le ?_ ?_ <;> norm_num

end Rule

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
