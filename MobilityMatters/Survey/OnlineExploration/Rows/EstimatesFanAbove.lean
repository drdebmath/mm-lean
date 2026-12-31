module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanBell
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with growing links for `2 < ϑ ≤ 4`

Hub task #7800 (continues `EstimatesFanBell`, #7798), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is proved only in part**: for growing links `q ^ j`, every `q ≥ 2`, `1 ≤ ϑ ≤ 4`, if both `s` and `t` lie some columns before the heavy end (for `q = 2`: `11` columns before column `n`).  With `s` or `t` closer to the heavy end, and for links `q ^ min(j, n - j)`, it is open.
**Item (2) is not treated.**

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.

1. **Growing links** (`fanAbove_plan`): the two side links of gap `j` are at most `l j` and together at least `l j`; `l (j + 1) ≥ 2 l j`; rung `j + 1` is at least `2 l j`.  If `s` and `t` lie in the columns up to `h` and `l (K - 1) ≥ 600 (l h + rung 0)`, one plan has ratio at most `19/10` for all `θ ≤ 4`.
   Nothing is asked of the shorter side links, of the changes of the short side, or of the length, and there is no upper bound on the rungs `1, …, K`.
2. **Links `q ^ j`** (`fanAbove_ratio`): the case `l j = q ^ j`, any `q ≥ 2`, with one rule, `fanAboveRule`.  `fanBell_fast` needed `q ≥ 1500` and a light last short link, but allows any `s`, `t` and lighter inner rungs.
3. **`q = 2`, rungs `2 ^ i`, `2 < ϑ ≤ 4`** (`fanAbove_two`): ratio at most `min(ϑ, 2) - 1/10`.

## Proof

*The rule* (`fanAbove_walk`, `fanAboveTurn`).  Go from `s` to column `0` and then along this side to the last column.  All rungs are seen on the way.  Turn at the last column `i > h` whose rung costs at most `5/2 · l (i - 1)`, at column `0` if there is none: go back to column `i`, cross, go out to the last column on the other side, and back to column `0` and `t`.
Up to the part near `s` and `t` the cost is `S h + S i + rung i`, where `S j` is the sum of all side links from gap `j` on.

*What a tour pays* (`fanAbove_far`, `fanAbove_near`).  From gap `h` on, a tour uses the two sides of a gap both an odd or both an even number of times.  If one side is not used, the columns behind the gap must be joined by a rung, or by gaps used twice on both sides and then a rung.
Going from the heavy end to column `h`, `9/5` of the price of all passages stays above the cost of the robot, with a reserve of a constant times `l j` that depends on the kind of the gap: `5/2` or `12/5` after an odd gap, `9` or `26/5` after an even gap whose two sides are used and joined behind it.  The reserve doubles in size at each step because `l` does, and this pays for the link that the tour avoids, at most `4 l j`.
Behind the turn all rungs are dear, so a tour also pays twice there or uses a dear rung.  Before the turn the cheap rung is paid by the gap before it.

*Why following the least walk is not used.*  It gives only `ϑ` minus a gain.  On one gap with rungs `1`, `2`, links `1` and `ε`, and `s`, `t` the nodes of column `0`, the least walk is the loop; for `ϑ = 3` a dear last rung makes it cost `7 + ε` against `3 + 2 ε`.  Turning back at a dear rung avoids this.

## By hand and by computation (no theorem rests on this)

* One gap, `ϑ = 3`, `ε → 0`: by hand the best ratio is `1` if `s` is at the long link and `(1 + √7)/3 ≈ 1.215` if it is at the short link.  Not formalised.
* A game search (`q = 2`, one to three gaps, a change in every column, shorter links `0.001`, `0.5`, `1` times the longer ones, rungs `2 ^ i`, half or twice of it, each weight at one end of its interval): worst value `1.55` for `ϑ = 3`, and `1.61` for `ϑ = 3.75` with fewer positions of `s` and `t`.  So no sign of a family that forces `2`, also with `t` at the heavy end.  Weights inside the intervals were not tried, so these values are not upper bounds.
* A random check of the turn rule with `s`, `t` in column `0`, up to three gaps: worst ratio `1.73`, below the `9/5` of the proof.
* **Three rules that fail for `s` at the light end and `t` in the last column**: (a) out, back and out again: ratio near `2.9` for `ϑ = 3.75`, by hand, if the long links are dear, the short ones light, and the rungs at their lower ends; (b) finish each column before the next one, the second node by the rung or by the way around, on the cheaper next link: ratio near `3`, by hand, with equal links and dear rungs; (c) the same, but with the way inside the column added to the price of the next link: `3.77` on four gaps, by a random search.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "growing" means `FanAboveGrow`.

| source | Lean | status |
|---|---|---|
| (none) the columns behind a gap do not join the sides | `fanAboveOpen` | DEFINED |
| (none) one step of it | `fanAbove_open` | PROVED (hypotheses: `j < K`, joined behind gap `j`, rung `j + 1` not used) |
| (none) one gap and the rung after it | `fanAbove_step` | PROVED (hypotheses: as stated there, about numbers only) |
| (none) what the passages of a tour satisfy | `FanAbovePaid` | DEFINED |
| (none) **behind the turn** | `fanAbove_far` | PROVED (hypotheses: `FanAbovePaid`, `h ≤ i`, each rung `j + 1` with `j ≥ i` at least `5/2 · l j`) |
| (none) **before the turn** | `fanAbove_near` | PROVED (hypotheses: `FanAbovePaid`, `i < K`, the rungs behind column `i + 1` dear in this sense, rung `i + 1` at most `5/2 · l i`) |
| (none) growing links | `FanAboveGrow` | DEFINED |
| (none) sizes | `FanAboveGrow.pos`, `FanAboveGrow.before` | PROVED (hypotheses: ladder, positive, growing) |
| (none) a tour satisfies `FanAbovePaid` | `fanAbove_paid` | PROVED (hypotheses: ladder, positive, `θ ≤ 4`, growing, weights in the intervals, `x, y ≤ h < K`, a tour) |
| (none) along one side; the walk of the robot | `fanAbove_up`, `fanAbove_walk` | PROVED (hypotheses: ladder, columns `≤ K`; for the price weights `≥ 0`) |
| (none) the column of the turn | `fanAboveTurn` | DEFINED |
| (none) it depends on the rungs only | `fanAbove_turn_congr` | PROVED (hypothesis: equal rungs) |
| (none) **the plan for growing links** | `fanAbove_plan` | PROVED (hypotheses: ladder, positive, `θ ≤ 4`, growing, `x, y ≤ h < K`, `600 (l h + rung 0) ≤ l (K - 1)`) |
| (none) the rule | `fanAboveRule` | DEFINED |
| (none) its ratio where a plan exists | `fanAbove_rule` | PROVED (hypothesis: a plan with ratio `19/10`) |
| (none) **links `q ^ j`, `q ≥ 2`, `ϑ ≤ 4`** (item (1) in part) | `fanAbove_ratio` | PROVED (hypotheses: `q ≥ 2`, `r 0 > 0`, `r (i + 1) ≥ 2 q ^ i`, shorter links in `(0, q ^ j]`, `1 ≤ θ ≤ 4`, `x, y ≤ h ≤ n`, `600 (q ^ h + r 0) ≤ q ^ n`, two different nodes) |
| (none) **`q = 2`, `ϑ > 2`** (item (1) in part) | `fanAbove_two` | PROVED (hypotheses: shorter links in `(0, 2 ^ j]`, rungs exactly `2 ^ i`, `2 < θ ≤ 4`, `x + 11 ≤ n`, `y + 11 ≤ n`, two different nodes) |
| (none) a family on which the ratio of every strategy tends to `2` (item (1)) | none | NOT STATED: not found, and not excluded outside the classes above |
| (none) links `q ^ min(j, n - j)`, columns without a change, `ϑ ≤ 2` (item (2)) | none | NOT STATED: not treated here |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **`s` or `t` near the heavy end** (for `q = 2`: in one of the last `12` columns, `n - 10` to `n + 1`), for `ϑ > 2` and `q ≥ 2`, unless `fanBell_fast` applies (`q ≥ 1500` and a light last short link).  If one of them is there and the other is not, a tour passes the gaps between them once or three times, and the robot must choose between a rung and a third passage; the three rules above fail.  If both are there, the robot must also explore from the heavy end towards the light one; no rule was tried.
2. Growing links with `q < 2`; there the reserves do not double.  `ϑ > 4`.
3. Rungs `i + 1` below `2 q ^ i`; a rung `0` that is not light against the last long link.
4. Links that shrink from column `0` on (the ladder read from right to left is not stated).
5. **Links `q ^ min(j, n - j)` with `2 < ϑ < 941/251`**, for every `q > 1`, also with a change in every column.
6. **Item (2)**: links `q ^ min(j, n - j)`, `ϑ ≤ 2`, some inner columns without a change, not so far apart as in `fanVary_bell_apart`.
7. The constants `19/10`, `600` and `11` are not optimised.
8. Graphs that are not ladders; randomised algorithms; lower bounds; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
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

/-! ## What a tour pays, gap by gap from the heavy end -/

section Count

/-- **Open to the right of gap `j`**: up to some column `g` no rung is used, and in gap `g` one side link is not used.  Then the columns after gap `j` do not join the two sides. -/
def fanAboveOpen (K : ℕ) (p q n : ℕ → ℕ) (j : ℕ) : Prop := ∃ g, j < g ∧ g ≤ K ∧ (p g = 0 ∨ q g = 0) ∧ ∀ i, j < i → i ≤ g → n i = 0

/-- If the columns after gap `j` join the two sides without the rung `j + 1`, then gap `j + 1` is used on both sides and the columns after it join them. -/
theorem fanAbove_open {K j : ℕ} {p q n : ℕ → ℕ} (hj : j < K) (h : ¬ fanAboveOpen K p q n j) (h0 : n (j + 1) = 0) : p (j + 1) ≠ 0 ∧ q (j + 1) ≠ 0 ∧ ¬ fanAboveOpen K p q n (j + 1) := by
  have one : ∀ i, j < i → i ≤ j + 1 → n i = 0 := fun i h1 h2 => by rwa [show i = j + 1 by omega]
  refine ⟨fun e => h ⟨j + 1, by omega, by omega, Or.inl e, one⟩, fun e => h ⟨j + 1, by omega, by omega, Or.inr e, one⟩, fun ⟨g, g1, g2, g3, g4⟩ => h ⟨g, by omega, g2, g3, fun i i1 i2 => ?_⟩⟩
  by_cases hi : i = j + 1
  · rw [hi]; exact h0
  · exact g4 i (by omega) i2

/-- **One gap and the rung after it.**  `X` is `9/5` of the price of all later passages: at least `E`, at least `E + o` after an odd gap, and at least `E + k` after an even gap whose two sides are used and joined later. -/
theorem fanAbove_step {a b R E o k X : ℝ} {p q n p' q' : ℕ} {op op' : Prop} (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R) (e1 : (n + p + p') % 2 = 0) (e2 : (n + q + q') % 2 = 0) (e3 : p' % 2 = q' % 2)
    (x0 : E ≤ X) (x1 : p' % 2 = 1 → E + o ≤ X) (x2 : p' % 2 = 0 → p' ≠ 0 → q' ≠ 0 → ¬ op' → E + k ≤ X) (l1 : ¬ op → n = 0 → p' ≠ 0 ∧ q' ≠ 0 ∧ ¬ op') (l3 : ¬ (p = 0 ∧ q = 0)) :
    p % 2 = q % 2 ∧ (p % 2 = 1 → ∀ z, z ≤ o → z ≤ 9 / 5 * R → 9 / 5 * (a + b) + E + z ≤ 9 / 5 * (p * a + q * b + n * R) + X) ∧
      (p % 2 = 0 → (p ≠ 0 → q ≠ 0 → 18 / 5 * (a + b) + E ≤ 9 / 5 * (p * a + q * b + n * R) + X) ∧
        (¬ op → ∀ z, z ≤ k → z ≤ 18 / 5 * R → z ≤ 9 / 5 * R + o → (p ≠ 0 → q ≠ 0 → 18 / 5 * (a + b) + E + z ≤ 9 / 5 * (p * a + q * b + n * R) + X) ∧
          (q = 0 → 18 / 5 * a + E + z ≤ 9 / 5 * (p * a + q * b + n * R) + X) ∧ (p = 0 → 18 / 5 * b + E + z ≤ 9 / 5 * (p * a + q * b + n * R) + X))) := by
  have mul : ∀ (i m : ℕ) (x : ℝ), i ≤ m → 0 ≤ x → (i : ℝ) * x ≤ m * x := fun i m x h hx => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hx
  have n0 := mul 0 n R (Nat.zero_le _) hR
  have p0 := mul 0 p a (Nat.zero_le _) ha
  have q0 := mul 0 q b (Nat.zero_le _) hb
  push_cast at n0 p0 q0
  refine ⟨by omega, fun hp z z1 z2 => ?_, fun hp => ⟨fun p1 q1 => ?_, fun hop z z1 z2 z3 => ?_⟩⟩
  · have a1 := mul 1 p a (by omega) ha
    have a2 := mul 1 q b (by omega) hb
    push_cast at a1 a2
    rcases Nat.mod_two_eq_zero_or_one p' with h | h
    · have a3 := mul 1 n R (by omega) hR
      push_cast at a3
      linarith
    · linarith [x1 h]
  · have a1 := mul 2 p a (by omega) ha
    have a2 := mul 2 q b (by omega) hb
    push_cast at a1 a2
    linarith
  · have rest : E + z ≤ 9 / 5 * (n * R) + X := by
      by_cases h0 : n = 0
      · obtain ⟨k1, k2, k3⟩ := l1 hop h0
        linarith [x2 (by omega) k1 k2 k3]
      · rcases Nat.mod_two_eq_zero_or_one p' with h | h
        · have a3 := mul 2 n R (by omega) hR
          push_cast at a3
          linarith
        · have a3 := mul 1 n R (by omega) hR
          push_cast at a3
          linarith [x1 h]
    refine ⟨fun p1 q1 => ?_, fun q1 => ?_, fun p1 => ?_⟩
    · have a1 := mul 2 p a (by omega) ha
      have a2 := mul 2 q b (by omega) hb
      push_cast at a1 a2
      linarith
    · have a1 := mul 2 p a (by omega) ha
      push_cast at a1
      linarith
    · have a2 := mul 2 q b (by omega) hb
      push_cast at a2
      linarith

variable {K h i : ℕ} {α β R l S Φ : ℕ → ℝ} {p q n : ℕ → ℕ}

/-- **Passages of a tour after column `h`**, with the weights `α`, `β` of the side links and `R` of the rungs, and sizes `l` of the gaps that at least double.  `S j` is the sum of all side links from gap `j` on, `Φ j` the price of all passages from gap `j` on without rung `j`. -/
structure FanAbovePaid (K h : ℕ) (α β R l S Φ : ℕ → ℝ) (p q n : ℕ → ℕ) : Prop where
  link : ∀ j < K, 0 ≤ α j ∧ α j ≤ 4 * l j ∧ 0 ≤ β j ∧ β j ≤ 4 * l j ∧ l j ≤ α j + β j ∧ 0 < l j ∧ 2 * l j ≤ R (j + 1)
  grow : ∀ j, j + 1 < K → 2 * l j ≤ l (j + 1)
  sum : ∀ j < K, S j = α j + β j + S (j + 1)
  sum_last : S K = 0
  paid : ∀ j < K, Φ j = p j * α j + q j * β j + n (j + 1) * R (j + 1) + Φ (j + 1)
  paid_last : Φ K = 0
  last : p K = 0 ∧ q K = 0
  even : ∀ j, h ≤ j → j < K → (n (j + 1) + p j + p (j + 1)) % 2 = 0 ∧ (n (j + 1) + q j + q (j + 1)) % 2 = 0
  used : ∀ j, h ≤ j → j < K → ¬ (p j = 0 ∧ q j = 0)
  joined : ∀ j, h ≤ j → j < K → p j = 0 ∨ q j = 0 → ¬ fanAboveOpen K p q n j

/-- **Behind the turn**, where every rung is dear: a tour pays for both passages of the robot on both sides. -/
theorem fanAbove_far (D : FanAbovePaid K h α β R l S Φ p q n) (hi : h ≤ i) (dear : ∀ j, i ≤ j → j < K → 5 / 2 * l j ≤ R (j + 1)) : ∀ d j, j + d = K → i ≤ j →
    p j % 2 = q j % 2 ∧ 2 * S j ≤ 9 / 5 * Φ j ∧ (p j % 2 = 1 → 2 * S j + 5 / 2 * l j ≤ 9 / 5 * Φ j) ∧ (p j % 2 = 0 → p j ≠ 0 → q j ≠ 0 → ¬ fanAboveOpen K p q n j → 2 * S j + 9 * l j ≤ 9 / 5 * Φ j)
  | 0, j, hj, _ => by
    obtain rfl : j = K := by omega
    rw [D.sum_last, D.paid_last, D.last.1, D.last.2]
    norm_num
  | d + 1, j, hj, hij => by
    obtain ⟨i1, i2, i3, i4⟩ := fanAbove_far D hi dear d (j + 1) (by omega) (by omega)
    have hK : j < K := by omega
    obtain ⟨a1, a2, b1, b2, w, l0, -⟩ := D.link j hK
    have r := dear j hij hK
    obtain ⟨e1, e2⟩ := D.even j (by omega) hK
    have big : p (j + 1) ≠ 0 → 2 * l j ≤ l (j + 1) := fun hp => D.grow j (by
      by_contra hc
      exact hp (by rw [show j + 1 = K by omega]; exact D.last.1))
    obtain ⟨s1, s2, s3⟩ := fanAbove_step (R := R (j + 1)) (E := 2 * S (j + 1)) (o := 5 * l j) (k := 18 * l j) (X := 9 / 5 * Φ (j + 1)) (op := fanAboveOpen K p q n j) (op' := fanAboveOpen K p q n (j + 1)) a1 b1 (by linarith) e1 e2 i1 i2
      (fun h => by linarith [i3 h, big (by omega)]) (fun h1 h2 h3 h4 => by linarith [i4 h1 h2 h3 h4, big h2]) (fanAbove_open hK) (D.used j (by omega) hK)
    have eP : 9 / 5 * Φ j = 9 / 5 * (p j * α j + q j * β j + n (j + 1) * R (j + 1)) + 9 / 5 * Φ (j + 1) := by rw [D.paid j hK]; ring
    rw [D.sum j hK, eP]
    have odd : p j % 2 = 1 → 2 * (α j + β j + S (j + 1)) + 5 / 2 * l j ≤ 9 / 5 * (p j * α j + q j * β j + n (j + 1) * R (j + 1)) + 9 / 5 * Φ (j + 1) := fun h => by
      linarith [s2 h (9 / 2 * l j) (by linarith) (by linarith)]
    refine ⟨s1, ?_, odd, fun h h1 h2 h3 => ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one (p j) with h | h
      · obtain ⟨t1, t2⟩ := s3 h
        by_cases hp : p j = 0
        · linarith [(t2 (D.joined j (by omega) hK (Or.inl hp)) (9 * l j) (by linarith) (by linarith) (by linarith)).2.2 hp]
        · by_cases hq : q j = 0
          · linarith [(t2 (D.joined j (by omega) hK (Or.inr hq)) (9 * l j) (by linarith) (by linarith) (by linarith)).2.1 hq]
          · linarith [t1 hp hq]
      · linarith [odd h]
    · linarith [((s3 h).2 h3 (9 * l j) (by linarith) (by linarith) (by linarith)).1 h1 h2]

/-- **Before the turn** at column `i`, whose rung is cheap: a tour pays for the robot's one passage on both sides, the rung `i`, and the second passage behind it. -/
theorem fanAbove_near (D : FanAbovePaid K h α β R l S Φ p q n) (hi : i < K) (dear : ∀ j, i + 1 ≤ j → j < K → 5 / 2 * l j ≤ R (j + 1)) (cheap : R (i + 1) ≤ 5 / 2 * l i) : ∀ d j, j + d = i → h ≤ j →
    p j % 2 = q j % 2 ∧ S j + S (i + 1) + R (i + 1) ≤ 9 / 5 * Φ j ∧ (p j % 2 = 1 → S j + S (i + 1) + R (i + 1) + 12 / 5 * l j ≤ 9 / 5 * Φ j) ∧
      (p j % 2 = 0 → p j ≠ 0 → q j ≠ 0 → ¬ fanAboveOpen K p q n j → S j + S (i + 1) + R (i + 1) + 26 / 5 * l j ≤ 9 / 5 * Φ j)
  | 0, j, hj, hhj => by
    obtain rfl : j = i := by omega
    obtain ⟨i1, i2, i3, i4⟩ := fanAbove_far D (by omega : h ≤ j + 1) dear (K - (j + 1)) (j + 1) (by omega) le_rfl
    obtain ⟨a1, a2, b1, b2, w, l0, r⟩ := D.link j hi
    obtain ⟨e1, e2⟩ := D.even j hhj hi
    have big : p (j + 1) ≠ 0 → 2 * l j ≤ l (j + 1) := fun hp => D.grow j (by
      by_contra hc
      exact hp (by rw [show j + 1 = K by omega]; exact D.last.1))
    obtain ⟨s1, s2, s3⟩ := fanAbove_step (R := R (j + 1)) (E := 2 * S (j + 1)) (o := 5 * l j) (k := 18 * l j) (X := 9 / 5 * Φ (j + 1)) (op := fanAboveOpen K p q n j) (op' := fanAboveOpen K p q n (j + 1)) a1 b1 (by linarith) e1 e2 i1 i2
      (fun h => by linarith [i3 h, big (by omega)]) (fun h1 h2 h3 h4 => by linarith [i4 h1 h2 h3 h4, big h2]) (fanAbove_open hi) (D.used j hhj hi)
    have eP : 9 / 5 * Φ j = 9 / 5 * (p j * α j + q j * β j + n (j + 1) * R (j + 1)) + 9 / 5 * Φ (j + 1) := by rw [D.paid j hi]; ring
    rw [D.sum j hi, eP]
    have odd : p j % 2 = 1 → α j + β j + S (j + 1) + S (j + 1) + R (j + 1) + 12 / 5 * l j ≤ 9 / 5 * (p j * α j + q j * β j + n (j + 1) * R (j + 1)) + 9 / 5 * Φ (j + 1) := fun h => by
      linarith [s2 h (9 / 5 * R (j + 1)) (by linarith) le_rfl]
    refine ⟨s1, ?_, odd, fun h h1 h2 h3 => ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one (p j) with h | h
      · obtain ⟨t1, t2⟩ := s3 h
        by_cases hp : p j = 0
        · linarith [(t2 (D.joined j hhj hi (Or.inl hp)) (18 / 5 * R (j + 1)) (by linarith) le_rfl (by linarith)).2.2 hp]
        · by_cases hq : q j = 0
          · linarith [(t2 (D.joined j hhj hi (Or.inr hq)) (18 / 5 * R (j + 1)) (by linarith) le_rfl (by linarith)).2.1 hq]
          · linarith [t1 hp hq]
      · linarith [odd h]
    · linarith [((s3 h).2 h3 (18 / 5 * R (j + 1)) (by linarith) le_rfl (by linarith)).1 h1 h2]
  | d + 1, j, hj, hhj => by
    obtain ⟨i1, i2, i3, i4⟩ := fanAbove_near D hi dear cheap d (j + 1) (by omega) (by omega)
    have hK : j < K := by omega
    obtain ⟨a1, a2, b1, b2, w, l0, r⟩ := D.link j hK
    obtain ⟨e1, e2⟩ := D.even j hhj hK
    have big := D.grow j (by omega)
    obtain ⟨s1, s2, s3⟩ := fanAbove_step (R := R (j + 1)) (E := S (j + 1) + S (i + 1) + R (i + 1)) (o := 24 / 5 * l j) (k := 52 / 5 * l j) (X := 9 / 5 * Φ (j + 1)) (op := fanAboveOpen K p q n j) (op' := fanAboveOpen K p q n (j + 1)) a1 b1 (by linarith) e1 e2 i1 i2
      (fun h => by linarith [i3 h]) (fun h1 h2 h3 h4 => by linarith [i4 h1 h2 h3 h4]) (fanAbove_open hK) (D.used j hhj hK)
    have eP : 9 / 5 * Φ j = 9 / 5 * (p j * α j + q j * β j + n (j + 1) * R (j + 1)) + 9 / 5 * Φ (j + 1) := by rw [D.paid j hK]; ring
    rw [D.sum j hK, eP]
    have odd : p j % 2 = 1 → α j + β j + S (j + 1) + S (i + 1) + R (i + 1) + 12 / 5 * l j ≤ 9 / 5 * (p j * α j + q j * β j + n (j + 1) * R (j + 1)) + 9 / 5 * Φ (j + 1) := fun h => by
      linarith [s2 h (18 / 5 * l j) (by linarith) (by linarith)]
    refine ⟨s1, ?_, odd, fun h h1 h2 h3 => ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one (p j) with h | h
      · obtain ⟨t1, t2⟩ := s3 h
        by_cases hp : p j = 0
        · linarith [(t2 (D.joined j hhj hK (Or.inl hp)) (36 / 5 * l j) (by linarith) (by linarith) (by linarith)).2.2 hp]
        · by_cases hq : q j = 0
          · linarith [(t2 (D.joined j hhj hK (Or.inr hq)) (36 / 5 * l j) (by linarith) (by linarith) (by linarith)).2.1 hq]
          · linarith [t1 hp hq]
      · linarith [odd h]
    · linarith [((s3 h).2 h3 (36 / 5 * l j) (by linarith) (by linarith) (by linarith)).1 h1 h2]

end Count

/-! ## The passages of a tour of a ladder -/

section Tour

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ : ℝ} {l : ℕ → ℝ} {h x y : ℕ} {b b' : Bool}

/-- **Growing links**: the longer link of gap `j` has the size `l j` (up to the factor `2` in the sum of both), each size is at least twice the one before, and the rung after a gap is at least twice the longer link. -/
structure FanAboveGrow (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) (l : ℕ → ℝ) : Prop where
  up : ∀ a, ∀ j < K, rungsSide c lo a j ≤ l j
  size : ∀ j < K, l j ≤ rungsBoth c lo j
  grow : ∀ j, j + 1 < K → 2 * l j ≤ l (j + 1)
  rung : ∀ j < K, 2 * l j ≤ rungsRung c lo (j + 1)

omit [DecidableEq V] in
/-- The sizes are positive. -/
theorem FanAboveGrow.pos (g : FanAboveGrow c lo K l) (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {j : ℕ} (hj : j < K) : 0 < l j :=
  (hlo _ _ (H.side false hj)).trans_le (g.up false j hj)

omit [DecidableEq V] in
/-- All sizes before a gap are together at most the size of the gap. -/
theorem FanAboveGrow.before (g : FanAboveGrow c lo K l) (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) : ∀ j < K, ∑ i ∈ Finset.range j, l i ≤ l j
  | 0, hj => by simpa using (g.pos H hlo hj).le
  | j + 1, hj => by
    rw [Finset.sum_range_succ]
    linarith [FanAboveGrow.before g H hlo j (by omega), g.grow j hj]

/-- **A tour between two nodes in the columns up to `h`** pays as `FanAbovePaid` says, for all weights in the intervals with `θ ≤ 4`. -/
theorem fanAbove_paid (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h4 : θ ≤ 4) (g : FanAboveGrow c lo K l) (hw : ChordsOk G B lo θ w) (hh : h < K) (hx : x ≤ h) (hy : y ≤ h)
    {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) :
    ∃ Φ p q n, FanAbovePaid K h (rungsSide c w false) (rungsSide c w true) (rungsRung c w) l (fun j => ∑ i ∈ Finset.Ico j K, rungsBoth c w i) Φ p q n ∧ Φ h ≤ walkWeight w Q := by
  obtain ⟨m, n, h1, h2, h3, h5, -, -⟩ := fanBell_count H (by omega) (by omega) hQ
  have ok := H.ok hlo hw
  have out : ∀ a, m a K = 0 := fun a => by
    by_contra hc
    exact absurd (h1.1 a K hc) (lt_irrefl _)
  have sP : ∀ j < K, 0 ≤ (m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j := fun j hj => by
    have a1 := ok.1 false j hj
    have a2 := ok.1 true j hj
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have nP : ∀ j ≤ K, 0 ≤ (n j : ℝ) * rungsRung c w j := fun j hj => by
    have a1 := ok.2 j hj
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  refine ⟨fun j => ∑ i ∈ Finset.Ico j K, ((m false i : ℝ) * rungsSide c w false i + (m true i : ℝ) * rungsSide c w true i) + ∑ i ∈ Finset.Ico (j + 1) (K + 1), (n i : ℝ) * rungsRung c w i, m false, m true, n,
    ⟨fun j hj => ?_, g.grow, fun j hj => ?_, by simp, fun j hj => ?_, by simp, ⟨out _, out _⟩, fun j j1 j2 => ?_, fun j j1 j2 hc => ?_, fun j j1 j2 hc ho => ?_⟩, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := ok.1 false j hj
    obtain ⟨b1, b2, b3⟩ := ok.1 true j hj
    obtain ⟨r1, r2, -⟩ := ok.2 (j + 1) hj
    have s := g.size j hj
    have u1 := g.up false j hj
    have u2 := g.up true j hj
    have r := g.rung j hj
    have m1 := mul_le_mul h4 u1 a1.le (by norm_num)
    have m2 := mul_le_mul h4 u2 b1.le (by norm_num)
    unfold rungsBoth at s
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, g.pos H hlo hj, by linarith⟩
  · rw [Finset.sum_eq_sum_Ico_succ_bot hj]
    rfl
  · rw [Finset.sum_eq_sum_Ico_succ_bot hj, Finset.sum_eq_sum_Ico_succ_bot (show j + 1 < K + 1 by omega)]
    ring
  · have key : ∀ a, (n (j + 1) + m a j + m a (j + 1)) % 2 = 0 := fun a => by
      have := h3 (a, j + 1)
      rw [ite_eq_right (by simp only [Prod.mk.injEq, not_and]; omega), ite_eq_right (by simp only [Prod.mk.injEq, not_and]; omega), Nat.even_iff] at this
      simpa [fanStatesDeg] using this
    exact ⟨key false, key true⟩
  · have := h5 (fun _ i => i ≤ j) ⟨fun a i hi => ?_, fun i _ => Iff.rfl⟩ (by show x ≤ j; omega) false K le_rfl
    · exact absurd this (by omega)
    · have : i ≠ j := fun e => hi (by subst e; cases a; exacts [hc.1, hc.2])
      show i ≤ j ↔ i + 1 ≤ j
      omega
  · -- the side `e` is not used in gap `j`
    obtain ⟨e, he⟩ : ∃ e, m e j = 0 := hc.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨k, k1, k2, k3, k4⟩ := ho
    by_cases hk : m e k = 0
    · have := h5 (fun a i => ¬ (a = e ∧ j < i ∧ i ≤ k)) ⟨fun a i hi => ?_, fun i hi => ?_⟩ (by show ¬ (b = e ∧ j < x ∧ x ≤ k); omega) e (j + 1) (by omega)
      · exact this ⟨rfl, by omega, by omega⟩
      · show ¬ (a = e ∧ j < i ∧ i ≤ k) ↔ ¬ (a = e ∧ j < i + 1 ∧ i + 1 ≤ k)
        by_cases ha : a = e
        · subst ha
          have n1 : i ≠ j := fun e => hi (e ▸ he)
          have n2 : i ≠ k := fun e => hi (e ▸ hk)
          simp only [true_and]
          omega
        · simp [ha]
      · have : ¬ (j < i ∧ i ≤ k) := fun hc => hi (k4 i hc.1 hc.2)
        simp [this]
    · have hk' : m (!e) k = 0 := by
        cases e
        · exact k3.resolve_left hk
        · exact k3.resolve_right hk
      have := h5 (fun a i => ¬ (j < i ∧ (a = e ∨ k < i))) ⟨fun a i hi => ?_, fun i hi => ?_⟩ (by show ¬ (j < x ∧ (b = e ∨ k < x)); omega) e (j + 1) (by omega)
      · exact this ⟨by omega, Or.inl rfl⟩
      · show ¬ (j < i ∧ (a = e ∨ k < i)) ↔ ¬ (j < i + 1 ∧ (a = e ∨ k < i + 1))
        by_cases ha : a = e
        · subst ha
          have n1 : i ≠ j := fun e => hi (e ▸ he)
          simp only [true_or, and_true]
          omega
        · obtain rfl : a = !e := by revert ha; cases a <;> cases e <;> simp
          have n2 : i ≠ k := fun e => hi (e ▸ hk')
          simp only [ha, false_or]
          omega
      · have : ¬ (j < i ∧ i ≤ k) := fun hc => hi (k4 i hc.1 hc.2)
        show ¬ (j < i ∧ (false = e ∨ k < i)) ↔ ¬ (j < i ∧ (true = e ∨ k < i))
        by_cases h1 : j < i
        · have : k < i := by omega
          simp [this]
        · simp [h1]
  · rw [← h2 w]
    unfold fanStatesCost
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => sP i (Finset.mem_range.1 hi)) (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => nP i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    · exact Finset.mem_range.2 (Finset.mem_Ico.1 hi).2
    · exact Finset.mem_range.2 (Finset.mem_Ico.1 hi).2

end Tour

/-! ## The walk of the robot -/

section Walk

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {x y : ℕ}

omit [DecidableEq V] in
/-- Along one side, with its price. -/
theorem fanAbove_up (H : RungsLadder G B K c) (a : Bool) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    ∃ l, LooksWay G B (c a i) (c a j) l ∧ (∀ w, walkWeight w l = ∑ m ∈ Finset.Ico i j, rungsSide c w a m) ∧ ∀ m, i ≤ m → m ≤ j → c a m ∈ l := by
  obtain ⟨l, h1, h2, h3⟩ := longRungs_along H a i (j - i) (by omega)
  rw [Nat.add_sub_cancel' hij] at h1
  refine ⟨l, h1, fun w => ?_, fun m m1 m2 => ?_⟩
  · rw [h2, ← Finset.sum_Ico_eq_sum_range (rungsSide c w a) i j]
  · have := h3 (m - i) (by omega)
    rwa [Nat.add_sub_cancel' m1] at this

omit [DecidableEq V] in
/-- **Out on one side, turn at column `i`, the other side out and back.**  `L` leads from column `x` to column `0` and then to the last column on the side `a`; it does not depend on `i`.
`T i` leads back to column `i`, over its rung, on the other side to the last column, back to column `0`, and to the exit in column `y`. -/
theorem fanAbove_walk (H : RungsLadder G B K c) (a b' : Bool) (hx : x ≤ K) (hy : y ≤ K) :
    ∃ L, LooksWay G B (c a x) (c a K) L ∧ (∀ m ≤ K, c a m ∈ L) ∧ ∀ i ≤ K, ∃ T, LooksWay G B (c a K) (c b' y) T ∧ (∀ m ≤ K, c (!a) m ∈ T) ∧
      ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) →
        walkWeight w L + walkWeight w T ≤ ∑ j ∈ Finset.Ico 0 x, rungsBoth c w j + ∑ j ∈ Finset.Ico 0 K, rungsBoth c w j + ∑ j ∈ Finset.Ico i K, rungsBoth c w j + ∑ j ∈ Finset.Ico 0 y, rungsBoth c w j + rungsRung c w i + rungsRung c w 0 := by
  obtain ⟨l1, a1, a2, -⟩ := fanAbove_up H a (Nat.zero_le x) hx
  obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H a (Nat.zero_le K) le_rfl
  obtain ⟨L, L1, L2, L3⟩ := longRungs_glue (ladders_reverse a1) b1
  refine ⟨L, L1, fun m hm => (L3 _).2 (Or.inr (b3 m (Nat.zero_le _) hm)), fun i hi => ?_⟩
  obtain ⟨l3, c1, c2, -⟩ := fanAbove_up H a hi le_rfl
  obtain ⟨l4, d1, d2, -⟩ := fanAbove_up H (!a) hi le_rfl
  obtain ⟨l5, e1, e2, e3⟩ := fanAbove_up H (!a) (Nat.zero_le K) le_rfl
  obtain ⟨M1, m1, m2, -⟩ := longRungs_glue (ladders_reverse c1) (rungs_pair (H.rung a hi))
  obtain ⟨M2, n1, n2, -⟩ := longRungs_glue m1 d1
  obtain ⟨M3, p1, p2, p3⟩ := longRungs_glue n1 (ladders_reverse e1)
  -- from column `0` to the exit
  obtain ⟨l6, f1, f2⟩ : ∃ l, LooksWay G B (c (!a) 0) (c b' y) l ∧ ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w l ≤ ∑ j ∈ Finset.Ico 0 y, rungsBoth c w j + rungsRung c w 0 := by
    obtain ⟨l7, g1, g2, -⟩ := fanAbove_up H b' (Nat.zero_le y) hy
    have le : ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w l7 ≤ ∑ j ∈ Finset.Ico 0 y, rungsBoth c w j := fun w hw => by
      rw [g2]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [rungs_both w b' j]
      have : 0 ≤ rungsSide c w (!b') j := hw _ _ (H.side _ (by have := (Finset.mem_Ico.1 hj).2; omega))
      linarith
    by_cases hb : b' = !a
    · subst hb
      refine ⟨l7, g1, fun w hw => ?_⟩
      have : 0 ≤ rungsRung c w 0 := hw _ _ (H.rung false (Nat.zero_le K))
      linarith [le w hw]
    · obtain rfl : b' = a := by revert hb; cases a <;> cases b' <;> simp
      obtain ⟨M, k1, k2, -⟩ := longRungs_glue (rungs_pair (looks_symm (H.rung b' (Nat.zero_le K)))) g1
      refine ⟨M, k1, fun w hw => ?_⟩
      have : w s(c (!b') 0, c b' 0) = rungsRung c w 0 := by rw [Sym2.eq_swap]; exact rungs_rung w b' 0
      rw [k2, rungs_pair_weight, this]
      linarith [le w hw]
  obtain ⟨T, t1, t2, t3⟩ := longRungs_glue p1 f1
  refine ⟨T, t1, fun m hm => (t3 _).2 (Or.inl ((p3 _).2 (Or.inr (List.mem_reverse.2 (e3 m (Nat.zero_le _) hm))))), fun w hw => ?_⟩
  have both : ∀ i, ∑ j ∈ Finset.Ico i K, rungsBoth c w j = ∑ j ∈ Finset.Ico i K, rungsSide c w a j + ∑ j ∈ Finset.Ico i K, rungsSide c w (!a) j := fun i => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => rungs_both w a j
  have start : ∑ j ∈ Finset.Ico 0 x, rungsSide c w a j ≤ ∑ j ∈ Finset.Ico 0 x, rungsBoth c w j := Finset.sum_le_sum fun j hj => by
    rw [rungs_both w a j]
    have : 0 ≤ rungsSide c w (!a) j := hw _ _ (H.side _ (by have := (Finset.mem_Ico.1 hj).2; omega))
    linarith
  rw [L2, t2, p2, n2, m2, looks_reverse, looks_reverse, looks_reverse, a2, b2, c2, d2, e2, rungs_pair_weight, rungs_rung w a i, both 0, both i]
  linarith [f2 w hw]

end Walk

/-! ## The plan -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {l : ℕ → ℝ} {h x y : ℕ}

open Classical in
/-- **The column where the robot turns**: the last column after `h` whose rung is seen to be at most `5/2` times the size of the gap before it, and column `0` if there is none. -/
noncomputable def fanAboveTurn (c : Bool → ℕ → V) (K h : ℕ) (l : ℕ → ℝ) (w : Sym2 V → ℝ) : ℕ := Nat.findGreatest (fun i => h < i ∧ rungsRung c w i ≤ 5 / 2 * l (i - 1)) K

omit [DecidableEq V] in
/-- The turn depends on the rungs only. -/
theorem fanAbove_turn_congr {w w' : Sym2 V → ℝ} (e : ∀ i ≤ K, rungsRung c w i = rungsRung c w' i) : fanAboveTurn c K h l w = fanAboveTurn c K h l w' := by
  classical
  have key : ∀ k ≤ K, Nat.findGreatest (fun i => h < i ∧ rungsRung c w i ≤ 5 / 2 * l (i - 1)) k = Nat.findGreatest (fun i => h < i ∧ rungsRung c w' i ≤ 5 / 2 * l (i - 1)) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Nat.findGreatest_succ, Nat.findGreatest_succ, ih (by omega), e (k + 1) hk]
  unfold fanAboveTurn
  convert key K le_rfl

/-- **The plan for growing links and `θ ≤ 4`**: ratio at most `19/10`, if `s` and `t` lie in the columns up to `h` and the last size is at least `600` times the size of gap `h` and the rung `0`. -/
theorem fanAbove_plan (H : RungsLadder G B K c) (h4 : θ ≤ 4) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveGrow c lo K l) (hh : h < K) (hx : x ≤ h) (hy : y ≤ h)
    (light : 600 * (l h + rungsRung c lo 0) ≤ l (K - 1)) (b b' : Bool) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (19 / 10) W := by
  classical
  obtain ⟨L, L1, L2, hT⟩ := fanAbove_walk H b b' (show x ≤ K by omega) (show y ≤ K by omega)
  choose! T T1 T2 T3 using hT
  have tK : ∀ w, fanAboveTurn c K h l w ≤ K := fun w => Nat.findGreatest_le K
  refine ⟨fun w => L.dropLast ++ T (fanAboveTurn c K h l w), fun w w' => ?_, fun w => ?_, fun w hw P hP => ?_⟩
  · by_cases e : ∀ i ≤ K, rungsRung c w i = rungsRung c w' i
    · left
      rw [fanAbove_turn_congr e]
    · push Not at e
      obtain ⟨i, hi, ne⟩ := e
      have pre : ∀ j ≤ K, L <+: L.dropLast ++ T j := fun j hj => by
        obtain ⟨A, T', k1, k2, k3⟩ := looks_glue L1.last (T1 j hj).head
        exact ⟨T', by rw [k3]; conv_lhs => rw [k1]
                      simp⟩
      exact Or.inr ⟨L, s(c false i, c true i), pre _ (tK w), pre _ (tK w'), ⟨c b i, L2 i hi, by cases b <;> simp⟩, ne⟩
  · refine (L1.glue (T1 _ (tK w))).tour fun v hv => ?_
    obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rw [looks_glue_mem L1.last (T1 _ (tK w)).head]
    by_cases ha : a = b
    · subst ha; exact Or.inl (L2 j hj)
    · obtain rfl : a = !b := by revert ha; cases a <;> cases b <;> simp
      exact Or.inr (T2 _ (tK w) j hj)
  · have ok := H.ok hlo hw
    have nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v) := fun u v huv => (hlo u v huv).le.trans (hw u v huv).1
    have cost := T3 _ (tK w) w nn
    rw [looks_glue_weight w L1.last (T1 _ (tK w)).head]
    obtain ⟨Φ, p, q, n, D, hΦ⟩ := fanAbove_paid H hlo h4 g hw hh hx hy hP
    -- the light part
    have bp : ∀ j < K, 0 ≤ rungsBoth c w j ∧ rungsBoth c w j ≤ 8 * l j := fun j hj => by
      obtain ⟨a1, a2, b1, b2, -⟩ := D.link j hj
      unfold rungsBoth
      exact ⟨by linarith, by linarith⟩
    have small : ∀ z ≤ h, ∑ j ∈ Finset.Ico 0 z, rungsBoth c w j ≤ 8 * l h := fun z hz => by
      have a1 : ∑ j ∈ Finset.Ico 0 z, rungsBoth c w j ≤ ∑ j ∈ Finset.range z, 8 * l j := by
        rw [Finset.range_eq_Ico]
        exact Finset.sum_le_sum fun j hj => (bp j (by have := (Finset.mem_Ico.1 hj).2; omega)).2
      rw [← Finset.mul_sum] at a1
      have a2 : ∑ j ∈ Finset.range z, l j ≤ ∑ j ∈ Finset.range h, l j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hz) fun j hj _ => (g.pos H hlo (by have := Finset.mem_range.1 hj; omega)).le
      linarith [g.before H hlo h hh]
    have cut : ∀ i ≤ h, ∑ j ∈ Finset.Ico i K, rungsBoth c w j ≤ 8 * l h + ∑ j ∈ Finset.Ico h K, rungsBoth c w j := fun i hi => by
      rw [← Finset.sum_Ico_consecutive _ hi hh.le]
      have : ∑ j ∈ Finset.Ico i h, rungsBoth c w j ≤ ∑ j ∈ Finset.Ico 0 h, rungsBoth c w j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le i)) fun j hj _ => (bp j (by have := (Finset.mem_Ico.1 hj).2; omega)).1
      linarith [small h le_rfl]
    have c0 := cut 0 (Nat.zero_le _)
    have cx := small x hx
    have cy := small y hy
    have r0 : rungsRung c w 0 ≤ 4 * rungsRung c lo 0 := by
      obtain ⟨r1, -, r3⟩ := ok.2 0 (Nat.zero_le _)
      exact r3.trans (mul_le_mul_of_nonneg_right h4 r1.le)
    have r00 := (ok.2 0 (Nat.zero_le _)).1
    have lh := g.pos H hlo hh
    have top : l (K - 1) ≤ ∑ j ∈ Finset.Ico h K, rungsBoth c w j := by
      have a1 := Finset.single_le_sum (f := fun j => rungsBoth c w j) (s := Finset.Ico h K) (fun j hj => (bp j (Finset.mem_Ico.1 hj).2).1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩ : K - 1 ∈ Finset.Ico h K)
      exact (D.link (K - 1) (by omega)).2.2.2.2.1.trans a1
    have spec : fanAboveTurn c K h l w ≠ 0 → h < fanAboveTurn c K h l w ∧ rungsRung c w (fanAboveTurn c K h l w) ≤ 5 / 2 * l (fanAboveTurn c K h l w - 1) := fun h0 => Nat.findGreatest_of_ne_zero rfl h0
    have dear : ∀ j, h ≤ j → fanAboveTurn c K h l w ≤ j → j < K → 5 / 2 * l j ≤ rungsRung c w (j + 1) := fun j j0 j1 j2 => by
      by_contra hc
      push Not at hc
      exact Nat.findGreatest_is_greatest (P := fun i => h < i ∧ rungsRung c w i ≤ 5 / 2 * l (i - 1)) (n := K) (k := j + 1) (Nat.lt_succ_of_le j1) j2 ⟨by omega, hc.le⟩
    by_cases h0 : fanAboveTurn c K h l w = 0
    · rw [h0] at cost dear ⊢
      have far := (fanAbove_far D le_rfl (fun j j1 j2 => dear j j1 (Nat.zero_le _) j2) (K - h) h (by omega) le_rfl).2.1
      linarith
    · obtain ⟨t1, t2⟩ := spec h0
      have t3 := tK w
      generalize fanAboveTurn c K h l w = i at *
      obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have near := (fanAbove_near D (by omega) (fun j j1 j2 => dear j (by omega) j1 j2) t2 (i - h) h (by omega) le_rfl).2.1
      have : 0 ≤ ∑ j ∈ Finset.Ico (i + 1) K, rungsBoth c w j := Finset.sum_nonneg fun j hj => (bp j (Finset.mem_Ico.1 hj).2).1
      have := (ok.2 (i + 1) t3)
      linarith

end Plan

/-! ## One rule, and the instances -/

section Rule

open Classical in
/-- **The rule**: follow a plan with ratio `19/10` if there is one, otherwise `oppositeRule`. -/
noncomputable def fanAboveRule : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K (19 / 10) W then modesFollow K (Classical.choose h) v else oppositeRule.next K v

variable {I : Instance}

/-- With such a plan the rule explores the graph and has ratio at most `19/10`. -/
theorem fanAbove_rule (h : ∃ W, ModesPlan I.known.G (ChordsOk I.known.G Finset.univ I.known.lo I.known.vartheta) Finset.univ I.known.s I.known.t (19 / 10) W) : Solves fanAboveRule I ∧ ratio fanAboveRule I ≤ 19 / 10 := by
  obtain ⟨W, hW⟩ := h
  have hex : ∃ W, ModesGlobal I.known (19 / 10) W := ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩
  have hW := Classical.choose_spec hex
  obtain ⟨h1, h2⟩ := modes_follow (A := fanAboveRule) hW.online (hW.tour I.w) fun v => by
    simp only [fanAboveRule]; exact dite_eq_left hex
  exact ⟨h1, lowTheta_ratio_of_tours (by norm_num) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **Links `q ^ j` for any `q ≥ 2`, `1 ≤ ϑ ≤ 4`** (item (1) in part): ratio at most `19/10`, for all lengths, all changes of the short side, all shorter links up to the longer one, and all rungs `i + 1` of at least `2 q ^ i`.
The nodes `s` and `t` lie in the columns up to `h`, and `q ^ n` is at least `600` times `q ^ h` and the rung `0` together. -/
theorem fanAbove_ratio {n h : ℕ} {q θ : ℝ} {r σ : ℕ → ℝ} (hq : 2 ≤ q) (hr0 : 0 < r 0) (hr : ∀ i, 2 * q ^ i ≤ r (i + 1)) (hσ : ∀ j, 0 < σ j ∧ σ j ≤ q ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ 4) (f : ℕ → Bool) (b b' : Bool)
    {x y : ℕ} (hh : h ≤ n) (hx : x ≤ h) (hy : y ≤ h) (light : 600 * (q ^ h + r 0) ≤ q ^ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = r i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else q ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then q ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves fanAboveRule J ∧ ratio fanAboveRule J ≤ 19 / 10 := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have rp : ∀ i, 0 < r i := fun i => by
    cases i with
    | zero => exact hr0
    | succ i => linarith [hr i, p i]
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n + 1) rp (α := fun j => if f j then q ^ j else σ j) (β := fun j => if f j then σ j else q ^ j) (fun j => by
    split_ifs
    exacts [p _, (hσ j).1]) (fun j => by
    split_ifs
    exacts [(hσ j).1, p _]) h1 (show x ≤ n + 1 by omega) (show y ≤ n + 1 by omega) hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have g : FanAboveGrow c I'.lo (n + 1) fun j => q ^ j := by
    refine ⟨fun a j hj => ?_, fun j hj => ?_, fun j _ => ?_, fun j hj => ?_⟩
    · have := (hσ j).2
      cases a
      · rw [e3 j hj]; split_ifs <;> linarith
      · rw [e2 j hj]; split_ifs <;> linarith
    · have := (hσ j).1
      unfold rungsBoth
      rw [e2 j hj, e3 j hj]
      split_ifs <;> linarith
    · rw [pow_succ]
      nlinarith [p j]
    · rw [e1 (j + 1) hj]
      exact hr j
  refine fanAbove_rule (I := ⟨I', w, h'⟩) ?_
  show ∃ W, ModesPlan I'.G (ChordsOk I'.G Finset.univ I'.lo I'.vartheta) Finset.univ I'.s I'.t (19 / 10) W
  rw [g1, g2]
  exact fanAbove_plan (h := h) H (hv.le.trans h2) (fun a b hab => I'.lo_pos _ hab.1) g (by omega) hx hy (by rw [e1 0 (Nat.zero_le _)]; simpa using light) b b'

/-- **The case `q = 2`, `2 < ϑ ≤ 4`** (item (1) in part): links and rungs `2 ^ j`, any changes, for example in every column, and `s`, `t` at least `11` columns before column `n`.  The ratio is at most `min(ϑ, 2) - 1/10`, for every length. -/
theorem fanAbove_two {n : ℕ} {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 2 < θ) (h2 : θ ≤ 4) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x + 11 ≤ n) (hy : y + 11 ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves fanAboveRule J ∧ ratio fanAboveRule J ≤ min θ 2 - 1 / 10 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  have := fanAbove_ratio (n := k + 11) (h := k) (q := 2) (r := fun i => 2 ^ i) le_rfl (by norm_num) (fun i => by rw [pow_succ]; linarith) hσ (by linarith) h2 f b b' (by omega) (by omega) (by omega) (by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_add]
    norm_num
    linarith) hne
  rw [min_eq_right h1.le]
  norm_num at this ⊢
  exact this

end Rule

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
