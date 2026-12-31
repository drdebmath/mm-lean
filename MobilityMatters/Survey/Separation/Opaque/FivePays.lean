module

public import MobilityMatters.Survey.Separation.Opaque.FiveMirror

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: what a landing outside costs, in the square root of the width

Hub task #7176 (continues #7167), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm
as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings belong to Lemma 3, pp. 18-19).
**Work in progress: item (A) of the task (a linear bound on the widenings that landings outside can
pay for, over all series) is OPEN; `Widenings5` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.**  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| a place on the circle over a level pair, in the disc of the width `(s + 2 w) ^ 2` | `fivePays_arc` | PROVED, arithmetic; hypotheses in the statement |
| the same for robots: a landing on the circle over two level robots whose columns are at most `w ^ 2` from that of `e` | `fivePays_circ` | PROVED, hypotheses: `Pair`, all robots below in the disc of the width `L ≤ s ^ 2`, `L` at least the distance of the ends |
| the count of a potential that halves at each widening and rises by `a r` otherwise | `fivePays_count` | PROVED, abstract; hypotheses in the statement |
| a linear bound on the widenings that the landings outside pay for, over all series | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as an all-choices statement for every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |

## The potential

Let `W` be the distance of the ends and `L` a width such that all robots below are in the disc over `e` with the width `L`
(`FiveMirror.InD`); `J` of `FiveMirror.out_le_strays` is `log 4 (L / W)`.  Take `Ψ = sqrt (L / W)`.
* A widening of `f` makes `W` at least four times longer (`pair_round`), so `Ψ` halves, and it needs a robot outside the true
  disc, so `Ψ ≥ 1` before it.  Hence each widening lowers `Ψ` by at least `1 / 2` (`fivePays_count`).
* `circ_lands` says a landing on the circle over a level pair costs a factor `4` in `L`.  `fivePays_circ` says more: it costs at
  most `2 sqrt X_b` in `sqrt L`, where `X_b` is the distance of the far robot of the pair to the column of `e`.  As `X_b ≤ W`
  (`series_bd`), `Ψ` rises by at most `2 sqrt (X_b / W) ≤ 2`.
* A short move that does not end on a circle (the case `key` of `FiveMirror.landing`) is different: a robot at the depth of its
  disc that moves a third of the way towards the column of `e` raises `L` by a factor up to `3 / 2`, and repeated it is not paid by
  any constant times `sqrt X`.  These are rounds with a `Shift`, item (B) of the task (by hand, not proved).

If the run lemma (item 3 below, not proved) holds, then in rounds without a `Shift` the widenings are at most `2 Ψ_0` plus four times the sum of `sqrt (X_b / W)` over the rounds with a landing outside.  This is
linear in `n` if `X_b / W` decays over the widenings (each widening makes `W` four times longer, and the columns of the robots grow
only by short moves, factor `4 / 3`, or by moves into the true disc).  Neither a proof of this decay nor a family against it exists
yet (by hand, not proved).

## Why this potential alone does not give (A) (arithmetic, by hand, not a run)

The decay fails at the first step: moves into the true disc bring robots far from `e` again, and two robots in the true disc already
give a landing outside that is enough for one widening.  With `W = 1`, `e` at the column `0`: robots at the columns `0.1` and `0.9`,
both at the depth `0.29`, are inside the true disc (`0.4 ^ 2 + 0.29 ^ 2 < 0.25`); the lowest place of the circle over them, column
`0.5`, depth `0.69`, needs the width `0.5 + 0.69 ^ 2 / 0.5 ≈ 1.452`, so `Ψ ≈ 1.205 > 1`.  Whether the program ever picks such a place
(it depends on the `Chooser`) was not checked.  So in the worst case each landing outside pays one widening, as in `out_le_strays`, and
a linear bound on the widenings needs a linear bound on the landings outside whose far robot is at least a fixed part of `W` from
the column of `e`.  That is where (A) now stands; that bounding only these far landings suffices
is not proved: near ones add up too, and `fivePays_circ` needs `L ≥ W`, which can fail after a widening (`Ψ < 1`).

## What is left, as a flat list

1. A linear bound on the landings outside whose pair reaches a fixed part of `W` (or a family against it); the chain of #7167 has far
   robots near the column of `e` and forces no widening.
2. The same for `shifts` (item (B)): a short move not on a circle multiplies `L` by up to `3 / 2`.
3. The run lemma: `Ψ` against the rounds of `step5`, with `fivePays_circ` for long moves and moves on a circle.
4. The first series, robots on the level of the ends, `Leaves5`, `Wides5`, `Quiet5`, as in `FiveSeries` (`FlagBack5` is false, `FiveFlagFive.fiveFlagFive_not`).
-/

namespace MobilityMatters.Survey.Separation.Opaque.FivePays

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror

noncomputable section

open Classical

/-! ## A landing on a circle, in the square root of the width -/

/-- **A place on the circle over a level pair**, at the column `X` between the columns `Xa ≤ Xb` of the pair, at the depth `m` below
the pair, which is `da` below the level of the ends.  If the near robot of the pair is in the disc of the width `L ≤ s ^ 2` and the far
one is at most `w ^ 2` away, the place is in the disc of the width `(s + 2 w) ^ 2`. -/
theorem fivePays_arc {da m X Xa Xb L s w : ℝ} (h : m ^ 2 = (Xa - X) * (X - Xb)) (hab : Xa ≤ Xb) (a0 : 0 ≤ Xa)
    (ha : da ^ 2 ≤ Xa * L) (hs : L ≤ s ^ 2) (hw : Xb ≤ w ^ 2) (s0 : 0 ≤ s) (w0 : 0 ≤ w) :
    (da + m) ^ 2 ≤ X * ((s + 2 * w) ^ 2 - X) := by
  obtain ⟨h1, h2⟩ := arc_between h hab
  have hX0 : 0 ≤ X := a0.trans h1
  have e1 : da ^ 2 ≤ X * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hs a0
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
    linarith
  have e2 : m ^ 2 ≤ X * w ^ 2 := by
    have q : m ^ 2 = (X - Xa) * (Xb - X) := by rw [h]; ring
    have := mul_le_mul (show X - Xa ≤ X by linarith) (show Xb - X ≤ Xb by linarith) (by linarith) hX0
    have := mul_le_mul_of_nonneg_left hw hX0
    linarith
  have e3 : da * m ≤ X * s * w := by
    have hP : 0 ≤ X * s * w := mul_nonneg (mul_nonneg hX0 s0) w0
    by_contra hc'
    have hc := lt_of_not_ge hc'
    have h5 := mul_self_lt_mul_self hP hc
    have h6 : (da * m) * (da * m) ≤ (X * s ^ 2) * (X * w ^ 2) := by
      have := mul_le_mul e1 e2 (sq_nonneg m) (mul_nonneg hX0 (sq_nonneg s))
      nlinarith
    nlinarith
  have e4 : X ≤ w ^ 2 := h2.trans hw
  nlinarith [mul_nonneg hX0 (mul_nonneg s0 w0), mul_nonneg hX0 (sub_nonneg.2 e4), mul_nonneg hX0 (sq_nonneg w)]

section Circ

variable {n : ℕ} {p : Config n} {o : ℝ} {e f : Fin n}

/-- **A landing on the circle over two level robots costs at most `2 w` in the square root of the width**, where `w ^ 2` bounds the
distances of the two robots to the column of `e` (`circ_lands` gives the factor `4` instead). -/
theorem fivePays_circ (H : Pair o p e f) {L s w : ℝ} (hL : o * p e 0 - o * p f 0 ≤ L)
    (hall : ∀ i, i ≠ e → i ≠ f → InD o (p e) L (p i)) {a b : Fin n} (hl : p a 1 = p b 1) (hab : p a 0 < p b 0) {x : P}
    (hx : OnCirc (p a) (p b) x) (hs : L ≤ s ^ 2) (s0 : 0 ≤ s) (w0 : 0 ≤ w) (hwa : o * p e 0 - o * p a 0 ≤ w ^ 2)
    (hwb : o * p e 0 - o * p b 0 ≤ w ^ 2) : InD o (p e) ((s + 2 * w) ^ 2) x := by
  obtain ⟨a1, -, a3, -⟩ := robot_bd H hL hall a
  obtain ⟨b1, -, b3, -⟩ := robot_bd H hL hall b
  have h := circ_dist (y := p e) H.ho hab hx
  unfold InD
  rcases le_total (o * p e 0 - o * p a 0) (o * p e 0 - o * p b 0) with h1 | h1
  · have := fivePays_arc h h1 a1 a3 hs hwb s0 w0
    rwa [show p a 1 - p e 1 + (x 1 - p a 1) = x 1 - p e 1 by ring] at this
  · rw [← hl] at b3
    have := fivePays_arc (arc_swap h) h1 b1 b3 hs hwa s0 w0
    rwa [show p a 1 - p e 1 + (x 1 - p a 1) = x 1 - p e 1 by ring] at this

end Circ

/-! ## The count of the potential -/

/-- **A potential that halves at each widening.**  If a widening needs `Ψ ≥ 1` and halves `Ψ`, and every other round raises
`Ψ` by at most `a r`, then half the number of widenings before `T` and `Ψ T` are together at most `Ψ 0` plus the sum of the `a r`. -/
theorem fivePays_count (Ψ a : ℕ → ℝ) (wid : ℕ → Prop)
    (hw : ∀ r, wid r → 1 ≤ Ψ r ∧ Ψ (r + 1) ≤ Ψ r / 2) (ha : ∀ r, ¬ wid r → Ψ (r + 1) ≤ Ψ r + a r) (a0 : ∀ r, 0 ≤ a r)
    (T : ℕ) : (((Finset.range T).filter wid).card : ℝ) / 2 + Ψ T ≤ Ψ 0 + ∑ r ∈ Finset.range T, a r := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.sum_insert Finset.notMem_range_self]
    by_cases hT : wid T
    · rw [ite_eq_left hT, Finset.card_insert_of_notMem (fun hm => Finset.notMem_range_self (Finset.mem_filter.1 hm).1)]
      obtain ⟨h1, h2⟩ := hw T hT
      push_cast
      linarith [a0 T]
    · rw [ite_eq_right hT]
      linarith [ha T hT]

end

end MobilityMatters.Survey.Separation.Opaque.FivePays
