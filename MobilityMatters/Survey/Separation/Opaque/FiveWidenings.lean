module

public import MobilityMatters.Survey.Separation.Opaque.FiveLifts

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: from level ends to the semicircle, what is proved and what is left

Hub task #7091, on **our** revised program (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed,
for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23).  The task is to prove or refute `∃ c, Widenings5 c`
and to say whether the quiet epochs are linear in total.  **`Widenings5` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.**  Proved is a part of the bound, and that four named statements give Lemma 3 (`FlagBack5` is false, hub task #7346, so `lemma3R_of` says nothing any more).  **This file is a partial result.**  A robot outside the disc that
sees neither end can move in a run (#7151, `blind_moves` in `Opaque/FiveMirror.lean`), so the hypothesis `hdm` of `later_count` is not true in
all runs; the open rest is task #7167 (`Opaque/FiveSeries.lean`).

| source | Lean name | status |
|---|---|---|
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as an all-choices statement for every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the same bound, from two statements on the ends | `widenings5_of` | PROVED (CONDITIONAL: `Leaves5 k`, `Wides5 w`), gives `Widenings5 (k + w + 2)`; since `Widenings5` is false for every `k`, `Leaves5 k` and `Wides5 w` cannot both hold |
| Lemmas 2 and 3, pp. 18-19 | `lemma3R_of` | PROVED (CONDITIONAL: `Leaves5 k`, `Wides5 w`, `Quiet5 d`, `FlagBack5`), gives `Lemma3R (step5 χ) (k + w + d + 3)`; `FlagBack5` is false (hub task 7346), so this says nothing any more |
| ends that go inside cost at most `k n` | `Leaves5` | STATED ONLY |
| at most `k n` epochs have a widening | `Wides5` | STATED ONLY |
| at most `k n` epochs are quiet, all together | `Quiet5` | STATED ONLY |
| the flag holds again on the semicircle | `FlagBack5` | FALSE as stated (`FiveFlagFive.lean`, `fiveFlagFive_not`, hub task 7346: five robots, two colours) |
| a round without an end that goes inside loses nothing of the potential | `loss_zero` | PROVED for every step rule, hypotheses: `Round`, `Sharp`, distinct robots, not in one column |
| the epochs in which an end moves | `moving_le` | PROVED for every step rule, hypotheses: distinct robots, `Round` and `Sharp` in every round, not in one column |
| the rounds of rule 5 are `Sharp` | `sharp5` | PROVED, hypotheses: `Chooser χ`, distinct robots, signs `1` or `-1` |
| an end that goes inside stays in its half | `halves5` | PROVED, hypotheses: the same, and not in one column |
| the robots do not come into one column again | `run_broad` | PROVED, hypotheses: `Chooser χ`, a run, not in one column at the start |
| Lemma 1, p. 16: the epochs before level ends | `epochs_before_level` | PROVED, hypotheses: `Chooser χ`, a run, no level ends, at least one epoch; the cost of ends that go inside is left in the bound |
| a quiet epoch ends with both ends on the highest level | `quiet_top` | PROVED, hypotheses: `Chooser χ`, a run, not in one column |
| depth in the disc: after a widening, on a false semicircle | `quarter`, `false_depth` | PROVED, not used here; hypotheses: at least three places seen, both ends among them; level places `c`, `d` inside |
| an outside robot seen by one end is in the disc once the other end widens too, and stays in it | `settled_two`, `inDisc_wider` | PROVED, not used here; hypotheses: at least three places seen by each; the second end sees the first; its level was the highest |
| who hides a robot of the disc from an end, and whom a later landing hides | `hider_inside`, `later_deeper` | PROVED, not used here; hypotheses: level ends; for the second the half of the end that stays |
| the place of a ray on the circle moves out like the diameter | `ray_circle` | PROVED, not used here |
| the round of an end with its partner: it stays only if all lower robots in sight are in the disc, and going out makes the distance of the ends at least four times as long | `pair_round` | PROVED, hypotheses: distinct robots, signs `1` or `-1`, the end is active, `Pair` (the two are the ends, level, all others lower) |
| who hides an outside robot from a blind end is near this end | `blind_hider` | PROVED, hypotheses: distinct robots, `Pair`, the end sees only robots of the disc, `d` is outside a disc at least as wide |
| while an end is blind, the other end goes out in fewer than `k` rounds before `d` is inside | `blind_bound` | PROVED, hypotheses: `Run`, `Pair` in all rounds from `t` to `T`, `e` keeps its place and is active in round `t`, `f` never goes inside, `d` has the same place at `t` and `T`, at `t` nobody is more than `4 ^ k` times nearer to the column of `e` than `d` |
| after its own widening an end is far from all columns | `widening_compact` | PROVED, hypotheses: `Run`, `Pair`, the two columns are not too far out |
| in a later series the first widening settles `d` | `second_series` | PROVED, hypotheses: those of `blind_bound` without the last one; `e` went out in round `u` with `Pair`; until `t` the robots inside stayed between the old column of `f` and twice the old distance beyond that of `e` |
| a robot below level ends that sees one of them moves only if it sees both and is in the disc; off the circle it keeps away from the end that is near | `mid_frame`, `pair_mid` | PROVED, hypotheses: `Chooser χ`, distinct robots, signs `1` or `-1`, `Pair`, the robot sees an end |
| a robot below level ends that sees neither of them is no end of its view, sees a higher robot, and moves only if two robots in its sight, one on each side, are level and it is on their level or in the disc over them | `blind_frame`, `blind_pair` | PROVED, hypotheses: distinct robots, `Pair` (for `blind_pair`: signs `1` or `-1`, every choice); the robot sees neither end |
| after its own widening an end stays far from all columns | `columns_far` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in all rounds, `e` keeps its place after round `u`, `f` never goes inside, no move of a robot on the circle or without an end in sight (`Risky`) is a long one; each such move costs a factor `2 / 3` |
| in a later series `f` goes out at most `k` times after one epoch | `later_count`, `later_series` (`k = 0`) | PROVED, hypotheses: those of `columns_far`, the last one only until the end `s` of an epoch after round `u`; until `s` each robot makes at most `k` moves of the kind `Risky`; `d` is outside in all rounds from `u + 1` to `T`, and when it moves it sees an end |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

No survey row is booked.

## What is new

**A long move costs nothing.**  #7090 left the losses of its potential by long moves open (`FiveLifts.Losses5`).  They are zero.
A robot `i` with a long move is on the semicircle over a level pair and sees only this circle, and nobody above the pair
(`high_stays`: otherwise it would stay).  A robot above the pair is thus hidden by a robot of the circle.  Behind that robot the ray
is outside the disc, and it passes the level beyond the pair (`ray_exit`, `high_beyond`).  So a long move, which ends strictly between the
pair, does not pass it.  Hence a climb is always paid, before and after level ends, and only ends that go inside cost more.

**What is left.**  An end moves by a climb, inside, or by a widening (`end_moves`).  `Leaves5` and `Wides5` count the last two.  An
epoch without a move of an end is quiet; `FromWidenings5` hides the bound `Quiet5` and the flag.

## The first question: the quiet epochs

BY HAND, with gaps, **not proved**: they are linear in total if the epochs with a move of an end are.  Let all robots stand near one end
`b`, and let only the other end `a` widen.  Robots that landed on one circle over `a` and `b` are on it together with `b`, so none hides
an end from another one of them.  A robot inside stays only if an end is hidden from it, and in the end by a robot that has been still for
longer.  So the last epoch in which it stays is at most one later than for some older robot, and one circle, that is one
widening, makes the latest such epoch later by at most one.  Together: `n`, plus the number of widenings, plus a constant.  Gaps: views with
false ends, short moves of flanked robots, ends that go inside, and robots around the middle column, where two robots of one circle
can hide an end from each other.

## Why the second bound is not constant

RUNS, not proved in Lean: `n - 2` epochs with a widening, for `n = 4, 5, 6, 7, 9, 12, 15`.  One outside robot `d` and `n - 3` robots inside are on one very
steep ray from `b`, those inside very near `b`.  In each epoch `b` sees nobody outside, since the next robot hides `d`; then this robot
goes down and leaves the ray; then `a` sees `d` and widens.  `d` stays outside, as the ray is steep.  So the largest count `2` in the
docstring of `RevisedFive` comes from its starts, which have one scale only.

BY HAND, not proved, for a linear bound: a robot that hides `d` from `b` leaves the ray when it goes down, unless it lands where the ray meets
the circle.  This place moves out by a factor of at least four with each widening of `a`, and one short move increases the distance to the column of `b` by at
most a third.  So one robot can serve one ray only a bounded number of times.  Not covered: how long a robot on the ray can stay,
and many short moves in one epoch.  New robots outside come only from false semicircles; `false_depth` and `quarter` are for this.

**This argument alone does not give a linear bound.**  It counts the widenings of one end while the other stays.  BY HAND, for true views
and no end that goes inside: call a maximal series of widenings of the same end a phase.  (1) When the other end widens, the robot
that caused the last widening is in the disc for good (`settled_two`, `inDisc_wider`), so there are at most `n + 1` phases.
(2) In a phase a robot that hides somebody inside from an end is strictly inside (`hider_inside`), and after the first widening of the
phase later landings hide no older robot (`later_deeper`).  So robots that wait are set free one after the other, and a robot that
landed serves the ray again only after its distance to the column of the end grew fourfold (`ray_circle`).  This gives `O(n)` for a phase,
if a robot makes only a bounded number of short moves between two widenings (not proved).  Together only `O(n ^ 2)`.

**Can many robots line up again for a later phase?**  Not if the columns inside stay where `second_series` asks for them.  A robot `w` that
hides `d` from the blind end `e` is on the way from `e` to `d` and in the disc.  So if `d` is still outside after the distance of the ends grew by a
factor `λ`, then `w` is more than `λ` times nearer to the column of `e` than `d` (`blind_hider`).  But `e` went out itself in the phase before, by at
least three times the old distance, so all columns are about equally far from it (`widening_compact`).  Hence from the first round
in which `e` is active and blind, one widening of `f` settles `d`.  BY HAND: a phase after the first then has only a bounded number of
epochs with a widening, so all later phases together have `O(n)`, and with `O(n)` for the first phase the bound is linear.
**The range of the columns is proved for moves off the circle** (`columns_far`): a robot that sees one end only, stays, since the ends of
its view are not level; one that sees both goes towards the middle, so it keeps away from the near end, and a robot in the
far half still has a third of the distance after its move.  So `later_series` needs no range of the columns, and that `d` stays is
proved too, for a robot that sees an end.  Other short moves, on the circle or with false views, cost one widening each at most
(`later_count`).  **Not proved for this:** (1) a bound on the number of these moves in the first epoch of a series, in the sum over all
series; (2) long moves (`longs`), and that `d` stays when it sees neither end (`blind_pair` narrows this: `d` then moves only on
the level of, or inside the disc over, a level pair of robots in its sight, one on each side; `mirror_pair_cap` gives such a pair for a
place outside the disc, and by #7151 this happens in a run); (3) the first phase, where the columns are
arbitrary and `blind_bound` alone gives only the logarithm of their ratio; (4) robots on the level of the ends, and ends that go inside.
The case to fear is a robot that sees a complete semicircle, since `d` is hidden from it, and goes to the first grid place beside the blind
end: this place is nearer to the column of `e` than the middle by a factor of the order of `(n m) ^ 2`, `m` the number of colours.

## Tests (scratch programs, 1500 bits, equality to 250 digits; the family with 3000 bits; **not exact arithmetic**)

`ownscratch/lane7/t7091`: `fam.py` (the family) and `srch7.py`, the adversary of #7046 that remembers the past, with starts on many
scales, 240 seconds for each `n`.  Largest number in one run:

| robots | 4 | 5 | 6 | 7 | 8 | 10 |
|---|---|---|---|---|---|---|
| epochs in which an end moves | 3 | 5 | 6 | 7 | 7 | 9 |
| quiet epochs | 3 | 4 | 5 | 8 | 6 | 8 |

All 323735 runs come to the goal, without a collision.  With the old starts the same program finds only `2` for `n = 7`.  The grid replay of #7040
finds 8 bad runs on the fourth revision and none on the fifth; the search with many scales did not find that fault of the fourth
revision (4 robots, 120 seconds).  For ten robots there are 8243 runs, so this is weak evidence.

`ownscratch/lane2/t7091/phase.py`: the same search, which also logs the side of each widening, 200 seconds for each `n` from 5 to 8.  In a run
between two climbs or moves inside there are at most 3 phases; the first has up to 11 rounds with a widening, a later one at most 3, for each
of these `n`.  This counts rounds, not epochs.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveWidenings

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

noncomputable section

open Classical

/-! ## Behind a robot of the circle -/

section Ray

/-- **A ray that leaves the disc below the level comes out beyond the end.**  `(xi, yi)` and `(xw, yw)` are on the circle with
the centre `(k, L)`, the first strictly below the level `L`, the second not above it and on the segment from the first to
`(xc, yc)`.  If `(xc, yc)` is above the level and further left than the first place, it is left of the whole circle. -/
theorem ray_exit {k r L xi yi xw yw xc yc τ : ℝ} (t0 : 0 < τ)
    (hi : (xi - k) ^ 2 + (yi - L) ^ 2 = r ^ 2) (hw : (xw - k) ^ 2 + (yw - L) ^ 2 = r ^ 2) (hx : xw = xi + τ * (xc - xi))
    (hy : yw = yi + τ * (yc - yi)) (h1 : yi < L) (h2 : yw ≤ L) (h3 : L < yc) (h4 : xc < xi) : xc < k - r := by
  by_contra hno
  push Not at hno
  have hd : 0 < yc - yi := by linarith
  set s := (L - yi) / (yc - yi) with hs
  have hsd : s * (yc - yi) = L - yi := div_mul_cancel₀ _ hd.ne'
  have s1 : s < 1 := by rw [hs, div_lt_one hd]; linarith
  have hts : τ ≤ s := by rw [hs, le_div_iff₀ hd]; linarith
  have s0 : 0 < s := t0.trans_le hts
  have hxi : xi ≤ k + r := by nlinarith [sq_nonneg (yi - L)]
  have hB : τ * ((xc - xi) ^ 2 + (yc - yi) ^ 2) + 2 * ((xi - k) * (xc - xi) + (yi - L) * (yc - yi)) = 0 := by
    have : τ * (τ * ((xc - xi) ^ 2 + (yc - yi) ^ 2) + 2 * ((xi - k) * (xc - xi) + (yi - L) * (yc - yi))) = 0 := by
      rw [hx, hy] at hw; linear_combination hw - hi
    exact (mul_eq_zero.1 this).resolve_left t0.ne'
  have hP : r ^ 2 ≤ (xi + s * (xc - xi) - k) ^ 2 := by
    have e : (xi + s * (xc - xi) - k) ^ 2 + (yi + s * (yc - yi) - L) ^ 2 - r ^ 2 =
        s * (s - τ) * ((xc - xi) ^ 2 + (yc - yi) ^ 2) := by linear_combination hi + s * hB
    have e2 : yi + s * (yc - yi) - L = 0 := by rw [hsd]; ring
    rw [e2] at e
    have : 0 ≤ s * (s - τ) * ((xc - xi) ^ 2 + (yc - yi) ^ 2) :=
      mul_nonneg (mul_nonneg s0.le (by linarith)) (by positivity)
    linarith
  have g1 : k - r < xi + s * (xc - xi) := by nlinarith
  have g2 : xi + s * (xc - xi) < k + r := by nlinarith
  nlinarith

variable {n : ℕ} {p : Config n} {i a b c : Fin n}

theorem radius_of (hab : p a 0 < p b 0) : radius (p a) (p b) = (p b 0 - p a 0) / 2 := by
  unfold radius; rw [abs_of_pos (by linarith)]

/-- **A hidden robot above the level is beyond the circle**: robot `i` is strictly below the level of `a` and `b` on the circle
over them and sees only robots of this circle, none of them above the level.  Then a robot above the level and further left
than `i` is left of `a`, and one further right is right of `b`. -/
theorem high_beyond (hp : Function.Injective p) (hab : p a 0 < p b 0) (hA : AllOn p i a b)
    (h1 : p i 1 < p a 1) (h2 : ∀ j, j ≠ i → SeesOpaque p i j → p j 1 ≤ p a 1) (hc : p a 1 < p c 1) :
    (p c 0 < p i 0 → p c 0 < p a 0) ∧ (p i 0 < p c 0 → p b 0 < p c 0) := by
  have hci : c ≠ i := fun h => by rw [h] at hc; exact lt_asymm hc h1
  obtain ⟨w, w1, -, ⟨t, t0, -, e0, e1⟩, w3⟩ := StageInside.nearest hp fun h => absurd (h2 c hci h) (not_le.2 hc)
  have hi := hA.1
  have hw := hA.2 w w1 w3
  have hr := radius_of hab
  unfold OnCirc at hi hw
  constructor
  · intro h
    have := ray_exit t0 hi hw e0 e1 h1 (h2 w w1 w3) hc h
    rw [hr] at this; unfold midX at this; linarith
  · intro h
    have := ray_exit (k := -midX (p a) (p b)) (xi := -p i 0) (xw := -p w 0) (xc := -p c 0) t0
      (by rw [← hi]; ring) (by rw [← hw]; ring) (by rw [e0]; ring) e1 h1 (h2 w w1 w3) hc (by linarith)
    rw [hr] at this; unfold midX at this; linarith

end Ray

/-! ## The front is never lost, for every step rule -/

section Front

variable {n : ℕ} {p q : Config n} {σ : Set (Fin n)} {o : ℝ} {e i j : Fin n}

/-- **What a long move must respect**: seen from the side `o`, robot `i` goes, below the level of `u` and `v`, to a column
strictly between them, and every robot above this level that is further in than `i` is further in than `v`. -/
def Sharp (p q : Config n) : Prop := ∀ i ∈ longs p q, ∀ o : ℝ, o = 1 ∨ o = -1 → ∃ u v, p u 1 = p v 1 ∧ p i 1 < p u 1 ∧
  o * p i 0 < o * p u 0 ∧ o * p v 0 < o * q i 0 ∧ ∀ c, p u 1 < p c 1 → o * p c 0 < o * p i 0 → o * p c 0 < o * p v 0

/-- A robot of the front ends the round further out than the old places of all robots above the end. -/
theorem keep_out (R : Round σ p q) (hS : Sharp p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1)
    (he : Outer o p e) (hi : i ∈ front o p) {c : Fin n} (hc : p e 1 < p c 1) :
    o * p c 0 < o * q i 0 ∧ ∀ j, j ∉ longs p q → o * p j 0 ≤ o * p c 0 → o * q j 0 < o * q i 0 := by
  rw [mem_front he] at hi
  by_cases hl : i ∈ longs p q
  · obtain ⟨u, v, -, -, h2, h3, h4⟩ := hS i hl o ho
    have hu : p u 1 ≤ p e 1 := not_lt.1 fun h => lt_asymm h2 (hi u h)
    have h5 := h4 c (by linarith) (hi c hc)
    refine ⟨h5.trans h3, fun j hj hjc => ?_⟩
    have := (R.tame hb hd hj) o ho v (by linarith)
    linarith
  · have ti := R.tame hb hd hl
    exact ⟨ti.above ho (hi c hc), fun j hj hjc => (R.tame hb hd hj).order ti ho (hjc.trans_lt (hi c hc))⟩

/-- Who is above the end after the round is further in than `i`, if `i` keeps out of the way of the robots above the new place
of the end. -/
theorem above_in (R : Round σ p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e)
    (h : ∀ c, q e 1 < p c 1 → o * p c 0 < o * q i 0 ∧ ∀ j, j ∉ longs p q → o * p j 0 ≤ o * p c 0 → o * q j 0 < o * q i 0) :
    ∀ j, q e 1 < q j 1 → o * q j 0 < o * q i 0 := by
  intro j hj
  have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
  by_cases hlj : j ∈ longs p q
  · obtain ⟨c, -, h1, h2⟩ := R.long ho hlj
    exact h2.trans (h c (by linarith)).1
  · rcases R.lift hb hd ho he hje with h1 | ⟨c, h1, h2⟩
    · exact (h j (by linarith)).2 j hlj le_rfl
    · exact (h c (by linarith)).2 j hlj h1

/-- **No robot leaves the front**, unless an end goes inside. -/
theorem front_keep (R : Round σ p q) (hS : Sharp p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1)
    (he : Outer o p e) : front o p ⊆ front o q := fun _ hi =>
  (mem_front (R.outer hb hd ho he)).2 (above_in R hb hd ho he fun _ hc =>
    keep_out R hS hb hd ho he hi ((R.end_up hb hd ho he).2.1.trans_lt hc))

/-- **A climb brings a new robot into the front.** -/
theorem front_grow (R : Round σ p q) (hS : Sharp p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1)
    (he : Outer o p e) (hs : e ∈ σ) (hov : Over p e) : (front o p).card < (front o q).card := by
  suffices h : ∃ l, l ∉ front o p ∧ l ∈ front o q by
    obtain ⟨l, h1, h2⟩ := h
    exact Finset.card_lt_card ⟨front_keep R hS hb hd ho he, fun h => h1 (h h2)⟩
  obtain ⟨h1, -, h3⟩ := R.climb o e ho hb he hs hov
  have hq := R.outer hb hd ho he
  have hup := (R.end_up hb hd ho he).2.1
  obtain ⟨j0, hj0⟩ := hov
  obtain ⟨l, hl, hm⟩ := (Finset.univ.filter fun j => p e 1 < p j 1).exists_max_image (fun j => o * p j 0)
    ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0⟩⟩
  have hl := (Finset.mem_filter.1 hl).2
  replace hm : ∀ k, p e 1 < p k 1 → o * p k 0 ≤ o * p l 0 := fun k hk =>
    hm k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)
  by_cases hc : p l 0 = p e 0
  · refine ⟨e, fun h => ?_, (mem_front hq).2 fun j hj => ?_⟩
    · have := (mem_front he).1 h l hl
      rw [hc] at this; exact lt_irrefl _ this
    · have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
      rcases R.inner hb hd ho he hje with h | ⟨h, -, h2⟩
      · exact h
      · rw [h2, h]; exact h1
  · have hll : l ∉ longs p q := fun h => by
      obtain ⟨u, v, -, h4, h5, -⟩ := hS l h o ho
      exact absurd (hm u (hl.trans h4)) (not_le.2 h5)
    have tl := R.tame hb hd hll
    refine ⟨l, fun h => lt_irrefl _ ((mem_front he).1 h l hl), (mem_front hq).2 (above_in R hb hd ho he fun c hc' => ?_)⟩
    have h4 : p e 1 < p c 1 := by linarith
    have key : o * p c 0 < o * p l 0 := by
      refine lt_of_le_of_ne (hm c h4) fun h5 => ?_
      have h6 : p c 0 = p l 0 := by rcases ho with rfl | rfl <;> linarith
      exact absurd (h3 c h4 (by rw [h6]; exact hc) fun k hk => by rw [h5]; exact hm k hk) (not_le.2 hc')
    exact ⟨tl.above ho key, fun j hj hjc => (R.tame hb hd hj).order tl ho (hjc.trans_lt key)⟩

/-- **The potential of #7090 loses nothing in a round in which no end goes inside**, and grows with every climb. -/
theorem loss_zero (R : Round σ p q) (hS : Sharp p q) (hp : Function.Injective p) (hb : Broad p) (hd : ¬ Departure p q) :
    loss σ p q = 0 := by
  obtain ⟨i0, -, -⟩ := id hb
  obtain ⟨b, hB⟩ := exists_outer hp i0 (o := 1) (Or.inl rfl)
  obtain ⟨a, hA⟩ := exists_outer hp i0 (o := -1) (Or.inr rfl)
  have h1 := Finset.card_le_card (front_keep R hS hb hd (Or.inl rfl) hB)
  have h2 := Finset.card_le_card (front_keep R hS hb hd (Or.inr rfl) hA)
  unfold loss pot
  split_ifs with h
  · obtain ⟨o, e, rfl | rfl, he, hs, hov⟩ := h
    · have := front_grow R hS hb hd (Or.inl rfl) he hs hov; omega
    · have := front_grow R hS hb hd (Or.inr rfl) he hs hov; omega
  · omega

/-- **An end that goes inside stays on its own side** of the middle between itself and a robot of its level. -/
def Halves (p q : Config n) : Prop := ∀ o e, (o = 1 ∨ o = -1) → Outer o p e → o * q e 0 < o * p e 0 →
  ∃ c, (o * p e 0 + o * p c 0) / 2 < o * q e 0

/-- **The robots do not come into one column**, also from level ends. -/
theorem broad_next (hH : Halves p q) (hp : Function.Injective p) (hb : Broad p) : Broad q := by
  obtain ⟨i0, -, -⟩ := id hb
  obtain ⟨b, hB⟩ := exists_outer hp i0 (o := 1) (Or.inl rfl)
  obtain ⟨a, hA⟩ := exists_outer hp i0 (o := -1) (Or.inr rfl)
  have hab := hb.ends_ne hA hB
  have h1 : q a 0 < (p a 0 + p b 0) / 2 := by
    by_cases h : -1 * q a 0 < -1 * p a 0
    · obtain ⟨c, hc⟩ := hH (-1) a (Or.inr rfl) hA h
      linarith [hB.le c]
    · linarith
  have h2 : (p a 0 + p b 0) / 2 < q b 0 := by
    by_cases h : 1 * q b 0 < 1 * p b 0
    · obtain ⟨c, hc⟩ := hH 1 b (Or.inl rfl) hB h
      linarith [hA.le c]
    · linarith
  exact ⟨a, b, h1.trans h2⟩

/-- An end on the highest level goes further out: a **widening**. -/
def WideRound (p q : Config n) : Prop := ∃ o e, (o = 1 ∨ o = -1) ∧ Outer o p e ∧ ¬ Over p e ∧ o * p e 0 < o * q e 0

/-- **A move of an end is a climb, a widening, or it goes inside.** -/
theorem end_moves (R : Round σ p q) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (h : q e ≠ p e) :
    ClimbRound σ p ∨ WideRound p q ∨ Departure p q := by
  by_cases hov : Over p e
  · exact Or.inl ⟨o, e, ho, he, by by_contra hs; exact h (R.idle e hs), hov⟩
  · rcases R.top o e ho hb he hov with h1 | ⟨h1, -⟩ | h1
    · exact absurd h1 h
    · exact Or.inr (Or.inl ⟨o, e, ho, he, hov, h1⟩)
    · exact Or.inr (Or.inr ⟨o, e, ho, he, h1.1⟩)

end Front

/-! ## Counting the epochs, for every step rule -/

section Count

variable {n : ℕ} {p : ℕ → Config n} {σ : RoundSchedule (Fin n)} {s T N : ℕ} {t u : ℕ → ℕ}

/-- `N` disjoint epochs `[t i, u i)`, one after the other. -/
def Epochs (σ : RoundSchedule (Fin n)) (N : ℕ) (t u : ℕ → ℕ) : Prop :=
  ∀ i, i < N → RoundEpoch σ (t i) (u i) ∧ u i ≤ t (i + 1)

theorem Epochs.mono (hE : Epochs σ N t u) {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) : t i ≤ t j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans ((hE j (by omega)).1.1.trans (hE j (by omega)).2)

/-- **Disjoint epochs with a round of a kind are not more than such rounds.** -/
theorem epochs_card (hE : Epochs σ N t u) (K : ℕ → Prop) :
    ((Finset.range N).filter fun i => ∃ r, t i ≤ r ∧ r < u i ∧ K r).card ≤ ((Finset.Ico (t 0) (t N)).filter K).card := by
  have key : ∀ i, i ∈ (Finset.range N).filter (fun i => ∃ r, t i ≤ r ∧ r < u i ∧ K r) → ∃ r, t i ≤ r ∧ r < u i ∧ K r :=
    fun i hi => (Finset.mem_filter.1 hi).2
  choose! f hf using key
  refine Finset.card_le_card_of_injOn f (fun i hi => ?_) fun i hi j hj hij => ?_
  · obtain ⟨h1, h2, h3⟩ := hf i hi
    have hN := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨(hE.mono (Nat.zero_le i) hN.le).trans h1,
      h2.trans_le ((hE i hN).2.trans (hE.mono hN le_rfl))⟩, h3⟩)
  · obtain ⟨a1, a2, -⟩ := hf i hi
    obtain ⟨b1, b2, -⟩ := hf j hj
    have hi := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hj := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    rcases lt_trichotomy i j with h | h | h
    · have := hE.mono (i := i + 1) (j := j) h hj.le; have := (hE i hi).2; omega
    · exact h
    · have := hE.mono (i := j + 1) (j := i) h hi.le; have := (hE j hj).2; omega

/-- **What the ends that go inside cost** from round `s` to `T - 1`: their rounds, and what the potential loses in them. -/
def leaveCost (σ : RoundSchedule (Fin n)) (p : ℕ → Config n) (s T : ℕ) : ℕ :=
  ∑ r ∈ departures p s T, (loss (σ r) (p r) (p (r + 1)) + 1)

/-- All losses are in the rounds in which an end goes inside. -/
theorem losses_eq (hp : ∀ r, Function.Injective (p r)) (hR : ∀ r, Round (σ r) (p r) (p (r + 1)))
    (hS : ∀ r, Sharp (p r) (p (r + 1))) (hb : ∀ r, s ≤ r → r < T → Broad (p r)) :
    losses σ p s T + (departures p s T).card = leaveCost σ p s T := by
  unfold leaveCost
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  unfold losses departures
  refine (Finset.sum_filter_of_ne fun r hr h => ?_).symm
  by_contra hd
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
  exact h (loss_zero (hR r) (hS r) (hp r) (hb r h1 h2) hd)

/-- An epoch in which an extreme robot moves. -/
def Moving (p : ℕ → Config n) (t u : ℕ) : Prop := ∃ r, t ≤ r ∧ r < u ∧ ∃ e, Extreme (p r) e ∧ p (r + 1) e ≠ p r e

theorem extreme_outer {q : Config n} {e : Fin n} (h : Extreme q e) : ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ Outer o q e := by
  rcases h with h | h
  · exact ⟨-1, Or.inr rfl, fun j hj => (h j hj).imp (fun h => by linarith) id⟩
  · exact ⟨1, Or.inl rfl, fun j hj => (h j hj).imp (fun h => by linarith) id⟩

/-- **The epochs in which an end moves**: at most `2 n`, the cost of the ends that go inside, and the epochs with a widening. -/
theorem moving_le (hp : ∀ r, Function.Injective (p r)) (hR : ∀ r, Round (σ r) (p r) (p (r + 1)))
    (hS : ∀ r, Sharp (p r) (p (r + 1))) (hE : Epochs σ N t u) (hb : ∀ r, t 0 ≤ r → r < t N → Broad (p r)) :
    ((Finset.range N).filter fun i => Moving p (t i) (u i)).card ≤ 2 * n + leaveCost σ p (t 0) (t N) +
      ((Finset.range N).filter fun i => ∃ r, t i ≤ r ∧ r < u i ∧ WideRound (p r) (p (r + 1))).card := by
  have h1 := epochs_card hE fun r => ClimbRound (σ r) (p r)
  have h2 := epochs_card hE fun r => Departure (p r) (p (r + 1))
  have h3 := climbs_le (σ := σ) (p := p) (hE.mono (Nat.zero_le N) le_rfl)
  have h4 := losses_eq hp hR hS hb
  have h5 := pot_le (p (t N))
  have h6 : ((Finset.range N).filter fun i => Moving p (t i) (u i)) ⊆
      (((Finset.range N).filter fun i => ∃ r, t i ≤ r ∧ r < u i ∧ ClimbRound (σ r) (p r)) ∪
        (Finset.range N).filter fun i => ∃ r, t i ≤ r ∧ r < u i ∧ Departure (p r) (p (r + 1))) ∪
        (Finset.range N).filter fun i => ∃ r, t i ≤ r ∧ r < u i ∧ WideRound (p r) (p (r + 1)) := by
    intro i hi
    obtain ⟨hN, r, h1, h2, e, he, hne⟩ := Finset.mem_filter.1 hi
    have hN' := Finset.mem_range.1 hN
    obtain ⟨o, ho, he⟩ := extreme_outer he
    have hbr := hb r ((hE.mono (Nat.zero_le i) hN'.le).trans h1)
      (h2.trans_le ((hE i hN').2.trans (hE.mono hN' le_rfl)))
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases end_moves (hR r) hbr ho he hne with h | h | h
    · exact Or.inl (Or.inl ⟨hN, r, h1, h2, h⟩)
    · exact Or.inr ⟨hN, r, h1, h2, h⟩
    · exact Or.inl (Or.inr ⟨hN, r, h1, h2, h⟩)
  have h7 := (Finset.card_le_card h6).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h8 : ((Finset.Ico (t 0) (t N)).filter fun r => Departure (p r) (p (r + 1))) = departures p (t 0) (t N) := rfl
  rw [h8] at h2
  omega

end Count

/-! ## The rounds of the fifth revision -/

section Five

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {i a b : Fin n} {χ : Choice}

/-- In the frame of a robot `i` that sees only robots of the circle over `a` and `b`, these two are the ends in sight. -/
theorem ends_of_allOn (hq : Function.Injective q) (hl : q a 1 = q b 1) (ha : q a 0 < q i 0) (hb : q i 0 < q b 0)
    (hA : AllOn q i a b) : q a ∈ (globalView col q i).image Prod.fst ∧ q b ∈ (globalView col q i).image Prod.fst ∧
      leftEnd ((globalView col q i).image Prod.fst) = q a ∧ rightEnd ((globalView col q i).image Prod.fst) = q b := by
  obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
  have hab := ha.trans hb
  have ia : a ≠ i := fun h => by rw [h] at ha; exact lt_irrefl _ ha
  have ib : b ≠ i := fun h => by rw [h] at hb; exact lt_irrefl _ hb
  have sa := mem_vis (col := col).2 ⟨a, ia, long_sees_circ hq hA.1 hA.2 ca ia, rfl⟩
  have sb := mem_vis (col := col).2 ⟨b, ib, long_sees_circ hq hA.1 hA.2 cb ib, rfl⟩
  have hr := radius_of hab
  have on : ∀ y ∈ (globalView col q i).image Prod.fst, (y 0 - midX (q a) (q b)) ^ 2 + (y 1 - q a 1) ^ 2 =
      ((q b 0 - q a 0) / 2) ^ 2 := fun y hy => by
    obtain ⟨j, j1, j2, rfl⟩ := mem_vis.1 hy
    have := hA.2 j j1 j2
    unfold OnCirc at this; rw [hr] at this; exact this
  unfold midX at on
  refine ⟨sa, sb, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := left_mem ⟨_, sa⟩
    have h3 := on _ h1
    have h4 := h2 _ sa
    set y := leftEnd ((globalView col q i).image Prod.fst)
    have h5 : y 0 = q a 0 := le_antisymm h4 (by nlinarith [sq_nonneg (y 1 - q a 1)])
    rw [h5] at h3
    have h6 : (y 1 - q a 1) ^ 2 = 0 := by linear_combination h3
    exact P_ext h5 (by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h6])
  · obtain ⟨h1, h2⟩ := right_mem ⟨_, sa⟩
    have h3 := on _ h1
    have h4 := h2 _ sb
    set y := rightEnd ((globalView col q i).image Prod.fst)
    have h5 : y 0 = q b 0 := le_antisymm (by nlinarith [sq_nonneg (y 1 - q a 1)]) h4
    rw [h5] at h3
    have h6 : (y 1 - q a 1) ^ 2 = 0 := by linear_combination h3
    exact P_ext h5 (by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h6])

/-- **Who sees a robot above the level of its circle, or is not below it, stays.** -/
theorem high_stays (hq : Function.Injective q) (hl : q a 1 = q b 1) (ha : q a 0 < q i 0) (hb : q i 0 < q b 0)
    (hA : AllOn q i a b) (h : q a 1 ≤ q i 1 ∨ ∃ j, j ≠ i ∧ SeesOpaque q i j ∧ q a 1 < q j 1) :
    rule5By χ (q i) (globalView col q i) = q i := by
  obtain ⟨sa, sb, e1, e2⟩ := ends_of_allOn (col := col) hq hl ha hb hA
  have hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h _ sa with h | h <;> linarith
    · rcases h _ sb with h | h <;> linarith
  have hne : q i 1 ≠ q a 1 := fun h => by
    have h1 := hA.1
    unfold OnCirc at h1
    rw [radius_of (ha.trans hb), h] at h1; unfold midX at h1
    nlinarith
  unfold rule5By
  rw [ite_eq_right hT, e1, e2]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, ha.trans hb⟩), ite_eq_right hne]
  refine ite_eq_left (h.imp (fun h => lt_of_le_of_ne h hne.symm) ?_)
  rintro ⟨j, j1, j2, j3⟩
  exact ⟨q j, mem_vis.2 ⟨j, j1, j2, rfl⟩, fun h => by rw [h] at j3; exact lt_irrefl _ j3,
    fun h => by rw [h, hl] at j3; exact lt_irrefl _ j3, j3.le⟩

/-- **A round of the fifth revision is sharp**, for every choice, whoever is hidden. -/
theorem sharp5 (hχ : Chooser χ) (hp : Function.Injective p) {σ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : Sharp p (step5 χ n m col σ s p) := by
  intro i hi
  have R := round5 (col := col) hχ hp (σ := σ) hs
  obtain ⟨-, h1, h2, r, hr, h3⟩ := Finset.mem_filter.1 hi
  have hne : step5 χ n m col σ s p i ≠ p i := fun h => by
    rw [h, sub_self, abs_zero] at h3; linarith [abs_pos.2 (sub_ne_zero.2 hr)]
  have hσ : i ∈ σ := by by_contra h; exact hne (R.idle i h)
  have e : step5 χ n m col σ s p i = Program.flip (s i) (rule5By χ (fl (s i) p i) (globalView col (fl (s i) p) i)) := by
    rw [← dest5 (hs i)]; exact ite_eq_left hσ
  cases R.mid i h1 h2 with
  | stay h => exact absurd h hne
  | short h _ _ => exact absurd (h r hr) (not_lt.2 h3)
  | long a b hl ha hb xa xb _ hA =>
    have low : ¬ (p a 1 ≤ p i 1 ∨ ∃ j, j ≠ i ∧ SeesOpaque p i j ∧ p a 1 < p j 1) := fun h => by
      refine hne ?_
      have hv : ∀ j, SeesOpaque (fl (s i) p) i j ↔ SeesOpaque p i j := fun j => sees_flip (hs i) p i j
      have : rule5By χ (fl (s i) p i) (globalView col (fl (s i) p) i) = fl (s i) p i := by
        rcases hs i with h' | h' <;> rw [h'] at hv ⊢
        · rw [fl_one]; exact high_stays hp hl ha hb hA h
        · refine high_stays (a := b) (b := a) (fl_inj (Or.inr rfl) hp) ?_ ?_ ?_ (allOn_flip ?_ ?_) ?_
          · simp only [flip_one']; exact hl.symm
          · simp only [flip_zero']; linarith
          · simp only [flip_zero']; linarith
          · simp only [flip_one']; exact hl
          · have e : fl (-1) (fl (-1) p) = p := by funext j; exact Program.flip_flip (Or.inr rfl) _
            rw [e]; exact hA
          · simp only [flip_one', hv]; rw [← hl]; exact h
      rw [e, this]; exact Program.flip_flip (hs i) _
    push Not at low
    obtain ⟨l1, l2⟩ := low
    have hab := ha.trans hb
    rintro o (rfl | rfl)
    · exact ⟨b, a, hl.symm, by rw [← hl]; exact l1, by linarith, by linarith, fun c h4 h5 => by
        have := (high_beyond hp hab hA l1 l2 (c := c) (by rw [hl]; exact h4)).1 (by linarith); linarith⟩
    · exact ⟨a, b, hl, l1, by linarith, by linarith, fun c h4 h5 => by
        have := (high_beyond hp hab hA l1 l2 (c := c) h4).2 (by linarith); linarith⟩

/-- A grid place of the own half, in the plane. -/
theorem grid_half (hm : 0 < m) {D : View m} {a b z : P} (S : Finset P) (hab : a 0 < b 0) {o : ℝ} (ho : o = 1 ∨ o = -1) :
    o * midX a b < o * perform3 D a b z S (.go ((chart D).grid o (freeIdx (chart D) o))) 0 := by
  have hR := radius_pos' hab
  obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := chart D) hm o
  obtain ⟨e, he, w, h0, h1, h2⟩ := target_grid (E := chart D) hm ho f1 f2.le
  have ha := RevisedThree.alpha_bounds (D := chart D) hm
  have hp := Real.pi_pos
  have g0 : 0 < (freeIdx (chart D) o : ℝ) * (chart D).alpha :=
    mul_pos (by exact_mod_cast f1) (by linarith [ha.1])
  have g1 : (freeIdx (chart D) o : ℝ) * (chart D).alpha < Real.pi / 2 := by
    have hf : (freeIdx (chart D) o : ℝ) < (chart D).I := by exact_mod_cast f2
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hf (by linarith [ha.1])) ?_
    exact (StageGrid.grid_ang (D := chart D) hm le_rfl).2
  have eg : (chart D).grid o (freeIdx (chart D) o) = polar o ((freeIdx (chart D) o : ℝ) * (chart D).alpha) 1 := rfl
  obtain ⟨w', k1, k2, k3, k4⟩ : ∃ w' : ℝ, warp D ((freeIdx (chart D) o : ℝ) * (chart D).alpha) = w' ∧ 0 < w' ∧
      w' ≤ Real.pi / 2 ∧ w' ≠ Real.pi / 2 := by
    obtain ⟨b1, b2⟩ := ThreeGrid.warp_bounds (D := D) hm g0 g1.le
    refine ⟨_, rfl, b1, b2, fun h => ?_⟩
    have q1 : (((freeIdx (chart D) o : ℚ) / (2 * (chart D).I) : ℚ) : ℝ) * Real.pi =
        (freeIdx (chart D) o : ℝ) * (chart D).alpha := by unfold View.alpha; push_cast; ring
    obtain ⟨-, -, -, -, h5⟩ := warp_rat (D := D) hm (q := (freeIdx (chart D) o : ℚ) / (2 * (chart D).I))
      (by rw [q1]; exact g0) (by rw [q1]; exact g1.le)
    rw [q1, h, unwarp_half hm] at h5
    linarith
  show o * midX a b < o * (Program.perform a b z S (.go (bend (warp D) ((chart D).grid o (freeIdx (chart D) o)))) 0)
  rw [eg, bend_polar (warp_half hm) ho g0 g1.le, k1]
  have hc : 0 < Real.cos w' := Real.cos_pos_of_mem_Ioo ⟨by linarith, lt_of_le_of_ne k3 k4⟩
  have e3 : Program.perform a b z S (.go (polar o w' 1)) 0 = midX a b + radius a b * (o * 1 * Real.cos w') := by
    simp [Program.perform, polar]
  rw [e3]
  have : 0 < radius a b * Real.cos w' := mul_pos hR hc
  rcases ho with rfl | rfl <;> nlinarith

/-- **An end that goes inside stays in its own half**, in its frame. -/
theorem end_half (hm : 0 < m) (hq : Function.Injective q) {o : ℝ} {e : Fin n}
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hS : ((globalView col q e).image Prod.fst).Nonempty)
    (h : o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 < o * q e 0) :
    ∃ c, (o * q e 0 + o * q c 0) / 2 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 := by
  have hown := own_not (col := col) (i := e) hq
  have hsp := span_pos hown hS
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hL0 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 < q e 0 := by
    have := Distinct.lowOf_le hz fun y : P => y 0
    show lowOf _ _ - _ * _ < _
    simp only at this; linarith
  have hR0 : q e 0 < farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
    have := Distinct.le_highOf hz fun y : P => y 0
    show _ < highOf _ _ + _ * _
    simp only at this; linarith
  unfold endRule5 at h ⊢
  rcases hT with ⟨rfl, hT⟩ | ⟨rfl, hT, hT'⟩
  · simp only [ite_eq_left hT] at h ⊢
    split_ifs at h ⊢ with c1 c2
    · linarith
    · unfold endDest3 at h ⊢
      split_ifs at h ⊢ with d
      · obtain ⟨hbS, -⟩ := right_mem hS
        obtain ⟨b, -, -, hb⟩ := mem_vis.1 hbS
        have hab : q e 0 < q b 0 := by
          rw [hb]; rcases hT _ hbS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (c1.1 _ hbS)
        rw [← hb]
        refine ⟨b, lt_of_eq_of_lt ?_ (grid_half hm _ hab (Or.inr rfl))⟩
        unfold midX; ring
      · exact absurd h (lt_irrefl _)
    · linarith
  · simp only [ite_eq_right hT'] at h ⊢
    split_ifs at h ⊢ with c1 c2
    · linarith
    · unfold endDest3 at h ⊢
      split_ifs at h ⊢ with d
      · obtain ⟨haS, -⟩ := left_mem hS
        obtain ⟨a, -, -, ha⟩ := mem_vis.1 haS
        have hab : q a 0 < q e 0 := by
          rw [ha]; rcases hT _ haS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (c1.1 _ haS)
        rw [← ha]
        refine ⟨a, lt_of_eq_of_lt ?_ (grid_half hm _ hab (Or.inl rfl))⟩
        unfold midX; ring
      · exact absurd h (lt_irrefl _)
    · linarith

/-- **An end of the fifth revision that goes inside stays in its own half**, for every choice. -/
theorem halves5 (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) {σ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : Halves p (step5 χ n m col σ s p) := by
  intro o e ho he h
  have R := round5 (col := col) hχ hp (σ := σ) hs
  have hσ : e ∈ σ := by by_contra h'; rw [R.idle e h'] at h; exact lt_irrefl _ h
  have hq := fl_inj (hs e) hp
  have hv : ((o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
      (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧
        ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst))) := by
    have h := outer_fl (hs e) he
    rcases (sg_mul (hs e) ho).1 with h1 | h1
    · rw [h1] at h
      refine Or.inr ⟨h1, (term_iff hq).2.2 h, fun h' => ?_⟩
      have h2 := (term_iff hq).1.1 h'
      obtain ⟨i, j, hij⟩ := hb
      have a1 := h.le i; have a2 := h.le j; have a3 := h2.le i; have a4 := h2.le j
      simp only [flip_zero'] at a1 a2 a3 a4
      rcases hs e with e' | e' <;> rw [e'] at a1 a2 a3 a4 <;> linarith
    · rw [h1] at h
      exact Or.inl ⟨h1, (term_iff hq).1.2 h⟩
  have hne : ((globalView col (fl (s e) p) e).image Prod.fst).Nonempty := by
    obtain ⟨i, j, h⟩ := hb
    obtain ⟨k, hk⟩ : ∃ k, k ≠ e := by
      by_cases h' : i = e
      · exact ⟨j, fun h2 => by rw [h', h2] at h; exact lt_irrefl _ h⟩
      · exact ⟨i, h'⟩
    obtain ⟨y, hy, -⟩ := ray_vis (col := col) hq hk
    exact ⟨y, hy⟩
  have e1 : step5 χ n m col σ s p e = Program.flip (s e) (endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e)
      ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have : step5 χ n m col σ s p e = Program.flip (s e) (rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
      rw [← dest5 (hs e)]; exact ite_eq_left hσ
    rw [this]; unfold rule5By
    rw [ite_eq_left (hv.imp (fun h => h.2) fun h => h.2.1)]
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  rw [e1, e3] at h
  obtain ⟨c, hc⟩ := end_half (col e).pos hq hv hne (by rw [flip_zero', e2]; exact h)
  rw [flip_zero', flip_zero', e2, e2] at hc
  exact ⟨c, by rw [e1, e3]; exact hc⟩

end Five

/-! ## Runs of the fifth revision -/

section Runs

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} {χ : Choice} {s T : ℕ}

theorem run_sharp (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (t : ℕ) : Sharp (p t) (p (t + 1)) := by
  obtain ⟨s, hs, e⟩ := hr.step t
  rw [e]; exact sharp5 hχ (hr.inj t) hs

/-- **Once the robots are not in one column, they never are again.** -/
theorem run_broad (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (hb : Broad (p s)) : ∀ r, s ≤ r → Broad (p r) := by
  intro r h
  induction r, h using Nat.le_induction with
  | base => exact hb
  | succ r _ ih =>
    obtain ⟨s', hs', e⟩ := hr.step r
    have hH : Halves (p r) (p (r + 1)) := by rw [e]; exact halves5 hχ (hr.inj r) ih hs'
    exact broad_next hH (hr.inj r) ih

theorem broad_of_level {q : Config n} (h : Level q) : Broad q := by
  obtain ⟨a, b, h, -⟩ := h; exact ⟨a, b, h.1⟩

/-- **A quiet epoch ends with both ends on the highest level**: if no end moves in an epoch, then at its end both ends are
where they were, on one level, and nobody is higher.  So in quiet epochs only the robots below the ends have work left. -/
theorem quiet_top (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) {t u : ℕ} (hE : RoundEpoch σ t u) (hb : Broad (p t))
    (hQ : ¬ Moving p t u) : Level (p u) ∧ ∃ a b, Outer (-1) (p u) a ∧ Outer 1 (p u) b ∧ p u a = p t a ∧ p u b = p t b ∧
      ∀ j, p u j 1 ≤ p u a 1 := by
  have hR := run_rounds hχ hr
  have hbr := run_broad hχ hr hb
  have ext : ∀ {r o e}, (o = 1 ∨ o = -1) → Outer o (p r) e → Extreme (p r) e := fun {r o e} ho h => by
    rcases ho with rfl | rfl
    · exact Or.inr fun j hj => (h j hj).imp (fun h => by linarith) id
    · exact Or.inl fun j hj => (h j hj).imp (fun h => by linarith) id
  have hno : ∀ r, t ≤ r → r < u → ∀ o e, (o = 1 ∨ o = -1) → Outer o (p r) e → p (r + 1) e = p r e := fun r h h' o e ho he => by
    by_contra h2; exact hQ ⟨r, h, h', e, ext ho he, h2⟩
  have hd : ∀ r, t ≤ r → r < u → ¬ Departure (p r) (p (r + 1)) := by
    rintro r h h' ⟨o, e, ho, he, h2⟩
    rw [hno r h h' o e ho he] at h2; exact lt_irrefl _ h2
  have stay : ∀ {o e}, (o = 1 ∨ o = -1) → Outer o (p t) e → ∀ r, t ≤ r → r ≤ u → Outer o (p r) e ∧ p r e = p t e := by
    intro o e ho he r h
    induction r, h using Nat.le_induction with
    | base => exact fun _ => ⟨he, rfl⟩
    | succ r h ih =>
      intro h'
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨(hR r).outer (hbr r h) (hd r h (by omega)) ho h1, (hno r h (by omega) o e ho h1).trans h2⟩
  have top : ∀ {o e}, (o = 1 ∨ o = -1) → Outer o (p t) e → ¬ Over (p u) e := by
    intro o e ho he
    obtain ⟨r, h1, h2, h3⟩ := hE.2 e
    suffices h : ∀ k, r ≤ k → k ≤ u → ¬ Over (p k) e from h u h2.le le_rfl
    intro k h
    induction k, h using Nat.le_induction with
    | base =>
      intro _ hov
      have h4 := (stay ho he r h1 h2.le).1
      have h5 := ((hR r).climb o e ho (hbr r h1) h4 h3 hov).1
      rw [hno r h1 h2 o e ho h4] at h5; exact lt_irrefl _ h5
    | succ k h ih =>
      rintro h' ⟨j, hj⟩
      have ih := ih (by omega)
      have hk := (stay ho he k (h1.trans h) (by omega)).1
      rw [hno k (h1.trans h) (by omega) o e ho hk] at hj
      by_cases hje : j = e
      · rw [hje, hno k (h1.trans h) (by omega) o e ho hk] at hj; exact lt_irrefl _ hj
      rcases (hR k).lift (hbr k (h1.trans h)) (hd k (h1.trans h) (by omega)) ho hk hje with h5 | ⟨c, -, h5⟩
      · exact ih ⟨j, by linarith⟩
      · exact ih ⟨c, by linarith⟩
  obtain ⟨i0, -, -⟩ := id hb
  obtain ⟨b, hB⟩ := exists_outer (hr.inj t) i0 (o := 1) (Or.inl rfl)
  obtain ⟨a, hA⟩ := exists_outer (hr.inj t) i0 (o := -1) (Or.inr rfl)
  obtain ⟨a1, a2⟩ := stay (Or.inr rfl) hA u hE.1 le_rfl
  obtain ⟨b1, b2⟩ := stay (Or.inl rfl) hB u hE.1 le_rfl
  have ta := top (Or.inr rfl) hA
  exact ⟨level_of_top (hbr u hE.1) a1 b1 ta (top (Or.inl rfl) hB), a, b, a1, b1, a2, b2, fun j =>
    not_lt.1 fun h => ta ⟨j, h⟩⟩

/-- **The losses of `FiveLifts` are all in rounds in which an end goes inside.** -/
theorem losses5_eq (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (hb : Broad (p s)) :
    losses σ p s T + (departures p s T).card = leaveCost σ p s T :=
  losses_eq hr.inj (run_rounds hχ hr) (run_sharp hχ hr) fun r h _ => run_broad hχ hr hb r h

/-- **A long move costs nothing**: before level ends there are at most `2 n + 1` epochs and the cost of the ends that go
inside.  Compare `FiveLifts.epochs5_le`. -/
theorem epochs_before_level (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (e : Fin n) {N : ℕ} (hN : 0 < N) {t u : ℕ → ℕ}
    (hE : Epochs σ N t u) (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (p r)) :
    N ≤ 2 * n + 1 + leaveCost σ p (t 1) (t N) := by
  have h1 := epochs5_le hχ hr e hN hE hL
  have hb0 := broad_of_epoch hr.inj (run_rounds hχ hr) (hE 0 hN).1 (two_robots hr e) fun r h h' =>
    hL r h (h'.trans_le ((hE 0 hN).2.trans (hE.mono (i := 1) hN le_rfl)))
  have h2 := losses5_eq (T := t N) hχ hr (run_broad hχ hr hb0 (t 1) (hE 0 hN).2)
  omega

end Runs

/-! ## What is left of Lemma 3 -/

section Left

/-- **First open statement**: from level ends to the goal of Lemma 3 the ends that go inside cost at most `k n`: their rounds,
and what the potential loses in them.  NOT PROVED. -/
def Leaves5 (k : ℕ) : Prop := ∀ χ, Chooser χ → ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n))
  (p : ℕ → Config n), Run (step5 χ) col σ p → ∀ t T, Level (p t) → (∀ r, t ≤ r → r < T → ¬ Goal3 n m col (p r)) →
    leaveCost σ p t T ≤ k * n

/-- The epochs of a kind among disjoint epochs from level ends to the goal of Lemma 3 are at most `k n`. -/
def FewEpochs (k : ℕ) (K : ∀ n : ℕ, (ℕ → Config n) → ℕ → ℕ → Prop) : Prop := ∀ χ, Chooser χ →
  ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n), Run (step5 χ) col σ p →
    ∀ (N : ℕ) (t u : ℕ → ℕ), Epochs σ N t u → Level (p (t 0)) → (∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (p r)) →
      ((Finset.range N).filter fun i => K n p (t i) (u i)).card ≤ k * n

/-- **Second open statement**: at most `k n` epochs have a round in which an end on the highest level goes further out.
NOT PROVED.  A constant bound is false by the runs in the docstring. -/
def Wides5 (k : ℕ) : Prop := FewEpochs k fun _ p t u => ∃ r, t ≤ r ∧ r < u ∧ WideRound (p r) (p (r + 1))

/-- **Third open statement**: at most `k n` epochs, all together, are quiet, that is, no end moves in them.  NOT PROVED. -/
def Quiet5 (k : ℕ) : Prop := FewEpochs k fun _ p t u => ¬ Moving p t u

/-- **Fourth open statement**, a safety statement: the flag of Lemma 3 holds again when all robots come to the semicircle.
FALSE as stated: `fiveFlagFive_not` (`Opaque/FiveFlagFive.lean`, hub task 7346). -/
def FlagBack5 : Prop := ∀ χ, Chooser χ → ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n))
  (p : ℕ → Config n), Run (step5 χ) col σ p → ∀ t u, t ≤ u → Level (p t) → SameExt3 col (p t) →
    (∀ r, t ≤ r → r < u → ¬ Goal3 n m col (p r)) → Circle (p u) → SameExt3 col (p u) ∨
      (TwoColours col ∧ Last3 col (p u))

variable {k w d : ℕ}

/-- **The epochs in which an end moves**, from level ends to the goal of Lemma 3, for every choice. -/
theorem moving_epochs (h1 : Leaves5 k) (h2 : Wides5 w) : FewEpochs (k + w + 2) fun _ p t u => Moving p t u := by
  intro χ hχ n m col σ p hr N t u hE hL hG
  have h3 := moving_le hr.inj (run_rounds hχ hr) (run_sharp hχ hr) hE fun r h _ =>
    run_broad hχ hr (broad_of_level hL) r h
  have h4 := h1 χ hχ n m col σ p hr (t 0) (t N) hL hG
  have h5 : ((Finset.range N).filter fun i => ∃ r, t i ≤ r ∧ r < u i ∧ WideRound (p r) (p (r + 1))).card ≤ w * n :=
    h2 χ hχ n m col σ p hr N t u hE hL hG
  show ((Finset.range N).filter fun i => Moving p (t i) (u i)).card ≤ _
  rw [add_mul, add_mul]; omega

/-- **`Widenings5` from the two statements about the ends.**  The climbs cost at most `2 n`.  The conclusion is
FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`),
so `Leaves5 k` and `Wides5 w` cannot both hold. -/
theorem widenings5_of (h1 : Leaves5 k) (h2 : Wides5 w) : Widenings5 (k + w + 2) := by
  intro χ hχ n m col σ p hr N t s hA hE hG
  have h3 : ((Finset.range N).filter fun i => Moving p (t i) (s i)).card ≤ (k + w + 2) * n :=
    moving_epochs h1 h2 χ hχ n m col σ p hr N t s (fun i hi => ⟨(hE i hi).1, (hE i hi).2.1⟩) hA hG
  rwa [Finset.filter_true_of_mem fun i hi => (show Moving p (t i) (s i) from (hE i (Finset.mem_range.1 hi)).2.2), Finset.card_range] at h3

/-- The rounds of consecutive epochs as one sequence. -/
theorem epochs_of_between {n : ℕ} {σ : RoundSchedule (Fin n)} : ∀ {N s T : ℕ}, EpochsBetween σ N s T →
    ∃ t : ℕ → ℕ, t 0 = s ∧ t N ≤ T ∧ Epochs σ N t fun i => t (i + 1)
  | 0, s, _, h => ⟨fun _ => s, rfl, h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | N + 1, s, _, ⟨u, hu, hrest⟩ => by
    obtain ⟨t, h0, hN, hE⟩ := epochs_of_between hrest
    refine ⟨fun i => if i = 0 then s else t (i - 1), ite_eq_left rfl, by simpa using hN, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp only [zero_add, one_ne_zero, ite_true, ite_false, Nat.sub_self]
      rw [h0]; exact ⟨hu, le_rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := (hE j (by omega)).1
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact ⟨this, le_rfl⟩

/-- **Lemma 3 from the four statements.**  This replaces `Widenings5` and `FromWidenings5`.  `Widenings5` is
FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`); `FlagBack5` is false (hub task #7346), so the
implication says nothing any more. -/
theorem lemma3R_of (h1 : Leaves5 k) (h2 : Wides5 w) (h3 : Quiet5 d) (h4 : FlagBack5) {χ : Choice} (hχ : Chooser χ) :
    Lemma3R (step5 χ) (k + w + d + 3) := by
  intro f n m col σ p hr t T ⟨hL, hF⟩ hE
  have hn : 0 < n := by obtain ⟨a, -⟩ := hL; exact a.pos
  obtain ⟨u, h0, hN, hE⟩ := epochs_of_between hE
  have hex : ∃ r, t ≤ r ∧ r ≤ T ∧ Goal3 n m col (p r) := by
    by_contra hno
    push Not at hno
    have hG : ∀ r, u 0 ≤ r → r < u ((k + w + d + 3) * n) → ¬ Goal3 n m col (p r) := fun r h h' =>
      hno r (h0 ▸ h) (by omega)
    have h5 : ((Finset.range ((k + w + d + 3) * n)).filter fun i => Moving p (u i) (u (i + 1))).card ≤ (k + w + 2) * n :=
      moving_epochs h1 h2 χ hχ n m col σ p hr _ u _ hE (by rw [h0]; exact hL) hG
    have h6 : ((Finset.range ((k + w + d + 3) * n)).filter fun i => ¬ Moving p (u i) (u (i + 1))).card ≤ d * n := by
      have h := h3 χ hχ n m col σ p hr _ u _ hE (by rw [h0]; exact hL) hG
      convert h
    have h7 := Finset.card_filter_add_card_filter_not (s := Finset.range ((k + w + d + 3) * n))
      fun i => Moving p (u i) (u (i + 1))
    rw [Finset.card_range] at h7
    have h8 : (k + w + d + 3) * n = (k + w + 2) * n + d * n + n := by ring
    omega
  obtain ⟨r, ⟨r1, r2, r3⟩, hmin⟩ : ∃ r, (t ≤ r ∧ r ≤ T ∧ Goal3 n m col (p r)) ∧
      ∀ r', r' < r → ¬ (t ≤ r' ∧ r' ≤ T ∧ Goal3 n m col (p r')) := ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  refine ⟨r, r1, r2, ?_⟩
  rcases r3 with h | h
  · by_cases hf : f = true
    · rcases h4 χ hχ n m col σ p hr t r r1 hL (hF hf) (fun r' h h' hg => hmin r' h' ⟨h, by omega, hg⟩) h with h5 | h5
      · exact Or.inl ⟨h, fun _ => h5⟩
      · exact Or.inr h5
    · exact Or.inl ⟨h, fun h => absurd h hf⟩
  · exact Or.inr h

end Left

/-! ## How deep a robot is in the disc -/

section Depth

variable {a b c d z : P}

/-- The disc over two level places, by the two distances to the columns of the ends. -/
theorem inDisc_iff (hab : a 0 < b 0) : InDisc a b z ↔ (z 1 - a 1) ^ 2 ≤ (z 0 - a 0) * (b 0 - z 0) := by
  unfold InDisc midX radius
  rw [abs_of_pos (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **A widening makes the depth of an inside robot small**: if the left end goes to `farL A`, where `A` has at least three
places, among them both ends, then for a robot inside the square of the depth is at most a quarter of what the new disc
allows. -/
theorem quarter {A : Finset P} (hab : a 0 < b 0) (ha : a ∈ A) (hb : b ∈ A) (h3 : 3 ≤ A.card)
    (hz : z 0 ≤ b 0) (h : InDisc a b z) : 4 * (z 1 - a 1) ^ 2 ≤ (z 0 - farL A 0) * (b 0 - z 0) := by
  have h1 := (inDisc_iff hab).1 h
  have l1 := Distinct.lowOf_le ha fun y : P => y 0
  have l2 := Distinct.le_highOf hb fun y : P => y 0
  have l3 := Distinct.lowOf_le ha fun y : P => y 1
  have l4 := Distinct.le_highOf ha fun y : P => y 1
  have hs : b 0 - a 0 ≤ span A := by unfold span; simp only at l1 l2 l3 l4 ⊢; linarith
  have hc : (3 : ℝ) ≤ A.card := by exact_mod_cast h3
  have hf : a 0 - farL A 0 ≥ 3 * (b 0 - a 0) := by
    show a 0 - (lowOf A (fun q => q 0) - A.card * span A) ≥ _
    simp only at l1
    nlinarith
  nlinarith

/-- **A robot on a false semicircle is not much deeper than the end of it**: `z` is on the semicircle over the level places
`c`, `d`, and `d` is left of the end `b`.  Then the depth of `z` against its distance to the column of `b` exceeds that of `d`
by at most the distance from `c` to `z`. -/
theorem false_depth (hl : c 1 = d 1) (hc : c 0 ≤ z 0) (hd : z 0 ≤ d 0) (hb : d 0 < b 0) (hh : c 1 ≤ a 1) (hz : z 1 ≤ c 1)
    (h : (z 1 - c 1) ^ 2 = (z 0 - c 0) * (d 0 - z 0)) :
    (z 1 - a 1) ^ 2 * (b 0 - d 0) ≤ ((d 1 - a 1) ^ 2 + (z 0 - c 0) * (b 0 - d 0)) * (b 0 - z 0) := by
  rw [← hl]
  obtain ⟨g, hg⟩ : ∃ g, g = c 1 - z 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = a 1 - c 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = z 0 - c 0 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = d 0 - z 0 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = b 0 - d 0 := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by linarith
  have y0 : 0 ≤ y := by linarith
  have u0 : 0 ≤ u := by linarith
  have v0 : 0 ≤ v := by linarith
  have x0 : 0 < x := by linarith
  have hs : g ^ 2 = u * v := by rw [hg, hu, hv, ← h]; ring
  have key : 2 * y * g * x ≤ y ^ 2 * v + u * x ^ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have : (y ^ 2 * v + u * x ^ 2) ^ 2 - (2 * y * g * x) ^ 2 = (y ^ 2 * v - u * x ^ 2) ^ 2 := by
      linear_combination (-4) * y ^ 2 * x ^ 2 * hs
    nlinarith [sq_nonneg (y ^ 2 * v - u * x ^ 2)]
  have e1 : z 1 - a 1 = -(y + g) := by rw [hg, hy]; ring
  have e2 : c 1 - a 1 = -y := by rw [hy]; ring
  have e3 : b 0 - z 0 = x + v := by rw [hx, hv]; ring
  rw [e1, e2, e3, ← hu, ← hx]
  nlinarith

/-- **An outside robot is settled when the other end widens too**: the left end `a` saw `d` and went to `farL A`; if later the
right end `b` sees this new left end and goes to `farR B`, then `d` is in the new disc, however steeply it hangs. -/
theorem settled_two {A B : Finset P} (ha : a ∈ A) (hd : d ∈ A) (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) (hb : b ∈ B)
    (ha' : farL A ∈ B) (e : farL A 1 = a 1) (hab : a 0 < b 0) (h1 : a 0 ≤ d 0) (h2 : d 0 ≤ b 0) : InDisc (farL A) (farR B) d := by
  have l1 := Distinct.lowOf_le ha fun y : P => y 0
  have l2 := Distinct.le_highOf hd fun y : P => y 0
  have l3 := Distinct.lowOf_le hd fun y : P => y 1
  have l4 := Distinct.le_highOf ha fun y : P => y 1
  have l5 := Distinct.lowOf_le ha fun y : P => y 1
  have l6 := Distinct.le_highOf hd fun y : P => y 1
  have r1 := Distinct.lowOf_le ha' fun y : P => y 0
  have r2 := Distinct.le_highOf hb fun y : P => y 0
  have r3 := Distinct.lowOf_le hb fun y : P => y 1
  have r4 := Distinct.le_highOf hb fun y : P => y 1
  have cA : (3 : ℝ) ≤ A.card := by exact_mod_cast hA
  have cB : (3 : ℝ) ≤ B.card := by exact_mod_cast hB
  simp only at l1 l2 l3 l4 l5 l6 r1 r2 r3 r4
  have sA : |d 1 - a 1| ≤ span A := by unfold span; rw [abs_le]; constructor <;> linarith
  have sB : b 0 - farL A 0 ≤ span B := by unfold span; linarith
  have s0 := abs_nonneg (d 1 - a 1)
  have hf : 3 * |d 1 - a 1| ≤ a 0 - farL A 0 := by
    show _ ≤ a 0 - (lowOf A (fun q => q 0) - A.card * span A)
    nlinarith
  have hg : 3 * (b 0 - farL A 0) ≤ farR B 0 - b 0 := by
    show _ ≤ (highOf B (fun q => q 0) + B.card * span B) - b 0
    nlinarith
  rw [inDisc_iff (by linarith), e, ← sq_abs]
  nlinarith

/-- A robot in the disc stays in it when the ends go further out on their level. -/
theorem inDisc_wider {a' b' : P} (hab : a 0 < b 0) (ha : a' 0 ≤ a 0) (hb : b 0 ≤ b' 0) (e : a' 1 = a 1) (h1 : a 0 ≤ z 0)
    (h2 : z 0 ≤ b 0) (h : InDisc a b z) : InDisc a' b' z := by
  rw [inDisc_iff hab] at h
  rw [inDisc_iff (by linarith), e]
  nlinarith

/-- **Who hides a robot of the disc from an end is strictly inside**: a place strictly between the end `b` and a place `z` of
the disc is not on the circle.  So a robot that just landed on the circle hides nobody inside from the ends. -/
theorem hider_inside {w : P} {τ : ℝ} (hab : a 0 < b 0) (hl : a 1 = b 1) (hz : z ≠ b) (h : InDisc a b z) (t0 : 0 < τ)
    (t1 : τ < 1) (h0 : w 0 = b 0 + τ * (z 0 - b 0)) (h1 : w 1 = b 1 + τ * (z 1 - b 1)) :
    (w 1 - a 1) ^ 2 < (w 0 - a 0) * (b 0 - w 0) := by
  rw [inDisc_iff hab, hl] at h
  have hx : 0 < (b 0 - a 0) * (b 0 - z 0) := by
    by_contra hno
    have h2 : (z 1 - b 1) ^ 2 + (b 0 - z 0) ^ 2 ≤ 0 := by nlinarith
    have h3 : z 1 - b 1 = 0 := by nlinarith [sq_nonneg (z 1 - b 1), sq_nonneg (b 0 - z 0)]
    have h4 : b 0 - z 0 = 0 := by nlinarith [sq_nonneg (z 1 - b 1), sq_nonneg (b 0 - z 0)]
    exact hz (P_ext (by linarith) (by linarith))
  rw [h0, h1, hl]
  have h5 := mul_le_mul_of_nonneg_left h (sq_nonneg τ)
  have h6 : 0 < τ * (1 - τ) * ((b 0 - a 0) * (b 0 - z 0)) := mul_pos (mul_pos t0 (by linarith)) hx
  nlinarith

/-- **A later landing hides no older robot from the end that widens**: `w` is on the circle over `a`, `b`, in the half of `b`,
and `z` is in the disc and not further from `b`.  Then `w` is at least as deep as `z`, so it is not on the way from a place
on the level of the ends to `z`. -/
theorem later_deeper {w : P} (hab : a 0 < b 0) (hw : (w 1 - a 1) ^ 2 = (w 0 - a 0) * (b 0 - w 0)) (hh : midX a b ≤ w 0)
    (hwz : w 0 ≤ z 0) (h : InDisc a b z) : (z 1 - a 1) ^ 2 ≤ (w 1 - a 1) ^ 2 := by
  rw [inDisc_iff hab] at h
  unfold midX at hh
  rw [hw]
  nlinarith [mul_nonneg (sub_nonneg.2 hwz) (show 0 ≤ w 0 + z 0 - a 0 - b 0 by linarith)]

/-- **The place where a ray from `b` meets the circle moves out in proportion to the diameter.**  `w` is on the circle over
`a`, `b`, `w'` on that over `a'`, `b`, and both are on one ray from `b`.  So if a widening makes the diameter four times as
long, a robot must be four times as far from the column of `b` to hide the same robot again. -/
theorem ray_circle {a' w w' : P} {s : ℝ} (hw : (w 1 - b 1) ^ 2 = (w 0 - a 0) * (b 0 - w 0))
    (hw' : (w' 1 - b 1) ^ 2 = (w' 0 - a' 0) * (b 0 - w' 0)) (h : w 1 - b 1 = s * (w 0 - b 0))
    (h' : w' 1 - b 1 = s * (w' 0 - b 0)) (h0 : w 0 < b 0) (h0' : w' 0 < b 0) :
    (b 0 - w' 0) * (b 0 - a 0) = (b 0 - w 0) * (b 0 - a' 0) := by
  have e1 : (b 0 - w 0) * (1 + s ^ 2) = b 0 - a 0 := by
    refine mul_left_cancel₀ (sub_pos.2 h0).ne' ?_
    rw [h] at hw; linear_combination hw
  have e2 : (b 0 - w' 0) * (1 + s ^ 2) = b 0 - a' 0 := by
    refine mul_left_cancel₀ (sub_pos.2 h0').ne' ?_
    rw [h'] at hw'; linear_combination hw'
  rw [← e1, ← e2]; ring

end Depth

/-! ## A blind end: how often the other end can widen -/

section Blind

/-- `z` is in the disc over the level places `x`, `y`, in either order. -/
def Cap (x y z : P) : Prop := (z 1 - x 1) ^ 2 ≤ (z 0 - x 0) * (y 0 - z 0)

/-- `e` is the end of the side `o`, `f` the other end on its level, and all other robots are lower. -/
structure Pair {n : ℕ} (o : ℝ) (p : Config n) (e f : Fin n) : Prop where
  ho : o = 1 ∨ o = -1
  he : Outer o p e
  hf : Outer (-o) p f
  lt : o * p f 0 < o * p e 0
  lev : p f 1 = p e 1
  low : ∀ j, j ≠ e → j ≠ f → p j 1 < p e 1

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f d : Fin n} {χ : Choice}

theorem Pair.ne (H : Pair o p e f) : f ≠ e := fun h => by have := H.lt; rw [h] at this; exact lt_irrefl _ this

theorem Pair.sees (H : Pair o p e f) : SeesOpaque p e f := Distinct.sees_of fun l h1 h2 b _ _ _ e1 => by
  have := H.low l h1 h2; rw [H.lev] at e1; linarith

/-- **An end with its partner in sight, in its frame**: if it stays, all lower robots in sight are in the disc; if it goes out,
the distance to the partner grows at least fourfold. -/
theorem pair_rule (hm : 0 < m) (H : Pair o q e f)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst))) :
    (endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) = q e →
      ∀ j, j ≠ e → j ≠ f → SeesOpaque q e j → Cap (q e) (q f) (q j)) ∧
    (o * q e 0 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 →
      4 * (o * q e 0 - o * q f 0) ≤
        o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 - o * q f 0) := by
  have hfS : q f ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨f, H.ne, H.sees, rfl⟩
  have hS : ((globalView col q e).image Prod.fst).Nonempty := ⟨_, hfS⟩
  have hle : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := fun y hy => by
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    by_cases h : j = f
    · rw [h, H.lev]
    · exact (H.low j hj h).le
  have hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
      ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
    refine ⟨fun y hy h => ?_, hle⟩
    have h2 := hle y hy
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    rcases H.he j hj with h' | ⟨-, h'⟩
    · rw [h] at h'; exact lt_irrefl _ h'
    · linarith
  -- who is as far out as the partner is the partner
  have hend : ∀ y ∈ (globalView col q e).image Prod.fst, -o * q f 0 ≤ -o * y 0 → y = q f := fun y hy h => by
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    by_contra hne
    have hjf : j ≠ f := fun h => hne (by rw [h])
    rcases H.hf j hjf with h' | ⟨-, h'⟩
    · linarith
    · have := H.low j hj hjf; rw [H.lev] at h'; linarith
  have big : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 < q e 1 → |q e 0 - q f 0| * 3 ≤
      ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) *
        span (insert (q e) ((globalView col q e).image Prod.fst)) := fun y hy h => by
    have h1 := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
    have h2 := Finset.mem_insert_of_mem (b := q e) hfS
    have h3 : 2 < (insert (q e) ((globalView col q e).image Prod.fst)).card := by
      refine Finset.two_lt_card.2 ⟨q e, h1, q f, h2, y, Finset.mem_insert_of_mem hy, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
      · have := H.lt; rw [h'] at this; exact lt_irrefl _ this
      · rw [h'] at h; exact lt_irrefl _ h
      · rw [← h', H.lev] at h; exact lt_irrefl _ h
    have h3' : (3 : ℝ) ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by exact_mod_cast h3
    have l1 := Distinct.lowOf_le h1 fun y : P => y 0
    have l2 := Distinct.le_highOf h1 fun y : P => y 0
    have l3 := Distinct.lowOf_le h2 fun y : P => y 0
    have l4 := Distinct.le_highOf h2 fun y : P => y 0
    have l5 := Distinct.lowOf_le h1 fun y : P => y 1
    have l6 := Distinct.le_highOf h1 fun y : P => y 1
    have h4 : |q e 0 - q f 0| ≤ span (insert (q e) ((globalView col q e).image Prod.fst)) := by
      unfold span; simp only at l1 l2 l3 l4 l5 l6; rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (q e 0 - q f 0)]
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hlt := H.lt
  unfold endRule5
  rw [ite_eq_left hc]
  rcases hT with ⟨rfl, h⟩ | ⟨rfl, -, h⟩
  · obtain ⟨r1, r2⟩ := right_mem hS
    have hr : rightEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q e 0 < q f 0 := by linarith
    rw [ite_eq_left h, hr]
    by_cases hW : Wide5 (q e) (q f) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left hW]
      obtain ⟨-, y, hy, hy1, -⟩ := id hW
      have h5 := big y hy hy1
      have h6 := Distinct.lowOf_le hz fun y : P => y 0
      have h7 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 ≤ q e 0 - 3 * (q f 0 - q e 0) := by
        show lowOf _ _ - _ * _ ≤ _
        rw [abs_sub_comm, abs_of_pos (by linarith)] at h5
        simp only at h6; linarith
      exact ⟨fun h' => by rw [h'] at h7; linarith, fun _ => by linarith⟩
    · rw [ite_eq_right hW]
      refine ⟨fun _ j h1 h2 h3 => ?_, fun h' => ?_⟩
      · by_contra hno
        exact hW ⟨H.lev.symm, q j, mem_vis.2 ⟨j, h1, h3, rfl⟩, H.low j h1 h2, fun h' => hno ((inDisc_iff hab).1 h')⟩
      · unfold endDest3 at h'
        split_ifs at h' with hL
        · exact absurd h' (not_lt.2 (end_go hm (Or.inl ⟨rfl, rfl, rfl⟩) hab hL).1.le)
        · exact absurd h' (lt_irrefl _)
  · obtain ⟨r1, r2⟩ := left_mem hS
    have hr : leftEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q f 0 < q e 0 := by linarith
    rw [ite_eq_right h, hr]
    by_cases hW : Wide5 (q f) (q e) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left hW]
      obtain ⟨-, y, hy, hy1, -⟩ := id hW
      rw [H.lev] at hy1
      have h5 := big y hy hy1
      have h6 := Distinct.le_highOf hz fun y : P => y 0
      have h7 : q e 0 + 3 * (q e 0 - q f 0) ≤ farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
        show _ ≤ highOf _ _ + _ * _
        rw [abs_of_pos (by linarith)] at h5
        simp only at h6; linarith
      exact ⟨fun h' => by rw [h'] at h7; linarith, fun _ => by linarith⟩
    · rw [ite_eq_right hW]
      refine ⟨fun _ j h1 h2 h3 => ?_, fun h' => ?_⟩
      · by_contra hno
        refine hW ⟨H.lev, q j, mem_vis.2 ⟨j, h1, h3, rfl⟩, by rw [H.lev]; exact H.low j h1 h2, fun h' => hno ?_⟩
        have := (inDisc_iff hab).1 h'
        rw [H.lev] at this
        unfold Cap; linarith
      · unfold endDest3 at h'
        split_ifs at h' with hL
        · exact absurd h' (not_lt.2 (end_go hm (Or.inr ⟨rfl, rfl, rfl⟩) hab hL).1.le)
        · exact absurd h' (lt_irrefl _)

theorem Pair.flip {s : ℝ} (hs : s = 1 ∨ s = -1) (H : Pair o p e f) : Pair (o * s) (fl s p) e f where
  ho := (sg_mul hs H.ho).1
  he := outer_fl hs H.he
  hf := by have := outer_fl hs H.hf; rwa [neg_mul] at this
  lt := by
    have e2 : ∀ x : ℝ, o * s * (s * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul hs H.ho).2]
    simp only [flip_zero', e2]; exact H.lt
  lev := by simp only [flip_one']; exact H.lev
  low := fun j h1 h2 => by simp only [flip_one']; exact H.low j h1 h2

/-- **The round of an end with its partner on its level**, for every choice: if the active end stays, all lower robots that it
sees are in the disc; if it goes out, the distance of the ends grows at least fourfold. -/
theorem pair_round (hp : Function.Injective p) (H : Pair o p e f) {σ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : e ∈ σ) :
    (step5 χ n m col σ s p e = p e → ∀ j, j ≠ e → j ≠ f → SeesOpaque p e j → Cap (p e) (p f) (p j)) ∧
    (o * p e 0 < o * step5 χ n m col σ s p e 0 →
      4 * (o * p e 0 - o * p f 0) ≤ o * step5 χ n m col σ s p e 0 - o * p f 0) := by
  have hq := fl_inj (hs e) hp
  have G := H.flip (hs e)
  have hT : (o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
      (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧
        ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have h := G.he
    have hl := G.lt
    rcases G.ho with h1 | h1
    · rw [h1] at h hl
      refine Or.inr ⟨h1, (term_iff hq).2.2 h, fun h' => ?_⟩
      have := ((term_iff hq).1.1 h').le f
      linarith
    · rw [h1] at h
      exact Or.inl ⟨h1, (term_iff hq).1.2 h⟩
  have e1 : step5 χ n m col σ s p e = Program.flip (s e) (endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e)
      ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have : step5 χ n m col σ s p e = Program.flip (s e) (rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
      rw [← dest5 (hs e)]; exact ite_eq_left hσ
    rw [this]; unfold rule5By
    rw [ite_eq_left (hT.imp (fun h => h.2) fun h => h.2.1)]
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) H.ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  obtain ⟨h1, h2⟩ := pair_rule (col := col) (col e).pos G hT
  constructor
  · intro h j j1 j2 j3
    have h3 := h1 (by rw [← Program.flip_flip (hs e) (endRule5 _ _ _), ← e1, h]) j j1 j2 ((sees_flip (hs e) p e j).2 j3)
    unfold Cap at h3 ⊢
    simp only [flip_zero', flip_one'] at h3
    have hss : s e * s e = 1 := by rcases hs e with h | h <;> rw [h] <;> norm_num
    calc _ ≤ _ := h3
      _ = s e * s e * ((p j 0 - p e 0) * (p f 0 - p j 0)) := by ring
      _ = _ := by rw [hss, one_mul]
  · intro h
    rw [e1, e3] at h ⊢
    simp only [flip_zero', e2] at h2
    exact h2 h

theorem cap_sign (ho : o = 1 ∨ o = -1) (x y z : P) :
    Cap x y z ↔ (z 1 - x 1) ^ 2 ≤ (o * x 0 - o * z 0) * (o * z 0 - o * y 0) := by
  unfold Cap
  rcases ho with rfl | rfl
  · rw [show (1 * x 0 - 1 * z 0) * (1 * z 0 - 1 * y 0) = (z 0 - x 0) * (y 0 - z 0) by ring]
  · rw [show (-1 * x 0 - -1 * z 0) * (-1 * z 0 - -1 * y 0) = (z 0 - x 0) * (y 0 - z 0) by ring]

/-- **Who hides an outside robot from a blind end is near this end.**  All robots that the end `e` sees are in the disc, but
`d` is not, not even in the disc over `e` and a place `y` further out than the other end.  Then a robot `w` hides `d`, and its
distance to the column of `e`, against that of `d`, is less than the old distance of the ends against the new one. -/
theorem blind_hider (hp : Function.Injective p) (H : Pair o p e f)
    (hB : ∀ j, j ≠ e → j ≠ f → SeesOpaque p e j → Cap (p e) (p f) (p j)) (de : d ≠ e) (df : d ≠ f) {y : P}
    (hy : o * y 0 ≤ o * p f 0) (hd : ¬ Cap (p e) y (p d)) :
    ∃ w, w ≠ e ∧ w ≠ f ∧ 0 < o * p e 0 - o * p w 0 ∧
      (o * p e 0 - o * p w 0) * (o * p e 0 - o * y 0) < (o * p e 0 - o * p d 0) * (o * p e 0 - o * p f 0) := by
  have hl := H.low d de df
  have hs : 0 < o * p e 0 - o * p d 0 := by
    rcases H.he d de with h | ⟨-, h⟩
    · linarith
    · linarith
  rw [cap_sign H.ho] at hd
  have hns : ¬ SeesOpaque p e d := fun h => by
    have h1 := (cap_sign H.ho _ _ _).1 (hB d de df h)
    exact hd (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hs.le))
  obtain ⟨w, w1, -, ⟨t, t0, t1, e0, e1⟩, w3⟩ := StageInside.nearest hp hns
  have wf : w ≠ f := fun h => by
    rw [h, H.lev] at e1
    have : t * (p d 1 - p e 1) < 0 := mul_neg_of_pos_of_neg t0 (by linarith)
    linarith
  have h1 := (cap_sign H.ho _ _ _).1 (hB w w1 wf w3)
  have hw : o * p e 0 - o * p w 0 = t * (o * p e 0 - o * p d 0) := by rw [e0]; ring
  have hy1 : p w 1 - p e 1 = t * (p d 1 - p e 1) := by rw [e1]; ring
  refine ⟨w, w1, wf, by rw [hw]; exact mul_pos t0 hs, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = o * p e 0 - o * p d 0 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = o * p e 0 - o * p f 0 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = o * p e 0 - o * y 0 := ⟨_, rfl⟩
  have e4 : o * p w 0 - o * p f 0 = L - t * a := by rw [hL, ha, ← hw]; ring
  have e5 : o * p d 0 - o * y 0 = M - a := by rw [hM, ha]; ring
  rw [hw, e4, hy1, ← ha] at h1
  rw [e5, ← ha, not_le] at hd
  rw [hw, ← ha, ← hL, ← hM]
  rw [← ha] at hs
  have h2 : t * (t * (a * (M - a))) < t * (a * (L - t * a)) := by
    calc _ = t ^ 2 * (a * (M - a)) := by ring
      _ < t ^ 2 * (p d 1 - p e 1) ^ 2 := mul_lt_mul_of_pos_left hd (by positivity)
      _ ≤ _ := by linarith
  have h3 := lt_of_mul_lt_mul_left h2 t0.le
  nlinarith

variable {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t T k : ℕ}

/-- A robot that is not active keeps its place. -/
theorem run_rounds_idle (hr : Run (step5 χ) col σ c) (t : ℕ) : ∀ i, i ∉ σ t → c (t + 1) i = c t i := fun i hi => by
  obtain ⟨s, -, e⟩ := hr.step t
  rw [e]; exact ite_eq_right hi

/-- The rounds from `t` to `T - 1` in which robot `f` changes its column. -/
def outs (c : ℕ → Config n) (f : Fin n) (t T : ℕ) : ℕ := ((Finset.Ico t T).filter fun r => c (r + 1) f 0 ≠ c r f 0).card

theorem outs_succ (c : ℕ → Config n) (f : Fin n) (h : t ≤ T) :
    outs c f t (T + 1) = outs c f t T + if c (T + 1) f 0 ≠ c T f 0 then 1 else 0 := by
  unfold outs; rw [Finset.card_filter, Finset.card_filter, Finset.sum_Ico_succ_top h]

/-- The distance of the ends grows fourfold with each widening. -/
theorem width_grows (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e) :
    4 ^ outs c f t T * (o * c t e 0 - o * c t f 0) ≤ o * c t e 0 - o * c T f 0 := by
  induction T, htT using Nat.le_induction with
  | base => simp [outs]
  | succ T h ih =>
    have ih := ih (fun r a b => H r a (by omega)) (fun r a b => hf r a (by omega)) fun r a b => he r a (by omega)
    have h1 := hf T h (by omega)
    rw [outs_succ c f h]
    split_ifs with hne
    · have hP := H T h (by omega)
      have hP' : Pair (-o) (c T) f e :=
        ⟨hP.ho.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h], hP.hf, by rw [neg_neg]; exact hP.he,
          by linarith [hP.lt], hP.lev.symm, fun j a b => by rw [hP.lev]; exact hP.low j b a⟩
      obtain ⟨s, hs, es⟩ := hr.step T
      have hσ : f ∈ σ T := by
        by_contra hno
        exact hne (by rw [(run_rounds_idle hr T) f hno])
      have h2 := (pair_round (χ := χ) (col := col) (hr.inj T) hP' hs hσ).2
      rw [← es] at h2
      have h3 : o * c (T + 1) f 0 < o * c T f 0 := lt_of_le_of_ne h1 fun h => hne (by
        rcases hP.ho with h' | h' <;> rw [h'] at h <;> linarith)
      have h4 := h2 (by linarith)
      rw [he T h (by omega)] at h4
      rw [pow_succ]
      linarith
    · rw [add_zero]; linarith

/-- **A blind end bounds the widenings of the other end.**  In round `t` the end `e` is active and stays.  From `t` to `T` the
robots `e` and `f` are the ends, on one level and above all others, `e` keeps its place and `f` never goes inside.  At `t` no robot is
more than `4 ^ k` times nearer to the column of `e` than `d`.  If `d` has not moved and is still outside at `T`, then `f` went out in
fewer than `k` rounds. -/
theorem blind_bound (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e)
    (ha : e ∈ σ t) (hstay : c (t + 1) e = c t e) (de : d ≠ e) (df : d ≠ f) (hd : c T d = c t d)
    (hk : ∀ j, j ≠ e → j ≠ f → o * c t e 0 - o * c t d 0 ≤ 4 ^ k * (o * c t e 0 - o * c t j 0))
    (hout : ¬ Cap (c T e) (c T f) (c T d)) : outs c f t T < k := by
  obtain ⟨s, hs, es⟩ := hr.step t
  have hP := H t le_rfl htT
  have h1 := (pair_round (χ := χ) (col := col) (hr.inj t) hP hs ha).1 (by rw [← es]; exact hstay)
  have h2 := width_grows hr htT H hf he
  have h3 := hP.lt
  have h4 : 1 * (o * c t e 0 - o * c t f 0) ≤ 4 ^ outs c f t T * (o * c t e 0 - o * c t f 0) :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by linarith)
  rw [he T htT le_rfl, hd] at hout
  obtain ⟨w, w1, w2, w3, w4⟩ := blind_hider (hr.inj t) hP h1 de df (y := c T f) (by linarith) hout
  have h5 := hk w w1 w2
  have hW : 0 < o * c t e 0 - o * c t f 0 := by linarith
  by_contra hno
  have h6 : (4 : ℝ) ^ k ≤ 4 ^ outs c f t T := pow_le_pow_right₀ (by norm_num) (not_lt.1 hno)
  have h7 : 4 ^ k * (o * c t e 0 - o * c t f 0) ≤ o * c t e 0 - o * c T f 0 :=
    (mul_le_mul_of_nonneg_right h6 hW.le).trans h2
  have h8 := mul_le_mul_of_nonneg_left h7 w3.le
  have h9 := mul_le_mul_of_nonneg_right h5 hW.le
  nlinarith

/-- **After its own widening an end is far from all columns**: the distances from its new column to any two robots `x`, `z` differ
at most fourfold, also if `x` went after it by up to twice the old distance of the ends. -/
theorem widening_compact (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f) (h : o * c t e 0 < o * c (t + 1) e 0) {x z : ℝ}
    (hx : o * x ≤ o * c t e 0 + 2 * (o * c t e 0 - o * c t f 0)) (hz : o * c t f 0 ≤ o * z) :
    o * c (t + 1) e 0 - o * z ≤ 4 * (o * c (t + 1) e 0 - o * x) := by
  obtain ⟨s, hs, es⟩ := hr.step t
  have hσ : e ∈ σ t := by
    by_contra hno
    rw [run_rounds_idle hr t e hno] at h; exact lt_irrefl _ h
  have h2 := (pair_round (χ := χ) (col := col) (hr.inj t) H hs hσ).2
  rw [← es] at h2
  have := h2 h
  linarith

/-- **In a later series the first widening settles every outside robot.**  The end `e` went out in round `u`.  Later, in round `t`, it is
active and stays, and until then no robot inside has gone beyond the old column of `f`, or further than twice the old distance of
the ends beyond the old column of `e`.  If `d` has not moved since `t` and is still outside at `T`, then `f` did not move
from `t` to `T`. -/
theorem second_series (hr : Run (step5 χ) col σ c) {u : ℕ} (hu : Pair o (c u) e f) (hw : o * c u e 0 < o * c (u + 1) e 0)
    (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c (u + 1) e)
    (hc : ∀ j, j ≠ e → j ≠ f → o * c u f 0 ≤ o * c t j 0 ∧
      o * c t j 0 ≤ o * c u e 0 + 2 * (o * c u e 0 - o * c u f 0))
    (ha : e ∈ σ t) (hstay : c (t + 1) e = c t e) (de : d ≠ e) (df : d ≠ f) (hd : c T d = c t d)
    (hout : ¬ Cap (c T e) (c T f) (c T d)) : outs c f t T = 0 := by
  have h1 := he t le_rfl htT
  refine Nat.lt_one_iff.1 (blind_bound hr htT H hf (fun r a b => (he r a b).trans h1.symm) ha hstay de df hd
    (fun j j1 j2 => ?_) hout)
  rw [h1, pow_one]
  exact widening_compact hr hu hw (hc j j1 j2).2 (hc d de df).1

/-! ### The columns stay where the later series needs them -/

/-- `z` is on the circle over the level places `x`, `y`, in either order. -/
def Rim (x y z : P) : Prop := (z 1 - x 1) ^ 2 = (z 0 - x 0) * (y 0 - z 0)

theorem onCirc_iff {a b z : P} (hab : a 0 < b 0) : OnCirc a b z ↔ (z 1 - a 1) ^ 2 = (z 0 - a 0) * (b 0 - z 0) := by
  unfold OnCirc midX radius
  rw [abs_of_pos (by linarith)]
  constructor <;> intro h <;> linarith

/-- All other robots are strictly between the columns of the two ends. -/
theorem Pair.strict (H : Pair o p e f) {j : Fin n} (je : j ≠ e) (jf : j ≠ f) :
    o * p f 0 < o * p j 0 ∧ o * p j 0 < o * p e 0 := by
  have h := H.low j je jf
  constructor
  · rcases H.hf j jf with h1 | ⟨-, h1⟩
    · linarith
    · rw [H.lev] at h1; linarith
  · rcases H.he j je with h1 | ⟨-, h1⟩
    · exact h1
    · linarith

/-- **A robot below level ends that sees one of them**, in its frame: it stays, or it sees both and is in the disc, and then it is
on the circle, or it goes towards the middle column by less than a third of the way to any other column. -/
theorem mid_frame (hχ : Chooser χ) (hq : Function.Injective q) {a b i : Fin n} (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hin : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1 ∧ q a 0 < q j 0 ∧ q j 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (hs : SeesOpaque q i a ∨ SeesOpaque q i b) :
    rule5By χ (q i) (globalView col q i) = q i ∨ (SeesOpaque q i a ∧ SeesOpaque q i b ∧ InDisc (q a) (q b) (q i) ∧
      (OnCirc (q a) (q b) (q i) ∨ ∃ δ : ℝ, 0 < δ ∧ (∀ r, q r 0 ≠ q i 0 → δ < |q r 0 - q i 0| / 3) ∧
        rule5By χ (q i) (globalView col q i) 0 = q i 0 + inward (q a) (q b) (q i) * δ)) := by
  obtain ⟨i1, i2, i3⟩ := hin i ia ib
  have hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rw [(term_iff hq).1, (term_iff hq).2]
    rintro (h | h)
    · have := h.le a; linarith
    · have := h.le b; linarith
  have ma : SeesOpaque q i a → q a ∈ (globalView col q i).image Prod.fst := fun h => mem_vis.2 ⟨a, ia.symm, h, rfl⟩
  have mb : SeesOpaque q i b → q b ∈ (globalView col q i).image Prod.fst := fun h => mem_vis.2 ⟨b, ib.symm, h, rfl⟩
  have ea : SeesOpaque q i a → leftEnd ((globalView col q i).image Prod.fst) = q a := fun h =>
    InnerPoint.leftEnd_eq (ma h) fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
      by_cases jb : j = b
      · rw [jb]; exact hab
      · exact (hin j (fun h => hne (by rw [h])) jb).2.1
  have eb : SeesOpaque q i b → rightEnd ((globalView col q i).image Prod.fst) = q b := fun h =>
    InnerPoint.rightEnd_eq (mb h) fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
      by_cases ja : j = a
      · rw [ja]; exact hab
      · exact (hin j ja (fun h => hne (by rw [h]))).2.2
  unfold rule5By
  rw [ite_eq_right hT]
  by_cases both : SeesOpaque q i a ∧ SeesOpaque q i b
  · obtain ⟨sa, sb⟩ := both
    have hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := ⟨q a, ma sa, i2.ne⟩
    have hh := horiz_pos hc
    have c4 : ¬ (q a 1 < q i 1 ∨ ∃ x, Above (q a) (q b) ((globalView col q i).image Prod.fst) x) := by
      rintro (h | ⟨x, hx, xa, xb, h⟩)
      · linarith
      · obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
        have := (hin j (fun h => xa (by rw [h])) (fun h => xb (by rw [h]))).1
        linarith
    rw [ea sa, eb sb]
    unfold midRule5By
    rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right i1.ne, ite_eq_right c4]
    by_cases c5 : OnCirc (q a) (q b) (q i)
    · exact Or.inr ⟨sa, sb, le_of_eq c5, Or.inl c5⟩
    rw [ite_eq_right c5]
    unfold looseRule5By
    by_cases d1 : InDisc (q a) (q b) (q i)
    · rw [ite_eq_right (not_not.2 d1)]
      have hg := gap_pos hab d1 c5
      split_ifs
      · exact Or.inl rfl
      · refine Or.inr ⟨sa, sb, d1, Or.inr ?_⟩
        unfold sinkBy
        obtain ⟨w, hw, e⟩ := aim5_param (S := (globalView col q i).image Prod.fst) (z := q i) hχ fun w =>
          !₂[q i 0 + w.1 * (inward (q a) (q b) (q i) * (horiz (q i) ((globalView col q i).image Prod.fst) / 3)),
            q i 1 - w.2 * (min (near (q i) ((globalView col q i).image Prod.fst))
              (horiz (q i) ((globalView col q i).image Prod.fst)) / 3)]
        refine ⟨w.1 * (horiz (q i) ((globalView col q i).image Prod.fst) / 3), mul_pos hw.1.1 (by positivity), fun r hr => ?_, ?_⟩
        · have h1 := horiz_all (col := col) hq r hr
          have h2 := hw.1.2
          nlinarith
        · rw [e]; simp; ring
      · refine Or.inr ⟨sa, sb, d1, Or.inr ?_⟩
        have h3 : 0 < min (horiz (q i) ((globalView col q i).image Prod.fst) / 3) (gap (q a) (q b) (q i)) :=
          lt_min (by positivity) hg
        have h4 := min_le_left (horiz (q i) ((globalView col q i).image Prod.fst) / 3) (gap (q a) (q b) (q i))
        unfold downBy
        obtain ⟨w, hw, e⟩ := aim5_param (S := (globalView col q i).image Prod.fst) (z := q i) hχ fun w =>
          lower (q a) (q b) (q i 0 + w.1 * (inward (q a) (q b) (q i) *
            min (horiz (q i) ((globalView col q i).image Prod.fst) / 3) (gap (q a) (q b) (q i))))
        refine ⟨w.1 * min (horiz (q i) ((globalView col q i).image Prod.fst) / 3) (gap (q a) (q b) (q i)),
          mul_pos hw.1.1 h3, fun r hr => ?_, ?_⟩
        · have h1 := horiz_all (col := col) hq r hr
          have h2 := hw.1.2
          nlinarith
        · rw [e]; simp [lower]; ring
    · rw [ite_eq_left d1]; exact Or.inl rfl
  · left
    obtain ⟨y, hy, hy1⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, q a 1 ≤ y 1 :=
      hs.elim (fun h => ⟨_, ma h, le_rfl⟩) fun h => ⟨_, mb h, hl.le⟩
    have top : ∀ y ∈ (globalView col q i).image Prod.fst, q a 1 ≤ y 1 →
        (y = q a ∧ SeesOpaque q i a) ∨ (y = q b ∧ SeesOpaque q i b) := fun y hy h => by
      obtain ⟨j, -, j2, rfl⟩ := mem_vis.1 hy
      by_cases ja : j = a
      · rw [ja] at j2 ⊢; exact Or.inl ⟨rfl, j2⟩
      by_cases jb : j = b
      · rw [jb] at j2 ⊢; exact Or.inr ⟨rfl, j2⟩
      · exact absurd (hin j ja jb).1 (not_lt.2 h)
    obtain ⟨hL, -⟩ := left_mem ⟨y, hy⟩
    obtain ⟨hR, -⟩ := right_mem ⟨y, hy⟩
    have c1 : ¬ (leftEnd ((globalView col q i).image Prod.fst) 1 = rightEnd ((globalView col q i).image Prod.fst) 1 ∧
        leftEnd ((globalView col q i).image Prod.fst) 0 < rightEnd ((globalView col q i).image Prod.fst) 0) := by
      rintro ⟨h1, h2⟩
      have h3 : q a 1 ≤ leftEnd ((globalView col q i).image Prod.fst) 1 := by
        rcases hs with h | h
        · rw [ea h]
        · rw [h1, eb h]; exact hl.le
      rcases top _ hL h3 with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases top _ hR (h1 ▸ h3) with ⟨k3, k4⟩ | ⟨k3, k4⟩
      · rw [k1, k3] at h2; exact lt_irrefl _ h2
      · exact both ⟨k2, k4⟩
      · exact both ⟨k4, k2⟩
      · rw [k1, k3] at h2; exact lt_irrefl _ h2
    unfold midRule5By
    rw [ite_eq_left c1]
    exact ite_eq_right fun h => by have := h.2 y hy; linarith

/-- **A robot below level ends that sees neither of them**, in its frame: the nearest robots that hide the two ends are in sight,
higher, one on each side.  So it is no end of its view, it lies strictly between the two ends of its view, and it moves only if these
are level and it is on their level, or below it and in their disc. -/
theorem blind_frame (hq : Function.Injective q) {a b i : Fin n}
    (hin : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1 ∧ q a 0 < q j 0 ∧ q j 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (na : ¬ SeesOpaque q i a) (nb : ¬ SeesOpaque q i b) :
    leftEnd ((globalView col q i).image Prod.fst) 0 < q i 0 ∧ q i 0 < rightEnd ((globalView col q i).image Prod.fst) 0 ∧
    (∃ y ∈ (globalView col q i).image Prod.fst, q i 1 < y 1) ∧
    (rule5By χ (q i) (globalView col q i) = q i ∨
      (leftEnd ((globalView col q i).image Prod.fst) 1 = rightEnd ((globalView col q i).image Prod.fst) 1 ∧
        leftEnd ((globalView col q i).image Prod.fst) 0 < rightEnd ((globalView col q i).image Prod.fst) 0 ∧
        (q i 1 = leftEnd ((globalView col q i).image Prod.fst) 1 ∨
          (q i 1 < leftEnd ((globalView col q i).image Prod.fst) 1 ∧
            InDisc (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i))))) := by
  obtain ⟨i1, i2, i3⟩ := hin i ia ib
  have hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rw [(term_iff hq).1, (term_iff hq).2]
    rintro (h | h)
    · have := h.le a; linarith
    · have := h.le b; linarith
  obtain ⟨l, l1, -, ⟨t, t0, t1, e0, e1⟩, ls⟩ := StageInside.nearest hq na
  obtain ⟨l', l1', -, ⟨t', t0', t1', e0', e1'⟩, ls'⟩ := StageInside.nearest hq nb
  have ml : q l ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨l, l1, ls, rfl⟩
  have ml' : q l' ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨l', l1', ls', rfl⟩
  have lx : q l 0 < q i 0 := by rw [e0]; nlinarith
  have ly : q i 1 < q l 1 := by rw [e1]; nlinarith
  have lx' : q i 0 < q l' 0 := by rw [e0']; nlinarith
  obtain ⟨-, hL0⟩ := left_mem ⟨_, ml⟩
  obtain ⟨-, hR0⟩ := right_mem ⟨_, ml⟩
  have xl : leftEnd ((globalView col q i).image Prod.fst) 0 < q i 0 := (hL0 _ ml).trans_lt lx
  have xr : q i 0 < rightEnd ((globalView col q i).image Prod.fst) 0 := lx'.trans_le (hR0 _ ml')
  refine ⟨xl, xr, ⟨_, ml, ly⟩, ?_⟩
  unfold rule5By
  rw [ite_eq_right hT]
  unfold midRule5By
  by_cases c1 : leftEnd ((globalView col q i).image Prod.fst) 1 = rightEnd ((globalView col q i).image Prod.fst) 1 ∧
      leftEnd ((globalView col q i).image Prod.fst) 0 < rightEnd ((globalView col q i).image Prod.fst) 0
  · rw [ite_eq_right (not_not.2 c1)]
    by_cases c2 : q i 1 = leftEnd ((globalView col q i).image Prod.fst) 1
    · exact Or.inr ⟨c1.1, c1.2, Or.inl c2⟩
    rw [ite_eq_right c2]
    by_cases c3 : leftEnd ((globalView col q i).image Prod.fst) 1 < q i 1 ∨
        ∃ x, Above (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst))
          ((globalView col q i).image Prod.fst) x
    · rw [ite_eq_left c3]; exact Or.inl rfl
    rw [ite_eq_right c3]
    have c4 : q i 1 < leftEnd ((globalView col q i).image Prod.fst) 1 :=
      lt_of_le_of_ne (not_lt.1 fun h => c3 (Or.inl h)) c2
    by_cases c5 : OnCirc (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i)
    · exact Or.inr ⟨c1.1, c1.2, Or.inr ⟨c4, le_of_eq c5⟩⟩
    rw [ite_eq_right c5]
    unfold looseRule5By
    by_cases d1 : InDisc (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i)
    · exact Or.inr ⟨c1.1, c1.2, Or.inr ⟨c4, d1⟩⟩
    · rw [ite_eq_left d1]; exact Or.inl rfl
  · rw [ite_eq_left c1]
    exact Or.inl (ite_eq_right fun h => by have := h.2 _ ml; linarith)

/-- **A robot below level ends that sees one of them**, for every choice.  It moves only if it sees both and is in the disc.  If it
is not on the circle, its distance to the column of `e` does not get smaller, or it is still a third of the distance of the ends. -/
theorem pair_mid (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {j : Fin n} (je : j ≠ e) (jf : j ≠ f) (h : SeesOpaque p j e ∨ SeesOpaque p j f) :
    step5 χ n m col τ s p j = p j ∨ (SeesOpaque p j e ∧ SeesOpaque p j f ∧ Cap (p e) (p f) (p j) ∧
      (Rim (p e) (p f) (p j) ∨ o * p e 0 - o * p j 0 ≤ o * p e 0 - o * step5 χ n m col τ s p j 0 ∨
        (o * p e 0 - o * p f 0) / 3 ≤ o * p e 0 - o * step5 χ n m col τ s p j 0)) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hq := fl_inj (hs j) hp
  have G := H.flip (hs j)
  have v : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have k0 : ∀ k, fl (s j) p k 0 = s j * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl (s j) p k 1 = p k 1 := fun k => flip_one' _ _
  have kk : Program.flip (s j) (fl (s j) p j) = p j := Program.flip_flip (hs j) _
  have os := (sg_mul (hs j) H.ho).2
  have ss : s j * s j = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  obtain ⟨q, hqd⟩ : ∃ q, q = fl (s j) p := ⟨_, rfl⟩
  rw [← hqd] at hq G v e1 k0 k1 kk
  clear hqd
  have hx : o * step5 χ n m col τ s p j 0 = o * s j * rule5By χ (q j) (globalView col q j) 0 := by
    rw [e1, flip_zero', mul_assoc]
  rcases G.ho with h1 | h1
  · have g0 : ∀ k, o * p k 0 = q k 0 := fun k => by rw [k0, ← os, h1, one_mul]
    have hab : q f 0 < q e 0 := by have := G.lt; rw [h1] at this; linarith
    rcases mid_frame (col := col) hχ hq (i := j) G.lev hab (fun k kf ke => by
      have a1 := G.strict ke kf
      rw [h1] at a1
      exact ⟨by rw [G.lev]; exact G.low k ke kf, by linarith [a1.1], by linarith [a1.2]⟩) jf je
      (h.symm.imp (v f).2 (v e).2) with M | ⟨m1, m2, m3, m4⟩
    · left; rw [e1, M]; exact kk
    refine Or.inr ⟨(v e).1 m2, (v f).1 m1, ?_, ?_⟩
    · have := (inDisc_iff hab).1 m3
      rw [cap_sign H.ho, g0, g0, g0, ← k1, ← k1, ← G.lev]; linarith
    · rw [hx, h1, one_mul, g0, g0, g0]
      rcases m4 with m4 | ⟨δ, d0, d1, d2⟩
      · left
        have := (onCirc_iff hab).1 m4
        rw [k0, k0, k0, k1, k1, H.lev] at this
        unfold Rim
        calc _ = _ := this
          _ = s j * s j * ((p j 0 - p e 0) * (p f 0 - p j 0)) := by ring
          _ = _ := by rw [ss, one_mul]
      · right
        have a1 := G.strict je jf
        rw [h1] at a1
        have a2 := d1 e (by intro h; rw [h] at a1; exact lt_irrefl _ a1.2)
        rw [abs_of_pos (by linarith [a1.2])] at a2
        unfold inward midX at d2
        split_ifs at d2 with g
        · left; linarith
        · right; linarith
  · have g0 : ∀ k, o * p k 0 = -q k 0 := fun k => by rw [k0, ← os, h1]; ring
    have hab : q e 0 < q f 0 := by have := G.lt; rw [h1] at this; linarith
    rcases mid_frame (col := col) hχ hq (i := j) G.lev.symm hab (fun k ke kf => by
      have a1 := G.strict ke kf
      rw [h1] at a1
      exact ⟨G.low k ke kf, by linarith [a1.2], by linarith [a1.1]⟩) je jf
      (h.imp (v e).2 (v f).2) with M | ⟨m1, m2, m3, m4⟩
    · left; rw [e1, M]; exact kk
    refine Or.inr ⟨(v e).1 m1, (v f).1 m2, ?_, ?_⟩
    · have := (inDisc_iff hab).1 m3
      rw [cap_sign H.ho, g0, g0, g0, ← k1, ← k1]; linarith
    · rw [hx, h1, g0, g0, g0]
      rcases m4 with m4 | ⟨δ, d0, d1, d2⟩
      · left
        have := (onCirc_iff hab).1 m4
        rw [k0, k0, k0, k1, k1] at this
        unfold Rim
        calc _ = _ := this
          _ = s j * s j * ((p j 0 - p e 0) * (p f 0 - p j 0)) := by ring
          _ = _ := by rw [ss, one_mul]
      · right
        have a1 := G.strict je jf
        rw [h1] at a1
        have a2 := d1 e (by intro h; rw [h] at a1; exact lt_irrefl _ a1.2)
        rw [abs_of_neg (by linarith [a1.2])] at a2
        unfold inward midX at d2
        split_ifs at d2 with g
        · right; linarith
        · left; linarith

/-- **A robot below level ends that sees neither of them**, for every choice: it stays, or two robots `u`, `w` in its sight are
level, one on each side of it, and it is on their level, or below it and in the disc over them. -/
theorem blind_pair (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {j : Fin n} (je : j ≠ e) (jf : j ≠ f) (na : ¬ SeesOpaque p j e) (nb : ¬ SeesOpaque p j f) :
    step5 χ n m col τ s p j = p j ∨ ∃ u w, u ≠ j ∧ w ≠ j ∧ SeesOpaque p j u ∧ SeesOpaque p j w ∧ p u 1 = p w 1 ∧
      p u 0 < p j 0 ∧ p j 0 < p w 0 ∧ (p j 1 = p u 1 ∨ (p j 1 < p u 1 ∧ Cap (p u) (p w) (p j))) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hq := fl_inj (hs j) hp
  have G := H.flip (hs j)
  have vs : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have k0 : ∀ k, fl (s j) p k 0 = s j * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl (s j) p k 1 = p k 1 := fun k => flip_one' _ _
  have kk : Program.flip (s j) (fl (s j) p j) = p j := Program.flip_flip (hs j) _
  obtain ⟨q, hqd⟩ : ∃ q, q = fl (s j) p := ⟨_, rfl⟩
  rw [← hqd] at hq G vs e1 k0 k1 kk
  clear hqd
  obtain ⟨a, b, hin, ja, jb, na', nb'⟩ : ∃ a b : Fin n, (∀ k, k ≠ a → k ≠ b → q k 1 < q a 1 ∧ q a 0 < q k 0 ∧ q k 0 < q b 0) ∧
      j ≠ a ∧ j ≠ b ∧ ¬ SeesOpaque q j a ∧ ¬ SeesOpaque q j b := by
    rcases G.ho with h1 | h1
    · refine ⟨f, e, fun k kf ke => ?_, jf, je, fun h => nb ((vs f).1 h), fun h => na ((vs e).1 h)⟩
      have a1 := G.strict ke kf
      rw [h1] at a1
      exact ⟨by rw [G.lev]; exact G.low k ke kf, by linarith [a1.1], by linarith [a1.2]⟩
    · refine ⟨e, f, fun k ke kf => ?_, je, jf, fun h => na ((vs e).1 h), fun h => nb ((vs f).1 h)⟩
      have a1 := G.strict ke kf
      rw [h1] at a1
      exact ⟨G.low k ke kf, by linarith [a1.2], by linarith [a1.1]⟩
  obtain ⟨xl, xr, ⟨y, hy, -⟩, M | ⟨c1, c2, c3⟩⟩ := blind_frame (col := col) (χ := χ) hq hin ja jb na' nb'
  · left; rw [e1, M]; exact kk
  right
  obtain ⟨u, u1, us, hu⟩ := mem_vis.1 (left_mem ⟨y, hy⟩).1
  obtain ⟨w, w1, ws, hw⟩ := mem_vis.1 (right_mem ⟨y, hy⟩).1
  rw [← hu, ← hw] at c1 c2 c3
  rw [← hu] at xl
  rw [← hw] at xr
  have c4 : q j 1 = q u 1 ∨ (q j 1 < q u 1 ∧ (q j 1 - q u 1) ^ 2 ≤ (q j 0 - q u 0) * (q w 0 - q j 0)) :=
    c3.imp id fun h => ⟨h.1, (inDisc_iff c2).1 h.2⟩
  have c5 := c1
  simp only [k0, k1] at c4 c5 xl xr
  rcases hs j with h | h <;> rw [h] at c4 xl xr
  · refine ⟨u, w, u1, w1, (vs u).1 us, (vs w).1 ws, c5, by linarith, by linarith, ?_⟩
    rcases c4 with c4 | ⟨c4, c6⟩
    · exact Or.inl c4
    · exact Or.inr ⟨c4, by unfold Cap; linarith [c6]⟩
  · refine ⟨w, u, w1, u1, (vs w).1 ws, (vs u).1 us, c5.symm, by linarith, by linarith, ?_⟩
    rcases c4 with c4 | ⟨c4, c6⟩
    · exact Or.inl (c4.trans c5)
    · refine Or.inr ⟨by rw [← c5]; exact c4, ?_⟩
      unfold Cap
      rw [← c5]
      linarith [c6]

/-- **In any round from level ends the robots below stay near the old columns**: beyond the ends by at most a third of their
distance.  For every step rule. -/
theorem first_columns {p' : Config n} {τ : Set (Fin n)} (R : Round τ p p') (H : Pair o p e f) {j : Fin n} (je : j ≠ e) (jf : j ≠ f) :
    o * p' j 0 ≤ o * p e 0 + (o * p e 0 - o * p f 0) / 3 ∧ o * p f 0 - (o * p e 0 - o * p f 0) / 3 ≤ o * p' j 0 := by
  obtain ⟨s1, s2⟩ := H.strict je jf
  have n1 : ¬ Outer 1 p j := fun h => by
    have a := h.le e
    have b := h.le f
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2 <;> linarith
  have n2 : ¬ Outer (-1) p j := fun h => by
    have a := h.le e
    have b := h.le f
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2 <;> linarith
  cases R.mid j n1 n2 with
  | stay h => rw [h]; constructor <;> linarith
  | short h1 _ _ =>
    have a := h1 f (by intro h; rw [h] at s1; exact lt_irrefl _ s1)
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2 ⊢
    · have k : |p f 0 - p j 0| = p j 0 - p f 0 := by rw [abs_of_neg (by linarith)]; ring
      rw [k] at a
      obtain ⟨a1, a2⟩ := abs_lt.1 a
      constructor <;> linarith
    · have k : |p f 0 - p j 0| = p f 0 - p j 0 := abs_of_pos (by linarith)
      rw [k] at a
      obtain ⟨a1, a2⟩ := abs_lt.1 a
      constructor <;> linarith
  | long a b hl ha hb xa xb h hA =>
    have a1 := H.he.le a
    have a2 := H.he.le b
    have a3 := H.hf.le a
    have a4 := H.hf.le b
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2 a1 a2 a3 a4 ⊢ <;> constructor <;> linarith

variable {u : ℕ}

/-- The end `f` does not come back. -/
theorem f_out (hf : ∀ r, u ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) : ∀ r, u ≤ r → r ≤ T → o * c r f 0 ≤ o * c u f 0 := by
  intro r h
  induction r, h using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ r h ih => exact fun h' => (hf r h (by omega)).trans (ih (by omega))

/-- The end `e` that goes out makes the distance to the old column of `f` at least four times as long. -/
theorem wide_four (hr : Run (step5 χ) col σ c) (hu : Pair o (c u) e f) (hw : o * c u e 0 < o * c (u + 1) e 0) :
    4 * (o * c u e 0 - o * c u f 0) ≤ o * c (u + 1) e 0 - o * c u f 0 := by
  obtain ⟨s, hs, es⟩ := hr.step u
  have hσ : e ∈ σ u := by
    by_contra hno
    rw [run_rounds_idle hr u e hno] at hw; exact lt_irrefl _ hw
  have h := (pair_round (χ := χ) (col := col) (hr.inj u) hu hs hσ).2
  rw [← es] at h
  exact h hw

/-- **The moves that `pair_mid` does not control**: in round `r` robot `j` moves, and it is on the circle over the two ends or
sees neither of them. -/
def Risky (c : ℕ → Config n) (e f j : Fin n) (r : ℕ) : Prop :=
  c (r + 1) j ≠ c r j ∧ (Rim (c r e) (c r f) (c r j) ∨ ¬ (SeesOpaque (c r) j e ∨ SeesOpaque (c r) j f))

/-- How many such moves robot `j` makes from round `t` to `T - 1`. -/
def risks (c : ℕ → Config n) (e f j : Fin n) (t T : ℕ) : ℕ := ((Finset.Ico t T).filter fun r => Risky c e f j r).card

theorem risks_succ (c : ℕ → Config n) (e f j : Fin n) (h : t ≤ T) :
    risks c e f j t (T + 1) = risks c e f j t T + if Risky c e f j T then 1 else 0 := by
  unfold risks; rw [Finset.card_filter, Finset.card_filter, Finset.sum_Ico_succ_top h]

/-- **After its own widening an end stays far from all columns**: the distance from its column to a robot is at least a third of the
distance to the old column of `f`, times `2 / 3` for each risky move of the robot, if no risky move is a long one. -/
theorem columns_far (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hu : Pair o (c u) e f) (hw : o * c u e 0 < o * c (u + 1) e 0)
    (H : ∀ r, u + 1 ≤ r → r ≤ T → Pair o (c r) e f) (hf : ∀ r, u ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0)
    (he : ∀ r, u + 1 ≤ r → r ≤ T → c r e = c (u + 1) e)
    (hm : ∀ r, u + 1 ≤ r → r < T → ∀ j, j ≠ e → j ≠ f → Risky c e f j r → j ∉ longs (c r) (c (r + 1))) :
    ∀ r, u + 1 ≤ r → r ≤ T → ∀ j, j ≠ e → j ≠ f →
      (o * c (u + 1) e 0 - o * c u f 0) * (2 / 3) ^ risks c e f j (u + 1) r ≤ 3 * (o * c (u + 1) e 0 - o * c r j 0) := by
  have h4 := wide_four hr hu hw
  have h5 := hu.lt
  intro r h
  induction r, h using Nat.le_induction with
  | base =>
    intro _ j je jf
    have := (first_columns (run_rounds hχ hr u) hu je jf).1
    have h0 : risks c e f j (u + 1) (u + 1) = 0 := by simp [risks]
    rw [h0, pow_zero]
    linarith
  | succ r h ih =>
    intro h' j je jf
    have ih := ih (by omega) j je jf
    have hP := H r h (by omega)
    have er := he r h (by omega)
    rw [risks_succ c e f j h]
    by_cases hj : c (r + 1) j = c r j
    · rw [ite_eq_right fun h => h.1 hj, add_zero, hj]; exact ih
    by_cases hR : Risky c e f j r
    · rw [ite_eq_left hR, pow_succ]
      obtain ⟨s1, s2⟩ := hP.strict je jf
      have hl := hm r h (by omega) j je jf hR
      have n1 : ¬ Outer 1 (c r) j := fun h => by
        have a := h.le e
        have b := h.le f
        rcases hP.ho with ho | ho <;> rw [ho] at s1 s2 <;> linarith
      have n2 : ¬ Outer (-1) (c r) j := fun h => by
        have a := h.le e
        have b := h.le f
        rcases hP.ho with ho | ho <;> rw [ho] at s1 s2 <;> linarith
      have a : |c (r + 1) j 0 - c r j 0| < |c r e 0 - c r j 0| / 3 := by
        by_contra hno
        exact hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, n1, n2, e,
          fun h => by rw [h] at s2; exact lt_irrefl _ s2, not_lt.1 hno⟩)
      have key : 2 * (o * c r e 0 - o * c r j 0) ≤ 3 * (o * c r e 0 - o * c (r + 1) j 0) := by
        rcases hP.ho with ho | ho <;> rw [ho] at s2 ⊢
        · rw [abs_of_pos (show 0 < c r e 0 - c r j 0 by linarith)] at a
          have := (abs_lt.1 a).2; linarith
        · rw [abs_of_neg (show c r e 0 - c r j 0 < 0 by linarith)] at a
          have := (abs_lt.1 a).1; linarith
      rw [er] at key
      linarith
    · rw [ite_eq_right hR, add_zero]
      have h1 : SeesOpaque (c r) j e ∨ SeesOpaque (c r) j f := by
        by_contra hno; exact hR ⟨hj, Or.inr hno⟩
      have h2 : ¬ Rim (c r e) (c r f) (c r j) := fun h => hR ⟨hj, Or.inl h⟩
      obtain ⟨s, hs, es⟩ := hr.step r
      have h6 := pair_mid (χ := χ) (col := col) hχ (hr.inj r) hP (τ := σ r) hs je jf h1
      rw [← es] at h6
      have h7 := f_out hf r (by omega) (by omega)
      rcases h6 with h6 | ⟨-, -, -, h6 | h6 | h6⟩
      · exact absurd h6 hj
      · exact absurd h6 h2
      · rw [er] at h6; linarith
      · rw [er] at h6
        have h8 : ((2 : ℝ) / 3) ^ risks c e f j (u + 1) r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ o * c (u + 1) e 0 - o * c u f 0 by linarith)
        linarith

/-- **How often the other end goes out in a later series.**  The end `e` went out in round `u` and then keeps its place; the two
ends stay level and above all others, and `f` never goes inside.  Let `[t, s)` be any epoch after round `u`.  Until `s` every robot
below makes at most `k` risky moves, and none of them is a long one.  If some robot `d` is outside in all rounds from
`u + 1` to `T`, and moves only when it sees an end, then `f` goes out at most `k` times from `s` to `T`. -/
theorem later_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hu : Pair o (c u) e f) (hw : o * c u e 0 < o * c (u + 1) e 0)
    (H : ∀ r, u + 1 ≤ r → r ≤ T → Pair o (c r) e f) (hf : ∀ r, u ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0)
    (he : ∀ r, u + 1 ≤ r → r ≤ T → c r e = c (u + 1) e) {s : ℕ} (hE : RoundEpoch σ t s) (hut : u + 1 ≤ t) (hsT : s ≤ T)
    (hm : ∀ r, u + 1 ≤ r → r < s → ∀ j, j ≠ e → j ≠ f → Risky c e f j r → j ∉ longs (c r) (c (r + 1)))
    (hk : ∀ j, j ≠ e → j ≠ f → risks c e f j (u + 1) s ≤ k)
    (de : d ≠ e) (df : d ≠ f) (hd : ∀ r, u + 1 ≤ r → r ≤ T → ¬ Cap (c r e) (c r f) (c r d))
    (hdm : ∀ r, u + 1 ≤ r → r < T → c (r + 1) d ≠ c r d → SeesOpaque (c r) d e ∨ SeesOpaque (c r) d f) : outs c f s T ≤ k := by
  obtain ⟨r, r1, r2, r3⟩ := hE.2 e
  have h4 := wide_four hr hu hw
  have h5 := hu.lt
  -- the outside robot keeps its place
  have fix : ∀ r, u + 1 ≤ r → r ≤ T → c r d = c (u + 1) d := by
    intro r h
    induction r, h using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ r h ih =>
      intro h'
      rw [← ih (by omega)]
      by_contra hne
      have h1 := hdm r h (by omega) hne
      obtain ⟨s', hs, es⟩ := hr.step r
      have h6 := pair_mid (χ := χ) (col := col) hχ (hr.inj r) (H r h (by omega)) (τ := σ r) hs de df h1
      rw [← es] at h6
      rcases h6 with h6 | ⟨-, -, h6, -⟩
      · exact hne h6
      · exact hd r h (by omega) h6
  have far := columns_far (T := r) hχ hr hu hw (fun r' a b => H r' a (by omega)) (fun r' a b => hf r' a (by omega))
    (fun r' a b => he r' a (by omega)) (fun r' a b => hm r' a (by omega)) r (by omega) le_rfl
  have hdc := (first_columns (run_rounds hχ hr u) hu de df).2
  have er := he r (by omega) (by omega)
  have key : outs c f r T < k + 1 := by
    refine blind_bound hr (t := r) (T := T) (k := k + 1) (by omega) (fun r' a b => H r' (by omega) b) (fun r' a b => hf r' (by omega) b)
      (fun r' a b => (he r' (by omega) b).trans er.symm) r3 ((he (r + 1) (by omega) (by omega)).trans er.symm) de df
      ((fix T (by omega) le_rfl).trans (fix r (by omega) (by omega)).symm) (fun j j1 j2 => ?_) (hd T (by omega) le_rfl)
    have h6 := far j j1 j2
    have h7 : risks c e f j (u + 1) r ≤ k := by
      refine le_trans ?_ (hk j j1 j2)
      unfold risks
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl (by omega)))
    have hV : 0 ≤ o * c (u + 1) e 0 - o * c u f 0 := by linarith
    have h8 : ((1 : ℝ) / 4) ^ k ≤ (2 / 3) ^ risks c e f j (u + 1) r :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) h7).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    have h9 := (mul_le_mul_of_nonneg_left h8 hV).trans h6
    have h10 : ((1 : ℝ) / 4) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; norm_num
    have h11 : o * c (u + 1) e 0 - o * c u f 0 ≤ 4 ^ k * (3 * (o * c (u + 1) e 0 - o * c r j 0)) := by
      calc _ = (o * c (u + 1) e 0 - o * c u f 0) * (((1 : ℝ) / 4) ^ k * 4 ^ k) := by rw [h10, mul_one]
        _ = 4 ^ k * ((o * c (u + 1) e 0 - o * c u f 0) * ((1 : ℝ) / 4) ^ k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)
    rw [er, fix r (by omega) (by omega), pow_succ]
    linarith
  have mono : outs c f s T ≤ outs c f r T := by
    unfold outs
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico (by omega) le_rfl))
  omega

/-- **Without risky moves a later series is over after one epoch**: if until `s` every robot below that moves sees an end and is not
on the circle, then `f` does not go out from `s` to `T`. -/
theorem later_series (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hu : Pair o (c u) e f) (hw : o * c u e 0 < o * c (u + 1) e 0)
    (H : ∀ r, u + 1 ≤ r → r ≤ T → Pair o (c r) e f) (hf : ∀ r, u ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0)
    (he : ∀ r, u + 1 ≤ r → r ≤ T → c r e = c (u + 1) e) {s : ℕ} (hE : RoundEpoch σ t s) (hut : u + 1 ≤ t) (hsT : s ≤ T)
    (hm : ∀ r, u + 1 ≤ r → r < s → ∀ j, j ≠ e → j ≠ f → ¬ Risky c e f j r)
    (de : d ≠ e) (df : d ≠ f) (hd : ∀ r, u + 1 ≤ r → r ≤ T → ¬ Cap (c r e) (c r f) (c r d))
    (hdm : ∀ r, u + 1 ≤ r → r < T → c (r + 1) d ≠ c r d → SeesOpaque (c r) d e ∨ SeesOpaque (c r) d f) : outs c f s T = 0 := by
  refine Nat.le_zero.1 (later_count hχ hr hu hw H hf he hE hut hsT (fun r a b j j1 j2 h => absurd h (hm r a b j j1 j2))
    (fun j j1 j2 => ?_) de df hd hdm)
  unfold risks
  rw [Finset.filter_false_of_mem fun r h => hm r (Finset.mem_Ico.1 h).1 (Finset.mem_Ico.1 h).2 j j1 j2, Finset.card_empty]

/-- **The way out of `blind_pair` is not closed by geometry alone.**  Two robots `u`, `w` at mirror places ON the semicircle over
level ends `a`, `b` (here `a = (-5,0)`, `b = (5,0)`, `u = (-4,-3)`, `w = (4,-3)`) are level, and a place `d = (0,-6)` between
their columns and below them is in the disc over `u w` but OUTSIDE the disc over `a b`.  So dropping `hdm` of `later_count`
needs the dynamics (that no such level pair is in the sight of a blind `d`), not only the position of `d` outside the disc. -/
theorem mirror_pair_cap : ∃ a b u w d : P, a 1 = b 1 ∧ a 0 < b 0 ∧ u 1 = w 1 ∧ u 1 < a 1 ∧
    (u 1 - a 1) ^ 2 = (u 0 - a 0) * (b 0 - u 0) ∧ (w 1 - a 1) ^ 2 = (w 0 - a 0) * (b 0 - w 0) ∧
    u 0 < d 0 ∧ d 0 < w 0 ∧ d 1 < u 1 ∧ Cap u w d ∧ ¬ Cap a b d := by
  refine ⟨!₂[-5, 0], !₂[5, 0], !₂[-4, -3], !₂[4, -3], !₂[0, -6], ?_⟩
  simp only [Cap]
  norm_num

end Blind

end

end MobilityMatters.Survey.Separation.Opaque.FiveWidenings
