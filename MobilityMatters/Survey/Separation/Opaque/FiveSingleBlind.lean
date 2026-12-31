module

public import MobilityMatters.Survey.Separation.Opaque.FiveManyCircle

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: five robots, a single robot that does not see `f`

Hub task #7314 (item 1 of the list in `Opaque/FiveManyCircle.lean`, #7278), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`,
#7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong
to Lemma 3, pp. 18-19).  **Item (1) of the task is proved: the ends of the view of a single blind robot, and where it lands.  Item (2) is proved while the
two low robots are not both on the semicircle over the ends.  Item (3) is proved in part: at most 7 rounds with a move, unless a robot moves in a state with
two robots on that semicircle.  Whether a run can come back to such a state for ever is OPEN**, so there is neither a full bound nor an endless
run.  No survey row is booked.

`f` is on top: all others are strictly lower and strictly further on the side `o` (`FivePairRoundsTop`).  `e` is the outermost robot of the side `o`.
A robot is *blind* if it is neither `f` nor `e` and does not see `f`; only blind robots move, besides `e` (`fivePairRounds_blind`).  `k` is the robot that
hides `f` from the blind robot `j`, and `w` is the fifth robot.

| source | Lean name | status |
|---|---|---|
| where a robot lands from below two level ends, with one more robot in sight | `FiveSingleBlindMove`, `fiveSingleBlind_frame` | PROVED, hypotheses: `Chooser χ`, at least one colour, the third robot is lower than the ends and not on the semicircle together with the mover |
| the view and the landing of a robot that moves | `fiveSingleBlind_open` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct places, `o = 1` or `-1`, `f` on top; the landing only for the cases in its statement |
| **item (1): the three kinds of moves of a single blind robot** | `fiveSingleBlind_ends` | PROVED, hypotheses: `Chooser χ`, `n = 5`, distinct places, `o`, `f` on top, at most one blind robot |
| item (1): the landing in the third kind | `fiveSingleBlind_step` | PROVED, hypotheses: `Chooser χ`, distinct places, `o`, `f` on top, the five places, the two low robots are not both on the semicircle |
| after a short move down from the level of `w` and `e` nobody but `e` moves | `FiveSingleBlindDead`, `fiveSingleBlind_dead` | PROVED, hypotheses: `Chooser χ`, distinct places, `o`, `f` on top, the state |
| **item (2): what hides `f` after the robot's own move** | `fiveSingleBlind_again` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top before and after the round, `e` rests, third kind, not both on the semicircle |
| every move of the third kind keeps the state and lowers the rank | `fiveSingleBlindRank`, `fiveSingleBlind_base` | PROVED, hypotheses: as in the row above, `f` on top before the round |
| **item (3) in part: at most 7 rounds with a move, or a move in a state with two robots on the semicircle** | `fiveSingleBlind_count` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top and the end of the side `o` rests in all these rounds |
| an endless run comes back to such a state for ever | `FiveSingleBlindBoth`, `fiveSingleBlind_endless` | PROVED, hypotheses: as in the row above for all later rounds, and moves for ever; that there is such a run is not claimed |
| moves with both low robots on the semicircle; rounds in which `e` moves; six robots or more | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as an all-choices statement for every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

* The mover is not higher than the two ends of its view, and these are level.  It sees `k`, which is higher than it.  So there are three kinds of moves.
  First kind: the ends are `w` and `e`, and `j` is on their level; it makes a short move down.  Second kind: the ends are `k` and `w`, and `e` is hidden; `j`
  lands between them, off the line `f`, `k`.  Third kind: the ends are `e` and one of `k`, `w`, and the other one is lower, like `j`.
* After the first kind `k` is above the level of `w` and `e`, `j` sees it, and the program lets `j` rest.  After the second kind all see `f`.
* In the third kind the end `a` sees `f` and rests, so the two low robots stay below `a` and `e`.  A move ends on the semicircle over `a`, `e`, or it is a dive from a
  rational place of the semicircle into the disc, or a short move down above a robot in the same column.  `Good5` keeps the landing from rational places and
  from the lines through the other robot and an end.  So the rank of the two places drops, and it is at most 6.
* With two blind robots one more round comes first (`fiveManyCircle_after`).
* If both low robots are on the semicircle, the long moves of the program are possible, and the rank says nothing.

## The search before the proof

Scratch programs in Python, about 6 CPU-minutes, in the notes of #7314 (not in the repository): the literal rule with exact rationals and certified
intervals; places are samples.  All 28465 starts were planted, none is idle: 12381 had a move, 471 had two rounds with a move, none had three.  The claims on
the ends and the landing held in all of them.  The control with four robots was not run again; it is the one reported in #7278.  This is evidence, no proof,
and no theorem uses it.

## What is left, as a flat list

1. Five robots, `e` at rest, both low robots on the semicircle over `a`, `e`: a bound on the moves, or an endless run.
2. Five robots: a bound that includes the rounds in which `e` moves.
3. Six robots or more.
4. `Leaves5`: how often an end goes inside, over all pairs.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveLonely
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveCircleMoves
open MobilityMatters.Survey.Separation.Opaque.FiveManyCircle

noncomputable section

open Classical

/-! ## One move, in the frame of the robot -/

section Frame

variable {m : ℕ} {a b z w x : P} {S : Finset P} {V : Finset (P × Fin m)} {χ : Choice}

/-- The height of `y` under the level of `a`, over the radius, is the sine of a rational multiple of `π`. -/
def FiveSingleBlindRat (a b y : P) : Prop := ∃ r : ℚ, (Program.unit a b y).2 = -Real.sin (r * Real.pi)

/-- `z` is on a line through an end and the robot `w`, and `w` is outside the disc over the ends. -/
def FiveSingleBlindBlock (a b z w : P) : Prop := ¬ InDisc a b w ∧ (turn a w z = 0 ∨ turn b w z = 0)

/-- **Where a robot lands** that goes from `z` to `x`, below the level ends `a`, `b`, if `w` is the only other robot in sight: below the ends, in another
column than `w`, on no line through `w` and an end; by a short move down if `w` is below it in its column (first case); otherwise off the lines through its old
place and an end, and on the semicircle, or from a rational place of the semicircle into the disc. -/
structure FiveSingleBlindMove (a b z w x : P) : Prop where
  low : x 1 < a 1
  col : x 0 ≠ w 0
  offa : turn a w x ≠ 0
  offb : turn b w x ≠ 0
  rat : OnCirc a b x → ¬ FiveSingleBlindRat a b x
  kind : (¬ OnCirc a b z ∧ InDisc a b z ∧ w 0 = z 0 ∧ w 1 < z 1) ∨
    ((turn a z x ≠ 0 ∧ turn b z x ≠ 0) ∧ InDisc a b x ∧
      ((¬ OnCirc a b z ∧ InDisc a b z ∧ OnCirc a b x) ∨
        (OnCirc a b z ∧ OnCirc a b x ∧ (FiveSingleBlindRat a b z ∨ FiveSingleBlindBlock a b z w)) ∨
        (OnCirc a b z ∧ FiveSingleBlindRat a b z)))

/-- Strictly below the ends and in the disc over them a place is strictly between their columns. -/
theorem fiveSingleBlind_inside (hab : a 0 < b 0) (hD : InDisc a b x) (hlt : x 1 < a 1) : a 0 < x 0 ∧ x 0 < b 0 := by
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hsq : 0 < (x 1 - a 1) ^ 2 := by
    have : x 1 - a 1 ≠ 0 := sub_ne_zero.2 hlt.ne
    positivity
  unfold InDisc midX at hD
  rw [hr] at hD
  constructor <;> by_contra h <;> nlinarith [not_lt.1 h]

/-- A short step aside does not end in the column of a robot in sight. -/
theorem fiveSingleBlind_col (hw : w ∈ S) (h0 : x 0 ≠ z 0) (h1 : |x 0 - z 0| < horiz z S / 3) : x 0 ≠ w 0 := by
  intro h
  have h2 : w 0 ≠ z 0 := by rw [← h]; exact h0
  have h3 := horiz_le hw h2
  rw [h] at h1
  have := abs_pos.2 (sub_ne_zero.2 h2)
  linarith

/-- What `Good5` says about the ends and the robot `w`. -/
theorem fiveSingleBlind_good (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hw : w ∈ S) (aw : a ≠ w) (bw : b ≠ w)
    (hlt : z 1 < a 1) (hx : x 1 < a 1) (hG : Good5 S z x) :
    turn a w x ≠ 0 ∧ turn b w x ≠ 0 ∧ (OnCirc a b x → ¬ FiveSingleBlindRat a b x) := by
  refine ⟨hG.2.2 a ha w hw aw, hG.2.2 b hb w hw bw, fun hC ⟨r, hr⟩ => ?_⟩
  have e : ∀ v, out z v 1 = v := fun v => P_ext (by simp [out]) (by simp [out])
  have := hG.1 a ha b hb 1 1 le_rfl le_rfl
  simp only [e] at this
  exact this hl hlt.ne' hab (FourRise.ratPt_of hab hC hx hr)

/-- A shift along the semicircle, seen from `z`. -/
theorem fiveSingleBlind_slide (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S) (hC : OnCirc a b z)
    (hlt : z 1 < a 1) : OnCirc a b (slide5By χ a b z S) ∧ slide5By χ a b z S 1 < a 1 ∧ slide5By χ a b z S 0 ≠ z 0 ∧
      |slide5By χ a b z S 0 - z 0| < horiz z S / 3 ∧ FiveCircleMovesOff a b z (slide5By χ a b z S) := by
  have h4 := slideStep_pos hab ha hz (RevisedThree.circ_between hab hC hlt).1 hlt
  have h5 : slideStep a b z S ≤ horiz z S / 3 := min_le_left _ _
  obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := z) hχ fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z S)
  have e' : slide5By χ a b z S = lower a b (z 0 + away a b z * w.1 * slideStep a b z S) := e
  obtain ⟨h1, h2⟩ := FourRise.slide_place hab ha hb hz hC hlt hw.1.1 hw.1.2
  have hd : slide5By χ a b z S 0 - z 0 = away a b z * (w.1 * slideStep a b z S) := by rw [e']; simp [lower]; ring
  have hp : 0 < w.1 * slideStep a b z S := mul_pos hw.1.1 h4
  have hs : |away a b z| = 1 := by rcases away_cases a b z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have hd' : |slide5By χ a b z S 0 - z 0| = w.1 * slideStep a b z S := by rw [hd, abs_mul, hs, one_mul, abs_of_pos hp]
  have hne : slide5By χ a b z S 0 ≠ z 0 := fun h => by rw [h, sub_self, abs_zero] at hd'; linarith
  rw [← e'] at h1 h2
  exact ⟨h1, h2, hne, by rw [hd']; nlinarith [hw.1.2], fiveCircleMoves_circ hl hab hC hlt h1 h2 fun h => hne (by rw [h])⟩

/-- A dive ends below the ends and in the disc over them. -/
theorem fiveSingleBlind_dive (hm : 0 < m) (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hC : OnCirc a b z) (hlt : z 1 < a 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hin : |z 0 - midX a b| + radius a b / (8 * m) < r * radius a b) :
    dive m a b z S r 1 < a 1 ∧ InDisc a b (dive m a b z S r) := by
  obtain ⟨h1, h2⟩ := RevisedThree.circ_between hab hC hlt
  have hR := radius_pos' hab
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hrR : 0 < r * radius a b := by positivity
  have p1 : 0 < horiz z (insert z S) := horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h1.ne⟩
  have p2 : 0 < horiz (mir a b z) (insert z S) := by
    by_cases h : a 0 = mir a b z 0
    · exact horiz_pos ⟨b, Finset.mem_insert_of_mem hb, fun h' => by linarith⟩
    · exact horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h⟩
  have p4 : 0 < diveStep m a b z (insert z S) := by
    have := lt_min p1 p2
    unfold diveStep; exact lt_min (by positivity) (by positivity)
  have p5 : diveStep m a b z (insert z S) ≤ radius a b / (8 * m) := min_le_right _ _
  obtain ⟨⟨w0, w1⟩, -⟩ := chooseTwo_unit (DiveOK m a b z (insert z S) r)
  set w := chooseTwo (DiveOK m a b z (insert z S) r) with hw
  have e0 : dive m a b z S r 0 - z 0 = away a b z * (w.1 * diveStep m a b z (insert z S)) := by
    have : dive m a b z S r 0 = z 0 + away a b z * w.1 * diveStep m a b z (insert z S) := by simp [dive, diveAt, lower, w]
    rw [this]; ring
  have hs : |away a b z| = 1 := by rcases away_cases a b z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have e2 : |dive m a b z S r 0 - z 0| < radius a b / (8 * m) := by
    rw [e0, abs_mul, hs, one_mul, abs_of_pos (mul_pos w0 p4)]; nlinarith
  have e1 : dive m a b z S r 1 = a 1 - √((r * radius a b) ^ 2 - (dive m a b z S r 0 - midX a b) ^ 2) := by
    unfold dive diveAt
    simp only [lower, Matrix.cons_val_one, Matrix.cons_val_zero, mid_in, radius_in hrR.le, in_level]
  generalize dive m a b z S r = D at e2 e1 ⊢
  have k1 : |D 0 - midX a b| < r * radius a b := by
    have := abs_add_le (D 0 - z 0) (z 0 - midX a b)
    rw [show D 0 - z 0 + (z 0 - midX a b) = D 0 - midX a b by ring] at this
    linarith
  have k2 : (D 0 - midX a b) ^ 2 < (r * radius a b) ^ 2 := by
    rw [← sq_abs (D 0 - midX a b)]; exact pow_lt_pow_left₀ k1 (abs_nonneg _) two_ne_zero
  have k3 : (r * radius a b) ^ 2 ≤ radius a b ^ 2 := pow_le_pow_left₀ hrR.le (by nlinarith) 2
  constructor
  · rw [e1]; linarith [Real.sqrt_pos.2 (sub_pos.2 k2)]
  · show (D 0 - midX a b) ^ 2 + (D 1 - a 1) ^ 2 ≤ radius a b ^ 2
    have := Real.sq_sqrt (sub_pos.2 k2).le
    rw [e1, show ∀ s : ℝ, a 1 - s - a 1 = -s from fun s => by ring, neg_sq, this]; linarith

/-- The way down onto the semicircle, seen from `z`. -/
theorem fiveSingleBlind_down (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (hc : ∃ q ∈ S, q 0 ≠ z 0) (hD : InDisc a b z)
    (hC : ¬ OnCirc a b z) (hlt : z 1 < a 1) : OnCirc a b (downBy χ a b z S) ∧ downBy χ a b z S 1 < a 1 ∧ downBy χ a b z S 0 ≠ z 0 ∧
      |downBy χ a b z S 0 - z 0| < horiz z S / 3 ∧ FiveCircleMovesOff a b z (downBy χ a b z S) := by
  obtain ⟨h1, h2⟩ := down_low hχ hc hab hD hC hlt
  have k1 := horiz_pos hc
  have k2 := gap_pos hab hD hC
  obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := z) hχ fun w => lower a b (z 0 + w.1 * (inward a b z * min (horiz z S / 3) (gap a b z)))
  have e' : downBy χ a b z S = lower a b (z 0 + w.1 * (inward a b z * min (horiz z S / 3) (gap a b z))) := e
  have hd : downBy χ a b z S 0 - z 0 = w.1 * (inward a b z * min (horiz z S / 3) (gap a b z)) := by rw [e']; simp [lower]
  have k3 : 0 < min (horiz z S / 3) (gap a b z) := lt_min (by positivity) k2
  have hs : |inward a b z| = 1 := by rcases inward_cases a b z with h | h <;> rw [h] <;> norm_num
  have hd' : |downBy χ a b z S 0 - z 0| = w.1 * min (horiz z S / 3) (gap a b z) := by
    rw [hd, abs_mul, abs_mul, hs, one_mul, abs_of_pos hw.1.1, abs_of_pos k3]
  refine ⟨h1, h2.trans hlt, fun h => ?_, ?_, fiveCircleMoves_gap hl hab hD hlt h1 (h2.trans hlt) ?_⟩
  · rw [h, sub_self, abs_zero] at hd'; have := mul_pos hw.1.1 k3; linarith
  · rw [hd']; nlinarith [hw.1.2, min_le_left (horiz z S / 3) (gap a b z)]
  · rw [hd']; nlinarith [hw.1.2, min_le_right (horiz z S / 3) (gap a b z)]

/-- A short move down, seen from `z`. -/
theorem fiveSingleBlind_sink (hχ : Chooser χ) (hc : ∃ q ∈ S, q 0 ≠ z 0) (hz : z ∉ S) :
    sinkBy χ a b z S 1 < z 1 ∧ sinkBy χ a b z S 0 ≠ z 0 ∧ |sinkBy χ a b z S 0 - z 0| < horiz z S / 3 := by
  have k1 := horiz_pos hc
  obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := z) hχ
    fun w => !₂[z 0 + w.1 * (inward a b z * (horiz z S / 3)), z 1 - w.2 * (min (near z S) (horiz z S) / 3)]
  have e' : sinkBy χ a b z S = !₂[z 0 + w.1 * (inward a b z * (horiz z S / 3)), z 1 - w.2 * (min (near z S) (horiz z S) / 3)] := e
  have hd : sinkBy χ a b z S 0 - z 0 = w.1 * (inward a b z * (horiz z S / 3)) := by rw [e']; simp
  have hs : |inward a b z| = 1 := by rcases inward_cases a b z with h | h <;> rw [h] <;> norm_num
  have k3 : 0 < horiz z S / 3 := by positivity
  have hd' : |sinkBy χ a b z S 0 - z 0| = w.1 * (horiz z S / 3) := by
    rw [hd, abs_mul, abs_mul, hs, one_mul, abs_of_pos hw.1.1, abs_of_pos k3]
  refine ⟨(sink_low hχ hc hz).1, fun h => ?_, ?_⟩
  · rw [h, sub_self, abs_zero] at hd'; have := mul_pos hw.1.1 k3; linarith
  · rw [hd']; nlinarith [hw.1.2]

/-- A legal view gives no small shift. -/
theorem fiveSingleBlind_project {E : View m} {g : Prop} (hL : Legit3 E g) : act3 E g ≠ .project := by
  have hl : lead3 E ≠ .project := by unfold lead3 leadTwo3 leadOne3; split_ifs <;> simp
  have hf : follow3 E g ≠ .project := by unfold follow3; split_ifs <;> simp
  have hu : unled3 E g ≠ .project := by unfold unled3 goIn3; split_ifs <;> simp
  unfold act3
  rw [ite_eq_right (not_not.2 hL.1.1)]
  split_ifs
  · simp
  · simp
  · exact hl
  · exact hf
  · exact hu

/-- **One move below two level ends, with one more robot `w` in sight**, for every choice, if `z` and `w` are not both on the semicircle. -/
theorem fiveSingleBlind_frame (hm : 0 < m) (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst)
    (hb : b ∈ V.image Prod.fst) (hz : z ∉ V.image Prod.fst) (hw : w ∈ V.image Prod.fst)
    (hS : ∀ q ∈ V.image Prod.fst, q = a ∨ q = b ∨ q = w) (hwl : w 1 < a 1) (hlt : z 1 < a 1) (hnb : OnCirc a b z → ¬ OnCirc a b w)
    (hne : midRule5By χ a b z V (V.image Prod.fst) ≠ z) : FiveSingleBlindMove a b z w (midRule5By χ a b z V (V.image Prod.fst)) := by
  have aw : a ≠ w := fun h => by rw [h] at hwl; exact lt_irrefl _ hwl
  have bw : b ≠ w := fun h => by rw [← h, hl] at hwl; exact lt_irrefl _ hwl
  have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ z 0 := by
    by_cases h : a 0 = z 0
    · exact ⟨b, hb, fun h' => by linarith⟩
    · exact ⟨a, ha, h⟩
  have good := fun x hx hG => fiveSingleBlind_good (x := x) hl hab ha hb hw aw bw hlt hx hG
  have circ_in : ∀ x, OnCirc a b x → InDisc a b x := fun x h => le_of_eq h
  unfold midRule5By at hne ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at hne ⊢
  by_cases c1 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1] at hne ⊢
  by_cases c2 : OnCirc a b z
  · rw [ite_eq_left c2] at hne ⊢
    have slide : FiveSingleBlindRat a b z ∨ FiveSingleBlindBlock a b z w →
        FiveSingleBlindMove a b z w (slide5By χ a b z (V.image Prod.fst)) := fun h => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := fiveSingleBlind_slide hχ hl hab ha hb hz c2 hlt
      obtain ⟨g1, g2, g3⟩ := good _ h2 (slide5_good5 hχ hab ha hb hz c2 hlt)
      exact ⟨h2, fiveSingleBlind_col hw h3 h4, g1, g2, g3, Or.inr ⟨h5, circ_in _ h1, Or.inr (Or.inl ⟨c2, h1, h⟩)⟩⟩
    unfold circleRule5By at hne ⊢
    by_cases d1 : (∀ q, ¬ Loose a b (V.image Prod.fst) q) ∨ (Clean a b (V.image Prod.fst) ∧ LegalAt a b z V)
    · rw [ite_eq_left d1] at hne ⊢
      obtain ⟨-, hL⟩ := d1.resolve_left fun h => h w ⟨hw, aw.symm, bw.symm, hwl, hnb c2⟩
      have key : ∀ A, act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) = A →
          perform3 (viewAt a b z V) a b z (V.image Prod.fst) A ≠ z →
          FiveSingleBlindMove a b z w (perform3 (viewAt a b z V) a b z (V.image Prod.fst) A) := by
        intro A h hne
        cases A with
        | stay => exact absurd rfl hne
        | project => exact absurd h (fiveSingleBlind_project hL)
        | go u =>
          rcases long_circ V hab (not_exists.1 (not_or.1 c1).2) d1 h w hw with e | e | e
          · exact absurd e.symm aw
          · exact absurd e.symm bw
          · exact absurd e.1 (hnb c2)
        | jump r =>
          obtain ⟨-, hU, hr⟩ := act3_jump h
          obtain ⟨r0, r1, r2⟩ := dive_strip hm hab V hL hU
          rw [← hr] at r0 r1 r2
          have hG : RevisedTwo.Good (insert z (V.image Prod.fst)) z (dive m a b z (V.image Prod.fst) r) :=
            (dive_good hm hab ha hb c2 hlt r0 r1 r2).1
          obtain ⟨k1, k2⟩ := fiveSingleBlind_dive hm hab ha hb c2 hlt r0 r1 r2
          obtain ⟨k3, k4⟩ := dive_column hm hab ha hb c2 hlt r
          rw [horiz_insert] at k4
          have ma := Finset.mem_insert_of_mem (b := z) ha
          have mb := Finset.mem_insert_of_mem (b := z) hb
          have mz := Finset.mem_insert_self z (V.image Prod.fst)
          obtain ⟨g1, g2, g3⟩ := fiveSingleBlind_good hl hab ma mb (Finset.mem_insert_of_mem (b := z) hw) aw bw hlt k1 (good5_of_good hG)
          have hrat : FiveSingleBlindRat a b z := by
            have hi := hL.1.1.2.2 hU.1.1 hU.1.2
            rw [StageGrid.idx_num (chart_n hm)] at hi
            exact FourStates.rat_of_idx hm hi hU.1.1
          exact ⟨k1, fiveSingleBlind_col hw k3 k4, g1, g2, g3, Or.inr ⟨⟨hG.2.2 a ma z mz fun e => hz (e ▸ ha),
            hG.2.2 b mb z mz fun e => hz (e ▸ hb)⟩, k2, Or.inr (Or.inr ⟨c2, hrat⟩)⟩⟩
      exact key _ rfl hne
    rw [ite_eq_right d1] at hne ⊢
    by_cases d2 : Blocks5 a b z (V.image Prod.fst)
    · rw [ite_eq_left d2]
      obtain ⟨u, hu, hu1, -, e, he, ht, -⟩ := d2
      have uw : u = w := by
        rcases hS u hu.1 with h | h | h
        · exact absurd h hu.2.1
        · exact absurd h hu.2.2.1
        · exact h
      rw [uw] at hu1 ht
      refine slide (Or.inr ⟨hu1, ?_⟩)
      rcases (by simpa using he : e = a ∨ e = b) with h | h <;> rw [h] at ht
      · exact Or.inl ht
      · exact Or.inr ht
    rw [ite_eq_right d2] at hne ⊢
    split_ifs at hne ⊢ with d3 d4
    · exact absurd rfl hne
    · exact slide (Or.inl d4)
    · exact absurd rfl hne
  · rw [ite_eq_right c2] at hne ⊢
    unfold looseRule5By at hne ⊢
    by_cases d1 : InDisc a b z
    swap
    · rw [ite_eq_left d1] at hne; exact absurd rfl hne
    rw [ite_eq_right (not_not.2 d1)] at hne ⊢
    split_ifs at hne ⊢ with d2 d3
    · exact absurd rfl hne
    · obtain ⟨h1, h2, h3⟩ := fiveSingleBlind_sink (a := a) (b := b) hχ hc hz
      obtain ⟨g1, g2, g3⟩ := good _ (h1.trans hlt) (sink_good5 (a := a) (b := b) hχ hc hz)
      have is : ∀ q ∈ V.image Prod.fst, q 1 ≤ z 1 → q = w := fun q hq h => by
        rcases hS q hq with e | e | e
        · rw [e] at h; linarith
        · rw [e, ← hl] at h; linarith
        · exact e
      refine ⟨h1.trans hlt, fiveSingleBlind_col hw h2 h3, g1, g2, g3, Or.inl ⟨c2, d1, ?_⟩⟩
      rcases d3 with ⟨q, hq, k1, k2⟩ | ⟨⟨q, hq, k1, k2⟩, q', hq', k1', k2'⟩
      · rw [is q hq k2.le] at k1 k2; exact ⟨k1, k2⟩
      · rw [is q hq k1.le] at k2; rw [is q' hq' k1'.le] at k2'; linarith
    · obtain ⟨h1, h2, h3, h4, h5⟩ := fiveSingleBlind_down hχ hl hab hc d1 c2 hlt
      obtain ⟨g1, g2, g3⟩ := good _ h2 (down_good5 hχ hc hab d1 c2)
      exact ⟨h2, fiveSingleBlind_col hw h3 h4, g1, g2, g3, Or.inr ⟨h5, circ_in _ h1, Or.inl ⟨c2, d1, h1⟩⟩⟩

/-- **One move below two level ends, with nobody else in sight**: the robot stays strictly between the columns of the ends and below them. -/
theorem fiveSingleBlind_two (hm : 0 < m) (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst)
    (hb : b ∈ V.image Prod.fst) (hz : z ∉ V.image Prod.fst) (hS : ∀ q ∈ V.image Prod.fst, q = a ∨ q = b) (hlt : z 1 < a 1)
    (hne : midRule5By χ a b z V (V.image Prod.fst) ≠ z) :
    (midRule5By χ a b z V (V.image Prod.fst) 1 < a 1 ∧ a 0 < midRule5By χ a b z V (V.image Prod.fst) 0 ∧
      midRule5By χ a b z V (V.image Prod.fst) 0 < b 0) ∧ FiveCircleMovesOff a b z (midRule5By χ a b z V (V.image Prod.fst)) := by
  refine ⟨?_, (fiveCircleMoves_frame hm hχ hl hab ha hb hz hS hlt).resolve_left hne⟩
  have circ : ∀ x, OnCirc a b x → x 1 < a 1 → x 1 < a 1 ∧ a 0 < x 0 ∧ x 0 < b 0 := fun x h1 h2 =>
    ⟨h2, fiveSingleBlind_inside hab (le_of_eq h1) h2⟩
  have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ z 0 := by
    by_cases h : a 0 = z 0
    · exact ⟨b, hb, fun h' => by linarith⟩
    · exact ⟨a, ha, h⟩
  unfold midRule5By at hne ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at hne ⊢
  by_cases c1 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1] at hne ⊢
  by_cases c2 : OnCirc a b z
  · rw [ite_eq_left c2] at hne ⊢
    have sl : slide5By χ a b z (V.image Prod.fst) 1 < a 1 ∧ a 0 < slide5By χ a b z (V.image Prod.fst) 0 ∧
        slide5By χ a b z (V.image Prod.fst) 0 < b 0 := by
      obtain ⟨h1, h2, -⟩ := fiveSingleBlind_slide hχ hl hab ha hb hz c2 hlt
      exact circ _ h1 h2
    unfold circleRule5By at hne ⊢
    split_ifs at hne ⊢ with d1 d2 d3 d4
    · have key : ∀ A, act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) = A →
          perform3 (viewAt a b z V) a b z (V.image Prod.fst) A ≠ z →
          perform3 (viewAt a b z V) a b z (V.image Prod.fst) A 1 < a 1 ∧ a 0 < perform3 (viewAt a b z V) a b z (V.image Prod.fst) A 0 ∧
            perform3 (viewAt a b z V) a b z (V.image Prod.fst) A 0 < b 0 := by
        intro A h hne
        cases A with
        | stay => exact absurd rfl hne
        | project =>
          obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim_eq (S := V.image Prod.fst) (z := z)
            fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z (V.image Prod.fst))
          obtain ⟨h1, h2⟩ := FourRise.slide_place hab ha hb hz c2 hlt w0 w1
          show slide a b z (V.image Prod.fst) 1 < a 1 ∧ a 0 < slide a b z (V.image Prod.fst) 0 ∧ slide a b z (V.image Prod.fst) 0 < b 0
          unfold slide; rw [e]
          exact circ _ h1 h2
        | go u =>
          rcases fiveCircleMoves_go hm (fiveCircleMoves_others (z := z) hl hab hS) h with hT | hT
          · obtain ⟨h1, h2, -⟩ := go_spec (D := viewAt a b z V) (z := z) hm (V.image Prod.fst) hab hT
            exact circ _ h1 h2
          · exfalso
            refine hne ?_
            have hR := (radius_pos' hab).ne'
            have e : bend (warp (viewAt a b z V)) u = Program.unit a b z := by rw [hT]; exact bend_back hm _
            show Program.perform a b z (V.image Prod.fst) (.go (bend (warp (viewAt a b z V)) u)) = z
            rw [e]
            refine P_ext ?_ ?_
            · show midX a b + radius a b * ((z 0 - midX a b) / radius a b) = z 0
              rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR]; ring
            · show a 1 + radius a b * ((z 1 - a 1) / radius a b) = z 1
              rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR]; ring
        | jump r =>
          obtain ⟨hL, hU, hr⟩ := act3_jump h
          obtain ⟨r0, r1, r2⟩ := dive_strip hm hab V hL hU
          rw [← hr] at r0 r1 r2
          obtain ⟨k1, k2⟩ := fiveSingleBlind_dive hm hab ha hb c2 hlt r0 r1 r2
          exact ⟨k1, fiveSingleBlind_inside hab k2 k1⟩
      exact key _ rfl hne
    · exact sl
    · exact absurd rfl hne
    · exact sl
    · exact absurd rfl hne
  · rw [ite_eq_right c2] at hne ⊢
    have hall : ∀ q ∈ V.image Prod.fst, q 1 = a 1 := fun q hq => by
      rcases hS q hq with h | h <;> rw [h]
      exact hl.symm
    unfold looseRule5By at hne ⊢
    by_cases d1 : InDisc a b z
    swap
    · rw [ite_eq_left d1] at hne; exact absurd rfl hne
    rw [ite_eq_right (not_not.2 d1)] at hne ⊢
    split_ifs at hne ⊢ with d2 d3
    · exact absurd rfl hne
    · exfalso
      rcases d3 with ⟨q, hq, -, h⟩ | ⟨⟨q, hq, h, -⟩, -⟩ <;> rw [hall q hq] at h <;> linarith
    · obtain ⟨h1, h2, -⟩ := fiveSingleBlind_down hχ hl hab hc d1 c2 hlt
      exact circ _ h1 h2

end Frame

/-! ## The rank -/

section Rank

variable {a b z w x : P}

/-- What a robot at `z` can still do below the ends `a`, `b`, if the other robot is at `w`: `3` on a rational place of the semicircle, `2` in the disc,
`1` on another place of the semicircle on a line through an end and an outside robot, `0` otherwise. -/
def fiveSingleBlindVal (a b z w : P) : ℕ :=
  if OnCirc a b z then if FiveSingleBlindRat a b z then 3 else if FiveSingleBlindBlock a b z w then 1 else 0
  else if InDisc a b z then 2 else 0

/-- **The rank of two robots below two level ends**; one more if they are in one column. -/
def fiveSingleBlindRank (a b z w : P) : ℕ := fiveSingleBlindVal a b z w + fiveSingleBlindVal a b w z + if z 0 = w 0 then 1 else 0

theorem fiveSingleBlind_rank_comm : fiveSingleBlindRank a b z w = fiveSingleBlindRank a b w z := by
  unfold fiveSingleBlindRank
  rw [add_comm (fiveSingleBlindVal a b z w)]
  congr 1
  by_cases h : z 0 = w 0
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem fiveSingleBlind_rank_le (h : OnCirc a b z → ¬ OnCirc a b w) : fiveSingleBlindRank a b z w ≤ 6 := by
  unfold fiveSingleBlindRank fiveSingleBlindVal
  by_cases h1 : OnCirc a b z
  · rw [ite_eq_right (h h1)]; split_ifs <;> omega
  · rw [ite_eq_right h1]; split_ifs <;> omega

/-- **Every move lowers the rank.** -/
theorem fiveSingleBlind_rank_lt (M : FiveSingleBlindMove a b z w x) : fiveSingleBlindRank a b x w < fiveSingleBlindRank a b z w := by
  have nb : ¬ FiveSingleBlindBlock a b x w := fun h => h.2.elim M.offa M.offb
  have x0 : OnCirc a b x → fiveSingleBlindVal a b x w = 0 := fun h => by
    unfold fiveSingleBlindVal; rw [ite_eq_left h, ite_eq_right (M.rat h), ite_eq_right nb]
  have x1 : ¬ InDisc a b x → fiveSingleBlindVal a b x w = 0 := fun h => by
    have h2 : ¬ OnCirc a b x := fun h' => h (le_of_eq h')
    unfold fiveSingleBlindVal; rw [ite_eq_right h2, ite_eq_right h]
  have x2 : fiveSingleBlindVal a b x w ≤ 2 := by
    by_cases h : OnCirc a b x
    · rw [x0 h]; omega
    · unfold fiveSingleBlindVal; rw [ite_eq_right h]; split_ifs <;> omega
  have w1 : InDisc a b x → fiveSingleBlindVal a b w x ≤ fiveSingleBlindVal a b w z := fun h => by
    have h' : ¬ FiveSingleBlindBlock a b w x := fun k => k.1 h
    unfold fiveSingleBlindVal; rw [ite_eq_right h']; split_ifs <;> omega
  have w2 : fiveSingleBlindVal a b w x ≤ fiveSingleBlindVal a b w z + 1 := by
    unfold fiveSingleBlindVal; split_ifs <;> omega
  have cx : (if x 0 = w 0 then 1 else 0 : ℕ) = 0 := ite_eq_right M.col
  unfold fiveSingleBlindRank
  rw [cx]
  rcases M.kind with ⟨h1, h2, h3, -⟩ | ⟨-, hD, h⟩
  · have z1 : fiveSingleBlindVal a b z w = 2 := by unfold fiveSingleBlindVal; rw [ite_eq_right h1, ite_eq_left h2]
    rw [z1, ite_eq_left h3.symm]
    by_cases h : InDisc a b x
    · have := w1 h; omega
    · have := x1 h; omega
  · have := w1 hD
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have z1 : fiveSingleBlindVal a b z w = 2 := by unfold fiveSingleBlindVal; rw [ite_eq_right h1, ite_eq_left h2]
      have := x0 h3; omega
    · have z1 : 1 ≤ fiveSingleBlindVal a b z w := by
        unfold fiveSingleBlindVal; rw [ite_eq_left h1]
        by_cases h : FiveSingleBlindRat a b z
        · rw [ite_eq_left h]; omega
        · rw [ite_eq_right h, ite_eq_left (h3.resolve_left h)]
      have := x0 h2; omega
    · have z1 : fiveSingleBlindVal a b z w = 3 := by unfold fiveSingleBlindVal; rw [ite_eq_left h1, ite_eq_left h2]
      omega

/-- The place where a robot lands does not depend on the order of the ends. -/
theorem fiveSingleBlind_swap (hl : a 1 = b 1) (M : FiveSingleBlindMove a b z w x) : FiveSingleBlindMove b a z w x := by
  have hm : midX b a = midX a b := by unfold midX; ring
  have hr : radius b a = radius a b := by unfold radius; rw [abs_sub_comm]
  have c : ∀ y, OnCirc b a y ↔ OnCirc a b y := fun y => fiveEndlessRun_circ_swap hl.symm
  have d : ∀ y, InDisc b a y ↔ InDisc a b y := fun y => by unfold InDisc; rw [hm, hr, hl]
  have r : ∀ y, FiveSingleBlindRat b a y ↔ FiveSingleBlindRat a b y := fun y => by
    unfold FiveSingleBlindRat Program.unit; simp only [hr, hl]
  have k : FiveSingleBlindBlock b a z w ↔ FiveSingleBlindBlock a b z w := by
    unfold FiveSingleBlindBlock; rw [d, or_comm]
  refine ⟨hl ▸ M.low, M.col, M.offb, M.offa, by rw [c, r]; exact M.rat, ?_⟩
  simp only [c, d, r, k]
  exact M.kind.imp id fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩

/-- The place where a robot lands does not depend on the sign of its frame. -/
theorem fiveSingleBlind_flip {s : ℝ} (hs : s = 1 ∨ s = -1)
    (M : FiveSingleBlindMove (Program.flip s a) (Program.flip s b) (Program.flip s z) (Program.flip s w) (Program.flip s x)) :
    FiveSingleBlindMove a b z w x := by
  have s0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have s1 : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have s2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hm : midX (Program.flip s a) (Program.flip s b) = s * midX a b := by unfold midX; rw [flip_zero', flip_zero']; ring
  have hr : radius (Program.flip s a) (Program.flip s b) = radius a b := by
    unfold radius; rw [flip_zero', flip_zero', ← mul_sub, abs_mul, s1, one_mul]
  have c : ∀ y, OnCirc (Program.flip s a) (Program.flip s b) (Program.flip s y) ↔ OnCirc a b y := fun y => fiveEndlessRun_circ_flip hs a b y
  have d : ∀ y, InDisc (Program.flip s a) (Program.flip s b) (Program.flip s y) ↔ InDisc a b y := fun y => by
    unfold InDisc; rw [hm, hr, flip_zero', flip_one', flip_one', ← mul_sub, mul_pow, s2, one_mul]
  have r : ∀ y, FiveSingleBlindRat (Program.flip s a) (Program.flip s b) (Program.flip s y) ↔ FiveSingleBlindRat a b y := fun y => by
    unfold FiveSingleBlindRat Program.unit; simp only [hr, flip_one']
  have t : ∀ A Z X, turn (Program.flip s A) (Program.flip s Z) (Program.flip s X) = 0 ↔ turn A Z X = 0 := fun A Z X => by
    rw [fiveCircleMoves_turn_flip]; simp [s0]
  have q : ∀ A B : P, Program.flip s A 0 = Program.flip s B 0 ↔ A 0 = B 0 := fun A B => by
    rw [flip_zero', flip_zero']; exact mul_right_inj' s0
  have k : FiveSingleBlindBlock (Program.flip s a) (Program.flip s b) (Program.flip s z) (Program.flip s w) ↔ FiveSingleBlindBlock a b z w := by
    unfold FiveSingleBlindBlock; rw [d, t, t]
  have M2 := M.col
  have M3 := M.offa
  have M4 := M.offb
  have M5 := M.rat
  have M6 := M.kind
  simp only [c, d, r, k, q, flip_one', ne_eq, t] at M2 M3 M4 M5 M6
  exact ⟨by have := M.low; rwa [flip_one', flip_one'] at this, M2, M3, M4, M5, M6⟩

end Rank

/-! ## The view of the robot that moves -/

section View

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j a x y : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **What the robot that moves sees and where it lands, for every `n`**: the ends `a`, `b` of its view are level and not lower than it.  From their
level it makes a short move down.  From below it moves only if every other robot in sight is lower than the ends; its landing is given if it sees only the
ends, or one more robot `w` that is not on the semicircle together with it. -/
theorem fiveSingleBlind_open (hχ : Chooser χ) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (jf : j ≠ f) (jO : ¬ Outer o p j) (hj : step5 χ n m col τ s p j ≠ p j) :
    ∃ a b, a ≠ j ∧ b ≠ j ∧ SeesOpaque p j a ∧ SeesOpaque p j b ∧ p a 1 = p b 1 ∧ p j 1 ≤ p a 1 ∧ o * p a 0 < o * p b 0 ∧
      (o * p a 0 ≤ o * p j 0 ∧ o * p j 0 ≤ o * p b 0) ∧
      (∀ i, i ≠ j → SeesOpaque p j i → (o * p a 0 ≤ o * p i 0 ∧ o * p i 0 ≤ o * p b 0) ∧ (p i 0 = p a 0 → p a 1 ≤ p i 1) ∧
        (p i 0 = p b 0 → p b 1 ≤ p i 1)) ∧
      (p j 1 = p a 1 → step5 χ n m col τ s p j 1 < p j 1 ∧
        ∀ i, i ≠ j → SeesOpaque p j i → p i 0 ≠ p j 0 → |step5 χ n m col τ s p j 0 - p j 0| < |p i 0 - p j 0|) ∧
      (p j 1 < p a 1 → (∀ i, i ≠ j → SeesOpaque p j i → i ≠ a → i ≠ b → p i 1 < p a 1) ∧
        ((∀ i, i ≠ j → SeesOpaque p j i → i = a ∨ i = b) → step5 χ n m col τ s p j 1 < p a 1 ∧
          o * p a 0 < o * step5 χ n m col τ s p j 0 ∧ o * step5 χ n m col τ s p j 0 < o * p b 0 ∧
          turn (p a) (p j) (step5 χ n m col τ s p j) ≠ 0) ∧
        ∀ w, w ≠ j → SeesOpaque p j w → p w 1 < p a 1 → (∀ i, i ≠ j → SeesOpaque p j i → i = a ∨ i = b ∨ i = w) →
          (OnCirc (p a) (p b) (p j) → ¬ OnCirc (p a) (p b) (p w)) →
          FiveSingleBlindMove (p a) (p b) (p j) (p w) (step5 χ n m col τ s p j)) := by
  obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho H jf jO
  have hm : 0 < m := Fin.pos (col j)
  have hb := fivePairRounds_blind hp ho H hs n1 n2 jf hj
  obtain ⟨d, dj, df, ⟨t, t0, t1, -, ed1⟩, sd⟩ := StageInside.nearest hp hb
  have hd1 : p j 1 < p d 1 := by
    have := mul_pos t0 (sub_pos.2 (H.low j jf)); linarith
  have hσ : j ∈ τ := by by_contra hσ; exact hj (ite_eq_right hσ)
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have hT := fivePairRounds_mid (col := col) (hs j) hp n1 n2
  have hq := fl_inj (hs j) hp
  have hown := own_not (col := col) (i := j) hq
  have hq0 : ∀ i, fl (s j) p i 0 = s j * p i 0 := fun i => flip_zero' _ _
  have hq1 : ∀ i, fl (s j) p i 1 = p i 1 := fun i => flip_one' _ _
  have vs : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have hrule : rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) =
      midRule5By χ (leftEnd ((globalView col (fl (s j) p) j).image Prod.fst)) (rightEnd ((globalView col (fl (s j) p) j).image Prod.fst))
        (fl (s j) p j) (globalView col (fl (s j) p) j) ((globalView col (fl (s j) p) j).image Prod.fst) := by
    unfold rule5By; exact ite_eq_right hT
  have ne : rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) ≠ fl (s j) p j := fun h => hj (by
    rw [e1, h]; exact Program.flip_flip (hs j) _)
  generalize step5 χ n m col τ s p j = x at hj e1 ⊢
  have hy : rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) = Program.flip (s j) x := by
    rw [e1]; exact (Program.flip_flip (hs j) _).symm
  rw [hrule] at ne hy
  have md : fl (s j) p d ∈ (globalView col (fl (s j) p) j).image Prod.fst := mem_vis.2 ⟨d, dj, (vs d).2 sd, rfl⟩
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h1 h2 =>
    mem_vis.2 ⟨i, h1, (vs i).2 h2, rfl⟩
  have inv : ∀ y ∈ (globalView col (fl (s j) p) j).image Prod.fst, ∃ i, i ≠ j ∧ SeesOpaque p j i ∧ fl (s j) p i = y := fun y hy => by
    obtain ⟨i, h1, h2, h3⟩ := mem_vis.1 hy; exact ⟨i, h1, (vs i).1 h2, h3⟩
  obtain ⟨hAS, hAL⟩ := left_mem ⟨_, md⟩
  obtain ⟨hBS, hBR⟩ := right_mem ⟨_, md⟩
  have hal := fun y hy => left_low (S := (globalView col (fl (s j) p) j).image Prod.fst) (y := y) hy
  have hbl := fun y hy => right_low (S := (globalView col (fl (s j) p) j).image Prod.fst) (y := y) hy
  have hA0 : leftEnd ((globalView col (fl (s j) p) j).image Prod.fst) 0 ≤ fl (s j) p j 0 := by
    have h := (not_or.1 hT).1
    unfold LeftTerm at h
    push Not at h
    obtain ⟨y, hy, y0, -⟩ := h
    exact (hAL y hy).trans y0
  have hB0 : fl (s j) p j 0 ≤ rightEnd ((globalView col (fl (s j) p) j).image Prod.fst) 0 := by
    have h := (not_or.1 hT).2
    unfold RightTerm at h
    push Not at h
    obtain ⟨y, hy, y0, -⟩ := h
    exact y0.trans (hBR y hy)
  obtain ⟨u, uj, su, eu⟩ := inv _ hAS
  obtain ⟨v, vj, sv, ev⟩ := inv _ hBS
  rw [← eu] at hAS hAL hal hA0 ne hy
  rw [← ev] at hBS hBR hbl hB0 ne hy
  have c1 : fl (s j) p u 1 = fl (s j) p v 1 ∧ fl (s j) p u 0 < fl (s j) p v 0 := by
    by_contra c1
    refine ne ?_
    unfold midRule5By
    rw [ite_eq_left c1]
    exact ite_eq_right fun h => absurd (h.2 _ md) (not_le.2 (by rw [hq1, hq1]; exact hd1))
  obtain ⟨hl, hab⟩ := c1
  have hle : fl (s j) p j 1 ≤ fl (s j) p u 1 := by
    by_contra h
    push Not at h
    refine ne ?_
    unfold midRule5By
    rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right h.ne', ite_eq_left (Or.inl h)]
  have hc : ∃ q ∈ (globalView col (fl (s j) p) j).image Prod.fst, q 0 ≠ fl (s j) p j 0 := by
    by_cases h : fl (s j) p u 0 = fl (s j) p j 0
    · exact ⟨_, hBS, fun h' => by linarith⟩
    · exact ⟨_, hAS, h⟩
  have hx1 : Program.flip (s j) x 1 = x 1 := flip_one' _ _
  have hx0 : Program.flip (s j) x 0 = s j * x 0 := flip_zero' _ _
  have abf : ∀ A B : ℝ, |s j * A - s j * B| = |A - B| := fun A B => by
    rw [← mul_sub, abs_mul]; rcases hs j with h | h <;> rw [h] <;> norm_num
  have L1 : p j 1 = p u 1 → x 1 < p j 1 ∧ ∀ i, i ≠ j → SeesOpaque p j i → p i 0 ≠ p j 0 → |x 0 - p j 0| < |p i 0 - p j 0| := fun h => by
    have h' : fl (s j) p j 1 = fl (s j) p u 1 := by rw [hq1, hq1]; exact h
    unfold midRule5By at hy
    rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_left h'] at hy
    obtain ⟨h1, -, h3⟩ := fiveSingleBlind_sink (a := fl (s j) p u) (b := fl (s j) p v) hχ hc hown
    rw [hy, hx1, hq1] at h1
    rw [hy, hx0, hq0, abf] at h3
    refine ⟨h1, fun i i1 i2 i3 => ?_⟩
    have h4 := horiz_le (mem i i1 i2) (z := fl (s j) p j) (by
      rw [hq0, hq0]; intro h; exact i3 (mul_left_cancel₀ (by rcases hs j with h | h <;> rw [h] <;> norm_num) h))
    rw [hq0 i, hq0 j, abf] at h4
    have := horiz_pos hc
    linarith
  have L2 : p j 1 < p u 1 → ∀ i, i ≠ j → SeesOpaque p j i → i ≠ u → i ≠ v → p i 1 < p u 1 := fun h i i1 i2 i3 i4 => by
    by_contra hno
    push Not at hno
    refine ne ?_
    unfold midRule5By
    rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right (by rw [hq1, hq1]; exact h.ne),
      ite_eq_left (Or.inr ⟨_, mem i i1 i2, fun h => i3 (hq h), fun h => i4 (hq h), by rw [hq1, hq1]; exact hno⟩)]
  have L3 : p j 1 < p u 1 → (∀ i, i ≠ j → SeesOpaque p j i → i = u ∨ i = v) → x 1 < p u 1 ∧ (fl (s j) p u 0 < s j * x 0 ∧
      s j * x 0 < fl (s j) p v 0) ∧ turn (p u) (p j) x ≠ 0 ∧ turn (p v) (p j) x ≠ 0 := fun h h2 => by
    obtain ⟨⟨k1, k2, k3⟩, k4, k5⟩ := fiveSingleBlind_two (V := globalView col (fl (s j) p) j) hm hχ hl hab hAS hBS hown (fun q hq => by
      obtain ⟨i, i1, i2, rfl⟩ := inv q hq
      exact (h2 i i1 i2).imp (fun h => by rw [h]) fun h => by rw [h]) (by rw [hq1, hq1]; exact h) ne
    rw [hy] at k1 k2 k3 k4 k5
    rw [hx1, hq1] at k1
    rw [hx0] at k2 k3
    have tf : ∀ A, turn (fl (s j) p A) (fl (s j) p j) (Program.flip (s j) x) ≠ 0 → turn (p A) (p j) x ≠ 0 := fun A h h' => h (by
      show turn (Program.flip (s j) (p A)) (Program.flip (s j) (p j)) (Program.flip (s j) x) = 0
      rw [fiveCircleMoves_turn_flip, h', mul_zero])
    exact ⟨k1, ⟨k2, k3⟩, tf u k4, tf v k5⟩
  have L4 : p j 1 < p u 1 → ∀ w, w ≠ j → SeesOpaque p j w → p w 1 < p u 1 → (∀ i, i ≠ j → SeesOpaque p j i → i = u ∨ i = v ∨ i = w) →
      (OnCirc (p u) (p v) (p j) → ¬ OnCirc (p u) (p v) (p w)) → FiveSingleBlindMove (p u) (p v) (p j) (p w) x := fun h w w1 w2 w3 w4 w5 => by
    have M := fiveSingleBlind_frame (V := globalView col (fl (s j) p) j) (w := fl (s j) p w) hm hχ hl hab hAS hBS hown (mem w w1 w2) (fun q hq => by
      obtain ⟨i, i1, i2, rfl⟩ := inv q hq
      rcases w4 i i1 i2 with h | h | h <;> rw [h] <;> simp) (by rw [hq1, hq1]; exact w3) (by rw [hq1, hq1]; exact h)
      (fun c c' => w5 ((fiveEndlessRun_circ_flip (hs j) _ _ _).1 c) ((fiveEndlessRun_circ_flip (hs j) _ _ _).1 c')) ne
    rw [hy] at M
    exact fiveSingleBlind_flip (hs j) M
  have hl' : p u 1 = p v 1 := by rw [← hq1, ← hq1 v]; exact hl
  have hle' : p j 1 ≤ p u 1 := by rw [← hq1, ← hq1 u]; exact hle
  have low : ∀ i, i ≠ j → SeesOpaque p j i → (p i 0 = p u 0 → p u 1 ≤ p i 1) ∧ (p i 0 = p v 0 → p v 1 ≤ p i 1) := fun i i1 i2 => by
    have h1 := hal _ (mem i i1 i2)
    have h2 := hbl _ (mem i i1 i2)
    rw [hq1, hq1, hq0, hq0] at h1 h2
    exact ⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h])⟩
  have hso : ∀ i, o * p i 0 = (o * s j) * fl (s j) p i 0 := fun i => by
    rw [hq0]; rcases hs j with h | h <;> rw [h] <;> ring
  have hsx : o * x 0 = (o * s j) * (s j * x 0) := by rcases hs j with h | h <;> rw [h] <;> ring
  have hw : o * s j = 1 ∨ o * s j = -1 := by rcases ho with rfl | rfl <;> rcases hs j with h | h <;> rw [h] <;> norm_num
  rcases hw with hw | hw
  · refine ⟨u, v, uj, vj, su, sv, hl', hle', by rw [hso, hso v, hw]; linarith, by rw [hso, hso v, hso j, hw]; constructor <;> linarith,
      fun i i1 i2 => ⟨?_, low i i1 i2⟩, L1, fun h => ⟨L2 h, fun h2 => ?_, L4 h⟩⟩
    · have a1 := hAL _ (mem i i1 i2); have a2 := hBR _ (mem i i1 i2)
      rw [hso, hso i, hso v, hw]; constructor <;> linarith
    · obtain ⟨k1, ⟨k2, k3⟩, k4, -⟩ := L3 h h2
      exact ⟨k1, by rw [hso, hsx, hw]; linarith, by rw [hso, hsx, hw]; linarith, k4⟩
  · refine ⟨v, u, vj, uj, sv, su, hl'.symm, hl' ▸ hle', by rw [hso, hso u, hw]; linarith,
      by rw [hso, hso u, hso j, hw]; constructor <;> linarith, fun i i1 i2 => ⟨?_, (low i i1 i2).symm⟩, fun h => L1 (h.trans hl'.symm), fun h => ?_⟩
    · have a1 := hAL _ (mem i i1 i2); have a2 := hBR _ (mem i i1 i2)
      rw [hso, hso i, hso u, hw]; constructor <;> linarith
    · rw [← hl'] at h ⊢
      refine ⟨fun i i1 i2 i3 i4 => L2 h i i1 i2 i4 i3, fun h2 => ?_, fun w w1 w2 w3 w4 w5 => ?_⟩
      · obtain ⟨k1, ⟨k2, k3⟩, -, k5⟩ := L3 h fun i i1 i2 => (h2 i i1 i2).symm
        exact ⟨k1, by rw [hso, hsx, hw]; linarith, by rw [hso, hsx, hw]; linarith, k5⟩
      · refine fiveSingleBlind_swap hl' (L4 h w w1 w2 w3 (fun i i1 i2 => ?_) ?_)
        · rcases w4 i i1 i2 with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rw [fiveEndlessRun_circ_swap hl', fiveEndlessRun_circ_swap hl']; exact w5

/-- Two robots that are lower than all others see each other. -/
theorem fiveSingleBlind_low {i : Fin n} {A : ℝ} (hi : p i 1 < A) (hj : p j 1 < A) (h : ∀ l, l ≠ i → l ≠ j → A ≤ p l 1) : SeesOpaque p i j :=
  fiveLonely_sees.2 fun l l1 l2 ⟨b, b0, b1, _, g1⟩ => by
    have := h l l1 l2
    nlinarith [mul_pos b0 (sub_pos.2 hj), mul_pos (sub_pos.2 b1) (sub_pos.2 hi)]

/-- **Two robots `x`, `y` below two level ends**: the five robots are `f`, `e`, `a`, `x`, `y`; `a` and `e` are level, `x` and `y` are lower. -/
structure FiveSingleBlindBase (p : Config n) (e f a x y : Fin n) : Prop where
  af : a ≠ f
  ae : a ≠ e
  xf : x ≠ f
  xe : x ≠ e
  yf : y ≠ f
  ye : y ≠ e
  ax : a ≠ x
  ay : a ≠ y
  xy : x ≠ y
  all : ∀ i, i = f ∨ i = e ∨ i = a ∨ i = x ∨ i = y
  lev : p a 1 = p e 1
  lx : p x 1 < p a 1
  ly : p y 1 < p a 1

theorem FiveSingleBlindBase.symm (B : FiveSingleBlindBase p e f a x y) : FiveSingleBlindBase p e f a y x :=
  ⟨B.af, B.ae, B.yf, B.ye, B.xf, B.xe, B.ay, B.ax, B.xy.symm, fun i => by rcases B.all i with h | h | h | h | h <;> simp [h], B.lev, B.ly, B.lx⟩

/-- **Where `y` lands if `x` and `y` are below the level ends `a`, `e`** and not both on the semicircle over them; for every choice. -/
theorem fiveSingleBlind_step (hχ : Chooser χ) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f) (hE : Outer o p e)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (B : FiveSingleBlindBase p e f a x y) (hj : step5 χ n m col τ s p y ≠ p y)
    (hnb : OnCirc (p a) (p e) (p y) → ¬ OnCirc (p a) (p e) (p x)) :
    FiveSingleBlindMove (p a) (p e) (p y) (p x) (step5 χ n m col τ s p y) := by
  have yO : ¬ Outer o p y := fun h => B.ye (outer_unique h hE)
  obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho H B.yf yO
  have hb := fivePairRounds_blind hp ho H hs n1 n2 B.yf hj
  obtain ⟨u, v, uj, vj, su, sv, hl, -, huv, -, -, -, hlow⟩ := fiveSingleBlind_open (col := col) (τ := τ) hχ hp ho H hs B.yf yO hj
  have uf : u ≠ f := fun h => hb (h ▸ su)
  have vf : v ≠ f := fun h => hb (h ▸ sv)
  have lx := B.lx
  have lev := B.lev
  have ux : u ≠ x := fun h => by
    rw [h] at hl huv
    rcases B.all v with h' | h' | h' | h' | h'
    · exact vf h'
    · rw [h'] at hl; linarith
    · rw [h'] at hl; linarith
    · rw [h'] at huv; exact lt_irrefl _ huv
    · exact vj h'
  have vx : v ≠ x := fun h => by
    rw [h] at hl huv
    rcases B.all u with h' | h' | h' | h' | h'
    · exact uf h'
    · rw [h'] at hl; linarith
    · rw [h'] at hl; linarith
    · rw [h'] at huv; exact lt_irrefl _ huv
    · exact uj h'
  have sx : SeesOpaque p y x := fiveSingleBlind_low B.ly B.lx fun l l1 l2 => by
    rcases B.all l with h | h | h | h | h
    · rw [h]; exact (H.low a B.af).le
    · rw [h]; exact lev.le
    · rw [h]
    · exact absurd h l2
    · exact absurd h l1
  have only : ∀ i, i ≠ y → SeesOpaque p y i → i = a ∨ i = e ∨ i = x := fun i i1 i2 => by
    rcases B.all i with h | h | h | h | h
    · exact absurd (h ▸ i2) hb
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact absurd h i1
  rcases B.all u with h | h | h | h | h
  · exact absurd h uf
  · rcases B.all v with h' | h' | h' | h' | h'
    · exact absurd h' vf
    · rw [h, h'] at huv; exact absurd huv (lt_irrefl _)
    · rw [h, h'] at hlow
      refine fiveSingleBlind_swap lev.symm ((hlow (by rw [← lev]; exact B.ly)).2.2 x B.xy sx (by rw [← lev]; exact lx) (fun i i1 i2 => ?_) ?_)
      · rcases only i i1 i2 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rw [fiveEndlessRun_circ_swap lev.symm, fiveEndlessRun_circ_swap lev.symm]; exact hnb
    · exact absurd h' vx
    · exact absurd h' vj
  · rcases B.all v with h' | h' | h' | h' | h'
    · exact absurd h' vf
    · rw [h, h'] at hlow
      exact (hlow B.ly).2.2 x B.xy sx lx only hnb
    · rw [h, h'] at huv; exact absurd huv (lt_irrefl _)
    · exact absurd h' vx
    · exact absurd h' vj
  · exact absurd h ux
  · exact absurd h uj

/-- **Item (1): the ends of the view of the only blind robot `j`, if it moves** (five robots, every choice).  `k` hides `f` from it, `w` is the last robot.
Either `j`, `w` and `e` are level and `j` makes a short move down; or `k` and `w` are level, `e` is hidden, and `j` lands between `k` and `w` off the
line `f`, `k`; or `e` and one of `k`, `w` are level, and the other one and `j` are lower. -/
theorem fiveSingleBlind_ends (hχ : Chooser χ) (hn : n = 5) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hE : Outer o p e) (hs : ∀ i, s i = 1 ∨ s i = -1) (h1 : FiveManyCircleOne o p f) (jf : j ≠ f) (je : j ≠ e)
    (hj : step5 χ n m col τ s p j ≠ p j) :
    ∃ k w, (k ≠ f ∧ k ≠ e ∧ k ≠ j ∧ w ≠ f ∧ w ≠ e ∧ w ≠ j ∧ k ≠ w) ∧ (∀ i, i = f ∨ i = e ∨ i = j ∨ i = k ∨ i = w) ∧
      StageInside.Between p f k j ∧ SeesOpaque p k f ∧ p j 1 < p k 1 ∧
      ((p w 1 = p e 1 ∧ p j 1 = p w 1 ∧ o * p w 0 ≤ o * p k 0 ∧ step5 χ n m col τ s p j 1 < p w 1 ∧ o * p w 0 < o * step5 χ n m col τ s p j 0) ∨
        (p k 1 = p w 1 ∧ ¬ SeesOpaque p j e ∧ step5 χ n m col τ s p j 1 < p k 1 ∧ o * step5 χ n m col τ s p j 0 < o * p w 0 ∧
          turn (p f) (p k) (step5 χ n m col τ s p j) ≠ 0) ∨
        FiveSingleBlindBase p e f k w j ∨ FiveSingleBlindBase p e f w k j) := by
  have jO : ¬ Outer o p j := fun h => je (outer_unique h hE)
  obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho H jf jO
  have hb := fivePairRounds_blind hp ho H hs n1 n2 jf hj
  have ej := hE.le j
  have xj := H.out j jf
  have yj := H.low j jf
  have ef : e ≠ f := fun h => by rw [h] at ej; linarith
  obtain ⟨k, kj, kf, ⟨t, t0, t1, k0, k1⟩, sk⟩ := StageInside.nearest hp hb
  have kx : o * p k 0 = o * p j 0 + t * (o * p f 0 - o * p j 0) := by rw [k0]; ring
  have kl : o * p k 0 < o * p j 0 := by nlinarith [mul_pos t0 (sub_pos.2 xj)]
  have kh : p j 1 < p k 1 := by nlinarith [mul_pos t0 (sub_pos.2 yj)]
  have ke : k ≠ e := fun h => by rw [h] at kl; linarith
  have kO : ¬ Outer o p k := fun h => ke (outer_unique h hE)
  have skf : SeesOpaque p k f := by
    by_contra h
    exact kj (h1 k j kf kO h jf jO hb)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ ({f, e, j, k} : Finset (Fin n)) := by
    by_contra h
    push Not at h
    have h2 := Finset.card_le_card (fun i _ => h i : (Finset.univ : Finset (Fin n)) ⊆ {f, e, j, k})
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have := h2.trans Finset.card_le_four
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨wf, we, wj, wk⟩ : w ≠ f ∧ w ≠ e ∧ w ≠ j ∧ w ≠ k := hw
  have all : ∀ i, i = f ∨ i = e ∨ i = j ∨ i = k ∨ i = w := by
    by_contra hno
    push Not at hno
    obtain ⟨i, i1, i2, i3, i4, i5⟩ := hno
    have h6 : ({i, f, e, j, k, w} : Finset (Fin n)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨i1, i2, i3, i4, i5⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ef.symm, jf.symm, kf.symm, wf.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨je.symm, ke.symm, we.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨kj.symm, wj.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact wk.symm), Finset.card_singleton]
    have := Finset.card_le_univ ({i, f, e, j, k, w} : Finset (Fin n))
    rw [h6, Fintype.card_fin] at this
    omega
  refine ⟨k, w, ⟨kf, ke, kj, wf, we, wj, Ne.symm wk⟩, all, ⟨1 - t, by linarith, by linarith, by rw [k0]; ring, by rw [k1]; ring⟩, skf, kh, ?_⟩
  obtain ⟨a, b, aj, bj, sa, sb, hl, hle, hab, ⟨-, hjb⟩, hx, hlev, hlow⟩ := fiveSingleBlind_open (col := col) (τ := τ) hχ hp ho H hs jf jO hj
  generalize step5 χ n m col τ s p j = x at hlev hlow ⊢
  have af : a ≠ f := fun h => hb (h ▸ sa)
  have bf : b ≠ f := fun h => hb (h ▸ sb)
  have ae : a ≠ e := fun h => by have := hE.le b; rw [h] at hab; linarith
  have we0 := hE.le w
  rcases all b with h | h | h | h | h
  · exact absurd h bf
  · subst h
    rcases all a with h' | h' | h' | h' | h'
    · exact absurd h' af
    · exact absurd h' ae
    · exact absurd h' aj
    · subst h'
      right; right; left
      refine ⟨kf, ke, wf, we, jf, je, Ne.symm wk, kj, wj, fun i => ?_, hl, ?_, kh⟩
      · rcases all i with h | h | h | h | h <;> simp [h]
      by_contra hw
      have sw : ¬ SeesOpaque p j w := fun sw => hw ((hlow kh).1 w wj sw wk we)
      have wf1 := H.low w wf
      obtain ⟨l, lj, lw, ⟨u, u0, u1, l0, l1⟩, sl⟩ := StageInside.nearest hp sw
      rcases all l with h | h | h | h | h
      · exact hb (h ▸ sl)
      · rw [h] at l0
        have g : o * p b 0 = o * p j 0 + u * (o * p w 0 - o * p j 0) := by rw [l0]; ring
        have : o * p j 0 < o * p b 0 := by
          rcases hE j je with h | ⟨-, h⟩
          · exact h
          · linarith
        nlinarith [mul_pos (sub_pos.2 u1) (sub_pos.2 this), mul_nonneg u0.le (sub_nonneg.2 we0)]
      · exact lj h
      · -- `w` is behind `k`, so it hides `f` from `k`
        rw [h] at l0 l1
        have hu : t / u * u = t := div_mul_cancel₀ _ u0.ne'
        generalize t / u = q at hu
        have q0 : p w 0 - p j 0 = q * (p f 0 - p j 0) := mul_left_cancel₀ u0.ne' (by linear_combination (-1) * l0 + k0 - (p f 0 - p j 0) * hu)
        have q1 : p w 1 - p j 1 = q * (p f 1 - p j 1) := mul_left_cancel₀ u0.ne' (by linear_combination (-1) * l1 + k1 - (p f 1 - p j 1) * hu)
        have qt : t < q := by
          by_contra hno
          nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hno)) u0.le, mul_pos t0 (sub_pos.2 u1)]
        have qo : q < 1 := by
          by_contra hno
          nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hno)) (sub_pos.2 yj).le]
        have ht : 0 < 1 - t := by linarith
        have hv : (q - t) / (1 - t) * (1 - t) = q - t := div_mul_cancel₀ _ ht.ne'
        refine fiveLonely_sees.1 skf w wk wf ⟨(q - t) / (1 - t), div_pos (by linarith) ht, (div_lt_one ht).2 (by linarith), ?_, ?_⟩
        · linear_combination q0 - (p f 0 - p j 0) * hv + ((q - t) / (1 - t) - 1) * k0
        · linear_combination q1 - (p f 1 - p j 1) * hv + ((q - t) / (1 - t) - 1) * k1
      · exact lw h
    · subst h'
      rcases lt_or_eq_of_le hle with hlt | heq
      · right; right; right
        refine ⟨wf, we, kf, ke, jf, je, wk, wj, kj, fun i => ?_, hl, (hlow hlt).1 k kj sk (Ne.symm wk) ke, hlt⟩
        rcases all i with h | h | h | h | h <;> simp [h]
      · left
        have g1 := (hx k kj sk).1.1
        obtain ⟨h2, h3⟩ := hlev heq
        refine ⟨hl, heq, g1, by rw [← heq]; exact h2, ?_⟩
        have g2 : o * p a 0 < o * p j 0 := by linarith
        have h4 := h3 a aj sa fun h => by rw [h] at g2; exact lt_irrefl _ g2
        rcases ho with rfl | rfl
        · rw [abs_of_neg (by linarith : p a 0 - p j 0 < 0)] at h4
          have := (abs_lt.1 h4).1; linarith
        · rw [abs_of_pos (by linarith : 0 < p a 0 - p j 0)] at h4
          have := (abs_lt.1 h4).2; linarith
  · exact absurd h bj
  · rw [h] at hjb; linarith
  · subst h
    rcases all a with h' | h' | h' | h' | h'
    · exact absurd h' af
    · exact absurd h' ae
    · exact absurd h' aj
    · subst h'
      right; left
      have se : ¬ SeesOpaque p j e := fun se => by
        obtain ⟨⟨-, g1⟩, -, g2⟩ := hx e (Ne.symm je) se
        rcases hE b we with h | ⟨h, h'⟩
        · linarith
        · have := g2 h.symm; linarith
      obtain ⟨g1, -, g3, g4⟩ := (hlow kh).2.1 fun i i1 i2 => by
        rcases all i with h | h | h | h | h
        · exact absurd (h ▸ i2) hb
        · exact absurd (h ▸ i2) se
        · exact absurd h i1
        · exact Or.inl h
        · exact Or.inr h
      refine ⟨hl, se, g1, g3, fun h => g4 ?_⟩
      have : (1 - t) * turn (p a) (p j) x = t * turn (p f) (p a) x := by unfold turn; rw [k0, k1]; ring
      rw [h, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    · rw [h'] at hab; exact absurd hab (lt_irrefl _)

/-- **A state in which nobody moves any more while `e` rests**, after a short move down from the level of `w` and `e`: `k` is above this level and `j` is
below it. -/
structure FiveSingleBlindDead (o : ℝ) (p : Config n) (e f k w j : Fin n) : Prop where
  kf : k ≠ f
  wf : w ≠ f
  we : w ≠ e
  kj : k ≠ j
  wj : w ≠ j
  kw : k ≠ w
  all : ∀ i, i = f ∨ i = e ∨ i = j ∨ i = k ∨ i = w
  lev : p w 1 = p e 1
  up : p w 1 < p k 1
  low : p j 1 < p w 1
  left : o * p w 0 ≤ o * p k 0
  out : o * p w 0 < o * p j 0
  sees : SeesOpaque p w f

theorem fiveSingleBlind_dead {k w : Fin n} (hχ : Chooser χ) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hE : Outer o p e) (hs : ∀ i, s i = 1 ∨ s i = -1) (D : FiveSingleBlindDead o p e f k w j) {i : Fin n} (hi : i ≠ f) (ie : i ≠ e) :
    step5 χ n m col τ s p i = p i := by
  by_contra hno
  have iO : ¬ Outer o p i := fun h => ie (outer_unique h hE)
  obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho H hi iO
  have hb := fivePairRounds_blind hp ho H hs n1 n2 hi hno
  have h1 := D.lev
  have h2 := D.up
  have h3 := D.low
  rcases D.all i with h | h | h | h | h
  · exact hi h
  · exact ie h
  · subst h
    have sk : SeesOpaque p i k := fiveLonely_sees.2 fun l l1 l2 ⟨b, b0, b1, g0, g1⟩ => by
      have g : o * p l 0 = o * p i 0 + b * (o * p k 0 - o * p i 0) := by rw [g0]; ring
      rcases D.all l with h | h | h | h | h
      · rw [h] at g1
        nlinarith [mul_pos b0 (sub_pos.2 (H.low k D.kf)), mul_pos (sub_pos.2 b1) (sub_pos.2 (H.low i hi))]
      · rw [h] at g
        have k1 := hE.le i
        have k2 := hE.le k
        rcases hE i ie with k3 | ⟨-, k3⟩
        · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 k3), mul_nonneg b0.le (sub_nonneg.2 k2)]
        · linarith
      · exact l1 h
      · exact l2 h
      · rw [h] at g
        nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 D.out), mul_nonneg b0.le (sub_nonneg.2 D.left)]
    obtain ⟨a, b, aj, bj, sa, sb, hl, -, hab, -, -, -, hlow⟩ := fiveSingleBlind_open (col := col) (τ := τ) hχ hp ho H hs hi iO hno
    have af : a ≠ f := fun h => hb (h ▸ sa)
    have bf : b ≠ f := fun h => hb (h ▸ sb)
    have key : ∀ u v, u ≠ i → v ≠ i → u ≠ f → v ≠ f → p u 1 = p v 1 → u ≠ v → p u 1 = p w 1 ∧ u ≠ k := fun u v u1 v1 u2 v2 e1 uv => by
      rcases D.all u with h | h | h | h | h
      · exact absurd h u2
      · exact ⟨by rw [h, h1], fun h' => by rw [← h', h] at h2; linarith⟩
      · exact absurd h u1
      · exfalso
        rw [h] at e1 uv
        rcases D.all v with h' | h' | h' | h' | h'
        · exact v2 h'
        · rw [h'] at e1; linarith
        · exact v1 h'
        · exact uv h'.symm
        · rw [h'] at e1; linarith
      · exact ⟨by rw [h], fun h' => by rw [← h', h] at h2; linarith⟩
    have ab : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
    obtain ⟨a1, ak⟩ := key a b aj bj af bf hl ab
    obtain ⟨-, bk⟩ := key b a bj aj bf af hl.symm ab.symm
    have := (hlow (by rw [a1]; exact h3)).1 k D.kj sk ak.symm bk.symm
    linarith
  · subst h
    refine hb (fiveLonely_sees.2 fun l l1 l2 ⟨b, b0, b1, g0, g1⟩ => ?_)
    have g := mul_pos b0 (sub_pos.2 (H.low i hi))
    rcases D.all l with h | h | h | h | h
    · exact l2 h
    · rw [h] at g1; linarith
    · rw [h] at g1; linarith
    · exact l1 h
    · rw [h] at g1; linarith
  · exact hb (h ▸ D.sees)

end View

/-! ## The rounds while `e` rests -/

section Rounds

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f j a x y : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r t T N : ℕ}

/-- If `j` moves and `e` rests, all others rest. -/
theorem fiveSingleBlind_others (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (hE : Outer o (c r) e) (he : c (r + 1) e = c r e) (jf : j ≠ f) (je : j ≠ e) (hj : c (r + 1) j ≠ c r j) {i : Fin n} (ij : i ≠ j) :
    c (r + 1) i = c r i := by
  by_cases hf : i = f
  · rw [hf]; exact (fiveManyCircle_ends hχ hr ho H hE).1
  by_cases h : i = e
  · rw [h]; exact he
  by_contra hno
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at hj hno
  exact ij (fiveManyCircle_one hχ hn (hr.inj r) ho H hs hf (fun h' => h (outer_unique h' hE)) jf (fun h' => je (outer_unique h' hE)) hno hj)

/-- **A move of `y` keeps the state with two robots below the level ends `a`, `e`, and lowers the rank**, unless both are on the semicircle. -/
theorem fiveSingleBlind_base (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (hE : Outer o (c r) e) (he : c (r + 1) e = c r e) (B : FiveSingleBlindBase (c r) e f a x y) (hj : c (r + 1) y ≠ c r y)
    (hnb : OnCirc (c r a) (c r e) (c r y) → ¬ OnCirc (c r a) (c r e) (c r x)) :
    FiveSingleBlindMove (c r a) (c r e) (c r y) (c r x) (c (r + 1) y) ∧ FiveSingleBlindBase (c (r + 1)) e f a x y ∧
      fiveSingleBlindRank (c (r + 1) a) (c (r + 1) e) (c (r + 1) x) (c (r + 1) y) < fiveSingleBlindRank (c r a) (c r e) (c r x) (c r y) := by
  have ha := fiveSingleBlind_others hχ hr hn ho H hE he B.yf B.ye hj B.ay
  have hx := fiveSingleBlind_others hχ hr hn ho H hE he B.yf B.ye hj B.xy
  have M : FiveSingleBlindMove (c r a) (c r e) (c r y) (c r x) (c (r + 1) y) := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at hj ⊢
    exact fiveSingleBlind_step hχ (hr.inj r) ho H hE hs B hj hnb
  refine ⟨M, ⟨B.af, B.ae, B.xf, B.xe, B.yf, B.ye, B.ax, B.ay, B.xy, B.all, by rw [ha, he]; exact B.lev, by rw [hx, ha]; exact B.lx,
    by rw [ha]; exact M.low⟩, ?_⟩
  rw [ha, he, hx, fiveSingleBlind_rank_comm, fiveSingleBlind_rank_comm (z := c r x)]
  exact fiveSingleBlind_rank_lt M

/-- **Item (2): what hides `f` from `y` after its own move.**  It is the other low robot `x`; or it is the end `a`, and then `x` hid `f` before the
move, or `y` made a short move down in the column of `x`, which was below it. -/
theorem fiveSingleBlind_again (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (H' : FivePairRoundsTop o (c (r + 1)) f) (hE : Outer o (c r) e) (he : c (r + 1) e = c r e) (B : FiveSingleBlindBase (c r) e f a x y)
    (hj : c (r + 1) y ≠ c r y) (hnb : OnCirc (c r a) (c r e) (c r y) → ¬ OnCirc (c r a) (c r e) (c r x)) (hb' : ¬ SeesOpaque (c (r + 1)) y f) :
    StageInside.Between (c (r + 1)) f x y ∨ (StageInside.Between (c (r + 1)) f a y ∧ (StageInside.Between (c r) f x y ∨
      (¬ OnCirc (c r a) (c r e) (c r y) ∧ c r x 0 = c r y 0 ∧ c r x 1 < c r y 1))) := by
  have near : ∀ {k}, FivePairRoundsTop o (c k) f → Outer o (c k) e → ¬ SeesOpaque (c k) y f →
      StageInside.Between (c k) f a y ∨ StageInside.Between (c k) f x y := fun {k} K KE h => by
    obtain ⟨l, ly, lf, ⟨t, t0, t1, l0, l1⟩, -⟩ := StageInside.nearest (hr.inj k) h
    have hB : StageInside.Between (c k) f l y := ⟨1 - t, by linarith, by linarith, by rw [l0]; ring, by rw [l1]; ring⟩
    rcases B.all l with h | h | h | h | h
    · exact absurd h lf
    · exfalso
      have g : o * c k l 0 = o * c k y 0 + t * (o * c k f 0 - o * c k y 0) := by rw [l0]; ring
      have g1 := KE.le y
      rw [h] at g
      nlinarith [mul_pos t0 (sub_pos.2 (K.out y B.yf))]
    · exact Or.inl (h ▸ hB)
    · exact Or.inr (h ▸ hB)
    · exact absurd h ly
  obtain ⟨hf, hE'⟩ := fiveManyCircle_ends hχ hr ho H hE
  have hb : ¬ SeesOpaque (c r) y f := fun h => hj (fiveManyCircle_still hr ho H B.yf (fun h' => B.ye (outer_unique h' hE)) h)
  rcases near H' hE' hb' with h' | h'
  swap
  · exact Or.inl h'
  refine Or.inr ⟨h', ?_⟩
  rcases near H hE hb with h | h
  swap
  · exact Or.inl h
  right
  rcases (fiveSingleBlind_base hχ hr hn ho H hE he B hj hnb).1.kind with ⟨h1, -, h2, h3⟩ | ⟨⟨h1, -⟩, -⟩
  · exact ⟨h1, h2, h3⟩
  · exfalso
    obtain ⟨u, -, R⟩ := fiveManyCircle_ray h
    obtain ⟨v, -, R'⟩ := fiveManyCircle_ray h'
    rw [hf, fiveSingleBlind_others hχ hr hn ho H hE he B.yf B.ye hj B.ay] at R'
    have Rk : FiveManyCircleRay (c r f) (c r a) (c r a) 1 := ⟨one_pos, by ring, by ring⟩
    have h2 := fiveManyCircle_turn R Rk (w := c (r + 1) y) (by unfold turn; rw [R'.2.1, R'.2.2]; ring)
    exact h1 ((mul_eq_zero.1 h2).resolve_left (mul_pos R.1 one_pos).ne')

/-- **The state in which the rank says nothing**: two robots on the semicircle over the level ends. -/
def FiveSingleBlindBoth (o : ℝ) (p : Config n) (f : Fin n) : Prop :=
  ∃ e a x y, Outer o p e ∧ FiveSingleBlindBase p e f a x y ∧ OnCirc (p a) (p e) (p x) ∧ OnCirc (p a) (p e) (p y)

/-- The states from which at most `N` rounds with a move are left, while `e` rests and `FiveSingleBlindBoth` is not reached. -/
def FiveSingleBlindLeft (o : ℝ) (p : Config n) (f : Fin n) (N : ℕ) : Prop :=
  7 ≤ N ∨ (6 ≤ N ∧ FiveManyCircleOne o p f) ∨ (∃ e a x y, Outer o p e ∧ FiveSingleBlindBase p e f a x y ∧
    fiveSingleBlindRank (p a) (p e) (p x) (p y) ≤ N) ∨ FiveCircleMovesCalm o p f ∨ ∃ e k w j, Outer o p e ∧ FiveSingleBlindDead o p e f k w j

/-- **After a round in which only one blind robot `j` moved** at most five rounds with a move are left. -/
theorem fiveSingleBlind_single (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (H' : FivePairRoundsTop o (c (r + 1)) f) (hE : Outer o (c r) e) (he : c (r + 1) e = c r e) (h1 : FiveManyCircleOne o (c r) f)
    (hnb : ¬ FiveSingleBlindBoth o (c r) f) (jf : j ≠ f) (je : j ≠ e) (hj : c (r + 1) j ≠ c r j) : FiveSingleBlindLeft o (c (r + 1)) f 5 := by
  obtain ⟨hf, hE'⟩ := fiveManyCircle_ends hχ hr ho H hE
  have rest := fun i (ij : i ≠ j) => fiveSingleBlind_others hχ hr hn ho H hE he jf je hj ij
  have base : ∀ {a x}, FiveSingleBlindBase (c r) e f a x j → FiveSingleBlindLeft o (c (r + 1)) f 5 := fun {a x} B => by
    have hc : OnCirc (c r a) (c r e) (c r j) → ¬ OnCirc (c r a) (c r e) (c r x) := fun h h' => hnb ⟨e, a, x, j, hE, B, h', h⟩
    obtain ⟨-, B', h⟩ := fiveSingleBlind_base hχ hr hn ho H hE he B hj hc
    have h6 := fiveSingleBlind_rank_le hc
    rw [fiveSingleBlind_rank_comm] at h6
    exact Or.inr (Or.inr (Or.inl ⟨e, a, x, j, hE', B', by omega⟩))
  have K : ∃ k w, (k ≠ f ∧ k ≠ e ∧ k ≠ j ∧ w ≠ f ∧ w ≠ e ∧ w ≠ j ∧ k ≠ w) ∧ (∀ i, i = f ∨ i = e ∨ i = j ∨ i = k ∨ i = w) ∧
      StageInside.Between (c r) f k j ∧ SeesOpaque (c r) k f ∧ c r j 1 < c r k 1 ∧
      ((c r w 1 = c r e 1 ∧ c r j 1 = c r w 1 ∧ o * c r w 0 ≤ o * c r k 0 ∧ c (r + 1) j 1 < c r w 1 ∧ o * c r w 0 < o * c (r + 1) j 0) ∨
        (c r k 1 = c r w 1 ∧ ¬ SeesOpaque (c r) j e ∧ c (r + 1) j 1 < c r k 1 ∧ o * c (r + 1) j 0 < o * c r w 0 ∧
          turn (c r f) (c r k) (c (r + 1) j) ≠ 0) ∨
        FiveSingleBlindBase (c r) e f k w j ∨ FiveSingleBlindBase (c r) e f w k j) := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at hj ⊢
    exact fiveSingleBlind_ends hχ hn (hr.inj r) ho H hE hs h1 jf je hj
  obtain ⟨k, w, ⟨kf, ke, kj, wf, we, wj, kw⟩, all, -, -, kh, hK⟩ := K
  -- the end `e` hides `f` from nobody
  have eh : ∀ {i b}, i ≠ f → 0 < b → o * c (r + 1) e 0 = o * c (r + 1) i 0 + b * (o * c (r + 1) f 0 - o * c (r + 1) i 0) → False :=
    fun {i b} hi b0 g => by
      have g1 := hE'.le i
      nlinarith [mul_pos b0 (sub_pos.2 (H'.out i hi))]
  rcases hK with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, -, h2, h3, h4⟩ | B | B
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e, k, w, j, hE', kf, wf, we, kj, wj, kw, all, ?_, ?_, ?_, ?_, ?_, ?_⟩)))
    · rw [rest w wj, he]; exact h1
    · rw [rest w wj, rest k kj, ← h2]; exact kh
    · rw [rest w wj]; exact h4
    · rw [rest w wj, rest k kj]; exact h3
    · rw [rest w wj]; exact h5
    · refine fiveLonely_sees.2 fun l l1 l2 ⟨b, b0, b1, g0, g1⟩ => ?_
      have g : o * c (r + 1) l 0 = o * c (r + 1) w 0 + b * (o * c (r + 1) f 0 - o * c (r + 1) w 0) := by rw [g0]; ring
      have g2 := mul_pos b0 (sub_pos.2 (H'.out w wf))
      have g3 := mul_pos b0 (sub_pos.2 (H'.low w wf))
      rcases all l with h | h | h | h | h
      · exact l2 h
      · rw [h] at g; exact eh wf b0 g
      · rw [h, rest w wj] at g1; rw [rest w wj] at g3; linarith
      · rw [h, rest k kj] at g; rw [rest w wj] at g g2; linarith
      · exact l1 h
  · refine Or.inr (Or.inr (Or.inr (Or.inl fun i i1 i2 => fiveLonely_sees.2 fun l l1 l2 ⟨b, b0, b1, g0, g1⟩ => ?_)))
    have ie : i ≠ e := fun h => i2 (h ▸ hE')
    have g : o * c (r + 1) l 0 = o * c (r + 1) i 0 + b * (o * c (r + 1) f 0 - o * c (r + 1) i 0) := by rw [g0]; ring
    have g2 := mul_pos b0 (sub_pos.2 (H'.out i i1))
    have g3 := mul_pos b0 (sub_pos.2 (H'.low i i1))
    have hk := rest k kj
    have hw := rest w wj
    by_cases le : l = e
    · rw [le] at g; exact eh i1 b0 g
    rcases all i with h | h | h | h | h
    · exact i1 h
    · exact ie h
    · rw [h] at g0 g1 g g2 g3 l1
      rcases all l with h' | h' | h' | h' | h'
      · exact l2 h'
      · exact le h'
      · exact l1 h'
      · rw [h', hk, hf] at g0 g1
        refine h4 ?_; unfold turn; rw [g0, g1]; ring
      · rw [h', hw] at g; linarith
    · rw [h] at g1 g3 l1
      rcases all l with h' | h' | h' | h' | h'
      · exact l2 h'
      · exact le h'
      · rw [h', hk] at g1; rw [hk] at g3; linarith
      · exact l1 h'
      · rw [h', hk, hw] at g1; rw [hk] at g3; linarith
    · rw [h] at g1 g3 l1
      rcases all l with h' | h' | h' | h' | h'
      · exact l2 h'
      · exact le h'
      · rw [h', hw] at g1; rw [hw] at g3; linarith
      · rw [h', hk, hw] at g1; rw [hw] at g3; linarith
      · exact l1 h'
  · exact base B
  · exact base B

/-- **Every round with a move uses up one of the rounds that are left**, unless both low robots are on the semicircle. -/
theorem fiveSingleBlind_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (H' : FivePairRoundsTop o (c (r + 1)) f) (he : ∀ e, Outer o (c r) e → c (r + 1) e = c r e) (hB : FiveInsideBusy c r)
    (hnb : ¬ FiveSingleBlindBoth o (c r) f) (h : FiveSingleBlindLeft o (c r) f N) : ∃ M, M < N ∧ FiveSingleBlindLeft o (c (r + 1)) f M := by
  obtain ⟨e, hE⟩ := exists_outer (hr.inj r) f ho
  obtain ⟨-, hE'⟩ := fiveManyCircle_ends hχ hr ho H hE
  have hee := he e hE
  obtain ⟨j, n1, n2, hj⟩ := hB
  have jf : j ≠ f := fun h => by
    have := fivePairRounds_outer H
    rw [← h] at this
    rcases ho with rfl | rfl
    · exact n2 this
    · exact n1 (by simpa using this)
  have je : j ≠ e := fun h => by
    rw [h] at n1 n2
    rcases ho with rfl | rfl
    · exact n1 hE
    · exact n2 hE
  have jO : ¬ Outer o (c r) j := fun h => je (outer_unique h hE)
  have one : FiveManyCircleOne o (c r) f → 6 ≤ N → ∃ M, M < N ∧ FiveSingleBlindLeft o (c (r + 1)) f M := fun h1 hN =>
    ⟨5, by omega, fiveSingleBlind_single hχ hr hn ho H H' hE hee h1 hnb jf je hj⟩
  rcases h with h | ⟨h, h1⟩ | ⟨e', a, x, y, hO, B, h⟩ | h | ⟨e', k, w, i, hO, D⟩
  · by_cases h1 : FiveManyCircleOne o (c r) f
    · exact one h1 (by omega)
    refine ⟨6, by omega, Or.inr (Or.inl ⟨le_rfl, ?_⟩)⟩
    obtain ⟨j', jf', jO', hb', jj⟩ : ∃ j', j' ≠ f ∧ ¬ Outer o (c r) j' ∧ ¬ SeesOpaque (c r) j' f ∧ j ≠ j' := by
      by_contra hno
      push Not at hno
      exact h1 fun i i' a b d a' b' d' => (hno i a b d).symm.trans (hno i' a' b' d')
    have hA := (fiveManyCircle_after hχ hr hn ho H hE hee jf je jf' (fun h => jO' (h ▸ hE)) jj hb' hj).2.2
    intro i i' a b d a' b' d'
    have k1 : i = j' := by by_contra h; exact d (hA i a b h)
    have k2 : i' = j' := by by_contra h; exact d' (hA i' a' b' h)
    rw [k1, k2]
  · exact one h1 h
  · obtain rfl := outer_unique hO hE
    have key : ∀ {x y}, FiveSingleBlindBase (c r) e' f a x y → c (r + 1) y ≠ c r y → fiveSingleBlindRank (c r a) (c r e') (c r x) (c r y) ≤ N →
        ∃ M, M < N ∧ FiveSingleBlindLeft o (c (r + 1)) f M := fun {x y} B hy hN => by
      obtain ⟨-, B', h⟩ := fiveSingleBlind_base hχ hr hn ho H hE hee B hy fun h h' => hnb ⟨e', a, x, y, hE, B, h', h⟩
      exact ⟨_, lt_of_lt_of_le h hN, Or.inr (Or.inr (Or.inl ⟨e', a, x, y, hE', B', le_rfl⟩))⟩
    rcases B.all j with h' | h' | h' | h' | h'
    · exact absurd h' jf
    · exact absurd h' je
    · exfalso
      refine hj (fiveManyCircle_still hr ho H jf jO ?_)
      rw [h']
      refine fiveLonely_sees.2 fun l l1 l2 ⟨b, b0, b1, g0, g1⟩ => ?_
      have g3 := mul_pos b0 (sub_pos.2 (H.low a B.af))
      have k1 := B.lev
      have k2 := B.lx
      have k3 := B.ly
      rcases B.all l with h | h | h | h | h
      · exact l2 h
      · rw [h] at g1; linarith
      · exact l1 h
      · rw [h] at g1; linarith
      · rw [h] at g1; linarith
    · rw [fiveSingleBlind_rank_comm] at h
      exact key B.symm (h' ▸ hj) h
    · exact key B (h' ▸ hj) h
  · exact absurd (fiveManyCircle_still hr ho H jf jO (h j jf jO)) hj
  · obtain rfl := outer_unique hO hE
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at hj
    exact absurd (fiveSingleBlind_dead hχ (hr.inj r) ho H hE hs D jf je) hj

theorem fiveSingleBlind_left (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (d : ℕ) : ∀ t N,
    (∀ k, t ≤ k → k ≤ t + d → FivePairRoundsTop o (c k) f) → (∀ k, t ≤ k → k < t + d → ∀ e, Outer o (c k) e → c (k + 1) e = c k e) →
    FiveSingleBlindLeft o (c t) f N → fiveInsideMoves c t (t + d) ≤ N ∨
      ∃ k, t ≤ k ∧ k < t + d ∧ FiveInsideBusy c k ∧ FiveSingleBlindBoth o (c k) f := by
  induction d with
  | zero => intro t N _ _ _; left; simp [fiveInsideMoves]
  | succ d ih =>
    intro t N H he h
    have e1 : t + (d + 1) = t + 1 + d := by omega
    have hsum : fiveInsideMoves c t (t + (d + 1)) = (if FiveInsideBusy c t then 1 else 0) + fiveInsideMoves c (t + 1) (t + 1 + d) := by
      unfold fiveInsideMoves
      simp only [Finset.card_filter]
      rw [e1, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have next : ∀ M, FiveSingleBlindLeft o (c (t + 1)) f M → fiveInsideMoves c (t + 1) (t + 1 + d) ≤ M ∨
        ∃ k, t ≤ k ∧ k < t + (d + 1) ∧ FiveInsideBusy c k ∧ FiveSingleBlindBoth o (c k) f := fun M hM =>
      (ih (t + 1) M (fun k a b => H k (by omega) (by omega)) (fun k a b => he k (by omega) (by omega)) hM).imp_right
        fun ⟨k, a, b, g⟩ => ⟨k, by omega, by omega, g⟩
    have H0 := H t le_rfl (by omega)
    have he0 := he t le_rfl (by omega)
    by_cases hB : FiveInsideBusy c t
    · by_cases hnb : FiveSingleBlindBoth o (c t) f
      · exact Or.inr ⟨t, le_rfl, by omega, hB, hnb⟩
      obtain ⟨M, hM, h'⟩ := fiveSingleBlind_round hχ hr hn ho H0 (H (t + 1) (by omega) (by omega)) he0 hB hnb h
      refine (next M h').imp_left fun g => ?_
      rw [hsum, ite_eq_left hB]; omega
    · have hs : c (t + 1) = c t := by
        obtain ⟨e, hE⟩ := exists_outer (hr.inj t) f ho
        funext i
        by_cases hO : Outer o (c t) i
        · exact he0 i hO
        by_cases hi : i = f
        · rw [hi]; exact (fiveManyCircle_ends hχ hr ho H0 hE).1
        by_contra hno
        obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho H0 hi hO
        exact hB ⟨i, n1, n2, hno⟩
      refine (next N (by rw [hs]; exact h)).imp_left fun g => ?_
      rw [hsum, ite_eq_right hB]; omega

/-- **Item (3) in part: five robots, `f` alone on top, `e` at rest: the robots that are no ends move in at most 7 rounds, or some robot moves in a state
with two robots on the semicircle over the level ends**; for every choice and every schedule. -/
theorem fiveSingleBlind_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k ≤ T → FivePairRoundsTop o (c k) f) (he : ∀ k, t ≤ k → k < T → ∀ e, Outer o (c k) e → c (k + 1) e = c k e) :
    fiveInsideMoves c t T ≤ 7 ∨ ∃ k, t ≤ k ∧ k < T ∧ FiveInsideBusy c k ∧ FiveSingleBlindBoth o (c k) f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htT
  exact fiveSingleBlind_left hχ hr hn ho d t 7 H he (Or.inl le_rfl)

/-- **An endless run with `f` alone on top and `e` at rest comes back for ever to a state with two robots on the semicircle over the level ends.** -/
theorem fiveSingleBlind_endless (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1)
    (H : ∀ k, t ≤ k → FivePairRoundsTop o (c k) f) (he : ∀ k, t ≤ k → ∀ e, Outer o (c k) e → c (k + 1) e = c k e)
    (hB : ∀ u, ∃ k, u ≤ k ∧ FiveInsideBusy c k) (u : ℕ) : ∃ k, u ≤ k ∧ FiveInsideBusy c k ∧ FiveSingleBlindBoth o (c k) f := by
  by_contra hno
  have hinf : {k | t + u ≤ k ∧ FiveInsideBusy c k}.Infinite := Set.infinite_of_forall_exists_gt fun v => by
    obtain ⟨k, h1, h2⟩ := hB (t + u + v + 1)
    exact ⟨k, ⟨by omega, h2⟩, by omega⟩
  obtain ⟨F, hF, h8⟩ := hinf.exists_subset_card_eq 8
  have hT : t + u ≤ t + u + F.sup id + 1 := by omega
  rcases fiveSingleBlind_count hχ hr hn ho hT (fun k a _ => H k (by omega)) (fun k a _ => he k (by omega)) with h | ⟨k, a, -, g⟩
  · have hsub : F ⊆ (Finset.Ico (t + u) (t + u + F.sup id + 1)).filter fun k => FiveInsideBusy c k := fun k hk => by
      have h1 := hF hk
      have h2 : k ≤ F.sup id := Finset.le_sup (f := id) hk
      exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1.1, by omega⟩, h1.2⟩
    have h3 := Finset.card_le_card hsub
    unfold fiveInsideMoves at h
    omega
  · exact hno ⟨k, by omega, g⟩

end Rounds

end

end MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
