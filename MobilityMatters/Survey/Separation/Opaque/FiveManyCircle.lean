module

public import MobilityMatters.Survey.Separation.Opaque.FiveCircleMoves

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: five robots with `f` alone on top, one end at rest

Hub task #7278 (item 1 of the list in `Opaque/FiveCircleMoves.lean`, #7269), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`,
#7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong
to Lemma 3, pp. 18-19).  **Item (1) of the task, `n = 5`, is proved for two robots that do not see `f`; if only one does not see `f`, its places after
a move are not described.  Item (2), a bound on the rounds or an endless run, is OPEN: it is reduced to the returns of a single robot.  Item (3) is not
reached.**  No survey row is booked.

`f` is on top: all others are strictly lower and strictly further on the side `o` (`FivePairRoundsTop`).  `e` is the outermost robot of the side `o`.
A robot is called *blind* here if it is no end and does not see `f`; only blind robots move, besides `e` (`fivePairRounds_blind`).

| source | Lean name | status |
|---|---|---|
| a move from below two level ends leaves the lines to them, also if a third robot is in sight | `fiveManyCircle_start`, `fiveManyCircle_frame` | PROVED, hypotheses: `Chooser χ`, at least one colour, nobody in sight level with the robot or below it in its column, the third robot is not on the semicircle together with it |
| the ends of the view of a robot that moves are level and not lower than it | `fiveManyCircle_mover` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct places, `o = 1` or `-1`, `f` on top |
| item (1): two blind robots `j`, `j'` are on one line `f`, `k`, `j`, `j'`, and `k` sees `f` | `fiveManyCircle_pair` | PROVED, hypotheses: `n = 5`, distinct places, `o`, `f` on top |
| item (1): the farther one moves only if the nearer one and `e` are level, the nearer one only if `k` and `e` are; the mover leaves the line | `fiveManyCircle_two` | PROVED, hypotheses: `Chooser χ`, distinct places, `o`, `f` on top, the places of the pair |
| **at most one robot that is no end moves in a round**, also if `e` moves | `fiveManyCircle_one` | PROVED, hypotheses: `Chooser χ`, `n = 5`, distinct places, `o`, `f` on top |
| **item (1): if one of two blind robots moves, then after the round the other one is the only blind robot** | `fiveManyCircle_after` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top, `e` rests in this round |
| at most one blind robot stays at most one, also if `e` moves | `fiveManyCircle_keep` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top before and after the round |
| **item (2) in part: `N ≤ returns + 2`**, with `N` the rounds in which a robot that is no end moves | `fiveManyCircle_count` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top and the end of the side `o` rests in all these rounds |
| a return: the only blind robot moves, and there is a blind robot again | `FiveManyCircleReturn` | DEFINED; that there are only finitely many, or an endless run of them, is OPEN |
| a bound for the rounds in which `e` moves; six robots or more | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as a statement for every choice and every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

* The nearest robot that hides `f` from a blind robot sees `f`, and it is not `e`, which is outermost.  With five robots and two blind ones only one
  robot `k` is left for this, so `f`, `k` and the two blind robots are on one line.
* The nearer blind robot sees `k`, the farther one and possibly `e`; the ends of its view are `k` and `e`, so it moves only if these are level.  The farther
  one sees at most the nearer one and `e`, so it moves only if these are level.  `k` is higher than the nearer one, so not both happen.
* The mover starts below its ends.  From the semicircle over them there is no long move of the nearer one: the farther robot is in sight, it is no end, and
  it is not on the semicircle, since a line through `k` meets it only once more.  A shift, a dive and `downBy` leave the line, as in #7269.
* So the mover is off the line `f`, `k`; it sees `f`, and it hides nobody, since `e` is no robot between the ends.
* Robots that see `f` rest.  If at most one robot is blind before a round and two are blind after it, two robots that saw `f` and rested would be on one
  ray from `f`.  So all later moves, but those of `e`, are moves of a single blind robot.

The docstring of `FiveCircleMoves.lean` says that for five robots two robots can move in one round; by `fiveManyCircle_one` this does not happen with `f`
alone on top, if the two are no ends.  In the search it happened with six robots.

## The search before the proof

Scratch programs in Python, about 6 CPU-minutes, in the notes of #7278 (not in the repository): the literal rule as in #7269, with exact rationals and
certified intervals.  `Free5` and the mirror half of `DiveOK` are not tested, places are samples and the starts are planted.  Five robots, 11818 starts: two blind robots always became one;
244 returns, at most one in a start, and at most 3 rounds in a stretch.  Six robots, 5614 starts: in 3 states two robots could move at once.  Controls: four
robots never had a second round, and 48 of 48 whole runs of four robots ended separated.  This is evidence, no proof, and no theorem uses it.

## What is left, as a flat list

1. Five robots, one blind robot, `e` at rest: a bound on the returns, or an endless run of them.
2. Five robots: a bound that includes the rounds in which `e` moves.
3. Six robots or more.
4. `Leaves5`: how often an end goes inside, over all pairs.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveManyCircle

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

noncomputable section

open Classical

/-! ## A move from below two level ends -/

section Frame

variable {m : ℕ} {a b z : P} {V : Finset (P × Fin m)} {χ : Choice}

/-- **A move that starts on the semicircle** over the two ends leaves the lines to them, if a robot in sight is no end and not on the
semicircle: then there is no long move. -/
theorem fiveManyCircle_start (hm : 0 < m) (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst)
    (hb : b ∈ V.image Prod.fst) (hz : z ∉ V.image Prod.fst) (hS : ∃ q ∈ V.image Prod.fst, q ≠ a ∧ q ≠ b ∧ ¬ OnCirc a b q) (hC : OnCirc a b z)
    (c6 : ∀ y, ¬ Above a b (V.image Prod.fst) y) (hlt : z 1 < a 1) : circleRule5By χ a b z V (V.image Prod.fst) = z ∨
      FiveCircleMovesOff a b z (circleRule5By χ a b z V (V.image Prod.fst)) := by
  have circ : ∀ x, OnCirc a b x → x 1 < a 1 → x = z ∨ FiveCircleMovesOff a b z x := fun x h1 h2 =>
    or_iff_not_imp_left.2 fun hne => fiveCircleMoves_circ hl hab hC hlt h1 h2 hne
  have sl5 : slide5By χ a b z (V.image Prod.fst) = z ∨ FiveCircleMovesOff a b z (slide5By χ a b z (V.image Prod.fst)) := by
    unfold slide5By aim5
    obtain ⟨⟨w0, w1⟩, -⟩ := hχ.unit fun w => Good5 (V.image Prod.fst) z
      (lower a b (z 0 + away a b z * w.1 * slideStep a b z (V.image Prod.fst)))
    obtain ⟨h1, h2⟩ := FourRise.slide_place hab ha hb hz hC hlt w0 w1
    exact circ _ h1 h2
  unfold circleRule5By
  split_ifs with d1 d2 d3 d4
  · cases h : act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) with
    | stay => exact Or.inl rfl
    | project =>
      show slide a b z (V.image Prod.fst) = z ∨ FiveCircleMovesOff a b z (slide a b z (V.image Prod.fst))
      obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim_eq (S := V.image Prod.fst) (z := z)
        fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z (V.image Prod.fst))
      obtain ⟨h1, h2⟩ := FourRise.slide_place hab ha hb hz hC hlt w0 w1
      unfold slide; rw [e]
      exact circ _ h1 h2
    | jump r =>
      obtain ⟨hL, hU, hr⟩ := act3_jump h
      obtain ⟨r0, r1, r2⟩ := dive_strip hm hab V hL hU
      rw [← hr] at r0 r1 r2
      have hG := (dive_good hm hab ha hb hC hlt r0 r1 r2).1.2.2
      refine Or.inr ⟨?_, ?_⟩
      · exact hG a (Finset.mem_insert_of_mem ha) z (Finset.mem_insert_self _ _) fun e => hz (e ▸ ha)
      · exact hG b (Finset.mem_insert_of_mem hb) z (Finset.mem_insert_self _ _) fun e => hz (e ▸ hb)
    | go u =>
      exfalso
      obtain ⟨q, hq, q1, q2, q3⟩ := hS
      rcases long_circ V hab c6 d1 h q hq with e | e | e
      · exact q1 e
      · exact q2 e
      · exact q3 e.1
  · exact sl5
  · exact Or.inl rfl
  · exact sl5
  · exact Or.inl rfl

/-- **A move of a robot below two level ends leaves the lines to these ends**, for every choice, if no robot in sight is below it in its column or
level with it, and if only the ends are in sight, or some other robot in sight is not on the semicircle together with it. -/
theorem fiveManyCircle_frame (hm : 0 < m) (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst)
    (hb : b ∈ V.image Prod.fst) (hz : z ∉ V.image Prod.fst)
    (hS : (∀ q ∈ V.image Prod.fst, q = a ∨ q = b) ∨ ∃ q ∈ V.image Prod.fst, q ≠ a ∧ q ≠ b ∧ (OnCirc a b z → ¬ OnCirc a b q))
    (hc : ∀ q ∈ V.image Prod.fst, q 0 = z 0 → z 1 < q 1) (hF : ∀ q ∈ V.image Prod.fst, q 1 ≠ z 1)
    (hlt : z 1 < a 1) : midRule5By χ a b z V (V.image Prod.fst) = z ∨
      FiveCircleMovesOff a b z (midRule5By χ a b z V (V.image Prod.fst)) := by
  rcases hS with hS | ⟨q, hq, q1, q2, q3⟩
  · exact fiveCircleMoves_frame hm hχ hl hab ha hb hz hS hlt
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne]
  by_cases c1 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c1]; exact Or.inl rfl
  rw [ite_eq_right c1]
  by_cases c2 : OnCirc a b z
  · rw [ite_eq_left c2]
    exact fiveManyCircle_start hm hχ hl hab ha hb hz ⟨q, hq, q1, q2, q3 c2⟩ c2 (not_exists.1 (not_or.1 c1).2) hlt
  rw [ite_eq_right c2]
  unfold looseRule5By
  by_cases d1 : InDisc a b z
  swap
  · rw [ite_eq_left d1]; exact Or.inl rfl
  rw [ite_eq_right (not_not.2 d1)]
  have d3 : ¬ ((∃ q ∈ V.image Prod.fst, q 0 = z 0 ∧ q 1 < z 1) ∨ Flanked (V.image Prod.fst) z) := by
    rintro (⟨q, hq, h1, h2⟩ | ⟨⟨q, hq, h, -⟩, -⟩)
    · exact absurd h2 (not_lt.2 (hc q hq h1).le)
    · exact hF q hq h
  rw [ite_eq_right d3]
  split_ifs with d2
  · exact Or.inl rfl
  · right
    have hc' : ∃ q ∈ V.image Prod.fst, q 0 ≠ z 0 := by
      by_cases h : a 0 = z 0
      · exact ⟨b, hb, fun h' => by linarith⟩
      · exact ⟨a, ha, h⟩
    obtain ⟨h1, h2⟩ := down_low hχ hc' hab d1 c2 hlt
    refine fiveCircleMoves_gap hl hab d1 hlt h1 (h2.trans hlt) ?_
    unfold downBy aim5
    obtain ⟨⟨w0, w1⟩, -⟩ := hχ.unit fun w => Good5 (V.image Prod.fst) z
      (lower a b (z 0 + w.1 * (inward a b z * min (horiz z (V.image Prod.fst) / 3) (gap a b z))))
    have := down_step (horiz_pos hc') (gap_pos hab d1 c2) w0 w1
    show |z 0 + _ - z 0| < _
    rw [add_sub_cancel_left]; exact this

end Frame

/-! ## The robot that moves, for every number of robots -/

section Mover

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- A robot that is neither `f` nor the outermost robot of the side `o` is no end. -/
theorem fiveManyCircle_inner (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f) (jf : j ≠ f) (jO : ¬ Outer o p j) :
    ¬ Outer 1 p j ∧ ¬ Outer (-1) p j := by
  have k2 : ¬ Outer (-o) p j := fun h => jf (outer_unique h (fivePairRounds_outer H))
  rcases ho with rfl | rfl
  · exact ⟨jO, k2⟩
  · exact ⟨by simpa using k2, jO⟩

/-- **What the robot that moves sees, for every `n`**: the two ends `a`, `b` of its view are level and not lower than it.  If it is lower than they
are and level with nobody in sight, nobody in sight is below it in its column, and only the ends are in sight or some other robot in sight is not on
the semicircle together with it, then its move leaves the line to the end `a`, the end on the side of `f`. -/
theorem fiveManyCircle_mover (hχ : Chooser χ) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (jf : j ≠ f) (jO : ¬ Outer o p j) (hj : step5 χ n m col τ s p j ≠ p j) :
    ∃ a b, a ≠ j ∧ b ≠ j ∧ SeesOpaque p j a ∧ SeesOpaque p j b ∧ p a 1 = p b 1 ∧ p j 1 ≤ p a 1 ∧ o * p a 0 < o * p b 0 ∧
      (∀ i, i ≠ j → SeesOpaque p j i → o * p a 0 ≤ o * p i 0 ∧ o * p i 0 ≤ o * p b 0) ∧
      (p j 1 < p a 1 → (∀ i, i ≠ j → SeesOpaque p j i → p i 1 ≠ p j 1) → (∀ i, i ≠ j → SeesOpaque p j i → p i 0 = p j 0 → p j 1 < p i 1) →
        ((∀ i, i ≠ j → SeesOpaque p j i → i = a ∨ i = b) ∨
          ∃ i, i ≠ j ∧ SeesOpaque p j i ∧ i ≠ a ∧ i ≠ b ∧ (OnCirc (p a) (p b) (p j) → ¬ OnCirc (p a) (p b) (p i))) →
        turn (p a) (p j) (step5 χ n m col τ s p j) ≠ 0) := by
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
  have circ : ∀ A B Y, (OnCirc (fl (s j) p A) (fl (s j) p B) (fl (s j) p Y) ↔ OnCirc (p A) (p B) (p Y)) := fun A B Y =>
    fiveEndlessRun_circ_flip (hs j) (p A) (p B) (p Y)
  have hrule : rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) =
      midRule5By χ (leftEnd ((globalView col (fl (s j) p) j).image Prod.fst)) (rightEnd ((globalView col (fl (s j) p) j).image Prod.fst))
        (fl (s j) p j) (globalView col (fl (s j) p) j) ((globalView col (fl (s j) p) j).image Prod.fst) := by
    unfold rule5By; exact ite_eq_right hT
  have ne : rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) ≠ fl (s j) p j := fun h => hj (by
    rw [e1, h]; exact Program.flip_flip (hs j) _)
  have tf : ∀ A, turn (fl (s j) p A) (fl (s j) p j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) ≠ 0 →
      turn (p A) (p j) (step5 χ n m col τ s p j) ≠ 0 := fun A h h' => h (by
    have hy : rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) = Program.flip (s j) (step5 χ n m col τ s p j) := by
      rw [e1]; exact (Program.flip_flip (hs j) _).symm
    rw [hy]
    show turn (Program.flip (s j) (p A)) (Program.flip (s j) (p j)) (Program.flip (s j) (step5 χ n m col τ s p j)) = 0
    rw [fiveCircleMoves_turn_flip, h', mul_zero])
  have hso : ∀ i, o * p i 0 = (o * s j) * fl (s j) p i 0 := fun i => by
    rw [hq0]; rcases hs j with h | h <;> rw [h] <;> ring
  have hw : o * s j = 1 ∨ o * s j = -1 := by rcases ho with rfl | rfl <;> rcases hs j with h | h <;> rw [h] <;> norm_num
  rw [hrule] at ne tf
  have md : fl (s j) p d ∈ (globalView col (fl (s j) p) j).image Prod.fst := mem_vis.2 ⟨d, dj, (vs d).2 sd, rfl⟩
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h1 h2 =>
    mem_vis.2 ⟨i, h1, (vs i).2 h2, rfl⟩
  have inv : ∀ y ∈ (globalView col (fl (s j) p) j).image Prod.fst, ∃ i, i ≠ j ∧ SeesOpaque p j i ∧ fl (s j) p i = y := fun y hy => by
    obtain ⟨i, h1, h2, h3⟩ := mem_vis.1 hy; exact ⟨i, h1, (vs i).1 h2, h3⟩
  obtain ⟨hAS, hAL⟩ := left_mem ⟨_, md⟩
  obtain ⟨hBS, hBR⟩ := right_mem ⟨_, md⟩
  obtain ⟨u, uj, su, eu⟩ := inv _ hAS
  obtain ⟨v, vj, sv, ev⟩ := inv _ hBS
  rw [← eu] at hAS hAL ne tf
  rw [← ev] at hBS hBR ne tf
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
  have F := fun hS hc hF hlt => (fiveManyCircle_frame (χ := χ) hm hχ hl hab hAS hBS hown hS hc hF hlt).resolve_left ne
  have hc' : (∀ i, i ≠ j → SeesOpaque p j i → p i 0 = p j 0 → p j 1 < p i 1) → ∀ q ∈ (globalView col (fl (s j) p) j).image Prod.fst,
      q 0 = fl (s j) p j 0 → fl (s j) p j 1 < q 1 := fun h q hq h0 => by
    obtain ⟨i, i1, i2, rfl⟩ := inv q hq
    rw [hq1, hq1]
    refine h i i1 i2 ?_
    rw [hq0, hq0] at h0
    rcases hs j with h | h <;> rw [h] at h0 <;> linarith
  have hF' : (∀ i, i ≠ j → SeesOpaque p j i → p i 1 ≠ p j 1) → ∀ q ∈ (globalView col (fl (s j) p) j).image Prod.fst,
      q 1 ≠ fl (s j) p j 1 := fun h q hq h0 => by
    obtain ⟨i, i1, i2, rfl⟩ := inv q hq
    rw [hq1, hq1] at h0
    exact h i i1 i2 h0
  rcases hw with hw | hw
  · refine ⟨u, v, uj, vj, su, sv, by rw [← hq1, ← hq1 v]; exact hl, by rw [← hq1, ← hq1 u]; exact hle, by rw [hso, hso v, hw]; linarith,
      fun i i1 i2 => ?_, fun h1 h2 h3 h4 => tf u (F ?_ (hc' h3) (hF' h2) (by rw [hq1, hq1]; exact h1)).1⟩
    · have a1 := hAL _ (mem i i1 i2); have a2 := hBR _ (mem i i1 i2)
      rw [hso, hso i, hso v, hw]; constructor <;> linarith
    · refine h4.imp (fun h q hq => ?_) fun ⟨i, i1, i2, i3, i4, i5⟩ => ⟨_, mem i i1 i2, fun h => i3 (hq h), fun h => i4 (hq h), fun h => ?_⟩
      · obtain ⟨i, i1, i2, rfl⟩ := inv q hq
        exact (h i i1 i2).imp (fun h => by rw [h]) fun h => by rw [h]
      · rw [circ]; exact i5 ((circ _ _ _).1 h)
  · refine ⟨v, u, vj, uj, sv, su, by rw [← hq1, ← hq1 u]; exact hl.symm, by rw [← hq1, ← hq1 v, ← hl]; exact hle,
      by rw [hso, hso u, hw]; linarith,
      fun i i1 i2 => ?_, fun h1 h2 h3 h4 => tf v (F ?_ (hc' h3) (hF' h2) (by rw [hl, hq1, hq1]; exact h1)).2⟩
    · have a1 := hAL _ (mem i i1 i2); have a2 := hBR _ (mem i i1 i2)
      rw [hso, hso i, hso u, hw]; constructor <;> linarith
    · have hl' : p v 1 = p u 1 := by rw [← hq1, ← hq1 u]; exact hl.symm
      refine h4.imp (fun h q hq => ?_) fun ⟨i, i1, i2, i3, i4, i5⟩ => ⟨_, mem i i1 i2, fun h => i4 (hq h), fun h => i3 (hq h), fun h => ?_⟩
      · obtain ⟨i, i1, i2, rfl⟩ := inv q hq
        exact (h i i1 i2).symm.imp (fun h => by rw [h]) fun h => by rw [h]
      · rw [circ, ← fiveEndlessRun_circ_swap hl']
        exact i5 ((fiveEndlessRun_circ_swap hl').2 ((circ _ _ _).1 h))

end Mover

/-! ## Rays from `f` -/

section Ray

/-- `k` is on the ray from `x` through `y`, at the part `t` of the way. -/
def FiveManyCircleRay (x k y : P) (t : ℝ) : Prop := 0 < t ∧ k 0 - x 0 = t * (y 0 - x 0) ∧ k 1 - x 1 = t * (y 1 - x 1)

variable {x k y y' w : P} {t t' : ℝ}

/-- Of two places on one ray the nearer one is between the start and the farther one. -/
theorem fiveManyCircle_mid (h : FiveManyCircleRay x k y t) (h' : FiveManyCircleRay x k y' t') (hlt : t < t') : FiveLonelyMid y x y' := by
  obtain ⟨t0, a0, a1⟩ := h
  obtain ⟨t0', b0, b1⟩ := h'
  have hs : t / t' * t' = t := div_mul_cancel₀ _ t0'.ne'
  have c : ∀ X Y : ℝ, t * X = t' * Y → Y = t / t' * X := fun X Y h => by
    refine mul_left_cancel₀ t0'.ne' ?_
    rw [← h]; linear_combination -X * hs
  have c0 := c _ _ (a0.symm.trans b0)
  have c1 := c _ _ (a1.symm.trans b1)
  have h1 : t / t' < 1 := (div_lt_one t0').2 hlt
  have h0 : 0 < t / t' := div_pos t0 t0'
  exact ⟨1 - t / t', by linarith, by linarith, by linear_combination c0, by linear_combination c1⟩

theorem fiveManyCircle_same (h : FiveManyCircleRay x k y t) (h' : FiveManyCircleRay x k y' t) : y = y' := by
  obtain ⟨t0, a0, a1⟩ := h
  obtain ⟨-, b0, b1⟩ := h'
  have c0 := mul_left_cancel₀ t0.ne' (a0.symm.trans b0)
  have c1 := mul_left_cancel₀ t0.ne' (a1.symm.trans b1)
  exact P_ext (by linarith) (by linarith)

/-- A place on the line through `x` and `k` is on the line through two places of the ray. -/
theorem fiveManyCircle_turn (h : FiveManyCircleRay x k y t) (h' : FiveManyCircleRay x k y' t') (hz : turn x k w = 0) : t * t' * turn y' y w = 0 := by
  obtain ⟨t0, a0, a1⟩ := h
  obtain ⟨t0', b0, b1⟩ := h'
  unfold turn at hz ⊢
  have c0 : t * t' * (y 0 - x 0) = t' * (k 0 - x 0) := by rw [a0]; ring
  have c1 : t * t' * (y 1 - x 1) = t' * (k 1 - x 1) := by rw [a1]; ring
  have d0 : t * t' * (y' 0 - x 0) = t * (k 0 - x 0) := by rw [b0]; ring
  have d1 : t * t' * (y' 1 - x 1) = t * (k 1 - x 1) := by rw [b1]; ring
  have hk : (k 0 - x 0) * (y' 1 - x 1) - (k 1 - x 1) * (y' 0 - x 0) = 0 := by rw [b0, b1]; ring
  linear_combination (w 1 - y' 1) * (c0 - d0) - (w 0 - y' 0) * (c1 - d1) - (t' - t) * hk + (t' - t) * hz

/-- The order on the ray is the same for both coordinates. -/
theorem fiveManyCircle_order {A A' B B' : ℝ} (t0 : 0 < t) (hA : 0 < A') (hB : 0 < B') (h : t * A = t' * A') (h2 : t * B = t' * B')
    (hlt : A' < A) : t < t' ∧ B' < B := by
  have ht : t < t' := by
    by_contra hno
    push Not at hno
    nlinarith [mul_pos t0 (sub_pos.2 hlt), mul_nonneg (sub_nonneg.2 hno) hA.le]
  refine ⟨ht, ?_⟩
  by_contra hno
  push Not at hno
  nlinarith [mul_nonneg t0.le (sub_nonneg.2 hno), mul_pos (sub_pos.2 ht) hB]

/-- Two places of a semicircle on one line through its end `a` are in one column. -/
theorem fiveManyCircle_circ {a b : P} {o : ℝ} (ho : o = 1 ∨ o = -1) (h1 : OnCirc a b y) (h2 : OnCirc a b y')
    (hy : 0 < o * y 0 - o * a 0) (hy' : 0 < o * y' 0 - o * a 0) (ht : turn a y y' = 0) : o * y 0 = o * y' 0 := by
  have key : ∀ q, OnCirc a b q → (q 1 - a 1) ^ 2 = (o * q 0 - o * a 0) * ((o * b 0 - o * a 0) - (o * q 0 - o * a 0)) := fun q h => by
    unfold OnCirc radius midX at h
    rw [div_pow, sq_abs] at h
    rcases ho with rfl | rfl <;> linear_combination h
  unfold turn at ht
  have := fiveCircleMoves_two hy hy' (key _ h1) (key _ h2) (by linear_combination o * ht)
  linarith

end Ray

/-! ## Five robots: two robots that do not see `f` -/

section Five

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j j' k : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

theorem fiveManyCircle_ray (h : StageInside.Between p f k j) : ∃ t, t < 1 ∧ FiveManyCircleRay (p f) (p k) (p j) t := by
  obtain ⟨t, t0, t1, a0, a1⟩ := h
  exact ⟨t, t1, t0, by linarith, by linarith⟩

/-- **Five robots, two robots `j`, `j'` that are no ends do not see `f`: one robot `k` hides `f` from both**; `f`, `k`, `j`, `j'` are on one line, and
`k` sees `f`. -/
theorem fiveManyCircle_pair (hn : n = 5) (hp : Function.Injective p) (H : FivePairRoundsTop o p f) (hE : Outer o p e)
    (jf : j ≠ f) (je : j ≠ e) (jf' : j' ≠ f) (je' : j' ≠ e) (jj : j ≠ j') (hb : ¬ SeesOpaque p j f) (hb' : ¬ SeesOpaque p j' f) :
    ∃ k, k ≠ f ∧ k ≠ e ∧ k ≠ j ∧ k ≠ j' ∧ StageInside.Between p f k j ∧ StageInside.Between p f k j' ∧ SeesOpaque p f k ∧
      ∀ i, i = f ∨ i = e ∨ i = k ∨ i = j ∨ i = j' := by
  have ef : e ≠ f := fun h => by have h1 := hE.le j; have h2 := H.out j jf; rw [h] at h1; linarith
  have near : ∀ {i i'}, i ≠ f → ¬ SeesOpaque p i f → ¬ SeesOpaque p i' f →
      ∃ k, k ≠ f ∧ k ≠ e ∧ k ≠ i ∧ k ≠ i' ∧ StageInside.Between p f k i ∧ SeesOpaque p f k := fun {i i'} i1 i3 i4 => by
    obtain ⟨k, kf, ki, hB, sk⟩ := StageInside.nearest hp (i := f) (j := i) fun h => i3 (StageInside.sees_symm h)
    refine ⟨k, kf, fun h => ?_, ki, fun h => i4 (h ▸ StageInside.sees_symm sk), hB, sk⟩
    obtain ⟨t, t0, t1, a0, -⟩ := hB
    have h1 := H.out i i1
    have h2 := hE.le i
    rw [← h] at h2
    have : o * p k 0 = o * p f 0 + t * (o * p i 0 - o * p f 0) := by rw [a0]; ring
    nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]
  obtain ⟨k, k1, k2, k3, k4, k5, k6⟩ := near (i' := j') jf hb hb'
  obtain ⟨l, l1, l2, l3, l4, l5, l6⟩ := near (i' := j) jf' hb' hb
  have all : ∀ i, i = f ∨ i = e ∨ i = k ∨ i = j ∨ i = j' := by
    by_contra hno
    push Not at hno
    obtain ⟨i, i1, i2, i3, i4, i5⟩ := hno
    have h6 : ({i, f, e, k, j, j'} : Finset (Fin n)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨i1, i2, i3, i4, i5⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ef.symm, k1.symm, jf.symm, jf'.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨k2.symm, je.symm, je'.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨k3, k4⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact jj), Finset.card_singleton]
    have := Finset.card_le_univ ({i, f, e, k, j, j'} : Finset (Fin n))
    rw [h6, Fintype.card_fin] at this
    omega
  have lk : l = k := by
    rcases all l with h | h | h | h | h
    · exact absurd h l1
    · exact absurd h l2
    · exact h
    · exact absurd h l4
    · exact absurd h l3
  exact ⟨k, k1, k2, k3, k4, k5, lk ▸ l5, k6, all⟩

/-- **What the mover sees if two robots do not see `f`** (five robots).  The farther one of the two moves only if the nearer one and `e` are level; the
nearer one only if `k` and `e` are level.  In both cases the mover leaves the line through `f` and `k`. -/
theorem fiveManyCircle_two (hχ : Chooser χ) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f) (hE : Outer o p e)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (kf : k ≠ f) (kj : k ≠ j) (jf : j ≠ f) (je : j ≠ e) (jf' : j' ≠ f) (je' : j' ≠ e)
    (jj : j ≠ j') (hB : StageInside.Between p f k j) (hB' : StageInside.Between p f k j') (all : ∀ i, i = f ∨ i = e ∨ i = k ∨ i = j ∨ i = j')
    (hj : step5 χ n m col τ s p j ≠ p j) :
    ((o * p j' 0 < o * p j 0 ∧ p j' 1 = p e 1) ∨ (o * p j 0 < o * p j' 0 ∧ p k 1 = p e 1)) ∧
      turn (p f) (p k) (step5 χ n m col τ s p j) ≠ 0 := by
  have jO : ¬ Outer o p j := fun h => je (outer_unique h hE)
  obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho H jf jO
  have hb := fivePairRounds_blind hp ho H hs n1 n2 jf hj
  obtain ⟨t, t1, R⟩ := fiveManyCircle_ray hB
  obtain ⟨t', t1', R'⟩ := fiveManyCircle_ray hB'
  have Rk : FiveManyCircleRay (p f) (p k) (p k) 1 := ⟨one_pos, by ring, by ring⟩
  obtain ⟨t0, a0, a1⟩ := id R
  obtain ⟨t0', b0, b1⟩ := id R'
  have xj := H.out j jf
  have xj' := H.out j' jf'
  have yj := H.low j jf
  have yj' := H.low j' jf'
  have ej := hE.le j
  have ej' := hE.le j'
  have A : o * p k 0 - o * p f 0 = t * (o * p j 0 - o * p f 0) := by linear_combination o * a0
  have A' : o * p k 0 - o * p f 0 = t' * (o * p j' 0 - o * p f 0) := by linear_combination o * b0
  have B : p f 1 - p k 1 = t * (p f 1 - p j 1) := by linear_combination -a1
  have B' : p f 1 - p k 1 = t' * (p f 1 - p j' 1) := by linear_combination -b1
  have kx : o * p k 0 < o * p j 0 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 xj)]
  have kx' : o * p k 0 < o * p j' 0 := by nlinarith [mul_pos (sub_pos.2 t1') (sub_pos.2 xj')]
  have ky : p j 1 < p k 1 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 yj)]
  have ky' : p j' 1 < p k 1 := by nlinarith [mul_pos (sub_pos.2 t1') (sub_pos.2 yj')]
  obtain ⟨a, b, aj, bj, sa, sb, hl, hle, hab, hx, hoff⟩ := fiveManyCircle_mover (col := col) (τ := τ) hχ hp ho H hs jf jO hj
  have af : a ≠ f := fun h => hb (h ▸ sa)
  have bf : b ≠ f := fun h => hb (h ▸ sb)
  have hne : o * p j 0 ≠ o * p j' 0 := fun h => by
    have h1 : t = t' := by
      have : t * (o * p j 0 - o * p f 0) = t' * (o * p j 0 - o * p f 0) := by rw [← A, A', h]
      exact mul_right_cancel₀ (sub_pos.2 xj).ne' this
    exact jj (hp (fiveManyCircle_same R (h1 ▸ R')))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- `j` is the nearer one
    obtain ⟨-, y1⟩ := fiveManyCircle_order t0' (sub_pos.2 xj) (sub_pos.2 yj) (A'.symm.trans A) (B'.symm.trans B) (by linarith)
    have sk : SeesOpaque p j k := fiveLonely_sees.2 fun l l1 l2 hM => by
      obtain ⟨u, u0, u1, g0, -⟩ := hM
      have g : o * p l 0 = o * p j 0 + u * (o * p k 0 - o * p j 0) := by rw [g0]; ring
      have g1 := mul_pos u0 (sub_pos.2 kx)
      have g2 := mul_pos (sub_pos.2 u1) (sub_pos.2 kx)
      rcases all l with h | h | h | h | h
      · rw [h] at g; have := H.out k kf; linarith
      · rw [h] at g; linarith
      · exact l2 h
      · exact l1 h
      · rw [h] at g; linarith
    have sj : SeesOpaque p j j' := fiveLonely_sees.2 fun l l1 l2 hM => by
      obtain ⟨u, u0, u1, g0, -⟩ := hM
      have g : o * p l 0 = o * p j 0 + u * (o * p j' 0 - o * p j 0) := by rw [g0]; ring
      have g1 := mul_pos u0 (sub_pos.2 hlt)
      have g2 := mul_pos (sub_pos.2 u1) (sub_pos.2 hlt)
      rcases all l with h | h | h | h | h
      · rw [h] at g; linarith
      · rw [h] at g; linarith
      · rw [h] at g; linarith
      · exact l1 h
      · exact l2 h
    have ak : a = k := by
      have h1 := (hx k kj sk).1
      rcases all a with h | h | h | h | h
      · exact absurd h af
      · rw [h] at h1; linarith
      · exact h
      · exact absurd h aj
      · rw [h] at h1; linarith
    rw [ak] at hl hle hab hx hoff
    have be : b = e := by
      rcases all b with h | h | h | h | h
      · exact absurd h bf
      · exact h
      · rw [h] at hab; exact absurd hab (lt_irrefl _)
      · exact absurd h bj
      · rw [h] at hl; linarith
    rw [be] at hl hoff
    have see : ∀ i, i ≠ j → SeesOpaque p j i → i = e ∨ i = k ∨ i = j' := fun i i1 i2 => by
      rcases all i with h | h | h | h | h
      · exact absurd (h ▸ i2) hb
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h i1
      · exact Or.inr (Or.inr h)
    refine ⟨Or.inr ⟨hlt, hl⟩, fun h0 => hoff ky (fun i i1 i2 => ?_) (fun i i1 i2 i3 => ?_)
      (Or.inr ⟨j', jj.symm, sj, fun h => by rw [h] at ky'; exact lt_irrefl _ ky', je', fun c1 c2 => ?_⟩) ?_⟩
    · rcases see i i1 i2 with h | h | h <;> rw [h]
      · rw [← hl]; exact ky.ne'
      · exact ky.ne'
      · exact (by linarith : p j' 1 < p j 1).ne
    · rcases see i i1 i2 with h | h | h
      · rw [h, ← hl]; exact ky
      · rw [h]; exact ky
      · rw [h] at i3; rw [i3] at hlt; exact absurd hlt (lt_irrefl _)
    · refine hne (fiveManyCircle_circ ho c1 c2 (by linarith) (by linarith) ?_)
      have h := fiveManyCircle_turn R Rk (w := p j') (by unfold turn; rw [b0, b1]; ring)
      exact (mul_eq_zero.1 h).resolve_left (mul_pos t0 one_pos).ne'
    · have := fiveManyCircle_turn R Rk h0
      exact (mul_eq_zero.1 this).resolve_left (mul_pos t0 one_pos).ne'
  · -- `j` is the farther one
    obtain ⟨tt, y1⟩ := fiveManyCircle_order t0 (sub_pos.2 xj') (sub_pos.2 yj') (A.symm.trans A') (B.symm.trans B') (by linarith)
    have nk : ¬ SeesOpaque p j k := fun h => by
      refine fiveLonely_sees.1 h j' jj.symm (fun h => by rw [h] at ky'; exact lt_irrefl _ ky') ?_
      have ht : 0 < 1 - t := by linarith
      have hu : (t' - t) / (t' * (1 - t)) * (t' * (1 - t)) = t' - t := div_mul_cancel₀ _ (mul_pos t0' ht).ne'
      refine ⟨(t' - t) / (t' * (1 - t)), div_pos (by linarith) (mul_pos t0' ht),
        (div_lt_one (mul_pos t0' ht)).2 (by nlinarith [mul_pos t0 (sub_pos.2 t1')]), ?_, ?_⟩
      · generalize (t' - t) / (t' * (1 - t)) = u at hu
        refine mul_left_cancel₀ t0'.ne' ?_
        linear_combination (-1) * b0 + (1 - t' * u) * a0 + (p j 0 - p f 0) * hu
      · generalize (t' - t) / (t' * (1 - t)) = u at hu
        refine mul_left_cancel₀ t0'.ne' ?_
        linear_combination (-1) * b1 + (1 - t' * u) * a1 + (p j 1 - p f 1) * hu
    have see : ∀ i, i ≠ j → SeesOpaque p j i → i = j' ∨ i = e := fun i i1 i2 => by
      rcases all i with h | h | h | h | h
      · exact absurd (h ▸ i2) hb
      · exact Or.inr h
      · exact absurd (h ▸ i2) nk
      · exact absurd h i1
      · exact Or.inl h
    have hab' : a = j' ∧ b = e := by
      rcases see a aj sa with h | h <;> rcases see b bj sb with h' | h'
      · rw [h, h'] at hab; exact absurd hab (lt_irrefl _)
      · exact ⟨h, h'⟩
      · rw [h, h'] at hab; linarith
      · rw [h, h'] at hab; exact absurd hab (lt_irrefl _)
    rw [hab'.1, hab'.2] at hl hoff
    have y2 : p j 1 < p j' 1 := by linarith
    refine ⟨Or.inl ⟨hlt, hl⟩, fun h0 => hoff y2 (fun i i1 i2 => ?_) (fun i i1 i2 _ => ?_) (Or.inl see) ?_⟩
    · rcases see i i1 i2 with h | h <;> rw [h]
      · exact y2.ne'
      · rw [← hl]; exact y2.ne'
    · rcases see i i1 i2 with h | h <;> rw [h]
      · exact y2
      · rw [← hl]; exact y2
    · exact (mul_eq_zero.1 (fiveManyCircle_turn R R' h0)).resolve_left (mul_pos t0 t0').ne'

/-- **With five robots and `f` alone on top at most one robot that is no end moves in a round**, for every choice, also if `e` moves. -/
theorem fiveManyCircle_one (hχ : Chooser χ) (hn : n = 5) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (jf : j ≠ f) (jO : ¬ Outer o p j) (jf' : j' ≠ f) (jO' : ¬ Outer o p j')
    (hj : step5 χ n m col τ s p j ≠ p j) (hj' : step5 χ n m col τ s p j' ≠ p j') : j = j' := by
  by_contra jj
  obtain ⟨e, hE⟩ := exists_outer hp f ho
  have je : j ≠ e := fun h => jO (h ▸ hE)
  have je' : j' ≠ e := fun h => jO' (h ▸ hE)
  have hb := fivePairRounds_blind hp ho H hs (fiveManyCircle_inner ho H jf jO).1 (fiveManyCircle_inner ho H jf jO).2 jf hj
  have hb' := fivePairRounds_blind hp ho H hs (fiveManyCircle_inner ho H jf' jO').1 (fiveManyCircle_inner ho H jf' jO').2 jf' hj'
  obtain ⟨k, kf, ke, kj, kj', hB, hB', -, all⟩ := fiveManyCircle_pair hn hp H hE jf je jf' je' jj hb hb'
  have K := (fiveManyCircle_two (col := col) hχ hp ho H hE hs kf kj jf je jf' je' jj hB hB' all hj).1
  have K' := (fiveManyCircle_two (col := col) hχ hp ho H hE hs kf kj' jf' je' jf je (Ne.symm jj) hB' hB
    (fun i => by rcases all i with h | h | h | h | h <;> simp [h]) hj').1
  have low : ∀ {i}, i ≠ f → StageInside.Between p f k i → p i 1 < p k 1 := fun {i} hi h => by
    obtain ⟨t, t0, t1, -, a1⟩ := h
    nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 (H.low i hi))]
  have l1 := low jf hB
  have l2 := low jf' hB'
  rcases K with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases K' with ⟨a', b'⟩ | ⟨a', b'⟩ <;> linarith

end Five

/-! ## Five robots: the round after -/

section After

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r t T : ℕ}

/-- At most one robot that is neither `f` nor the outermost robot of the side `o` does not see `f`. -/
def FiveManyCircleOne (o : ℝ) (p : Config n) (f : Fin n) : Prop := ∀ i i', i ≠ f → ¬ Outer o p i → ¬ SeesOpaque p i f → i' ≠ f → ¬ Outer o p i' →
  ¬ SeesOpaque p i' f → i = i'

/-- `f` is in its place in the next round, and the end is still the outermost robot. -/
theorem fiveManyCircle_ends (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (hE : Outer o (c r) e) : c (r + 1) f = c r f ∧ Outer o (c (r + 1)) e := by
  obtain ⟨j, hj, -⟩ := hr.twice f
  refine ⟨?_, (run_rounds hχ hr r).outer (fivePairRounds_broad ho H hj)
    (fiveNextPair_quiet hχ hr (fivePairRounds_broad ho H hj) ho (fivePairRounds_outer H) H.low) ho hE⟩
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es]; exact fivePairRounds_stay (hr.inj r) ho H hs hj

/-- A robot that is no end and sees `f` rests. -/
theorem fiveManyCircle_still (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f) {i : Fin n} (hi : i ≠ f)
    (iO : ¬ Outer o (c r) i) (hS : SeesOpaque (c r) i f) : c (r + 1) i = c r i := by
  obtain ⟨s, hs, es⟩ := hr.step r
  by_contra hno
  rw [es] at hno
  obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho H hi iO
  exact fivePairRounds_blind (hr.inj r) ho H hs n1 n2 hi hno hS

/-- **Two robots do not see `f` and one of them, `j`, moves while `e` rests: after the round the other one, `j'`, is the only robot between the ends that
does not see `f`** (five robots, every choice); `j` is off the line through `f` and the resting robot `k` that hid `f`. -/
theorem fiveManyCircle_after (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (hE : Outer o (c r) e) (he : c (r + 1) e = c r e) {j j' : Fin n} (jf : j ≠ f) (je : j ≠ e) (jf' : j' ≠ f) (je' : j' ≠ e) (jj : j ≠ j')
    (hb' : ¬ SeesOpaque (c r) j' f) (hj : c (r + 1) j ≠ c r j) :
    (∃ k, k ≠ f ∧ k ≠ e ∧ k ≠ j ∧ k ≠ j' ∧ StageInside.Between (c r) f k j ∧ StageInside.Between (c r) f k j' ∧ c (r + 1) k = c r k ∧
      c (r + 1) j' = c r j' ∧ turn (c r f) (c r k) (c (r + 1) j) ≠ 0) ∧ ¬ SeesOpaque (c (r + 1)) j' f ∧
      ∀ i, i ≠ f → ¬ Outer o (c (r + 1)) i → i ≠ j' → SeesOpaque (c (r + 1)) i f := by
  have hp := hr.inj r
  obtain ⟨hf, hE'⟩ := fiveManyCircle_ends hχ hr ho H hE
  have out : ∀ {i}, i ≠ e → ¬ Outer o (c r) i := fun h h' => h (outer_unique h' hE)
  have hb : ¬ SeesOpaque (c r) j f := fun h => hj (fiveManyCircle_still hr ho H jf (out je) h)
  obtain ⟨k, kf, ke, kj, kj', hB, hB', sk, all⟩ := fiveManyCircle_pair hn hp H hE jf je jf' je' jj hb hb'
  have hk := fiveManyCircle_still hr ho H kf (out ke) (StageInside.sees_symm sk)
  obtain ⟨s, hs, es⟩ := hr.step r
  have hj' : c (r + 1) j' = c r j' := by
    by_contra hno
    rw [es] at hj hno
    exact jj (fiveManyCircle_one hχ hn hp ho H hs jf (out je) jf' (out je') hj hno)
  have ht : turn (c r f) (c r k) (c (r + 1) j) ≠ 0 := by
    rw [es] at hj ⊢
    exact (fiveManyCircle_two hχ hp ho H hE hs kf kj jf je jf' je' jj hB hB' all hj).2
  obtain ⟨t, t1, R⟩ := fiveManyCircle_ray hB'
  have Rk : FiveManyCircleRay (c r f) (c r k) (c r k) 1 := ⟨one_pos, by ring, by ring⟩
  refine ⟨⟨k, kf, ke, kj, kj', hB, hB', hk, hj', ht⟩, fun h => ?_, fun i i1 i2 i3 => fiveLonely_sees.2 fun l l1 l2 hM => ?_⟩
  · have := fiveLonely_sees.1 h k kj' kf
    rw [hj', hf, hk] at this
    exact this (fiveManyCircle_mid R Rk t1)
  have ie : i ≠ e := fun h => i2 (h ▸ hE')
  obtain ⟨b, b0, b1, g0, g1⟩ := hM
  rw [hf] at g0 g1
  have le : l ≠ e := fun h => by
    have h1 := hE'.le i
    have h2 := H.out e fun h' => by have h3 := hE.le j; have h4 := H.out j jf; rw [h'] at h3; linarith
    rw [h, he] at g0
    rw [he] at h1
    have : o * c r e 0 = o * c (r + 1) i 0 + b * (o * c r f 0 - o * c (r + 1) i 0) := by rw [g0]; ring
    nlinarith [mul_pos b0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 b1.le) (sub_nonneg.2 h1)]
  rcases all i with h | h | h | h | h
  · exact i1 h
  · exact ie h
  · -- `k`
    rcases all l with h' | h' | h' | h' | h'
    · exact l2 h'
    · exact le h'
    · exact l1 (h'.trans h.symm)
    · rw [h, h', hk] at g0 g1
      refine ht ?_; unfold turn; rw [g0, g1]; ring
    · rw [h, h', hk, hj'] at g0 g1
      exact fiveLonely_sees.1 (StageInside.sees_symm sk) j' (Ne.symm kj') jf' ⟨b, b0, b1, g0, g1⟩
  · -- `j`
    rcases all l with h' | h' | h' | h' | h'
    · exact l2 h'
    · exact le h'
    · rw [h, h', hk] at g0 g1
      refine ht ?_; unfold turn; rw [g0, g1]; ring
    · exact l1 (h'.trans h.symm)
    · rw [h, h', hj'] at g0 g1
      refine ht ?_
      obtain ⟨-, a0, a1⟩ := R
      unfold turn; rw [a0, a1, g0, g1]; ring
  · exact i3 h

/-- **If at most one robot does not see `f`, this stays so** (five robots), also if `e` moves. -/
theorem fiveManyCircle_keep (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (H' : FivePairRoundsTop o (c (r + 1)) f) (hE : Outer o (c r) e) (h1 : FiveManyCircleOne o (c r) f) :
    FiveManyCircleOne o (c (r + 1)) f := by
  intro i i' i1 i2 i3 i1' i2' i3'
  by_contra hne
  obtain ⟨hf, hE'⟩ := fiveManyCircle_ends hχ hr ho H hE
  have ie : i ≠ e := fun h => i2 (h ▸ hE')
  have ie' : i' ≠ e := fun h => i2' (h ▸ hE')
  obtain ⟨k, kf, ke, ki, ki', hB, hB', -, -⟩ := fiveManyCircle_pair hn (hr.inj (r + 1)) H' hE' i1 ie i1' ie' hne i3 i3'
  obtain ⟨t, -, R⟩ := fiveManyCircle_ray hB
  obtain ⟨t', -, R'⟩ := fiveManyCircle_ray hB'
  have Rk : FiveManyCircleRay (c (r + 1) f) (c (r + 1) k) (c (r + 1) k) 1 := ⟨one_pos, by ring, by ring⟩
  have out : ∀ {i}, i ≠ e → ¬ Outer o (c r) i := fun h h' => h (outer_unique h' hE)
  -- two robots on the ray did not both see `f`
  have key : ∀ {g g' : Fin n} {u u' : ℝ}, g ≠ g' → g ≠ f → g' ≠ f → g ≠ e → g' ≠ e → FiveManyCircleRay (c (r + 1) f) (c (r + 1) k) (c (r + 1) g) u →
      FiveManyCircleRay (c (r + 1) f) (c (r + 1) k) (c (r + 1) g') u' → SeesOpaque (c r) g f → SeesOpaque (c r) g' f → False := by
    intro g g' u u' gg gf gf' ge ge' S S' v v'
    have hg := fiveManyCircle_still hr ho H gf (out ge) v
    have hg' := fiveManyCircle_still hr ho H gf' (out ge') v'
    rcases lt_trichotomy u u' with h | h | h
    · have := fiveManyCircle_mid S S' h
      rw [hg, hg', hf] at this
      exact fiveLonely_sees.1 v g' gg.symm gf' this
    · exact gg (hr.inj (r + 1) (fiveManyCircle_same S (h ▸ S')))
    · have := fiveManyCircle_mid S' S h
      rw [hg, hg', hf] at this
      exact fiveLonely_sees.1 v' g gg gf this
  by_cases v : SeesOpaque (c r) i f
  · by_cases v' : SeesOpaque (c r) i' f
    · exact key hne i1 i1' ie ie' R R' v v'
    · by_cases w : SeesOpaque (c r) k f
      · exact key ki kf i1 ke ie Rk R w v
      · exact ki' (h1 k i' kf (out ke) w i1' (out ie') v')
  · by_cases v' : SeesOpaque (c r) i' f
    · by_cases w : SeesOpaque (c r) k f
      · exact key ki' kf i1' ke ie' Rk R' w v'
      · exact ki (h1 k i kf (out ke) w i1 (out ie) v)
    · exact hne (h1 i i' i1 (out ie) v i1' (out ie') v')

/-- **A return**: a robot that is no end moves, at most one robot did not see `f` before, and after the round one still does not. -/
def FiveManyCircleReturn (o : ℝ) (c : ℕ → Config n) (f : Fin n) (k : ℕ) : Prop :=
  FiveInsideBusy c k ∧ FiveManyCircleOne o (c k) f ∧ ¬ FiveCircleMovesCalm o (c (k + 1)) f

/-- **Five robots, `f` alone on top, `e` at rest: the robots that are no ends move in at most two rounds more than there are returns**, for every choice
and every schedule. -/
theorem fiveManyCircle_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k ≤ T → FivePairRoundsTop o (c k) f) (he : ∀ k, t ≤ k → k < T → ∀ e, Outer o (c k) e → c (k + 1) e = c k e) :
    fiveInsideMoves c t T ≤ ((Finset.Ico t T).filter fun k => FiveManyCircleReturn o c f k).card + 2 := by
  suffices key : fiveInsideMoves c t T ≤ ((Finset.Ico t T).filter fun k => FiveManyCircleReturn o c f k).card ∨
      (fiveInsideMoves c t T ≤ ((Finset.Ico t T).filter fun k => FiveManyCircleReturn o c f k).card + 1 ∧ FiveManyCircleOne o (c T) f) ∨
      (fiveInsideMoves c t T ≤ ((Finset.Ico t T).filter fun k => FiveManyCircleReturn o c f k).card + 2 ∧ FiveCircleMovesCalm o (c T) f) by
    rcases key with h | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  unfold fiveInsideMoves
  simp only [Finset.card_filter]
  induction T, htT using Nat.le_induction with
  | base => left; simp
  | succ T hT ih =>
    rw [Finset.sum_Ico_succ_top hT, Finset.sum_Ico_succ_top hT]
    have ih := ih (fun k a b => H k a (by omega)) fun k a b => he k a (by omega)
    have HT := H T hT (by omega)
    have HT' := H (T + 1) (by omega) le_rfl
    have heT := he T hT (by omega)
    obtain ⟨e, hE⟩ := exists_outer (hr.inj T) f ho
    generalize (∑ k ∈ Finset.Ico t T, if FiveInsideBusy c k then 1 else 0) = N at ih ⊢
    generalize (∑ k ∈ Finset.Ico t T, if FiveManyCircleReturn o c f k then 1 else 0) = R at ih ⊢
    by_cases hB : FiveInsideBusy c T
    swap
    · -- nobody moves
      have hs : c (T + 1) = c T := by
        funext i
        by_cases hO : Outer o (c T) i
        · exact heT i hO
        by_cases hi : i = f
        · rw [hi]; exact (fiveManyCircle_ends hχ hr ho HT hE).1
        by_contra hno
        obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho HT hi hO
        exact hB ⟨i, n1, n2, hno⟩
      rw [ite_eq_right hB, hs, add_zero]
      rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · left; omega
      · right; left; exact ⟨by omega, h'⟩
      · right; right; exact ⟨by omega, h'⟩
    have nc : ¬ FiveCircleMovesCalm o (c T) f := fun hC => by
      obtain ⟨j, -, -, hj⟩ := hB
      exact hj (by rw [fiveCircleMoves_rest hr ho HT heT hC])
    rw [ite_eq_left hB]
    by_cases h1 : FiveManyCircleOne o (c T) f
    · have h2 := fiveManyCircle_keep hχ hr hn ho HT HT' hE h1
      by_cases hC : FiveCircleMovesCalm o (c (T + 1)) f
      · right; right
        refine ⟨?_, hC⟩
        rcases ih with h | ⟨h, -⟩ | ⟨-, h'⟩
        · omega
        · omega
        · exact absurd h' nc
      · rw [ite_eq_left (show FiveManyCircleReturn o c f T from ⟨hB, h1, hC⟩)]
        right; left
        refine ⟨?_, h2⟩
        rcases ih with h | ⟨h, -⟩ | ⟨-, h'⟩
        · omega
        · omega
        · exact absurd h' nc
    · -- two robots do not see `f`
      have ih : N ≤ R := by
        rcases ih with h | ⟨-, h'⟩ | ⟨-, h'⟩
        · exact h
        · exact absurd h' h1
        · exact absurd h' nc
      right; left
      refine ⟨by omega, ?_⟩
      obtain ⟨j, n1, n2, hj⟩ := hB
      have jf : j ≠ f := fun h => by
        have := fivePairRounds_outer HT
        rw [← h] at this
        rcases ho with rfl | rfl
        · exact n2 this
        · exact n1 (by simpa using this)
      have je : j ≠ e := fun h => by
        rw [h] at n1 n2
        rcases ho with rfl | rfl
        · exact n1 hE
        · exact n2 hE
      obtain ⟨j', jf', jO', hb', jj⟩ : ∃ j', j' ≠ f ∧ ¬ Outer o (c T) j' ∧ ¬ SeesOpaque (c T) j' f ∧ j ≠ j' := by
        by_contra hno
        push Not at hno
        exact h1 fun i i' a b d a' b' d' => (hno i a b d).symm.trans (hno i' a' b' d')
      have hA := (fiveManyCircle_after hχ hr hn ho HT hE (heT e hE) jf je jf' (fun h => jO' (h ▸ hE)) jj hb' hj).2.2
      intro i i' a b d a' b' d'
      have k1 : i = j' := by by_contra h; exact d (hA i a b h)
      have k2 : i' = j' := by by_contra h; exact d' (hA i' a' b' h)
      rw [k1, k2]

end After

end

end MobilityMatters.Survey.Separation.Opaque.FiveManyCircle
