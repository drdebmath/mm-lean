module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, odd moves with exactly one robot outside

Hub task #7719 (continues #7658, `Opaque/SixGoalInsideMoves.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23).

**PARTIAL: one of the two kinds of odd moves is bounded.  While the ends rest, from every start, for every choice and all colours: at most 9406 rounds start with exactly one robot outside and have a blind move, that is, a move of a robot of
the disc that sees neither end.**  The bound counts rounds and does not use `Goal3`.  With #7658 only the odd moves of the second kind are left, the full views: **the number of epochs in a row without `Goal3` is at most 5652610793 plus 145 times
the number of those epochs with a full view while exactly one robot is outside.**  This is an account and no bound on the epochs, since the epochs with a full view are not bounded here.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`, a hypothesis.  "Between the ends": every robot but the ends `a`, `b`.  "The disc" is the closed disc over the ends.  "Loose": strictly inside it.  `Goal3`: all robots are on one full semicircle,
or there are two colours and it is the end phase.  "Rational place": `FiveSingleBlindRat`, the places of the circle from which a robot may dive.  "Window" from `u` to `T`: `Chooser χ`, `Run`, exactly four robots between the ends, `Pair (-1)` in
the round `u` (the ends are level, all others strictly lower and between their columns), and the ends rest from `u` to `T`.  "Epochs window": Window from `t 0` to `t N`, and the rounds from `t i` to before `t (i + 1)` are an epoch for every
`i < N`.  "Full view", in a round that starts with exactly one robot outside: a robot of the circle moves, it sees an end, and all that it sees between the ends is on the circle.  "One round" is `SixGoalInsideOneRd`: `Chooser χ`, one round of
`step5`, a `Pair` before and after it, the ends rest, distinct positions before and after it, frames with the signs `1`, `-1`, exactly four robots between the ends, `z` is one of them, is outside and rests, the other three are in the disc
before and after it.

## Status

| source | Lean name | status |
|---|---|---|
| **at most 9406 rounds start with exactly one robot outside and have a blind move** | `sixGoalInsideOneBlindRounds`, `sixGoalInsideOne_blindRounds` | DEFINED, PROVED, hypotheses: Window, `u ≤ T` |
| **epochs without `Goal3` are at most 5652610793 plus 145 times the epochs with a full view while exactly one robot is outside** | `sixGoalInsideOneViewRounds`, `sixGoalInsideOne_viewAccount` | DEFINED, PROVED, an account and no bound; hypotheses: Epochs window; no `Goal3` in the rounds from `t 0` to before `t N` |
| the potential is at most 22, never goes up, and goes down in a round with a blind move | `sixGoalInsideOnePot`, `sixGoalInsideOne_potLe`, `SixGoalInsideOneRd.pot` | DEFINED, PROVED, hypotheses: none for `_potLe`; for `.pot` One round |
| from the run to one round; the robots outside stay the same | `sixGoalInsideOne_rd`, `sixGoalInsideOne_outEq` | PROVED, hypotheses: the ends rest in the round, nobody outside moves, nobody leaves the disc; for `_rd` also `Chooser χ`, `Run`, four robots between the ends, `Pair (-1)` before and after the round, `z` is the only one outside |
| who sees neither end: the other two of the disc are loose, one hides each end | `SixGoalInsideOneCore`, `SixGoalInsideOneRd.core` | DEFINED, PROVED, hypotheses: One round, the robot is in the disc and sees neither end |
| **a robot of the disc that sees neither end sees the robot outside** | `SixGoalInsideOneRd.coreSees` | PROVED, hypotheses: One round, `SixGoalInsideOneCore` |
| the moves of the robot furthest towards an end | `SixGoalInsideOneExt`, `SixGoalInsideOneRd.extMove`, `.extSees` | DEFINED, PROVED, hypotheses: One round, the robot is in the disc and furthest towards the end; for `.extMove` also somebody is loose |
| the potential for the rounds with somebody loose, at most 20 | `sixGoalInsideOneBlind`, `sixGoalInsideOneLeft`, `sixGoalInsideOneSinks`, `sixGoalInsideOne_blindLe` | DEFINED, PROVED, no hypotheses |
| with somebody loose it does not go up in a round without a blind move | `SixGoalInsideOneRd.blindRest` | PROVED, hypotheses: One round, somebody is loose, every robot of the disc sees an end or rests |
| it goes down in a round with a blind move, short or long | `SixGoalInsideOneRd.blindDrop`, `.blindShort`, `.longHalf` | PROVED, hypotheses: One round; for `.blindDrop` the robot is in the disc, sees neither end and moves; for `.blindShort`, `.longHalf` `SixGoalInsideOneCore`, a move, and as in the statements |
| the moves in a round that starts with all three of the disc on the circle | `SixGoalInsideOneOn`, `SixGoalInsideOneRd.onMove`, `.onSees`, `.onUnique`, `.onNoNew` | DEFINED, PROVED, hypotheses: One round, `SixGoalInsideOneOn` before it, and as in the statements |
| **a state without blind moves that lasts, also through full views** | `SixGoalInsideOneDiver`, `SixGoalInsideOneLast`, `SixGoalInsideOneRd.lastNext`, `.coreLast` | DEFINED, PROVED, hypotheses: for `.lastNext` One round and the state before it; for `.coreLast` `SixGoalInsideOneCore` and the state, which are contradictory |
| after a blind move this state comes as soon as all three are on the circle | `SixGoalInsideOneAfter`, `SixGoalInsideOneRd.coreAfter`, `.afterNext`, `.afterOn` | DEFINED, PROVED, hypotheses: for `.coreAfter` One round, `SixGoalInsideOneCore`; for `.afterNext` One round, somebody loose, the state `SixGoalInsideOneAfter`; for `.afterOn` this state and `SixGoalInsideOneOn` |
| who does not see `z` from the circle looks through the disc, who hides it does not | `SixGoalInsideOneFar`, `sixGoalInsideOne_far`, `sixGoalInsideOne_near` | DEFINED, PROVED, hypotheses: the places as in the statements; for `_far` also distinct positions |
| (1) a bound on the epochs with a full view while exactly one robot is outside | no name | NOT STATED, OPEN; also for bounds that depend on the number `m` of colours |
| (2) an admitted run with the ends at rest that never reaches `Goal3` | no name | NOT STATED, OPEN |
| (3) `Goal3` or a move of an end within a bounded number of epochs | no name | NOT STATED, OPEN; by `sixGoalInsideOne_viewAccount` a constant in (1) is enough |
| (4) a bound on the rounds in which the ends move; `FiveCircleFlagGoal χ 6 K` | no name | OPEN for every `K` |

`FiveCircleFlagGoal χ 6 K` has `K` before the number `m` of colours; so a bound that depends on `m` would not give it.

## The mirrored case

The bounds over a run are stated for `Pair (-1)`, the end `a` on the left.  A `Pair 1` with the ends `a`, `b` is a `Pair (-1)` with the ends `b`, `a` (`Pair.swap`), and the disc is the same.  The lemmas on one round are for both signs `o`.

## The argument

Let `z` be the robot outside, at rest.

*A blind move.*  `x` sees neither end, so one robot `h` hides the end `e` from it and one robot `h'` hides `f`.  Both are strictly inside, and with `x` they are all of the disc.  Each of `h`, `h'` is furthest towards its end and sees it.  A robot
behind which `x` does not see `z` would be `h` or `h'`, and then `z` would be in the disc; so `x` sees `z`.

*A short one.*  `x` leaves one of its two lines, to `e` through `h` or to `f` through `h'`.  Until this `h` moves, nobody comes on this line in a way that hides the end: this is the guard.  From strictly inside `h` goes to an irrational place of
the circle, and then its side is dead, or it sinks because of `z`, from the column of `z` or from its level, at most once each.  So the potential is at most 20 and goes down.

*A long one.*  Then `z` is an end of the view, and the other end is `h'` or `h`, level with `z`.  After it no blind move comes while somebody stays loose.

*Rounds with all three on the circle* do not lower this potential, and it may start again after them.  But after a blind move all of the disc but one are loose or at irrational places, and this lasts while somebody is loose, since such robots come
to the circle only at irrational places.  When all three are on the circle, at most one of them is at a rational place.  Then at most one robot is ever strictly inside again, and a blind move needs two.  So there is one series of blind
moves at most between two events (a move outside, a way in or out).

*The count.*  The potential is at most 22 and there are at most 408 events (`sixGoalInsideMoves_events`): `22 + 23 · 408 = 9406`.  Then `5651246923 + 145 · 9406 = 5652610793`.

## What is a computation and what is a proof

All statements marked PROVED are proved in Lean and use no computation.  For the open full views there is only a finite search outside Lean, not a proof and not used here: in an abstraction of the places with `z` at rest, no cycle holds both an
odd move and a full epoch, and while no event and no blind move comes at most five epochs have a full view.  It rests on a hand argument about short steps along the circle that is not in Lean.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalInsideOne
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
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves waiting_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.FiveOutside
open MobilityMatters.Survey.Separation.Opaque.FiveHidden
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
open MobilityMatters.Survey.Separation.Opaque.FiveSettled
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
open MobilityMatters.Survey.Separation.Opaque.SixGoalSecond
open MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
open MobilityMatters.Survey.Separation.Opaque.SixGoalComeBack
open MobilityMatters.Survey.Separation.Opaque.SixGoalDives
open MobilityMatters.Survey.Separation.Opaque.SixGoalAfterDive
open MobilityMatters.Survey.Separation.Opaque.SixGoalAnyStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves

noncomputable section

open Classical

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {p q : Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h h' i j k l r v w x y z : Fin n} {A B X Y Z : P} {u T N : ℕ}

/-! ## Geometry -/

/-- Three different places of one circle are not on one line. -/
theorem sixGoalInsideOne_circ3 (lev : A 1 = B 1) (cX : OnCirc A B X) (cY : OnCirc A B Y) (cZ : OnCirc A B Z) (ht : turn X Y Z = 0) (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z) : False := by
  rw [sixGoalInside_circIff lev] at cX cY cZ
  unfold turn at ht
  have key : ∀ {U V : P}, U ≠ V → 0 < (V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2 := fun {U V} h => by
    by_contra h'
    have h0 : (V 0 - U 0) ^ 2 = 0 := by nlinarith [sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
    have h1 : (V 1 - U 1) ^ 2 = 0 := by nlinarith [sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
    exact h (P_ext (by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h0]) (by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h1]))
  have d := key xy; have d' := key xz; have d'' := key yz
  -- the scalar product of the two chords from `X` is the square of each of them
  set a0 := Y 0 - X 0 with ha0
  set a1 := Y 1 - X 1 with ha1
  set b0 := Z 0 - X 0 with hb0
  set b1 := Z 1 - X 1 with hb1
  set m0 := 2 * X 0 - A 0 - B 0 with hm0
  set m1 := 2 * (X 1 - A 1) with hm1
  have e1 : a0 ^ 2 + a1 ^ 2 + (a0 * m0 + a1 * m1) = 0 := by
    have y0 : Y 0 = X 0 + a0 := by rw [ha0]; ring
    have y1 : Y 1 = X 1 + a1 := by rw [ha1]; ring
    rw [y0, y1] at cY; rw [hm0, hm1]; linarith
  have e2 : b0 ^ 2 + b1 ^ 2 + (b0 * m0 + b1 * m1) = 0 := by
    have y0 : Z 0 = X 0 + b0 := by rw [hb0]; ring
    have y1 : Z 1 = X 1 + b1 := by rw [hb1]; ring
    rw [y0, y1] at cZ; rw [hm0, hm1]; linarith
  have e4 : (Z 0 - Y 0) = b0 - a0 := by rw [ha0, hb0]; ring
  have e5 : (Z 1 - Y 1) = b1 - a1 := by rw [ha1, hb1]; ring
  rw [e4, e5] at d''
  have hc : a0 * b1 = a1 * b0 := by linarith
  -- `b = l a`
  obtain ⟨l, l0, l1⟩ : ∃ l : ℝ, b0 = l * a0 ∧ b1 = l * a1 := by
    refine ⟨(a0 * b0 + a1 * b1) / (a0 ^ 2 + a1 ^ 2), ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff d.ne']; linear_combination (-a1) * hc
    · rw [div_mul_eq_mul_div, eq_div_iff d.ne']; linear_combination a0 * hc
  rw [l0, l1] at e2 d' d''
  have e6 : l * (l - 1) * (a0 ^ 2 + a1 ^ 2) = 0 := by linear_combination e2 - l * e1
  rcases mul_eq_zero.1 e6 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [h] at d'; simp at d'
    · have : l = 1 := by linarith
      rw [this] at d''; simp at d''
  · exact d.ne' h

/-- `i` looks at `z` through the inside of the disc: the angle at `i` between `z` and the centre is acute. -/
def SixGoalInsideOneFar (p : Config n) (e f z i : Fin n) : Prop := 0 < (p i 0 - p z 0) * (p i 0 - midX (p e) (p f)) + (p i 1 - p z 1) * (p i 1 - p e 1)

theorem sixGoalInsideOne_between_ne (hp : Function.Injective p) (iz : i ≠ z) (B : StageInside.Between p i l z) : l ≠ i ∧ l ≠ z := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  constructor
  · rintro rfl
    refine iz (hp (P_ext ?_ ?_))
    · have : t * (p z 0 - p l 0) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    · have : t * (p z 1 - p l 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
  · rintro rfl
    refine iz (hp (P_ext ?_ ?_))
    · have : (1 - t) * (p l 0 - p i 0) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    · have : (1 - t) * (p l 1 - p i 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith

/-- Who is on the circle and does not see `z` because of a robot of the disc is far. -/
theorem sixGoalInsideOne_far (hp : Function.Injective p) (iz : i ≠ z) (C : OnCirc (p e) (p f) (p i)) (D : InDisc (p e) (p f) (p l)) (B : StageInside.Between p i l z) : SixGoalInsideOneFar p e f z i := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  unfold OnCirc at C; unfold InDisc at D; unfold SixGoalInsideOneFar
  rw [← C, e0, e1] at D
  have hd : 0 < (p z 0 - p i 0) ^ 2 + (p z 1 - p i 1) ^ 2 := by
    by_contra h'
    have h0 : (p z 0 - p i 0) ^ 2 = 0 := by nlinarith [sq_nonneg (p z 0 - p i 0), sq_nonneg (p z 1 - p i 1)]
    have h1 : (p z 1 - p i 1) ^ 2 = 0 := by nlinarith [sq_nonneg (p z 0 - p i 0), sq_nonneg (p z 1 - p i 1)]
    exact iz (hp (P_ext (by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h0]) (by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h1])))
  by_contra h
  push Not at h
  nlinarith [mul_pos (mul_pos t0 t0) hd, mul_nonneg t0.le (neg_nonneg.2 h)]

/-- Who is on the circle and hides `z` from a robot of the disc is not far. -/
theorem sixGoalInsideOne_near (C : OnCirc (p e) (p f) (p l)) (D : InDisc (p e) (p f) (p i)) (B : StageInside.Between p i l z) : ¬ SixGoalInsideOneFar p e f z l := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  intro h
  unfold OnCirc at C; unfold InDisc at D; unfold SixGoalInsideOneFar at h
  rw [← C] at D
  have hd : 0 ≤ (p z 0 - p i 0) ^ 2 + (p z 1 - p i 1) ^ 2 := by positivity
  have f0 : p i 0 = p l 0 - t * (p z 0 - p i 0) := by linarith
  have f1 : p i 1 = p l 1 - t * (p z 1 - p i 1) := by linarith
  have g0 : p l 0 - p z 0 = -(1 - t) * (p z 0 - p i 0) := by rw [e0]; ring
  have g1 : p l 1 - p z 1 = -(1 - t) * (p z 1 - p i 1) := by rw [e1]; ring
  rw [g0, g1] at h
  set d0 := p z 0 - p i 0
  set d1 := p z 1 - p i 1
  rw [f0, f1] at D
  set c0 := p l 0 - midX (p e) (p f) with hc0
  set c1 := p l 1 - p e 1 with hc1
  have D' : t * (t * (d0 ^ 2 + d1 ^ 2) - 2 * (d0 * c0 + d1 * c1)) ≤ 0 := by rw [hc0, hc1]; nlinarith
  have D'' : t * (d0 ^ 2 + d1 ^ 2) - 2 * (d0 * c0 + d1 * c1) ≤ 0 := by
    by_contra h'; push Not at h'; nlinarith [mul_pos t0 h']
  have h2 : 0 < (1 - t) * (-(d0 * c0 + d1 * c1)) := by nlinarith
  have h3 : 0 < -(d0 * c0 + d1 * c1) := by
    by_contra h'; push Not at h'; nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (neg_nonneg.2 h')]
  nlinarith [mul_nonneg t0.le hd]

/-! ## One round -/

/-- The robots of the disc between the ends. -/
def SixGoalInsideOneIn (e f z j : Fin n) : Prop := j ≠ e ∧ j ≠ f ∧ j ≠ z

/-- One round with the ends at rest and exactly one robot `z` outside, which rests; the others are in the disc before and after it. -/
structure SixGoalInsideOneRd (χ : Choice) (col : Fin n → Fin m) (τ : Set (Fin n)) (s : Fin n → ℝ) (o : ℝ) (p q : Config n) (e f z : Fin n) : Prop where
  R : SixGoalEveryStartRound χ col τ s o p q e f
  injq : Function.Injective q
  four : (fiveQuietInner e f).card = 4
  zi : z ≠ e ∧ z ≠ f
  out : ¬ InDisc (p e) (p f) (p z)
  zz : q z = p z
  D : ∀ j, SixGoalInsideOneIn e f z j → InDisc (p e) (p f) (p j)
  Dq : ∀ j, SixGoalInsideOneIn e f z j → InDisc (p e) (p f) (q j)

/-- `x` of the disc sees neither end: `h` hides `e`, `h'` hides `f`. -/
structure SixGoalInsideOneCore (o : ℝ) (p : Config n) (e f z x h h' : Fin n) : Prop where
  xi : SixGoalInsideOneIn e f z x
  hi : SixGoalInsideOneIn e f z h
  hi' : SixGoalInsideOneIn e f z h'
  lh : SixGoalReturnsLoose p e f h
  lh' : SixGoalReturnsLoose p e f h'
  hx : h ≠ x
  hx' : h' ≠ x
  hh : h ≠ h'
  all : ∀ j, SixGoalInsideOneIn e f z j → j = x ∨ j = h ∨ j = h'
  c1 : o * p x 0 < o * p h 0
  c2 : o * p h' 0 < o * p x 0
  B : StageInside.Between p x h e
  B' : StageInside.Between p x h' f
  sh : SeesOpaque p x h
  sh' : SeesOpaque p x h'

/-- `g` is further towards the end `e` than all other robots of the disc. -/
def SixGoalInsideOneExt (o : ℝ) (p : Config n) (e f z g : Fin n) : Prop := ∀ j, SixGoalInsideOneIn e f z j → j ≠ g → o * p j 0 < o * p g 0

theorem sixGoalInsideOne_inSwap (h : SixGoalInsideOneIn e f z j) : SixGoalInsideOneIn f e z j := ⟨h.2.1, h.1, h.2.2⟩

namespace SixGoalInsideOneRd

variable (C : SixGoalInsideOneRd χ col τ s o p q e f z)
include C

theorem swap : SixGoalInsideOneRd χ col τ s (-o) p q f e z := by
  have ds := fun y => fiveQuiet_disc_swap (y := y) C.R.old.lev.symm
  exact ⟨⟨C.R.ch, C.R.inj, C.R.sg, C.R.es, Pair.swap C.R.old, Pair.swap C.R.new, C.R.ef, C.R.ee⟩, C.injq, by rw [sixGoalInsideMoves_innerSwap]; exact C.four, C.zi.symm, fun h => C.out ((ds _).2 h), C.zz,
    fun j hj => (ds _).1 (C.D j ⟨hj.2.1, hj.1, hj.2.2⟩), fun j hj => (ds _).1 (C.Dq j ⟨hj.2.1, hj.1, hj.2.2⟩)⟩

theorem noFour (hi : SixGoalInsideOneIn e f z i) (hj : SixGoalInsideOneIn e f z j) (hk : SixGoalInsideOneIn e f z k) (hl : SixGoalInsideOneIn e f z l) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) : False :=
  sixGoalCircle_five C.four.le (fiveQuiet_inner.2 ⟨hi.1, hi.2.1⟩) (fiveQuiet_inner.2 ⟨hj.1, hj.2.1⟩) (fiveQuiet_inner.2 ⟨hk.1, hk.2.1⟩) (fiveQuiet_inner.2 ⟨hl.1, hl.2.1⟩) (fiveQuiet_inner.2 C.zi) ij ik il hi.2.2 jk jl hj.2.2 kl hk.2.2 hl.2.2

theorem third (hi : SixGoalInsideOneIn e f z i) (hj : SixGoalInsideOneIn e f z j) (hk : SixGoalInsideOneIn e f z k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : ∀ l, SixGoalInsideOneIn e f z l → l = i ∨ l = j ∨ l = k := fun l hl => by
  by_contra h
  push Not at h
  exact C.noFour hi hj hk hl ij ik (Ne.symm h.1) jk (Ne.symm h.2.1) (Ne.symm h.2.2)

theorem zout : ¬ OnCirc (p e) (p f) (p z) := fun h => C.out (le_of_eq h)

theorem low (hj : SixGoalInsideOneIn e f z j) : p j 1 < p e 1 := C.R.old.low j hj.1 hj.2.1

theorem zlow : p z 1 < p e 1 := C.R.old.low z C.zi.1 C.zi.2

theorem ofLow (h : p l 1 < p e 1) (lz : l ≠ z) : SixGoalInsideOneIn e f z l :=
  ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h, fun h' => by rw [h', C.R.old.lev] at h; exact lt_irrefl _ h, lz⟩

theorem ofLoose (h : SixGoalReturnsLoose p e f l) : SixGoalInsideOneIn e f z l := ⟨h.1.1, h.1.2, fun h' => C.out (h' ▸ h.2.1)⟩

/-- Who is between two robots of the disc (ends included) is strictly inside and not `z`. -/
theorem inner (di : InDisc (p e) (p f) (p i)) (dj : InDisc (p e) (p f) (p j)) (ij : i ≠ j) (B : StageInside.Between p i l j) : SixGoalInsideOneIn e f z l ∧ SixGoalReturnsLoose p e f l := by
  have h := sixGoalReturns_between C.R.inj C.R.old di dj ij B
  exact ⟨C.ofLoose h, h⟩

theorem blocker (di : InDisc (p e) (p f) (p i)) (dj : InDisc (p e) (p f) (p j)) (ij : i ≠ j) (h : ¬ SeesOpaque p i j) : ∃ l, SixGoalInsideOneIn e f z l ∧ SixGoalReturnsLoose p e f l ∧ l ≠ i ∧ l ≠ j ∧ StageInside.Between p i l j := by
  obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest C.R.inj h
  obtain ⟨h1, h2⟩ := C.inner di dj ij B
  exact ⟨l, h1, h2, l1, l2, B⟩

theorem de : InDisc (p e) (p f) (p e) := le_of_eq (circ_ends C.R.old.lev.symm).1
theorem df : InDisc (p e) (p f) (p f) := le_of_eq (circ_ends C.R.old.lev.symm).2

/-- Who hides `z` from a robot of the disc is a robot of the disc. -/
theorem blockZ (hj : SixGoalInsideOneIn e f z j) (h : ¬ SeesOpaque p j z) : ∃ l, SixGoalInsideOneIn e f z l ∧ l ≠ j ∧ StageInside.Between p j l z := by
  obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest C.R.inj h
  refine ⟨l, C.ofLow ?_ l2, l1, B⟩
  obtain ⟨t, t0, t1, -, e1⟩ := B
  have := C.low hj; have := C.zlow
  rw [e1]; nlinarith

theorem core (hx : SixGoalInsideOneIn e f z x) (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f) : ∃ h h', SixGoalInsideOneCore o p e f z x h h' := by
  obtain ⟨h, h', lh, lh', hx1, hx2, hh, sh, sh', B, B'⟩ := sixGoalReturns_blind C.R.inj C.R.old hx.1 hx.2.1 na nb (C.D x hx)
  obtain ⟨c1, c2⟩ := C.R.old.strict hx.1 hx.2.1
  have hi := C.ofLoose lh; have hi' := C.ofLoose lh'
  have k1 : o * p x 0 < o * p h 0 := by
    obtain ⟨t, t0, t1, e0, -⟩ := B
    rw [e0]; nlinarith
  have k2 : o * p h' 0 < o * p x 0 := by
    obtain ⟨t, t0, t1, e0, -⟩ := B'
    rw [e0]; nlinarith
  exact ⟨h, h', hx, hi, hi', lh, lh', hx1, hx2, hh, fun j hj => C.third hx hi hi' hx1.symm hx2.symm hh j hj, k1, k2, B, B', sh, sh'⟩

theorem coreSwap (K : SixGoalInsideOneCore o p e f z x h h') : SixGoalInsideOneCore (-o) p f e z x h' h :=
  ⟨sixGoalInsideOne_inSwap K.xi, sixGoalInsideOne_inSwap K.hi', sixGoalInsideOne_inSwap K.hi, sixGoalComeBack_looseSwap C.R.old K.lh', sixGoalComeBack_looseSwap C.R.old K.lh, K.hx', K.hx, K.hh.symm, fun j hj => (K.all j ⟨hj.2.1, hj.1, hj.2.2⟩).imp id Or.symm,
    by linarith [K.c2], by linarith [K.c1], K.B', K.B, K.sh', K.sh⟩

/-- **A robot of the disc that sees neither end sees the robot outside.** -/
theorem coreSeesHalf (K : SixGoalInsideOneCore o p e f z x h h') (Bz : StageInside.Between p x h z) : False := by
  obtain ⟨t, t0, t1, e0, e1⟩ := K.B
  obtain ⟨u, u0, u1, f0, f1⟩ := Bz
  have hx := C.low K.xi; have hz := C.zlow
  have g0 : p z 0 = p x 0 + t / u * (p e 0 - p x 0) := by field_simp; linarith
  have g1 : p z 1 = p x 1 + t / u * (p e 1 - p x 1) := by field_simp; linarith
  have tu : 0 < t / u := div_pos t0 u0
  have tu' : t / u < 1 := by
    by_contra h'; push Not at h'
    nlinarith
  exact C.out (C.inner (C.D x K.xi) C.de K.xi.1 ⟨t / u, tu, tu', g0, g1⟩).2.2.1

theorem coreSees (K : SixGoalInsideOneCore o p e f z x h h') : SeesOpaque p x z := by
  by_contra ns
  obtain ⟨l, hl, lx, B⟩ := C.blockZ K.xi ns
  rcases K.all l hl with rfl | rfl | rfl
  · exact lx rfl
  · exact C.coreSeesHalf K B
  · exact C.swap.coreSeesHalf (C.coreSwap K) B

/-- Who is furthest towards an end sees it. -/
theorem extSees (hg : SixGoalInsideOneIn e f z g) (E : SixGoalInsideOneExt o p e f z g) : SeesOpaque p g e := by
  by_contra ns
  obtain ⟨l, hl, -, lg, -, B⟩ := C.blocker (C.D g hg) C.de hg.1 ns
  have := E l hl lg
  obtain ⟨t, t0, t1, e0, -⟩ := B
  have c2 := (C.R.old.strict hg.1 hg.2.1).2
  rw [e0] at this; nlinarith

/-- Among the robots of the disc nobody is between two whose columns have nobody between them. -/
theorem seesNext (hy : SixGoalInsideOneIn e f z y) (hg : SixGoalInsideOneIn e f z g) (yg : y ≠ g) (hc : o * p y 0 < o * p g 0) (no : ∀ w, SixGoalInsideOneIn e f z w → w ≠ g → w ≠ y → o * p w 0 ≤ o * p y 0) : SeesOpaque p y g := by
  by_contra ns
  obtain ⟨l, hl, -, ly, lg, B⟩ := C.blocker (C.D y hy) (C.D g hg) yg ns
  have := no l hl lg ly
  obtain ⟨t, t0, t1, e0, -⟩ := B
  rw [e0] at this; nlinarith

theorem irrSwap (h : SixGoalCircleIrr p e f j) : SixGoalCircleIrr p f e j := sixGoalEveryStart_irrSwap C.R.old.lev.symm h
theorem irrSwapQ (h : SixGoalCircleIrr q e f j) : SixGoalCircleIrr q f e j := sixGoalEveryStart_irrSwap C.R.new.lev.symm h

theorem irrQ (h1 : OnCirc (p e) (p f) (q j)) (h2 : ¬ FiveSingleBlindRat (p e) (p f) (q j)) : SixGoalCircleIrr q e f j := by
  unfold SixGoalCircleIrr; rw [C.R.ee, C.R.ef]; exact ⟨h1, h2⟩

theorem looseQ (hj : SixGoalInsideOneIn e f z j) (h : ¬ OnCirc (p e) (p f) (q j)) : SixGoalReturnsLoose q e f j :=
  ⟨⟨hj.1, hj.2.1⟩, by rw [C.R.ee, C.R.ef]; exact C.Dq j hj, by rw [C.R.ee, C.R.ef]; exact h⟩

/-- A quiet move from an irrational place of the circle ends at one. -/
theorem irrMove (I : SixGoalCircleIrr p e f j) (M : FiveQuietMove p e f j (q j)) : SixGoalCircleIrr q e f j := by
  rcases M.kind with ⟨h, -⟩ | ⟨-, -, h1, h2⟩
  · exact absurd I.1 h
  · obtain ⟨u, uj, su, ou, -⟩ := h2.resolve_left I.2
    have : OnCirc (p e) (p f) (q j) := h1.resolve_right fun h => by
      by_cases ue : u = e
      · exact ou (ue ▸ C.de)
      by_cases uf : u = f
      · exact ou (uf ▸ C.df)
      exact ou (h u uj su ue uf)
    exact C.irrQ this (M.rat this)

/-- **The moves of the robot furthest towards `e`**, with somebody strictly inside. -/
theorem extMove (hv : SixGoalReturnsLoose p e f v) (hg : SixGoalInsideOneIn e f z g) (E : SixGoalInsideOneExt o p e f z g) : q g = p g ∨ SixGoalCircleIrr q e f g ∨
    (SixGoalReturnsLoose p e f g ∧ SixGoalReturnsLoose q e f g ∧ q g 1 < p g 1 ∧ q g 0 ≠ p g 0 ∧ ((p z 0 = p g 0 ∧ p z 1 < p g 1) ∨ (p z 1 = p g 1 ∧ o * p g 0 < o * p z 0))) ∨
    (OnCirc (p e) (p f) (p g) ∧ SixGoalReturnsLoose q e f g) := by
  rcases C.R.quiet hv hg.1 hg.2.1 (Or.inl (C.extSees hg E)) with h | ⟨-, -, M⟩
  · exact Or.inl h
  by_cases hC : OnCirc (p e) (p f) (q g)
  · exact Or.inr (Or.inl (C.irrQ hC (M.rat hC)))
  have lq := C.looseQ hg hC
  rcases M.kind with ⟨h1, h2, h3⟩ | ⟨h1, -⟩
  · refine Or.inr (Or.inr (Or.inl ⟨⟨⟨hg.1, hg.2.1⟩, C.D g hg, h1⟩, lq, h2, M.ne, ?_⟩))
    have lg := C.low hg
    rcases (h3.resolve_left hC).1 with ⟨k, k1, -, k2, k3⟩ | ⟨k, l, -, -, k1, k2, k3, k4⟩
    · left
      by_cases kz : k = z
      · rw [← kz]; exact ⟨k2, k3⟩
      · have := E k (C.ofLow (k3.trans lg) kz) k1
        rw [k2] at this; exact absurd this (lt_irrefl _)
    · right
      have key : ∀ k, p k 1 = p g 1 → o * p g 0 < o * p k 0 → p z 1 = p g 1 ∧ o * p g 0 < o * p z 0 := fun k k1 k2 => by
        by_cases kz : k = z
        · rw [← kz]; exact ⟨k1, k2⟩
        · have := E k (C.ofLow (by rw [k1]; exact lg) kz) fun h => by rw [h] at k2; exact lt_irrefl _ k2
          linarith
      rcases C.R.old.ho with ho | ho
      · exact key l k2 (by rw [ho]; linarith)
      · exact key k k1 (by rw [ho]; linarith)
  · exact Or.inr (Or.inr (Or.inr ⟨h1, lq⟩))

end SixGoalInsideOneRd

/-! ## States without blind moves -/

/-- `g` is furthest towards `e`, strictly inside, and a robot on the line through `e` and `g` is furthest towards `f`. -/
def SixGoalInsideOneGuard (o : ℝ) (p : Config n) (e f z g : Fin n) : Prop :=
  SixGoalInsideOneIn e f z g ∧ SixGoalReturnsLoose p e f g ∧ SixGoalInsideOneExt o p e f z g ∧
    ∀ y, SixGoalInsideOneIn e f z y → y ≠ g → turn (p e) (p g) (p y) = 0 → ∀ w, SixGoalInsideOneIn e f z w → w ≠ g → w ≠ y → o * p y 0 < o * p w 0

/-- `g` has no reason to sink, now or later. -/
def SixGoalInsideOneNoWhy (o : ℝ) (p : Config n) (z g : Fin n) : Prop := p g 0 ≠ p z 0 ∧ (p g 1 < p z 1 ∨ o * p z 0 < o * p g 0)

/-- On the side of `e` no robot can hide the end any more. -/
def SixGoalInsideOneDead (o : ℝ) (p : Config n) (e f z : Fin n) : Prop :=
  (∃ g, SixGoalInsideOneIn e f z g ∧ SixGoalCircleIrr p e f g ∧ SixGoalInsideOneExt o p e f z g) ∨ ∃ g, SixGoalInsideOneGuard o p e f z g ∧ SixGoalInsideOneNoWhy o p z g

/-- Two robots are at irrational places of the circle. -/
def SixGoalInsideOneTwo (p : Config n) (e f z : Fin n) : Prop := ∃ i j, SixGoalInsideOneIn e f z i ∧ SixGoalInsideOneIn e f z j ∧ i ≠ j ∧ SixGoalCircleIrr p e f i ∧ SixGoalCircleIrr p e f j

/-- No blind move comes any more while nobody makes a long move with a full view. -/
def SixGoalInsideOneOver (o : ℝ) (p : Config n) (e f z : Fin n) : Prop := SixGoalInsideOneDead o p e f z ∨ SixGoalInsideOneDead (-o) p f e z ∨ SixGoalInsideOneTwo p e f z

def SixGoalInsideOneGuards (o : ℝ) (p : Config n) (e f z : Fin n) : Prop := (∃ g, SixGoalInsideOneGuard o p e f z g) ∨ ∃ g, SixGoalInsideOneGuard (-o) p f e z g

/-- How often `g` can still sink because of `z`. -/
def sixGoalInsideOneSinks (p : Config n) (e f z g : Fin n) : ℕ :=
  if OnCirc (p e) (p f) (p g) then 3 else (if p g 0 = p z 0 then 1 else 0) + if p z 1 ≤ p g 1 then 1 else 0

/-- The robots `g`, `g'` are furthest towards the two ends. -/
def SixGoalInsideOneOrder (o : ℝ) (p : Config n) (e f z g g' : Fin n) : Prop :=
  SixGoalInsideOneIn e f z g ∧ SixGoalInsideOneIn e f z g' ∧ g ≠ g' ∧ SixGoalInsideOneExt o p e f z g ∧ SixGoalInsideOneExt (-o) p f e z g'

/-- The number of sinks left for the robots furthest towards the ends. -/
def sixGoalInsideOneLeft (o : ℝ) (p : Config n) (e f z : Fin n) : ℕ :=
  ∑ g ∈ Finset.univ.filter fun g => SixGoalInsideOneIn e f z g ∧ (SixGoalInsideOneExt o p e f z g ∨ SixGoalInsideOneExt (-o) p f e z g), sixGoalInsideOneSinks p e f z g

/-- **The potential of the blind moves**, for the rounds without a full view: at most 20. -/
def sixGoalInsideOneBlind (o : ℝ) (p : Config n) (e f z : Fin n) : ℕ :=
  if SixGoalInsideOneOver o p e f z then 0 else if ∃ g g', SixGoalInsideOneOrder o p e f z g g' then 1 + ((if SixGoalInsideOneGuards o p e f z then 0 else 1) + 2 * sixGoalInsideOneLeft o p e f z) else 20

theorem sixGoalInsideOne_sinksLe (p : Config n) (e f z g : Fin n) : sixGoalInsideOneSinks p e f z g ≤ 3 := by unfold sixGoalInsideOneSinks; split_ifs <;> omega

theorem sixGoalInsideOne_leftEq (O : SixGoalInsideOneOrder o p e f z g h) : sixGoalInsideOneLeft o p e f z = sixGoalInsideOneSinks p e f z g + sixGoalInsideOneSinks p e f z h := by
  obtain ⟨hg, hh, gh, E, E'⟩ := O
  have : (Finset.univ.filter fun g => SixGoalInsideOneIn e f z g ∧ (SixGoalInsideOneExt o p e f z g ∨ SixGoalInsideOneExt (-o) p f e z g)) = {g, h} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, F | F⟩
      · left; by_contra jg
        exact lt_asymm (E j hj jg) (F g hg (Ne.symm jg))
      · right; by_contra jh
        exact lt_asymm (E' j (sixGoalInsideOne_inSwap hj) jh) (F h (sixGoalInsideOne_inSwap hh) (Ne.symm jh))
    · rintro (rfl | rfl)
      · exact ⟨hg, Or.inl E⟩
      · exact ⟨hh, Or.inr E'⟩
  unfold sixGoalInsideOneLeft
  rw [this, Finset.sum_pair gh]

theorem sixGoalInsideOne_blindLe (o : ℝ) (p : Config n) (e f z : Fin n) : sixGoalInsideOneBlind o p e f z ≤ 20 := by
  unfold sixGoalInsideOneBlind
  split_ifs with h1 h2 h3
  · omega
  all_goals first
    | (obtain ⟨g, g', O⟩ := h2
       rw [sixGoalInsideOne_leftEq O]
       have := sixGoalInsideOne_sinksLe p e f z g; have := sixGoalInsideOne_sinksLe p e f z g'
       omega)
    | omega

namespace SixGoalInsideOneRd

variable (C : SixGoalInsideOneRd χ col τ s o p q e f z)
include C

omit C in
theorem coreOrder (K : SixGoalInsideOneCore o p e f z x h h') : SixGoalInsideOneOrder o p e f z h h' := by
  have c1 := K.c1; have c2 := K.c2
  refine ⟨K.hi, K.hi', K.hh, fun j hj jh => ?_, fun j hj jh => ?_⟩
  · rcases K.all j hj with rfl | rfl | rfl
    · exact c1
    · exact absurd rfl jh
    · linarith
  · rcases K.all j (sixGoalInsideOne_inSwap hj) with rfl | rfl | rfl
    · linarith
    · linarith
    · exact absurd rfl jh

omit C in
theorem coreExt (K : SixGoalInsideOneCore o p e f z x h h') (hg : SixGoalInsideOneIn e f z g) (E : SixGoalInsideOneExt o p e f z g) : g = h := by
  by_contra gh
  exact lt_asymm (E h K.hi (Ne.symm gh)) ((coreOrder K).2.2.2.1 g hg gh)

omit C in
theorem coreTurn (K : SixGoalInsideOneCore o p e f z x h h') : turn (p e) (p h) (p x) = 0 := sixGoalInsideMoves_turnB K.B

omit C in
theorem coreGuard (K : SixGoalInsideOneCore o p e f z x h h') (G : SixGoalInsideOneGuard o p e f z g) : False := by
  obtain ⟨hg, -, E, hy⟩ := G
  obtain rfl := coreExt K hg E
  exact lt_asymm (hy x K.xi K.hx.symm (coreTurn K) h' K.hi' K.hh.symm K.hx') K.c2

omit C in
theorem coreDead (K : SixGoalInsideOneCore o p e f z x h h') (d : SixGoalInsideOneDead o p e f z) : False := by
  rcases d with ⟨g, hg, I, E⟩ | ⟨g, G, -⟩
  · obtain rfl := coreExt K hg E
    exact K.lh.2.2 I.1
  · exact coreGuard K G

theorem coreOver (K : SixGoalInsideOneCore o p e f z x h h') (d : SixGoalInsideOneOver o p e f z) : False := by
  rcases d with d | d | ⟨i, j, hi, hj, ij, I, J⟩
  · exact coreDead K d
  · exact coreDead (C.coreSwap K) d
  · rcases K.all i hi with rfl | rfl | rfl
    · rcases K.all j hj with rfl | rfl | rfl
      · exact ij rfl
      · exact K.lh.2.2 J.1
      · exact K.lh'.2.2 J.1
    · exact K.lh.2.2 I.1
    · exact K.lh'.2.2 I.1

theorem coreGuards (K : SixGoalInsideOneCore o p e f z x h h') (d : SixGoalInsideOneGuards o p e f z) : False := by
  rcases d with ⟨g, G⟩ | ⟨g, G⟩
  · exact coreGuard K G
  · exact coreGuard (C.coreSwap K) G

theorem nearZ : SixGoalInsideNear p z (q z) := Or.inl C.zz

theorem extNear (nr : ∀ j, SixGoalInsideOneIn e f z j → SixGoalInsideNear p j (q j)) (hg : SixGoalInsideOneIn e f z g) (E : SixGoalInsideOneExt o p e f z g) : SixGoalInsideOneExt o q e f z g := fun j hj jg =>
  sixGoalInside_order C.R.old.ho (nr j hj) (nr g hg) (E j hj jg)

theorem orderNear (nr : ∀ j, SixGoalInsideOneIn e f z j → SixGoalInsideNear p j (q j)) (O : SixGoalInsideOneOrder o p e f z g h) : SixGoalInsideOneOrder o q e f z g h :=
  ⟨O.1, O.2.1, O.2.2.1, C.extNear nr O.1 O.2.2.2.1, C.swap.extNear (fun j hj => nr j (sixGoalInsideOne_inSwap hj)) (sixGoalInsideOne_inSwap O.2.1) O.2.2.2.2⟩

/-- **How the sinks left go down.** -/
theorem sinksNext (hv : SixGoalReturnsLoose p e f v) (hg : SixGoalInsideOneIn e f z g) (E : SixGoalInsideOneExt o p e f z g) :
    SixGoalCircleIrr q e f g ∨ (q g = p g ∧ sixGoalInsideOneSinks q e f z g = sixGoalInsideOneSinks p e f z g) ∨ sixGoalInsideOneSinks q e f z g < sixGoalInsideOneSinks p e f z g := by
  rcases C.extMove hv hg E with h | h | ⟨lp, lq, dn, ne, w⟩ | ⟨cp, lq⟩
  · right; left
    refine ⟨h, ?_⟩
    unfold sixGoalInsideOneSinks; rw [C.R.ee, C.R.ef, h, C.zz]
  · exact Or.inl h
  · right; right
    unfold sixGoalInsideOneSinks
    rw [ite_eq_right lp.2.2, ite_eq_right lq.2.2, C.zz]
    rcases w with ⟨w1, w2⟩ | ⟨w1, w2⟩
    · rw [ite_eq_right (show ¬ q g 0 = p z 0 by rw [w1]; exact ne), ite_eq_left w1.symm, ite_eq_left w2.le]
      split_ifs <;> omega
    · have n1 : p g 0 ≠ p z 0 := fun h => by rw [h] at w2; exact lt_irrefl _ w2
      have n2 : q g 0 ≠ p z 0 := fun h => by
        rcases C.R.quietNear hv hg.1 hg.2.1 (Or.inl (C.extSees hg E)) with h' | h'
        · rw [h'] at h; exact n1 h
        · have := h' z n1.symm
          rw [h] at this
          have h3 : 0 < |p z 0 - p g 0| := abs_pos.2 (sub_ne_zero.2 n1.symm)
          linarith
      rw [ite_eq_right n2, ite_eq_right n1, ite_eq_right (show ¬ p z 1 ≤ q g 1 by rw [w1]; exact not_le.2 dn), ite_eq_left (le_of_eq w1)]
      omega
  · right; right
    unfold sixGoalInsideOneSinks
    rw [ite_eq_right lq.2.2, ite_eq_left cp]
    split_ifs <;> omega

/-- The guard stays while `g` rests. -/
theorem guardNext (hv : SixGoalReturnsLoose p e f v) (qt : ∀ j, SixGoalInsideOneIn e f z j → SeesOpaque p j e ∨ SeesOpaque p j f ∨ q j = p j) (nr : ∀ j, SixGoalInsideOneIn e f z j → SixGoalInsideNear p j (q j)) (G : SixGoalInsideOneGuard o p e f z g) (rg : q g = p g) :
    SixGoalInsideOneGuard o q e f z g := by
  obtain ⟨hg, lg, E, hy⟩ := G
  refine ⟨hg, C.looseQ hg (by rw [rg]; exact lg.2.2), C.extNear nr hg E, fun y yi yg ht w wi wg wy => ?_⟩
  rw [C.R.ee, rg] at ht
  refine sixGoalInside_order C.R.old.ho (nr y yi) (nr w wi) ?_
  by_cases my : q y = p y
  · rw [my] at ht; exact hy y yi yg ht w wi wg wy
  by_contra h
  push Not at h
  have sg : SeesOpaque p y g := C.seesNext yi hg yg (E y yi yg) fun v vi vg vy => by
    obtain rfl : v = w := by
      rcases C.third yi hg wi yg wy.symm wg.symm v vi with h' | h' | h'
      · exact absurd h' vy
      · exact absurd h' vg
      · exact h'
    exact h
  have so : SeesOpaque p y e ∨ SeesOpaque p y f := by
    rcases qt y yi with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h my
  obtain ⟨se, -, M⟩ := (C.R.quiet hv yi.1 yi.2.1 so).resolve_left my
  exact M.off e g yi.1.symm yg.symm hg.1.symm se sg ht

/-- A dead side stays dead without a blind move. -/
theorem deadNext (hv : SixGoalReturnsLoose p e f v) (qt : ∀ j, SixGoalInsideOneIn e f z j → SeesOpaque p j e ∨ SeesOpaque p j f ∨ q j = p j) (nr : ∀ j, SixGoalInsideOneIn e f z j → SixGoalInsideNear p j (q j)) (d : SixGoalInsideOneDead o p e f z) :
    SixGoalInsideOneDead o q e f z := by
  rcases d with ⟨g, hg, I, E⟩ | ⟨g, G, w1, w2⟩
  · refine Or.inl ⟨g, hg, ?_, C.extNear nr hg E⟩
    rcases C.R.quiet hv hg.1 hg.2.1 (Or.inl (C.extSees hg E)) with h | ⟨-, -, M⟩
    · exact C.irrQ (by rw [h]; exact I.1) (by rw [h]; exact I.2)
    · exact C.irrMove I M
  · obtain ⟨hg, lg, E, -⟩ := id G
    rcases C.extMove hv hg E with h | h | ⟨-, -, -, -, w⟩ | ⟨cp, -⟩
    · refine Or.inr ⟨g, C.guardNext hv qt nr G h, ?_⟩
      unfold SixGoalInsideOneNoWhy; rw [h, C.zz]; exact ⟨w1, w2⟩
    · exact Or.inl ⟨g, hg, h, C.extNear nr hg E⟩
    · exfalso
      rcases w with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact w1 h1.symm
      · rcases w2 with w2 | w2 <;> linarith
    · exact absurd cp lg.2.2

theorem overNext (hv : SixGoalReturnsLoose p e f v) (qt : ∀ j, SixGoalInsideOneIn e f z j → SeesOpaque p j e ∨ SeesOpaque p j f ∨ q j = p j) (nr : ∀ j, SixGoalInsideOneIn e f z j → SixGoalInsideNear p j (q j)) (d : SixGoalInsideOneOver o p e f z) :
    SixGoalInsideOneOver o q e f z := by
  rcases d with d | d | ⟨i, j, hi, hj, ij, I, J⟩
  · exact Or.inl (C.deadNext hv qt nr d)
  · refine Or.inr (Or.inl (C.swap.deadNext (sixGoalComeBack_looseSwap C.R.old hv) (fun j hj => ?_) (fun j hj => nr j (sixGoalInsideOne_inSwap hj)) d))
    rcases qt j (sixGoalInsideOne_inSwap hj) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · have key : ∀ i, SixGoalInsideOneIn e f z i → SixGoalCircleIrr p e f i → SixGoalCircleIrr q e f i := fun i hi I => by
      by_cases h : q i = p i
      · exact C.irrQ (by rw [h]; exact I.1) (by rw [h]; exact I.2)
      · have so : SeesOpaque p i e ∨ SeesOpaque p i f := by
          rcases qt i hi with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
          · exact absurd h' h
        exact C.irrMove I ((C.R.quiet hv hi.1 hi.2.1 so).resolve_left h).2.2
    exact Or.inr (Or.inr ⟨i, j, hi, hj, ij, key i hi I, key j hj J⟩)

/-- What the potential is after a round in which all steps are short, if the order of the columns is strict. -/
theorem shortNext (hv : SixGoalReturnsLoose p e f v) (nr : ∀ j, SixGoalInsideOneIn e f z j → SixGoalInsideNear p j (q j)) (O : SixGoalInsideOneOrder o p e f z g h) :
    sixGoalInsideOneBlind o q e f z = 0 ∨ (q g = p g ∧ q h = p h ∧ sixGoalInsideOneBlind o q e f z = 1 + ((if SixGoalInsideOneGuards o q e f z then 0 else 1) + 2 * sixGoalInsideOneLeft o p e f z)) ∨
      sixGoalInsideOneBlind o q e f z + 1 ≤ 1 + 2 * sixGoalInsideOneLeft o p e f z := by
  have O' := C.orderNear nr O
  by_cases d : SixGoalInsideOneOver o q e f z
  · left; unfold sixGoalInsideOneBlind; rw [ite_eq_left d]
  right
  have e1 : sixGoalInsideOneBlind o q e f z = 1 + ((if SixGoalInsideOneGuards o q e f z then 0 else 1) + 2 * sixGoalInsideOneLeft o q e f z) := by
    unfold sixGoalInsideOneBlind; rw [ite_eq_right d, ite_eq_left ⟨g, h, O'⟩]
  have ig : ¬ SixGoalCircleIrr q e f g := fun I => d (Or.inl (Or.inl ⟨g, O'.1, I, O'.2.2.2.1⟩))
  have ih : ¬ SixGoalCircleIrr q e f h := fun I => d (Or.inr (Or.inl (Or.inl ⟨h, sixGoalInsideOne_inSwap O'.2.1, C.irrSwapQ I, O'.2.2.2.2⟩)))
  have sw : ∀ (p : Config n), p f 1 = p e 1 → sixGoalInsideOneSinks p f e z h = sixGoalInsideOneSinks p e f z h := fun p l => by
    unfold sixGoalInsideOneSinks
    by_cases hC : OnCirc (p e) (p f) (p h)
    · rw [ite_eq_left hC, ite_eq_left ((fiveEndlessRun_circ_swap l.symm).1 hC)]
    · rw [ite_eq_right hC, ite_eq_right fun h => hC ((fiveEndlessRun_circ_swap l.symm).2 h)]
  have a1 := (C.sinksNext hv O.1 O.2.2.2.1).resolve_left ig
  have a2 := (C.swap.sinksNext (sixGoalComeBack_looseSwap C.R.old hv) (sixGoalInsideOne_inSwap O.2.1) O.2.2.2.2).resolve_left fun I => ih (sixGoalEveryStart_irrSwap C.R.new.lev I)
  rw [sw p C.R.old.lev, sw q C.R.new.lev] at a2
  rw [e1, sixGoalInsideOne_leftEq O, sixGoalInsideOne_leftEq O']
  rcases a1 with ⟨r1, a1⟩ | a1
  · rcases a2 with ⟨r2, a2⟩ | a2
    · left; exact ⟨r1, r2, by rw [a1, a2]⟩
    · right; split_ifs <;> omega
  · right
    have a3 : sixGoalInsideOneSinks q e f z h ≤ sixGoalInsideOneSinks p e f z h := by rcases a2 with ⟨-, h⟩ | h <;> omega
    split_ifs <;> omega

/-- **A round without a blind move and without a full view does not raise the potential.** -/
theorem blindRest (hv : SixGoalReturnsLoose p e f v) (qt : ∀ j, SixGoalInsideOneIn e f z j → SeesOpaque p j e ∨ SeesOpaque p j f ∨ q j = p j) : sixGoalInsideOneBlind o q e f z ≤ sixGoalInsideOneBlind o p e f z := by
  have nr : ∀ j, SixGoalInsideOneIn e f z j → SixGoalInsideNear p j (q j) := fun j hj => by
    rcases qt j hj with h | h | h
    · exact C.R.quietNear hv hj.1 hj.2.1 (Or.inl h)
    · exact C.R.quietNear hv hj.1 hj.2.1 (Or.inr h)
    · exact Or.inl h
  by_cases d : SixGoalInsideOneOver o p e f z
  · have e1 : sixGoalInsideOneBlind o q e f z = 0 := by unfold sixGoalInsideOneBlind; rw [ite_eq_left (C.overNext hv qt nr d)]
    omega
  by_cases O : ∃ g g', SixGoalInsideOneOrder o p e f z g g'
  · obtain ⟨g, h, O⟩ := O
    have e1 : sixGoalInsideOneBlind o p e f z = 1 + ((if SixGoalInsideOneGuards o p e f z then 0 else 1) + 2 * sixGoalInsideOneLeft o p e f z) := by
      unfold sixGoalInsideOneBlind; rw [ite_eq_right d, ite_eq_left ⟨g, h, O⟩]
    rcases C.shortNext hv nr O with h1 | ⟨r1, r2, h1⟩ | h1
    · omega
    · have key : SixGoalInsideOneGuards o p e f z → SixGoalInsideOneGuards o q e f z := by
        rintro (⟨k, G⟩ | ⟨k, G⟩)
        · obtain rfl : k = g := by
            by_contra kg
            exact lt_asymm (G.2.2.1 g O.1 (Ne.symm kg)) (O.2.2.2.1 k G.1 kg)
          exact Or.inl ⟨k, C.guardNext hv qt nr G r1⟩
        · obtain rfl : k = h := by
            by_contra kg
            exact lt_asymm (G.2.2.1 h (sixGoalInsideOne_inSwap O.2.1) (Ne.symm kg)) (O.2.2.2.2 k G.1 kg)
          refine Or.inr ⟨k, C.swap.guardNext (sixGoalComeBack_looseSwap C.R.old hv) (fun j hj => ?_) (fun j hj => nr j (sixGoalInsideOne_inSwap hj)) G r2⟩
          rcases qt j (sixGoalInsideOne_inSwap hj) with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      rw [h1, e1]
      by_cases G : SixGoalInsideOneGuards o p e f z
      · rw [ite_eq_left G, ite_eq_left (key G)]
      · rw [ite_eq_right G]; split_ifs <;> omega
    · rw [e1]; omega
  · have e1 : sixGoalInsideOneBlind o p e f z = 20 := by unfold sixGoalInsideOneBlind; rw [ite_eq_right d, ite_eq_right O]
    rw [e1]; exact sixGoalInsideOne_blindLe _ _ _ _ _

end SixGoalInsideOneRd

/-! ## A round with a blind move -/

theorem sixGoalInsideOne_lineTwo (h : A ≠ B) (h1 : turn A B X = 0) (h2 : turn A B Y = 0) : turn B X Y = 0 :=
  sixGoalInsideMoves_line3 h (by unfold turn; ring) h1 h2

namespace SixGoalInsideOneRd

variable (C : SixGoalInsideOneRd χ col τ s o p q e f z)
include C

theorem coreNear (K : SixGoalInsideOneCore o p e f z x h h') : SixGoalInsideNear p h (q h) ∧ SixGoalInsideNear p h' (q h') :=
  ⟨C.R.quietNear K.lh K.hi.1 K.hi.2.1 (Or.inl (C.extSees K.hi (coreOrder K).2.2.2.1)),
    C.R.quietNear K.lh K.hi'.1 K.hi'.2.1 (Or.inr (C.swap.extSees (sixGoalInsideOne_inSwap K.hi') (coreOrder K).2.2.2.2))⟩

theorem coreRestGuard (K : SixGoalInsideOneCore o p e f z x h h') (nr : ∀ j, SixGoalInsideOneIn e f z j → SixGoalInsideNear p j (q j)) (rh : q h = p h) (ht : turn (p e) (p h) (q x) ≠ 0) : SixGoalInsideOneGuard o q e f z h := by
  have O := C.orderNear nr (coreOrder K)
  refine ⟨K.hi, C.looseQ K.hi (by rw [rh]; exact K.lh.2.2), O.2.2.2.1, fun y yi yh hy w wi wh wy => ?_⟩
  rw [C.R.ee, rh] at hy
  rcases K.all y yi with rfl | rfl | rfl
  · exact absurd hy ht
  · exact absurd rfl yh
  · have := O.2.2.2.2 w (sixGoalInsideOne_inSwap wi) wy
    linarith

/-- **A short blind move lowers the potential.** -/
theorem blindShort (K : SixGoalInsideOneCore o p e f z x h h') (nx : SixGoalInsideNear p x (q x)) (hm : q x ≠ p x) : sixGoalInsideOneBlind o q e f z < sixGoalInsideOneBlind o p e f z := by
  obtain ⟨n1, n2⟩ := C.coreNear K
  have nr : ∀ j, SixGoalInsideOneIn e f z j → SixGoalInsideNear p j (q j) := fun j hj => by
    rcases K.all j hj with rfl | rfl | rfl
    · exact nx
    · exact n1
    · exact n2
  have O := coreOrder K
  have e1 : sixGoalInsideOneBlind o p e f z = 1 + (1 + 2 * sixGoalInsideOneLeft o p e f z) := by
    unfold sixGoalInsideOneBlind; rw [ite_eq_right (C.coreOver K), ite_eq_left ⟨h, h', O⟩, ite_eq_right (C.coreGuards K)]
  rcases C.shortNext K.lh nr O with h1 | ⟨r1, r2, h1⟩ | h1
  · omega
  · have G : SixGoalInsideOneGuards o q e f z := by
      by_cases ht : turn (p e) (p h) (q x) = 0
      · by_cases ht' : turn (p f) (p h') (q x) = 0
        · exfalso
          have a1 := sixGoalInsideMoves_line3 (C.R.inj.ne K.hi.1.symm) (by unfold turn; ring : turn (p e) (p h) (p e) = 0) ht (coreTurn K)
          have a2 := sixGoalInsideMoves_line3 (C.R.inj.ne K.hi'.2.1.symm) (by unfold turn; ring : turn (p f) (p h') (p f) = 0) ht' (coreTurn (C.coreSwap K))
          have a3 := sixGoalInsideMoves_line3 hm (X := p e) (Y := p f) (Z := p x) (by unfold turn at a1 ⊢; linarith) (by unfold turn at a2 ⊢; linarith) (by unfold turn; ring)
          unfold turn at a3
          have lv := C.R.old.lev; have lx := C.low K.xi
          have lt := C.R.old.lt
          rw [lv] at a3
          have a4 : (p f 0 - p e 0) * (p x 1 - p e 1) = 0 := by linarith
          rcases mul_eq_zero.1 a4 with h | h
          · have : p f 0 = p e 0 := by linarith
            rw [this] at lt; exact lt_irrefl _ lt
          · linarith
        · exact Or.inr ⟨h', C.swap.coreRestGuard (C.coreSwap K) (fun j hj => nr j (sixGoalInsideOne_inSwap hj)) r2 ht'⟩
      · exact Or.inl ⟨h, C.coreRestGuard K nr r1 ht⟩
    rw [h1, e1, ite_eq_left G]; omega
  · omega

/-- **After a long blind move no blind move comes any more**; here `z` is the end of the view on the side of `e`, so the other end is `h'`, level with `z`. -/
theorem longHalf (K : SixGoalInsideOneCore o p e f z x h h') (lev : p z 1 = p h' 1) (cx : OnCirc (p z) (p h') (p x)) (ch : OnCirc (p z) (p h') (p h)) (cX : OnCirc (p z) (p h') (q x)) (dn : q x 1 < p z 1) (lh : p h 1 < p z 1)
    (cz : o * p x 0 < o * p z 0) (hm : q x ≠ p x) : SixGoalInsideOneOver o q e f z := by
  have ho := C.R.old.ho
  have O := coreOrder K
  obtain ⟨n1, n2⟩ := C.coreNear K
  have k1 := K.c1; have k2 := K.c2
  have ho' : -o = 1 ∨ -o = -1 := by rcases ho with h | h <;> rw [h] <;> norm_num
  have ch' : OnCirc (p z) (p h') (p h') := (circ_ends lev).2
  obtain ⟨x1, x2⟩ := sixGoalInsideMoves_cols ho lev cX dn (k2.trans cz)
  obtain ⟨h1, h2⟩ := sixGoalInsideMoves_cols ho lev ch lh (k2.trans cz)
  have te := coreTurn K
  have tf := coreTurn (C.coreSwap K)
  have inj := C.R.inj
  -- `h` and `h'` see each other
  have noT : turn (p h) (p x) (p h') ≠ 0 := fun ht => sixGoalInsideOne_circ3 lev ch cx ch' ht (inj.ne K.hx) (inj.ne K.hh) (inj.ne K.hx'.symm)
  have shh : SeesOpaque p h h' := by
    by_contra ns
    obtain ⟨l, hl, -, l1, l2, B⟩ := C.blocker (C.D h K.hi) (C.D h' K.hi') K.hh ns
    rcases K.all l hl with rfl | rfl | rfl
    · have := sixGoalInsideMoves_turnB B
      exact noT (by unfold turn at this ⊢; linarith)
    · exact l1 rfl
    · exact l2 rfl
  have shh' := StageInside.sees_symm shh
  have she := C.extSees K.hi O.2.2.2.1
  have shf := C.swap.extSees (sixGoalInsideOne_inSwap K.hi') O.2.2.2.2
  have qh := C.R.quiet K.lh K.hi.1 K.hi.2.1 (Or.inl she)
  have qh' := C.R.quiet K.lh K.hi'.1 K.hi'.2.1 (Or.inr shf)
  have cols : o * q h' 0 < o * q h 0 := sixGoalInside_order ho n2 n1 (k2.trans k1)
  by_cases rh' : q h' = p h'
  · -- `h'` rests: the side of `f` is dead
    refine Or.inr (Or.inl (Or.inr ⟨h', ⟨sixGoalInsideOne_inSwap K.hi', C.swap.looseQ (sixGoalInsideOne_inSwap K.hi') (by rw [rh']; exact (C.coreSwap K).lh.2.2), fun j hj jh => ?_, fun y yi yh hy => ?_⟩, ?_, Or.inr ?_⟩))
    · rcases K.all j (sixGoalInsideOne_inSwap hj) with rfl | rfl | rfl
      · rw [rh']; linarith
      · linarith
      · exact absurd rfl jh
    · exfalso
      rw [C.R.ef, rh'] at hy
      rcases K.all y (sixGoalInsideOne_inSwap yi) with rfl | rfl | rfl
      · exact sixGoalInsideOne_circ3 lev ch' cx cX (sixGoalInsideOne_lineTwo (inj.ne K.hi'.2.1.symm) tf hy) (inj.ne K.hx') (fun h => C.injq.ne K.hx' (rh'.trans h)) hm.symm
      · rcases qh with h | ⟨-, -, M⟩
        · rw [h] at hy
          exact sixGoalInsideOne_circ3 lev ch' cx ch (sixGoalInsideOne_lineTwo (inj.ne K.hi'.2.1.symm) tf hy) (inj.ne K.hx') (inj.ne K.hh.symm) (inj.ne K.hx.symm)
        · exact M.off f h' K.hi.2.1.symm K.hh.symm K.hi'.2.1.symm (((C.R.quiet K.lh K.hi.1 K.hi.2.1 (Or.inl she)).resolve_left fun h => M.ne (by rw [h])).2.1) shh hy
      · exact absurd rfl yh
    · rw [rh', C.zz]; exact fun h => by rw [h] at k2; linarith
    · rw [rh', C.zz]; linarith
  -- `h'` goes to an irrational place
  have ih' : SixGoalCircleIrr q f e h' := by
    rcases C.swap.extMove (sixGoalComeBack_looseSwap C.R.old K.lh) (sixGoalInsideOne_inSwap K.hi') O.2.2.2.2 with h | h | ⟨-, -, -, -, ⟨w, -⟩ | ⟨-, w⟩⟩ | ⟨w, -⟩
    · exact absurd h rh'
    · exact h
    · rw [w] at cz; linarith
    · linarith
    · exact absurd w (C.coreSwap K).lh.2.2
  by_cases rh : q h = p h
  · by_cases hX : o * q x 0 < o * p h 0
    · -- the side of `e` is dead
      refine Or.inl (Or.inr ⟨h, ⟨K.hi, C.looseQ K.hi (by rw [rh]; exact K.lh.2.2), fun j hj jh => ?_, fun y yi yh hy => ?_⟩, ?_, Or.inl ?_⟩)
      · rcases K.all j hj with rfl | rfl | rfl
        · rw [rh]; exact hX
        · exact absurd rfl jh
        · exact cols
      · exfalso
        rw [C.R.ee, rh] at hy
        rcases K.all y yi with rfl | rfl | rfl
        · exact sixGoalInsideOne_circ3 lev ch cx cX (sixGoalInsideOne_lineTwo (inj.ne K.hi.1.symm) te hy) (inj.ne K.hx) (fun h => C.injq.ne K.hx (rh.trans h)) hm.symm
        · exact yh rfl
        · obtain ⟨se, -, M⟩ := qh'.resolve_left rh'
          exact M.off e h K.hi'.1.symm K.hh K.hi.1.symm se shh' hy
      · rw [rh, C.zz]; exact fun h => by rw [h] at h2; exact lt_irrefl _ h2
      · rw [rh, C.zz]; exact lh
    · -- `h'` is furthest towards `f` and at an irrational place
      push Not at hX
      refine Or.inr (Or.inl (Or.inl ⟨h', sixGoalInsideOne_inSwap K.hi', ih', fun j hj jh => ?_⟩))
      rw [rh] at cols
      rcases K.all j (sixGoalInsideOne_inSwap hj) with rfl | rfl | rfl
      · linarith
      · rw [rh]; linarith
      · exact absurd rfl jh
  · -- both go to irrational places
    refine Or.inr (Or.inr ⟨h, h', K.hi, K.hi', K.hh, ?_, sixGoalEveryStart_irrSwap C.R.new.lev ih'⟩)
    rcases C.extMove K.lh K.hi O.2.2.2.1 with h | h | ⟨-, -, -, -, ⟨w, -⟩ | ⟨w, -⟩⟩ | ⟨w, -⟩
    · exact absurd h rh
    · exact h
    · rw [w] at h2; exact absurd h2 (lt_irrefl _)
    · rw [w] at lh; exact absurd lh (lt_irrefl _)
    · exact absurd w K.lh.2.2

/-- **A blind move lowers the potential.** -/
theorem blindDrop (hx : SixGoalInsideOneIn e f z x) (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f) (hm : q x ≠ p x) : sixGoalInsideOneBlind o q e f z < sixGoalInsideOneBlind o p e f z := by
  obtain ⟨h, h', K⟩ := C.core hx na nb
  have hm' := hm
  rw [C.R.at' x] at hm'
  obtain ⟨k, r, h1, h1', B⟩ := sixGoalInsideMoves_blind (m := m) (col := col) (τ := τ) C.R.ch C.R.inj C.R.old C.four.le C.R.sg (C.D x hx) hx.1 hx.2.1 na nb hm'
    (by rw [← C.R.at' x, ← C.R.ee]; exact C.R.new.low x hx.1 hx.2.1)
  rw [← C.R.at' x] at B
  rcases B.kind with ⟨nx, -⟩ | ⟨cx, cX, all⟩
  · exact C.blindShort K nx hm
  have T := B.T
  have sz := C.coreSees K
  have zx : z ≠ x := hx.2.2.symm
  have czz := all z zx sz
  have ho := C.R.old.ho
  have t1 := T.ck; have t2 := T.cr; have k1 := K.c1; have k2 := K.c2
  have hp0 : 0 < sixGoalInsideOneBlind o p e f z := by
    unfold sixGoalInsideOneBlind; rw [ite_eq_right (C.coreOver K), ite_eq_left ⟨h, h', coreOrder K⟩]; omega
  have kh : k ≠ z → k = h := fun kz => by
    rcases K.all k ⟨B.ki.1, B.ki.2, kz⟩ with rfl | rfl | rfl
    · exact absurd rfl T.nk
    · rfl
    · linarith
  have rh : r ≠ z → r = h' := fun kz => by
    rcases K.all r ⟨B.ri.1, B.ri.2, kz⟩ with rfl | rfl | rfl
    · exact absurd rfl T.nr
    · linarith
    · rfl
  suffices ov : SixGoalInsideOneOver o q e f z by
    have : sixGoalInsideOneBlind o q e f z = 0 := by unfold sixGoalInsideOneBlind; rw [ite_eq_left ov]
    omega
  by_cases kz : k = z
  · have rz : r ≠ z := fun h => by rw [kz] at t1; rw [h] at t2; linarith
    obtain rfl := rh rz
    subst kz
    exact C.longHalf K T.lev cx (all h K.hx K.sh) cX B.dn (B.low h K.hx K.sh K.hi.2.2 K.hh) t1 hm
  obtain rfl := kh kz
  by_cases rz : r = z
  · subst rz
    have cs := fun y => fiveEndlessRun_circ_swap (Y := y) T.lev
    have := C.swap.longHalf (C.coreSwap K) T.lev.symm ((cs _).1 cx) ((cs _).1 (all h' K.hx' K.sh')) ((cs _).1 cX) (by rw [← T.lev]; exact B.dn) (by rw [← T.lev]; exact B.low h' K.hx' K.sh' K.hh.symm K.hi'.2.2) (by linarith) hm
    rcases this with d | d | ⟨i, j, hi, hj, ij, I, J⟩
    · exact Or.inr (Or.inl d)
    · rw [neg_neg] at d; exact Or.inl d
    · exact Or.inr (Or.inr ⟨i, j, sixGoalInsideOne_inSwap hi, sixGoalInsideOne_inSwap hj, ij, sixGoalEveryStart_irrSwap C.R.new.lev I, sixGoalEveryStart_irrSwap C.R.new.lev J⟩)
  -- both ends of the view in the disc: then `z` would be in the disc
  exfalso
  obtain rfl := rh rz
  obtain ⟨t, t0, t1', e0, e1⟩ := K.B
  obtain ⟨u, -, -, f0, f1⟩ := K.B'
  exact C.out ((sixGoalInside_homothety C.R.old.lev.symm (C.low hx) t0 t1' e0 e1 f0 f1 T.lev B.disc).2 cx _ czz)

end SixGoalInsideOneRd

/-! ## Rounds with a full view -/

/-- All robots of the disc are on the circle. -/
def SixGoalInsideOneOn (p : Config n) (e f z : Fin n) : Prop := ∀ j, SixGoalInsideOneIn e f z j → OnCirc (p e) (p f) (p j)

/-- `i` can make a dive in a full view, now or later: it is far, at a rational place of the circle. -/
def SixGoalInsideOneDiver (p : Config n) (e f z i : Fin n) : Prop := FiveSingleBlindRat (p e) (p f) (p i) ∧ SixGoalInsideOneFar p e f z i

/-- **No blind move comes any more**, with or without full views. -/
def SixGoalInsideOneLast (p : Config n) (e f z : Fin n) : Prop :=
  (SixGoalInsideOneOn p e f z ∧ ∀ i, SixGoalInsideOneIn e f z i → ¬ SixGoalInsideOneDiver p e f z i) ∨
  (SixGoalInsideOneOn p e f z ∧ ∃ y, ∀ i, SixGoalInsideOneIn e f z i → i ≠ y → ¬ SixGoalInsideOneDiver p e f z i ∧
    ∀ h, SixGoalInsideOneIn e f z h → h ≠ y → StageInside.Between p i h z → ¬ FiveSingleBlindRat (p e) (p f) (p h)) ∨
  (SixGoalInsideOneOn p e f z ∧ ∀ i h, SixGoalInsideOneIn e f z i → SixGoalInsideOneIn e f z h → ¬ StageInside.Between p i h z) ∨
  ∃ y, SixGoalInsideOneIn e f z y ∧ SixGoalReturnsLoose p e f y ∧ ∀ i, SixGoalInsideOneIn e f z i → i ≠ y → OnCirc (p e) (p f) (p i) ∧ ¬ SixGoalInsideOneDiver p e f z i

/-- All robots of the disc but one are strictly inside or at irrational places: so it is after a blind move. -/
def SixGoalInsideOneAfter (p : Config n) (e f z : Fin n) : Prop := ∃ x, ∀ j, SixGoalInsideOneIn e f z j → j ≠ x → SixGoalReturnsLoose p e f j ∨ SixGoalCircleIrr p e f j

theorem sixGoalInsideOne_between (hq : q i = p i) (hl : q l = p l) (hz : q z = p z) (B : StageInside.Between q i l z) : StageInside.Between p i l z := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  rw [hq, hl, hz] at e0 e1
  exact ⟨t, t0, t1, e0, e1⟩

namespace SixGoalInsideOneRd

variable (C : SixGoalInsideOneRd χ col τ s o p q e f z)
include C

theorem diverRest (h : q i = p i) : SixGoalInsideOneDiver q e f z i ↔ SixGoalInsideOneDiver p e f z i := by
  unfold SixGoalInsideOneDiver SixGoalInsideOneFar; rw [C.R.ee, C.R.ef, h, C.zz]

omit C in
theorem irrNoDiver (h : SixGoalCircleIrr q e f i) : ¬ SixGoalInsideOneDiver q e f z i := fun h' => h.2 h'.1

/-- On the circle two robots see each other and the ends. -/
theorem onSees (O : SixGoalInsideOneOn p e f z) (hj : SixGoalInsideOneIn e f z j) (dj : InDisc (p e) (p f) (p l)) (jl : j ≠ l) : SeesOpaque p j l := by
  by_contra ns
  obtain ⟨w, hw, lw, -⟩ := C.blocker (C.D j hj) dj jl ns
  exact lw.2.2 (O w hw)

/-- **The moves in a round that starts with all robots of the disc on the circle.** -/
theorem onMove (O : SixGoalInsideOneOn p e f z) (hj : SixGoalInsideOneIn e f z j) : q j = p j ∨
    (SeesOpaque p j z ∧ SixGoalCircleIrr q e f j ∧ (∀ v, SixGoalInsideOneIn e f z v → v ≠ j → turn (p z) (p v) (q j) ≠ 0) ∧ (FiveSingleBlindRat (p e) (p f) (p j) ∨ turn (p e) (p z) (p j) = 0 ∨ turn (p f) (p z) (p j) = 0)) ∨
    (¬ SeesOpaque p j z ∧ (OnCirc (p e) (p f) (q j) ∨ FiveSingleBlindRat (p e) (p f) (p j))) := by
  by_cases hm : q j = p j
  · exact Or.inl hm
  right
  have se := C.onSees O hj C.de hj.1
  have sf := C.onSees O hj C.df hj.2.1
  have hm' := hm
  rw [C.R.at' j] at hm'
  by_cases sz : SeesOpaque p j z
  · left
    obtain ⟨-, -, M⟩ := fiveQuiet_move (m := m) (col := col) (τ := τ) C.R.ch C.R.inj C.R.old C.R.sg hj.1 hj.2.1 (Or.inl se) (fun _ => ⟨z, hj.2.2.symm, C.zi.1, C.zi.2, sz, C.zout⟩) hm'
    rw [← C.R.at' j] at M
    rcases M.kind with ⟨h, -⟩ | ⟨-, -, h1, h2⟩
    · exact absurd (O j hj) h
    have cq := h1.resolve_right fun h => C.out (h z hj.2.2.symm sz C.zi.1 C.zi.2)
    refine ⟨sz, C.irrQ cq (M.rat cq), fun v hv vj => M.off z v hj.2.2.symm vj hv.2.2.symm sz (C.onSees O hj (C.D v hv) vj.symm), h2.imp id ?_⟩
    rintro ⟨u, uj, -, ou, h⟩
    obtain rfl : u = z := by
      by_contra uz
      by_cases ue : u = e
      · exact ou (ue ▸ C.de)
      by_cases uf : u = f
      · exact ou (uf ▸ C.df)
      exact ou (C.D u ⟨ue, uf, uz⟩)
    exact h
  · right
    refine ⟨sz, ?_⟩
    have := sixGoalComeBack_diveRat (m := m) (col := col) (χ := χ) (τ := τ) C.R.inj C.R.old C.R.sg hj.1 hj.2.1 se sf (O j hj) (fun w we wf wj sw => O w ⟨we, wf, fun h => sz (h ▸ sw)⟩) 
    rw [← C.R.at' j] at this
    rcases this with h | h | h
    · exact absurd h hm
    · exact Or.inl h
    · exact Or.inr h.1

omit C in
theorem betweenTurn (B : StageInside.Between p i h z) : turn (p z) (p h) (p i) = 0 := sixGoalInsideMoves_turnB B

/-- On the circle at most one robot does not see `z`. -/
theorem onUnique (O : SixGoalInsideOneOn p e f z) (hi : SixGoalInsideOneIn e f z i) (hh : SixGoalInsideOneIn e f z h) (B : StageInside.Between p i h z) (hj : SixGoalInsideOneIn e f z j) (hk : SixGoalInsideOneIn e f z k) (B' : StageInside.Between p j k z) : j = i := by
  by_contra ji
  have f1 := sixGoalInsideOne_far C.R.inj hi.2.2 (O i hi) (C.D h hh) B
  have f2 := sixGoalInsideOne_far C.R.inj hj.2.2 (O j hj) (C.D k hk) B'
  have n1 := sixGoalInsideOne_near (O h hh) (C.D i hi) B
  have n2 := sixGoalInsideOne_near (O k hk) (C.D j hj) B'
  have hi' : h ≠ i := fun h => n1 (h ▸ f1)
  have hj' : h ≠ j := fun h => n1 (h ▸ f2)
  have ki : k ≠ i := fun h => n2 (h ▸ f1)
  have kj : k ≠ j := fun h => n2 (h ▸ f2)
  have hk' : k = h := by
    by_contra kh
    exact C.noFour hi hj hh hk (Ne.symm ji) hi'.symm ki.symm hj'.symm kj.symm (Ne.symm kh)
  rw [hk'] at B'
  exact sixGoalInsideOne_circ3 C.R.old.lev.symm (O h hh) (O i hi) (O j hj) (sixGoalInsideOne_lineTwo (C.R.inj.ne hh.2.2.symm) (betweenTurn B) (betweenTurn B')) (C.R.inj.ne hi') (C.R.inj.ne hj') (C.R.inj.ne (Ne.symm ji))

/-- Who sees `z` and both it and `h` do not move together, does not stand behind `h` after the round. -/
theorem onNoNew (O : SixGoalInsideOneOn p e f z) (hi : SixGoalInsideOneIn e f z i) (hh : SixGoalInsideOneIn e f z h) (si : SeesOpaque p i z) (sh : SeesOpaque p h z) (B : StageInside.Between q i h z) : q h ≠ p h ∧ q i ≠ p i := by
  obtain ⟨n1, -⟩ := sixGoalInsideOne_between_ne C.injq hi.2.2 B
  have tq := sixGoalInsideMoves_turnB B
  rw [C.zz] at tq
  by_cases rh : q h = p h <;> by_cases ri : q i = p i
  · exact absurd si (sixGoalInsideMoves_hides (sixGoalInsideOne_between ri rh C.zz B) n1 hh.2.2)
  · exfalso
    rw [rh] at tq
    rcases C.onMove O hi with h | ⟨-, -, h, -⟩ | ⟨h, -⟩
    · exact ri h
    · exact h _ hh n1 tq
    · exact h si
  · exfalso
    rw [ri] at tq
    rcases C.onMove O hh with h | ⟨-, -, h, -⟩ | ⟨h, -⟩
    · exact rh h
    · exact h _ hi n1.symm (by unfold turn at tq ⊢; linarith)
    · exact h sh
  · exact ⟨rh, ri⟩

theorem onRest (O : SixGoalInsideOneOn p e f z) (hj : SixGoalInsideOneIn e f z j) (sj : SeesOpaque p j z) : q j = p j ∨ SixGoalCircleIrr q e f j := by
  rcases C.onMove O hj with h | ⟨-, h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd sj h

theorem onQ (hj : SixGoalInsideOneIn e f z j) (O : SixGoalInsideOneOn p e f z) (h : q j = p j ∨ SixGoalCircleIrr q e f j) : OnCirc (q e) (q f) (q j) := by
  rcases h with h | h
  · rw [C.R.ee, C.R.ef, h]; exact O j hj
  · exact h.1

/-- **The last state lasts through a round that starts with all robots of the disc on the circle.** -/
theorem lastOn (O : SixGoalInsideOneOn p e f z) (L : SixGoalInsideOneLast p e f z) : SixGoalInsideOneLast q e f z := by
  by_cases hid : ∃ i h, SixGoalInsideOneIn e f z i ∧ SixGoalInsideOneIn e f z h ∧ StageInside.Between p i h z
  swap
  · -- everybody sees `z`
    push Not at hid
    have see : ∀ j, SixGoalInsideOneIn e f z j → SeesOpaque p j z := fun j hj => by
      by_contra ns
      obtain ⟨l, hl, -, B⟩ := C.blockZ hj ns
      exact hid j l hj hl B
    have Oq : SixGoalInsideOneOn q e f z := fun j hj => C.onQ hj O (C.onRest O hj (see j hj))
    by_cases hid' : ∃ i h, SixGoalInsideOneIn e f z i ∧ SixGoalInsideOneIn e f z h ∧ StageInside.Between q i h z
    swap
    · push Not at hid'; exact Or.inr (Or.inr (Or.inl ⟨Oq, hid'⟩))
    obtain ⟨i, h, hi, hh, B⟩ := hid'
    obtain ⟨mh, mi⟩ := C.onNoNew O hi hh (see i hi) (see h hh) B
    have Ii := (C.onRest O hi (see i hi)).resolve_left mi
    have Ih := (C.onRest O hh (see h hh)).resolve_left mh
    obtain ⟨n1, -⟩ := sixGoalInsideOne_between_ne C.injq hi.2.2 B
    obtain ⟨w, hw⟩ : ∃ w, ∀ j, SixGoalInsideOneIn e f z j → j ≠ w → j = i ∨ j = h := by
      by_cases hw : ∃ w, SixGoalInsideOneIn e f z w ∧ w ≠ i ∧ w ≠ h
      · obtain ⟨w, h1, h2, h3⟩ := hw
        exact ⟨w, fun j hj jw => (C.third hi hh h1 n1.symm h2.symm h3.symm j hj).imp id fun h => h.resolve_right jw⟩
      · push Not at hw
        exact ⟨z, fun j hj _ => by by_cases ji : j = i; exacts [Or.inl ji, Or.inr (hw j hj ji)]⟩
    have irr : ∀ j, SixGoalInsideOneIn e f z j → j ≠ w → SixGoalCircleIrr q e f j := fun j hj jw => by
      rcases hw j hj jw with rfl | rfl
      · exact Ii
      · exact Ih
    exact Or.inr (Or.inl ⟨Oq, w, fun j hj jw => ⟨irrNoDiver (irr j hj jw), fun k hk kw _ => (irr k hk kw).2⟩⟩)
  obtain ⟨i, h, hi, hh, B⟩ := hid
  obtain ⟨hi', -⟩ := sixGoalInsideOne_between_ne C.R.inj hi.2.2 B
  have fi := sixGoalInsideOne_far C.R.inj hi.2.2 (O i hi) (C.D h hh) B
  have nh := sixGoalInsideOne_near (O h hh) (C.D i hi) B
  have see : ∀ j, SixGoalInsideOneIn e f z j → j ≠ i → SeesOpaque p j z := fun j hj ji => by
    by_contra ns
    obtain ⟨l, hl, -, B'⟩ := C.blockZ hj ns
    exact ji (C.onUnique O hi hh B hj hl B')
  have oth : ∀ j, SixGoalInsideOneIn e f z j → j ≠ i → q j = p j ∨ SixGoalCircleIrr q e f j := fun j hj ji => C.onRest O hj (see j hj ji)
  by_cases ci : OnCirc (p e) (p f) (q i)
  swap
  · -- `i` dives
    have ri : FiveSingleBlindRat (p e) (p f) (p i) := by
      rcases C.onMove O hi with h | ⟨-, h, -⟩ | ⟨-, h⟩
      · rw [h] at ci; exact absurd (O i hi) ci
      · have := h.1; rw [C.R.ee, C.R.ef] at this; exact absurd this ci
      · exact h.resolve_left ci
    have key : ∀ j, SixGoalInsideOneIn e f z j → j ≠ i → ¬ SixGoalInsideOneDiver p e f z j := fun j hj ji => by
      rcases L with ⟨-, L⟩ | ⟨-, y, L⟩ | ⟨-, L⟩ | ⟨y, hy, ly, -⟩
      · exact L j hj
      · obtain rfl : i = y := by by_contra iy; exact (L i hi iy).1 ⟨ri, fi⟩
        exact (L j hj ji).1
      · exact absurd B (L i h hi hh)
      · exact absurd (O y hy) ly.2.2
    refine Or.inr (Or.inr (Or.inr ⟨i, hi, C.looseQ hi ci, fun j hj ji => ⟨C.onQ hj O (oth j hj ji), ?_⟩⟩))
    rcases oth j hj ji with h | h
    · rw [C.diverRest h]; exact key j hj ji
    · exact irrNoDiver h
  have Oq : SixGoalInsideOneOn q e f z := fun j hj => by
    by_cases ji : j = i
    · rw [ji, C.R.ee, C.R.ef]; exact ci
    · exact C.onQ hj O (oth j hj ji)
  -- if no other robot can dive, `i` is the exception
  have claim : (∀ j, SixGoalInsideOneIn e f z j → j ≠ i → ¬ SixGoalInsideOneDiver q e f z j) → SixGoalInsideOneLast q e f z := fun nd =>
    Or.inr (Or.inl ⟨Oq, i, fun j hj ji => ⟨nd j hj ji, fun k hk ki B' => by
      obtain ⟨mk, -⟩ := C.onNoNew O hj hk (see j hj ji) (see k hk ki) B'
      have := ((oth k hk ki).resolve_left mk).2
      exact this⟩⟩)
  rcases L with ⟨-, L⟩ | ⟨-, y, L⟩ | ⟨-, L⟩ | ⟨y, hy, ly, -⟩
  · refine claim fun j hj ji => ?_
    rcases oth j hj ji with h | h
    · rw [C.diverRest h]; exact L j hj
    · exact irrNoDiver h
  · by_cases bad : SixGoalInsideOneIn e f z y ∧ y ≠ i ∧ q y = p y ∧ SixGoalInsideOneDiver p e f z y
    swap
    · refine claim fun j hj ji => ?_
      rcases oth j hj ji with h | h
      · rw [C.diverRest h]
        by_cases jy : j = y
        · subst jy; exact fun d => bad ⟨hj, ji, h, d⟩
        · exact (L j hj jy).1
      · exact irrNoDiver h
    obtain ⟨hy, yi, ry, dy⟩ := bad
    have hy' : h ≠ y := fun h => nh (h ▸ dy.2)
    have irh := (L i hi yi.symm).2 h hh hy' B
    have iri : ¬ FiveSingleBlindRat (p e) (p f) (p i) := fun r => (L i hi yi.symm).1 ⟨r, fi⟩
    have ti := betweenTurn B
    -- `h` is on no line through `z` and an end, so it rests
    have rh : q h = p h := by
      have key : ∀ {g : Fin n}, OnCirc (p e) (p f) (p g) → g ≠ h → g ≠ i → turn (p g) (p z) (p h) ≠ 0 := fun {g} cg gh gi ht =>
        sixGoalInsideOne_circ3 C.R.old.lev.symm (O h hh) (O i hi) cg (sixGoalInsideOne_lineTwo (C.R.inj.ne hh.2.2.symm) ti (by unfold turn at ht ⊢; linarith)) (C.R.inj.ne hi') (C.R.inj.ne gh.symm) (C.R.inj.ne gi.symm)
      obtain ⟨ce, cf⟩ := circ_ends C.R.old.lev.symm
      rcases C.onMove O hh with h1 | ⟨-, -, -, h1 | h1 | h1⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 irh
      · exact absurd h1 (key ce hh.1.symm hi.1.symm)
      · exact absurd h1 (key cf hh.2.1.symm hi.2.1.symm)
      · exact absurd (see h hh hi') h1
    have all := C.third hi hh hy hi'.symm yi.symm hy'
    have nhq : ¬ SixGoalInsideOneFar q e f z h := by unfold SixGoalInsideOneFar; rw [C.R.ee, C.R.ef, rh, C.zz]; exact nh
    by_cases di : SixGoalInsideOneDiver q e f z i
    · -- `i` lands far, off the line of `h`: now everybody sees `z`
      refine Or.inr (Or.inr (Or.inl ⟨Oq, fun j k hj hk B' => ?_⟩))
      have mi : q i ≠ p i := fun h => iri ((C.diverRest h).1 di).1
      obtain ⟨kj, -⟩ := sixGoalInsideOne_between_ne C.injq hj.2.2 B'
      have nk := sixGoalInsideOne_near (Oq k hk) (by rw [C.R.ee, C.R.ef]; exact C.Dq j hj) B'
      have dyq := (C.diverRest ry).2 dy
      have hk' : k = h := by
        rcases all k hk with rfl | rfl | rfl
        · exact absurd di.2 nk
        · rfl
        · exact absurd dyq.2 nk
      subst hk'
      rcases all j hj with rfl | rfl | rfl
      · have tq := sixGoalInsideMoves_turnB B'
        rw [C.zz, rh] at tq
        have cq := Oq j hj
        rw [C.R.ee, C.R.ef] at cq
        exact sixGoalInsideOne_circ3 C.R.old.lev.symm (O k hh) (O j hi) cq (sixGoalInsideOne_lineTwo (C.R.inj.ne hh.2.2.symm) ti tq) (C.R.inj.ne hi') (by rw [← rh]; exact C.injq.ne hi') mi.symm
      · exact kj rfl
      · exact yi (C.onUnique O hi hh B hj hh (sixGoalInsideOne_between ry rh C.zz B'))
    · refine Or.inr (Or.inl ⟨Oq, y, fun j hj jy => ?_⟩)
      have nr : ¬ FiveSingleBlindRat (q e) (q f) (q h) := by rw [C.R.ee, C.R.ef, rh]; exact irh
      constructor
      · rcases all j hj with rfl | rfl | rfl
        · exact di
        · exact fun d => nr d.1
        · exact absurd rfl jy
      · intro k hk ky B'
        rcases all k hk with rfl | rfl | rfl
        · exfalso
          rcases all j hj with rfl | rfl | rfl
          · exact (sixGoalInsideOne_between_ne C.injq hj.2.2 B').1 rfl
          · exact nhq (sixGoalInsideOne_far C.injq hj.2.2 (Oq j hj) (le_of_eq (Oq k hk)) B')
          · exact jy rfl
        · exact nr
        · exact absurd rfl ky
  · exact absurd B (L i h hi hh)
  · exact absurd (O y hy) ly.2.2

/-- The last state lasts through a round that starts with one robot strictly inside. -/
theorem lastIn (hy : SixGoalInsideOneIn e f z y) (ly : SixGoalReturnsLoose p e f y) (L : ∀ i, SixGoalInsideOneIn e f z i → i ≠ y → OnCirc (p e) (p f) (p i) ∧ ¬ SixGoalInsideOneDiver p e f z i) : SixGoalInsideOneLast q e f z := by
  have so : ∀ j, SixGoalInsideOneIn e f z j → SeesOpaque p j e ∨ SeesOpaque p j f := fun j hj => by
    by_contra h
    push Not at h
    obtain ⟨h1, h2, K⟩ := C.core hj h.1 h.2
    by_cases h1y : h1 = y
    · exact K.lh'.2.2 (L h2 K.hi' fun h => K.hh (h1y.trans h.symm)).1
    · exact K.lh.2.2 (L h1 K.hi h1y).1
  have st : ∀ j, SixGoalInsideOneIn e f z j → j ≠ y → q j = p j ∨ SixGoalCircleIrr q e f j := fun j hj jy => by
    obtain ⟨cj, dj⟩ := L j hj jy
    rcases C.R.quiet ly hj.1 hj.2.1 (so j hj) with h | ⟨-, -, M⟩
    · exact Or.inl h
    right
    by_cases cq : OnCirc (p e) (p f) (q j)
    · exact C.irrQ cq (M.rat cq)
    exfalso
    rcases M.kind with ⟨h, -⟩ | ⟨-, -, h1, h2⟩
    · exact h cj
    have h1 := h1.resolve_left cq
    have rj : FiveSingleBlindRat (p e) (p f) (p j) := h2.resolve_right fun ⟨u, uj, su, ou, _⟩ => by
      by_cases ue : u = e
      · exact ou (ue ▸ C.de)
      by_cases uf : u = f
      · exact ou (uf ▸ C.df)
      exact ou (h1 u uj su ue uf)
    have sz : ¬ SeesOpaque p j z := fun sz => C.out (h1 z hj.2.2.symm sz C.zi.1 C.zi.2)
    obtain ⟨l, hl, -, B⟩ := C.blockZ hj sz
    exact dj ⟨rj, sixGoalInsideOne_far C.R.inj hj.2.2 cj (C.D l hl) B⟩
  have key : ∀ j, SixGoalInsideOneIn e f z j → j ≠ y → OnCirc (q e) (q f) (q j) ∧ ¬ SixGoalInsideOneDiver q e f z j := fun j hj jy => by
    rcases st j hj jy with h | h
    · rw [C.diverRest h, C.R.ee, C.R.ef, h]; exact L j hj jy
    · exact ⟨h.1, irrNoDiver h⟩
  by_cases cy : OnCirc (p e) (p f) (q y)
  · have Iy : SixGoalCircleIrr q e f y := by
      rcases C.R.quiet ly hy.1 hy.2.1 (so y hy) with h | ⟨-, -, M⟩
      · rw [h] at cy; exact absurd cy ly.2.2
      · exact C.irrQ cy (M.rat cy)
    refine Or.inl ⟨fun j hj => ?_, fun j hj => ?_⟩ <;> by_cases jy : j = y
    · rw [jy]; exact Iy.1
    · exact (key j hj jy).1
    · rw [jy]; exact irrNoDiver Iy
    · exact (key j hj jy).2
  · exact Or.inr (Or.inr (Or.inr ⟨y, hy, C.looseQ hy cy, key⟩))

theorem lastNext (L : SixGoalInsideOneLast p e f z) : SixGoalInsideOneLast q e f z := by
  rcases id L with ⟨O, -⟩ | ⟨O, -⟩ | ⟨O, -⟩ | ⟨y, hy, ly, L'⟩
  · exact C.lastOn O L
  · exact C.lastOn O L
  · exact C.lastOn O L
  · exact C.lastIn hy ly L'

omit C in
theorem coreLast (K : SixGoalInsideOneCore o p e f z x h h') (L : SixGoalInsideOneLast p e f z) : False := by
  rcases L with ⟨O, -⟩ | ⟨O, -⟩ | ⟨O, -⟩ | ⟨y, -, -, L⟩
  · exact K.lh.2.2 (O h K.hi)
  · exact K.lh.2.2 (O h K.hi)
  · exact K.lh.2.2 (O h K.hi)
  · by_cases hy : h = y
    · exact K.lh'.2.2 (L h' K.hi' fun h => K.hh (hy.trans h.symm)).1
    · exact K.lh.2.2 (L h K.hi hy).1

theorem coreAfter (K : SixGoalInsideOneCore o p e f z x h h') : SixGoalInsideOneAfter q e f z := by
  have O := coreOrder K
  refine ⟨x, fun j hj jx => ?_⟩
  by_cases cq : OnCirc (p e) (p f) (q j)
  swap
  · exact Or.inl (C.looseQ hj cq)
  right
  have key : ∀ g, SixGoalInsideOneIn e f z g → SixGoalReturnsLoose p e f g → (SeesOpaque p g e ∨ SeesOpaque p g f) → OnCirc (p e) (p f) (q g) → SixGoalCircleIrr q e f g := fun g hg lg so cg => by
    rcases C.R.quiet K.lh hg.1 hg.2.1 so with h | ⟨-, -, M⟩
    · rw [h] at cg; exact absurd cg lg.2.2
    · exact C.irrQ cg (M.rat cg)
  rcases K.all j hj with rfl | rfl | rfl
  · exact absurd rfl jx
  · exact key _ hj K.lh (Or.inl (C.extSees hj O.2.2.2.1)) cq
  · exact key _ hj K.lh' (Or.inr (C.swap.extSees (sixGoalInsideOne_inSwap hj) O.2.2.2.2)) cq

theorem afterNext (hv : SixGoalReturnsLoose p e f v) (A : SixGoalInsideOneAfter p e f z) : SixGoalInsideOneAfter q e f z := by
  by_cases hB : ∃ x h h', SixGoalInsideOneCore o p e f z x h h'
  · obtain ⟨x, h, h', K⟩ := hB; exact C.coreAfter K
  obtain ⟨x, A⟩ := A
  refine ⟨x, fun j hj jx => ?_⟩
  have so : SeesOpaque p j e ∨ SeesOpaque p j f := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2, K⟩ := C.core hj h.1 h.2
    exact hB ⟨j, h1, h2, K⟩
  rcases C.R.quiet hv hj.1 hj.2.1 so with h | ⟨-, -, M⟩
  · rcases A j hj jx with a | a
    · exact Or.inl (C.looseQ hj (by rw [h]; exact a.2.2))
    · exact Or.inr (C.irrQ (by rw [h]; exact a.1) (by rw [h]; exact a.2))
  · by_cases cq : OnCirc (p e) (p f) (q j)
    · exact Or.inr (C.irrQ cq (M.rat cq))
    · exact Or.inl (C.looseQ hj cq)

omit C in
theorem afterOn (O : SixGoalInsideOneOn p e f z) (A : SixGoalInsideOneAfter p e f z) : SixGoalInsideOneLast p e f z := by
  obtain ⟨x, A⟩ := A
  have irr : ∀ j, SixGoalInsideOneIn e f z j → j ≠ x → SixGoalCircleIrr p e f j := fun j hj jx => (A j hj jx).resolve_left fun h => h.2.2 (O j hj)
  exact Or.inr (Or.inl ⟨O, x, fun j hj jx => ⟨fun d => (irr j hj jx).2 d.1, fun k hk kx _ => (irr k hk kx).2⟩⟩)

end SixGoalInsideOneRd

/-! ## The bound on the blind moves with one robot outside -/

/-- **The potential of the blind moves with one robot `z` outside**: at most 22; it is `0` when no blind move can come any more, with or without full views. -/
def sixGoalInsideOnePot (o : ℝ) (p : Config n) (e f z : Fin n) : ℕ :=
  if SixGoalInsideOneLast p e f z then 0 else if SixGoalInsideOneAfter p e f z then 1 + sixGoalInsideOneBlind o p e f z else 22

theorem sixGoalInsideOne_potLe (o : ℝ) (p : Config n) (e f z : Fin n) : sixGoalInsideOnePot o p e f z ≤ 22 := by
  have := sixGoalInsideOne_blindLe o p e f z
  unfold sixGoalInsideOnePot
  split_ifs <;> omega

/-- **One round**: the potential does not go up, and it goes down if a robot of the disc moves that sees neither end. -/
theorem SixGoalInsideOneRd.pot (C : SixGoalInsideOneRd χ col τ s o p q e f z) : sixGoalInsideOnePot o q e f z ≤ sixGoalInsideOnePot o p e f z ∧
    ((∃ x, SixGoalInsideOneIn e f z x ∧ q x ≠ p x ∧ ¬ SeesOpaque p x e ∧ ¬ SeesOpaque p x f) → sixGoalInsideOnePot o q e f z < sixGoalInsideOnePot o p e f z) := by
  have hq := sixGoalInsideOne_blindLe o q e f z
  by_cases L : SixGoalInsideOneLast p e f z
  · have e1 : sixGoalInsideOnePot o q e f z = 0 := ite_eq_left (C.lastNext L)
    refine ⟨by omega, ?_⟩
    rintro ⟨x, hx, -, na, nb⟩
    obtain ⟨h, h', K⟩ := C.core hx na nb
    exact (SixGoalInsideOneRd.coreLast K L).elim
  by_cases A : SixGoalInsideOneAfter p e f z
  · have e1 : sixGoalInsideOnePot o p e f z = 1 + sixGoalInsideOneBlind o p e f z := by unfold sixGoalInsideOnePot; rw [ite_eq_right L, ite_eq_left A]
    obtain ⟨v, hv⟩ : ∃ v, SixGoalReturnsLoose p e f v := by
      by_contra h
      push Not at h
      exact L (SixGoalInsideOneRd.afterOn (fun j hj => by by_contra cj; exact h j ⟨⟨hj.1, hj.2.1⟩, C.D j hj, cj⟩) A)
    have e2 : sixGoalInsideOnePot o q e f z ≤ 1 + sixGoalInsideOneBlind o q e f z := by
      unfold sixGoalInsideOnePot; rw [ite_eq_left (C.afterNext hv A)]; split_ifs <;> omega
    have key : (∃ x, SixGoalInsideOneIn e f z x ∧ q x ≠ p x ∧ ¬ SeesOpaque p x e ∧ ¬ SeesOpaque p x f) → sixGoalInsideOnePot o q e f z < sixGoalInsideOnePot o p e f z := by
      rintro ⟨x, hx, hm, na, nb⟩
      have := C.blindDrop hx na nb hm
      omega
    refine ⟨?_, key⟩
    by_cases B : ∃ x, SixGoalInsideOneIn e f z x ∧ q x ≠ p x ∧ ¬ SeesOpaque p x e ∧ ¬ SeesOpaque p x f
    · exact (key B).le
    · push Not at B
      have := C.blindRest hv fun j hj => by
        by_cases hm : q j = p j
        · exact Or.inr (Or.inr hm)
        by_cases se : SeesOpaque p j e
        · exact Or.inl se
        · exact Or.inr (Or.inl (B j hj hm se))
      omega
  · have e1 : sixGoalInsideOnePot o p e f z = 22 := by unfold sixGoalInsideOnePot; rw [ite_eq_right L, ite_eq_right A]
    refine ⟨by rw [e1]; exact sixGoalInsideOne_potLe _ _ _ _ _, ?_⟩
    rintro ⟨x, hx, -, na, nb⟩
    obtain ⟨h, h', K⟩ := C.core hx na nb
    have : sixGoalInsideOnePot o q e f z ≤ 21 := by
      unfold sixGoalInsideOnePot; rw [ite_eq_left (C.coreAfter K)]; split_ifs <;> omega
    omega

section Rounds

variable {c : ℕ → Config n} {σ : RoundSchedule (Fin n)} {a b : Fin n} {r u T N : ℕ} {t : ℕ → ℕ}

/-- The rounds from `u` to before `T` that start with exactly one robot outside and in which a robot of the disc moves that sees neither end. -/
def sixGoalInsideOneBlindRounds (c : ℕ → Config n) (a b : Fin n) (u T : ℕ) : Finset ℕ :=
  (Finset.Ico u T).filter fun r => (sixGoalInsideMovesOutside (c r) a b).card = 1 ∧ ∃ j ∈ fiveQuietInner a b, InDisc (c r a) (c r b) (c r j) ∧ c (r + 1) j ≠ c r j ∧ ¬ SeesOpaque (c r) j a ∧ ¬ SeesOpaque (c r) j b

/-- The rounds from `u` to before `T` that start with exactly one robot outside and in which a robot of the circle moves that sees an end, and sees no robot between the ends that is not on the circle. -/
def sixGoalInsideOneViewRounds (c : ℕ → Config n) (a b : Fin n) (u T : ℕ) : Finset ℕ :=
  (Finset.Ico u T).filter fun r => (sixGoalInsideMovesOutside (c r) a b).card = 1 ∧ ∃ j ∈ fiveQuietInner a b, c (r + 1) j ≠ c r j ∧ (SeesOpaque (c r) j a ∨ SeesOpaque (c r) j b) ∧
    OnCirc (c r a) (c r b) (c r j) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque (c r) j k → OnCirc (c r a) (c r b) (c r k)

/-- With exactly one robot outside, a round without a move outside and without a way out is a `SixGoalInsideOneRd`. -/
theorem sixGoalInsideOne_rd (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c r) a b) (H' : Pair (-1) (c (r + 1)) a b) (ra : c (r + 1) a = c r a) (rb : c (r + 1) b = c r b)
    (calm : ∀ j ∈ fiveQuietInner a b, (¬ InDisc (c r a) (c r b) (c r j) → c (r + 1) j = c r j) ∧ (InDisc (c r a) (c r b) (c r j) → InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) j)))
    (hz : sixGoalInsideMovesOutside (c r) a b = {z}) : ∃ s, SixGoalInsideOneRd χ col (σ r) s (-1) (c r) (c (r + 1)) a b z := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have mem : ∀ j, j ∈ fiveQuietInner a b ∧ ¬ InDisc (c r a) (c r b) (c r j) ↔ j = z := fun j => by
    rw [← Finset.mem_singleton, ← hz, sixGoalInsideMovesOutside, Finset.mem_filter]
  obtain ⟨z1, z2⟩ := (mem z).2 rfl
  have D : ∀ j, SixGoalInsideOneIn a b z j → InDisc (c r a) (c r b) (c r j) := fun j hj => by
    by_contra o
    exact hj.2.2 ((mem j).1 ⟨fiveQuiet_inner.2 ⟨hj.1, hj.2.1⟩, o⟩)
  exact ⟨s, ⟨hχ, hr.inj r, hs, es, H, H', ra, rb⟩, hr.inj (r + 1), four, fiveQuiet_inner.1 z1, z2, (calm z z1).1 z2, D, fun j hj => by
    have := (calm j (fiveQuiet_inner.2 ⟨hj.1, hj.2.1⟩)).2 (D j hj)
    rwa [ra, rb] at this⟩

/-- Without a move outside and without a way out the robots outside stay the same. -/
theorem sixGoalInsideOne_outEq (ra : c (r + 1) a = c r a) (rb : c (r + 1) b = c r b)
    (calm : ∀ j ∈ fiveQuietInner a b, (¬ InDisc (c r a) (c r b) (c r j) → c (r + 1) j = c r j) ∧ (InDisc (c r a) (c r b) (c r j) → InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) j))) :
    sixGoalInsideMovesOutside (c (r + 1)) a b = sixGoalInsideMovesOutside (c r) a b := by
  refine Finset.filter_congr fun j hj => ?_
  obtain ⟨h1, h2⟩ := calm j hj
  constructor
  · exact fun h h' => h (h2 h')
  · exact fun h h' => h (by rwa [ra, rb, h1 h] at h')

/-- **At most 9406 rounds start with exactly one robot outside and have a move of a robot of the disc that sees neither end**, from any start, for every choice and all colours, while the ends rest.  `Goal3` is not used. -/
theorem sixGoalInsideOne_blindRounds (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (uT : u ≤ T) : (sixGoalInsideOneBlindRounds c a b u T).card ≤ 9406 := by
  obtain ⟨pr, rs⟩ := sixGoalComeBack_window hχ hr H rest
  let F : ℕ → ℕ := fun t => if (sixGoalInsideMovesOutside (c t) a b).card = 1 then ∑ z ∈ sixGoalInsideMovesOutside (c t) a b, sixGoalInsideOnePot (-1) (c t) a b z else 0
  have F1 : ∀ t, F t ≤ 22 := fun t => by
    show (if _ then _ else _) ≤ _
    split_ifs with h
    · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h
      rw [hz, Finset.sum_singleton]; exact sixGoalInsideOne_potLe _ _ _ _ _
    · omega
  have key : ∀ t, u ≤ t → t ≤ T → (sixGoalInsideOneBlindRounds c a b u t).card + F t ≤ 22 + 23 * (sixGoalInsideMovesEvents c a b u t).card := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have := F1 u
      unfold sixGoalInsideOneBlindRounds sixGoalInsideMovesEvents
      simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
      omega
    | succ t ht ih =>
      intro tT
      have ih := ih (by omega)
      have f1 := F1 (t + 1)
      unfold sixGoalInsideOneBlindRounds sixGoalInsideMovesEvents at ih ⊢
      rw [sixGoalInsideMoves_countSucc _ ht, sixGoalInsideMoves_countSucc _ ht]
      by_cases hE : ∃ j ∈ fiveQuietInner a b, (¬ InDisc (c t a) (c t b) (c t j) ∧ c (t + 1) j ≠ c t j) ∨ (InDisc (c t a) (c t b) (c t j) ∧ ¬ InDisc (c (t + 1) a) (c (t + 1) b) (c (t + 1) j))
      · rw [ite_eq_left hE]; split_ifs <;> omega
      rw [ite_eq_right hE]
      push Not at hE
      obtain ⟨ra, rb⟩ := rs t ht (by omega)
      have oe := sixGoalInsideOne_outEq (c := c) (r := t) ra rb hE
      by_cases h1 : (sixGoalInsideMovesOutside (c t) a b).card = 1
      · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
        obtain ⟨s, C⟩ := sixGoalInsideOne_rd hχ hr four (pr t ht (by omega)) (pr (t + 1) (by omega) tT) ra rb hE hz
        obtain ⟨a1, a2⟩ := C.pot
        have e1 : F t = sixGoalInsideOnePot (-1) (c t) a b z := by show (if _ then _ else _) = _; rw [ite_eq_left h1, hz, Finset.sum_singleton]
        have e2 : F (t + 1) = sixGoalInsideOnePot (-1) (c (t + 1)) a b z := by show (if _ then _ else _) = _; rw [oe, ite_eq_left h1, hz, Finset.sum_singleton]
        by_cases hB : (sixGoalInsideMovesOutside (c t) a b).card = 1 ∧ ∃ j ∈ fiveQuietInner a b, InDisc (c t a) (c t b) (c t j) ∧ c (t + 1) j ≠ c t j ∧ ¬ SeesOpaque (c t) j a ∧ ¬ SeesOpaque (c t) j b
        · obtain ⟨x, hx, dx, h2⟩ := hB.2
          have := a2 ⟨x, ⟨(fiveQuiet_inner.1 hx).1, (fiveQuiet_inner.1 hx).2, fun h => C.out (h ▸ dx)⟩, h2⟩
          rw [ite_eq_left hB]; omega
        · rw [ite_eq_right hB]; omega
      · have e2 : F (t + 1) = 0 := by show (if _ then _ else _) = _; rw [oe, ite_eq_right h1]
        rw [ite_eq_right fun h => h1 h.1]; omega
  have h1 := key T uT le_rfl
  have h2 := sixGoalInsideMoves_events hχ hr four H rest uT
  omega

/-- **The epochs before `Goal3` are at most a constant and 145 times the epochs with a full view while exactly one robot is outside**: a robot of the circle moves and every robot between the ends that it sees is on the circle, and it sees an end.  From any start, for every choice and all colours, while the ends rest. -/
theorem sixGoalInsideOne_viewAccount (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b)
    (rest : ∀ r, t 0 ≤ r → r ≤ t N → c r a = c (t 0) a ∧ c r b = c (t 0) b) (hG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r)) :
    N ≤ 5652610793 + 145 * ((Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideOneViewRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1)).card := by
  have mn : ∀ j, j ≤ N → t 0 ≤ t j := fun j => by
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih => exact fun h2 => (ih (by omega)).trans (hE j (by omega)).1
  have h1 := sixGoalInsideMoves_oneAccount hχ hr four hE H rest hG
  have h2 := sixGoalInsideOne_blindRounds hχ hr four H rest (mn N le_rfl)
  have h3 : ((Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideOneBlindRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1)).card ≤ (sixGoalInsideOneBlindRounds c a b (t 0) (t N)).card :=
    sixGoalInsideMoves_count (N := N) (t := t) (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1) (fun i hi => (hE i hi).1) fun i hi => (Finset.mem_filter.1 hi).2
  have cover : ((Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideMovesOddRounds c a b (t 0) (t N), (t i ≤ r ∧ r < t (i + 1)) ∧ (sixGoalInsideMovesOutside (c r) a b).card = 1) ⊆
      ((Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideOneViewRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1)) ∪
        (Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideOneBlindRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1) := fun i hi => by
    obtain ⟨i1, r, hr', i2, o1⟩ := Finset.mem_filter.1 hi
    obtain ⟨r1, -, j, j1, j2, j3, j4⟩ := Finset.mem_filter.1 hr'
    by_cases hb : ¬ SeesOpaque (c r) j a ∧ ¬ SeesOpaque (c r) j b
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨i1, r, Finset.mem_filter.2 ⟨r1, o1, j, j1, j2, j3, hb⟩, i2⟩)
    · have j5 := j4.resolve_left hb
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨i1, r, Finset.mem_filter.2 ⟨r1, o1, j, j1, j3, by tauto, j5.1, j5.2.2⟩, i2⟩)
  have h4 := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

end Rounds

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalInsideOne
