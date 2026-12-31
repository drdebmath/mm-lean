module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, the outside robot moves while other robots are inside the disc

Hub task #7550 (continues #7544), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1
(arXiv version 2510.22434, p. 23; the stages pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**PARTIAL.**  Item (1) of the task has two cases without the hypothesis Start of `SixGoalUnseen.lean`.  **The first one is decided: if the outside robot `z` moves in a round in which no second robot between
the ends is outside the disc (the others may be strictly inside it or on the circle), then from that round on `z` moves in at most sixteen rounds** while the ends rest and `z` is outside, whatever the others see
and do.  The second case, a second robot outside each time `z` moves, is OPEN, and so are the items (2) and (3).
`FiveCircleFlagGoal χ 6 K` stays OPEN for every `K`.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Pair o p e f`: `e` and `f` are the two
ends, level, all others strictly lower and between their columns; `o = ±1` says on which side `e` is.  "The circle" is the one over the ends, "the disc" is its disc.  "Round" means: distinct positions, `Pair`,
and every robot has its view as it is or turned over (`s i = ±1`).  "Rest round" (`SixGoalInsideRound`) means a Round with places `p` before and `q` after it, in which the ends and `z` rest.
"Window" means, for the rounds from `u` to before `T`: `Chooser χ`, `Run`, exactly four robots between the ends (`sixGoalInside_card`: six robots), `z` one of them, `Pair` in the round `u`, the ends rest, `z` is
outside the disc.  "Base" (`SixGoalInsideBase`) means: `Pair`, the four robots between the ends by name, `z` outside the disc.

| source | Lean name | status |
|---|---|---|
| **(1), first case: `z` moves in at most sixteen rounds**; nothing is asked of what the others see | `sixGoalInside_fewMoves` | PROVED, hypotheses: Window; in the round `u` `z` moves and all other robots between the ends are in the disc or on the circle |
| (1), any window: at most sixteen moves of `z` are made in rounds without a second robot outside; so all its moves are at most sixteen more than those made while a second one is outside | `sixGoalInside_secondBill`, `sixGoalInsideSecond` | PROVED, hypotheses: Window; the number of the rounds with a second robot outside is NOT bounded |
| (1), first case, no endless run: from some round on `z` rests | `sixGoalInside_restsAtLast` | PROVED, hypotheses: Window without an end `T`; in the round `u` `z` moves and all others between the ends are in the disc or on the circle |
| (1), second case: a second robot between the ends is outside each time `z` moves | no name | OPEN, neither proved nor refuted |
| (2) `z` goes into the disc and out again, an end goes further out | no name | OPEN, not attempted |
| (3) a bound on the rounds with a `Departure`, then `Goal3` within a fixed number of epochs from every `Pair` | no name | OPEN, not attempted |
| **no robot comes to hide an end from `z` between two moves of `z`**: at the next move the two hiders are where they were in the round after the last one, and the third robot is too, or it went once to an irrational place of the circle | `sixGoalInside_back`, `SixGoalInsideState.back` | PROVED, hypotheses: `Chooser χ`, `Run` (or a Rest round), `SixGoalInsideWindow`, `z` rests in between, `SixGoalInsideState` and not all three others on the circle in these rounds, `SixGoalInsideShape` at the next move (for one round: the order of the columns and the two lines) |
| from one move of `z` to the next a number that is at most 11 falls | `sixGoalInside_fall`, `sixGoalInside_drop`, `sixGoalInsideBill`, `sixGoalInside_bill11`, `sixGoalInside_count` | PROVED, hypotheses of `_fall`: those of `_back`, `z` moves in the round `t`; of `_drop`: `Chooser χ`, two lists of places with the shape and with what `_back` gives; of `_count`: Window, the shape at the move |
| the state before the three others are on the circle: `g` next to `e` and `k` next to `f` are in the disc; if `h` is outside, one of the two lines a move of `z` needs is missing | `SixGoalInsideState`, `SixGoalInsideBase.start` | DEFINED; it holds when `z` moves, PROVED, hypotheses: `Chooser χ`, Round, Base, `z` moves, the three others in the disc |
| it stays while `z` rests, or the three others are on the circle in some round | `SixGoalInsideState.next`, `sixGoalInside_track` | PROVED, hypotheses: `Chooser χ`, Rest round (or `Run` and `SixGoalInsideWindow`), the state, not all three others on the circle |
| the places after a round with the three others on the circle, up to the next move of `z`: they stay, and `z` moves only if the three are on the circle again | `SixGoalInsideDone`, `.next`, `.on` | PROVED, hypotheses: `Chooser χ`, Rest round (for `.on`: Round), `SixGoalInsideDone` |
| the shape of a move of `z` | `SixGoalInsideState.shape`, `SixGoalInsideShape` | PROVED, hypotheses: `Chooser χ`, Round, the state, `z` moves |
| in the round of a move of `z` each other robot rests or goes to an irrational place of the circle; after it the state holds or `z` is at the side of the others | `SixGoalInsideShape.movers`, `.irrG`, `.change`, `.nearH`, `.land` | PROVED, hypotheses: `Chooser χ`, Round, the shape; for `.land` also the ends rest, `Pair` and `z` outside after it |
| **a robot that sees neither end makes a short step** if it has one robot between the ends on one side and, of any two on the other side, one is `z` | `SixGoalInsideTo.short` | PROVED for every number of robots, hypotheses: distinct positions, `Pair`, what it sees (`SixGoalInsideTo`), `z` outside the disc, the robot sees `z` or only `z` can hide `f` from it when it is in the disc |
| what a robot sees that moves and sees neither end | `sixGoalInside_to`, `SixGoalInsideTo` | PROVED for every number of robots, hypotheses: `Chooser χ`, Round, the robot is between the ends |
| a robot that sees one full semicircle over the ends of its view: a short step or along that circle, and off it only from a rational place | `sixGoalInside_full`, `sixGoalInside_frame` | PROVED for every number of robots, hypotheses: distinct positions, what it sees (in the statements) |
| plane geometry, orders, counting | `sixGoalInside_homothety`, `_loose`, `_inner`, `_twice`, `_second` and the other small lemmas | PROVED, hypotheses in the statements |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

The hypotheses of the first case can hold: `sixGoalCircle_outside` (`SixGoalCircle.lean`) has six robots, `z` at (75, -90) the only one outside and moving, and two others strictly inside the disc.

## The argument

`z` moves, so it sees neither end: `h` hides `e`, `k` hides `f`, `g` is the other end of its view, level with `k`; `h` is lower than both and `z` lowest.  All three others are seen by `z`.

*Between two moves.*  While `z` rests, the robot next to an end sees this end and stays in the disc, and `h` makes short steps, also when it sees neither end.  So the order of the columns stays.  `h` and `k` see `z`;
so one that sees an end and moves does not come to the line of this end and `z`.  If `h` sees neither end and moves, `k` is not on the line of `f` and `z`.  So both hiders of the next move rested since the round after the last
one.  `g` moves at most once in between: at an irrational place of the circle it leaves only if a robot outside is behind it on a line to an end, and `z` is not.

*From move to move.*  `4 ·` (the number of `g`, `k` that are not at an irrational place of the circle) `+` a rank from 0 to 3.  If `g` or `k` has moved, the first number falls, because `g` and `k` are level again and a mover goes
to the level of nobody in sight.  If both are where they were, `z` first goes to an irrational place of the circle over `g` and `k`; there it is on the line of `f` and `k`, which meets that circle only once more, so it moves again only
from the other side, and that only once (`sixGoalInside_twice`).  So there are at most twelve moves before the three others are all on the circle in some round.  From then on `SixGoalInsideDone` holds until `z` moves;
then the three are on the circle, and `sixGoalUnseen_fewMoves` gives four more.

## The question of the task: a robot that goes from the circle into the disc

The task asks first for a test whether such a robot can hide the end from `h` and so let `z` move again.  The search before the proof (`ownscratch/lane1/t7550/ins.py`, two seeds, 180432 starts planted in the shape
of a move of `z`, at most 60 rounds each, random and aimed choices) computes with 1500 bits, so it is **not exact**; `z` never moved twice in it.  It is no evidence that the bound sixteen is reached.
The proof answers the question for the first case: `h` may lose its end from sight, but then its step is short and `k` is off the line of `f` and `z` (`SixGoalInsideState.moveH'`), so this step does not bring the next move of `z`.

## What is open

With a second robot `w` outside, `w` can be one of the hiders or the robot level with a hider, and `w` can make moves without seeing an end itself.  Then neither "a hider that moves sees `z` and an end" nor the bound on the
moves of `g` and `k` is proved.  Nothing is claimed for this case.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalInside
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
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves)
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
noncomputable section
open Classical
/-! ## Plane geometry -/

section Geometry

variable {A B C D L R X Y Z U V : P} {o s t : ℝ}

theorem sixGoalInside_discIff (_h : A 1 = B 1) : InDisc A B X ↔ (X 0 - A 0) * (X 0 - B 0) + (X 1 - A 1) ^ 2 ≤ 0 := by
  unfold InDisc midX radius
  rw [div_pow, sq_abs]
  constructor <;> intro h <;> nlinarith

theorem sixGoalInside_circIff (_h : A 1 = B 1) : OnCirc A B X ↔ (X 0 - A 0) * (X 0 - B 0) + (X 1 - A 1) ^ 2 = 0 := by
  unfold OnCirc midX radius
  rw [div_pow, sq_abs]
  constructor <;> intro h <;> nlinarith

/-- The robot `X` with two level hiders `L`, `R` of the ends as the ends of its view: it is in the disc; and if it is on the circle over them, then this circle is in the disc over the ends. -/
theorem sixGoalInside_homothety (hl : A 1 = B 1) (hX : X 1 < A 1) (s0 : 0 < s) (s1 : s < 1) (l0 : L 0 = X 0 + s * (A 0 - X 0)) (l1 : L 1 = X 1 + s * (A 1 - X 1))
    (r0 : R 0 = X 0 + t * (B 0 - X 0)) (r1 : R 1 = X 1 + t * (B 1 - X 1)) (lr : L 1 = R 1) (hD : InDisc L R X) :
    InDisc A B X ∧ (OnCirc L R X → ∀ Z, OnCirc L R Z → InDisc A B Z) := by
  have hst : t = s := by
    rw [l1, r1, ← hl] at lr
    exact (mul_right_cancel₀ (sub_pos.2 hX).ne' (add_left_cancel lr)).symm
  subst hst
  rw [sixGoalInside_discIff lr] at hD
  rw [sixGoalInside_discIff hl]
  have e : ∀ Z : P, (Z 0 - L 0) * (Z 0 - R 0) + (Z 1 - L 1) ^ 2 =
      ((Z 0 - X 0) ^ 2 + (Z 1 - X 1) ^ 2) - t * ((Z 0 - X 0) * ((A 0 - X 0) + (B 0 - X 0)) + 2 * (Z 1 - X 1) * (A 1 - X 1)) + t ^ 2 * ((X 0 - A 0) * (X 0 - B 0) + (X 1 - A 1) ^ 2) := fun Z => by
    rw [l0, r0, l1]; ring
  have t2 : 0 < t ^ 2 := by positivity
  have eX := e X
  simp only [sub_self, zero_mul, mul_zero, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at eX
  refine ⟨?_, fun hC Z hZ => ?_⟩
  · rw [eX] at hD
    by_contra h
    push Not at h
    have := mul_pos t2 h
    linarith
  · rw [sixGoalInside_circIff lr] at hC hZ
    rw [sixGoalInside_discIff hl]
    have h0 : (X 0 - A 0) * (X 0 - B 0) + (X 1 - A 1) ^ 2 = 0 := by
      rw [eX] at hC
      rcases mul_eq_zero.1 (by linarith : t ^ 2 * ((X 0 - A 0) * (X 0 - B 0) + (X 1 - A 1) ^ 2) = 0) with h | h
      · exact absurd h t2.ne'
      · exact h
    rw [e Z, h0] at hZ
    have h1 : t * ((Z 0 - A 0) * (Z 0 - B 0) + (Z 1 - A 1) ^ 2) = (t - 1) * ((Z 0 - X 0) ^ 2 + (Z 1 - X 1) ^ 2) := by linear_combination hZ + t * h0
    by_contra h
    push Not at h
    have h2 := mul_pos s0 h
    have h3 : (t - 1) * ((Z 0 - X 0) ^ 2 + (Z 1 - X 1) ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith

/-- **A hider that is not the end of the view is off the circle of the view**: `X` is outside the disc over `A`, `B` and on the circle over the level places `L`, `R`; `L` hides `A` and `V` hides `B`, and `V`
is lower than `L`. -/
theorem sixGoalInside_loose (hl : A 1 = B 1) (hX : X 1 < A 1) (hab : (A 0 - X 0) * (B 0 - X 0) < 0) (s0 : 0 < s) (l0 : L 0 = X 0 + s * (A 0 - X 0)) (l1 : L 1 = X 1 + s * (A 1 - X 1))
    (t0 : 0 < t) (v0 : V 0 = X 0 + t * (B 0 - X 0)) (v1 : V 1 = X 1 + t * (B 1 - X 1)) (lr : L 1 = R 1) (vl : V 1 < L 1) (out : ¬ InDisc A B X) (hC : OnCirc L R X) : ¬ OnCirc L R V := by
  intro hV
  rw [sixGoalInside_circIff lr] at hC hV
  rw [sixGoalInside_discIff hl] at out
  push Not at out
  have hB : B 1 = A 1 := hl.symm
  rw [hB] at v1
  rw [l1, v1] at vl
  rw [l0, l1] at hC
  rw [l0, l1, v0, v1] at hV
  obtain ⟨a, ha⟩ : ∃ a, a = A 0 - X 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = B 0 - X 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = R 0 - X 0 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = A 1 - X 1 := ⟨_, rfl⟩
  have H0 : 0 < H := by linarith
  rw [← ha, ← hb] at hab
  rw [← ha, ← hH] at hC hV
  rw [← hb] at hV
  rw [← hH] at vl
  have hts : t < s := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h H0.le
    linarith
  have o1 : 0 < a * b + H ^ 2 := by rw [ha, hb, hH]; nlinarith
  have c1 : a * w + s * H ^ 2 = 0 := by
    have : s * (a * w + s * H ^ 2) = 0 := by rw [hw]; linear_combination hC
    exact (mul_eq_zero.1 this).resolve_left s0.ne'
  have c2 : t * (b ^ 2 + H ^ 2) = b * w + s * H ^ 2 + s * (a * b + H ^ 2) := by
    have : t * (t * (b ^ 2 + H ^ 2) - (b * w + s * H ^ 2 + s * (a * b + H ^ 2))) = 0 := by rw [hw]; linear_combination hV - c1 * s + s * (a * hw)
    linarith [(mul_eq_zero.1 this).resolve_left t0.ne']
  have c3 : t * (a ^ 2 * b ^ 2 + a ^ 2 * H ^ 2) = s * (-(a * b) * H ^ 2 + 2 * a ^ 2 * H ^ 2 + a ^ 2 * (a * b)) := by linear_combination a ^ 2 * c2 + a * b * c1
  have a2 : 0 < a ^ 2 := by
    have : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact lt_irrefl _ hab
    positivity
  have p1 : 0 < a ^ 2 * b ^ 2 + a ^ 2 * H ^ 2 := by positivity
  have c4 := mul_lt_mul_of_pos_right hts p1
  rw [c3] at c4
  have c5 := lt_of_mul_lt_mul_left c4 s0.le
  nlinarith [mul_pos (neg_pos.2 hab) o1, mul_pos a2 o1]

/-- Two lines through two common places are one. -/
theorem sixGoalInside_line2 (h1 : turn A B C = 0) (h2 : turn A B D = 0) (h : A 0 ≠ B 0) : turn A C D = 0 ∧ turn B C D = 0 := by
  unfold turn at *
  have h' : B 0 - A 0 ≠ 0 := fun e => h (by linarith)
  constructor <;> refine (mul_eq_zero.1 (?_ : (B 0 - A 0) * _ = 0)).resolve_left h'
  · linear_combination (D 0 - A 0) * (-h1) + (C 0 - A 0) * h2
  · linear_combination (D 0 - B 0) * (-h1) + (C 0 - B 0) * h2

/-- A place of the circle has the column of an end only at the end. -/
theorem sixGoalInside_atEnd (h : A 1 = B 1) (hC : OnCirc A B X) (h0 : X 0 = A 0) : X = A := by
  rw [sixGoalInside_circIff h, h0, sub_self, zero_mul, zero_add] at hC
  exact P_ext h0 (by linarith [pow_eq_zero_iff two_ne_zero |>.1 hC])

/-- The disc is between the columns of the ends. -/
theorem sixGoalInside_cols (h : A 1 = B 1) (ho : o = 1 ∨ o = -1) (hD : InDisc A B X) (hAB : o * B 0 < o * A 0) : o * B 0 ≤ o * X 0 ∧ o * X 0 ≤ o * A 0 := by
  rw [sixGoalInside_discIff h] at hD
  have h1 : (X 0 - A 0) * (X 0 - B 0) ≤ 0 := by nlinarith [sq_nonneg (X 1 - A 1)]
  rcases ho with rfl | rfl <;> constructor <;> nlinarith

/-- A line through the end `B` of the level places meets the circle in one more place. -/
theorem sixGoalInside_second (h : A 1 = B 1) (hF : V 1 ≠ B 1) (hX : OnCirc A B X) (hY : OnCirc A B Y) (x1 : X 1 < A 1) (y1 : Y 1 < A 1) (tX : turn V B X = 0) (tY : turn V B Y = 0) : X = Y := by
  rw [sixGoalInside_circIff h] at hX hY
  unfold turn at tX tY
  have hF' : B 1 - V 1 ≠ 0 := fun e => hF (by linarith)
  obtain ⟨c, hc⟩ : ∃ c, c = (B 0 - V 0) / (B 1 - V 1) := ⟨_, rfl⟩
  have eq : ∀ W : P, (B 0 - V 0) * (W 1 - V 1) - (B 1 - V 1) * (W 0 - V 0) = 0 → W 0 - B 0 = c * (W 1 - B 1) := fun W hW => by
    rw [hc]; field_simp; linear_combination -hW
  have eX := eq X tX
  have eY := eq Y tY
  have key : ∀ W : P, (W 0 - A 0) * (W 0 - B 0) + (W 1 - A 1) ^ 2 = 0 → W 1 < A 1 → W 0 - B 0 = c * (W 1 - B 1) → (c ^ 2 + 1) * (W 1 - B 1) = c * (A 0 - B 0) := fun W hW w1 eW => by
    have h2 : W 1 - B 1 ≠ 0 := fun e => by linarith
    refine mul_right_cancel₀ h2 ?_
    rw [h] at hW
    have : W 0 - A 0 = c * (W 1 - B 1) - (A 0 - B 0) := by linarith
    rw [this, eW] at hW
    linear_combination hW
  have k := (key X hX x1 eX).trans (key Y hY y1 eY).symm
  have h1 : X 1 - B 1 = Y 1 - B 1 := mul_left_cancel₀ (by positivity) k
  exact P_ext (by rw [h1] at eX; linarith) (by linarith)

/-- **No two passes**: on one circle over level places `z` is lower than `h` and on its side `-o`, and one round later lower than `h` and on the other side; `h` makes a short step at most. -/
theorem sixGoalInside_twice (_h : A 1 = B 1) (hX : OnCirc A B X) (hU : OnCirc A B U) (hY : OnCirc A B Y) (hV : OnCirc A B V) (x1 : X 1 < U 1) (u1 : U 1 < A 1) (y1 : Y 1 < V 1) (v1 : V 1 < A 1)
    (ho : o = 1 ∨ o = -1) (c1 : o * X 0 < o * U 0) (c2 : o * V 0 < o * Y 0) (hs : V 0 = U 0 ∨ |V 0 - U 0| < |X 0 - U 0| / 3) : False := by
  unfold OnCirc at hX hU hY hV
  have low : ∀ {W W' : P}, (W 0 - midX A B) ^ 2 + (W 1 - A 1) ^ 2 = radius A B ^ 2 → (W' 0 - midX A B) ^ 2 + (W' 1 - A 1) ^ 2 = radius A B ^ 2 → W 1 < W' 1 → W' 1 < A 1 →
      |W 0 - midX A B| < |W' 0 - midX A B| := fun {W W'} a b c d => by rw [← sq_lt_sq]; nlinarith
  have k1 := low hX hU x1 u1
  have k2 := low hY hV y1 v1
  generalize midX A B = M at k1 k2
  have k3 : ∀ x u y v : ℝ, |x - M| < |u - M| → |y - M| < |v - M| → x < u → v < y → (v = u ∨ |v - u| < |x - u| / 3) → False := fun x u y v k1 k2 c1 c2 hs => by
    have a1 : M < u := by
      by_contra h; push Not at h
      rw [abs_of_nonpos (by linarith : x - M ≤ 0), abs_of_nonpos (by linarith : u - M ≤ 0)] at k1; linarith
    have a2 : v < M := by
      by_contra h; push Not at h
      rw [abs_of_nonneg (by linarith : 0 ≤ y - M), abs_of_nonneg (by linarith : 0 ≤ v - M)] at k2; linarith
    rw [abs_of_pos (by linarith : 0 < u - M)] at k1
    have a3 := (abs_lt.1 k1).1
    rcases hs with hs | hs
    · linarith
    · rw [abs_of_neg (by linarith : x - u < 0)] at hs
      have := (abs_lt.1 hs).1
      linarith
  rcases ho with rfl | rfl
  · exact k3 _ _ _ _ k1 k2 (by linarith) (by linarith) hs
  · refine k3 (2 * M - X 0) (2 * M - U 0) (2 * M - Y 0) (2 * M - V 0) ?_ ?_ (by linarith) (by linarith) ?_
    · rw [show 2 * M - X 0 - M = -(X 0 - M) by ring, show 2 * M - U 0 - M = -(U 0 - M) by ring, abs_neg, abs_neg]; exact k1
    · rw [show 2 * M - Y 0 - M = -(Y 0 - M) by ring, show 2 * M - V 0 - M = -(V 0 - M) by ring, abs_neg, abs_neg]; exact k2
    · rw [show 2 * M - V 0 - (2 * M - U 0) = -(V 0 - U 0) by ring, show 2 * M - X 0 - (2 * M - U 0) = -(X 0 - U 0) by ring, abs_neg, abs_neg]
      exact hs.imp (fun h => by linarith) id

end Geometry

section Inner

variable {A B L R X : P} {s : ℝ}

/-- **The other end of the view is in the disc**: `X` is in the disc over `A`, `B` and on the circle over the level places `L`, `R`, and `L` hides `A`. -/
theorem sixGoalInside_inner (hl : A 1 = B 1) (hX : X 1 < A 1) (hab : (A 0 - X 0) * (B 0 - X 0) < 0) (s0 : 0 < s) (s1 : s < 1) (l0 : L 0 = X 0 + s * (A 0 - X 0)) (l1 : L 1 = X 1 + s * (A 1 - X 1))
    (lr : L 1 = R 1) (hD : InDisc A B X) (hC : OnCirc L R X) : InDisc A B R := by
  rw [sixGoalInside_circIff lr, l0, l1] at hC
  rw [sixGoalInside_discIff hl] at hD ⊢
  rw [← lr, l1]
  obtain ⟨a, ha⟩ : ∃ a, a = A 0 - X 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = B 0 - X 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = R 0 - X 0 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = A 1 - X 1 := ⟨_, rfl⟩
  have H0 : 0 < H := by linarith
  rw [← ha, ← hb] at hab
  rw [← ha, ← hH] at hC
  rw [← hH]
  have o1 : a * b + H ^ 2 ≤ 0 := by rw [ha, hb, hH]; nlinarith
  have c1 : a * w + s * H ^ 2 = 0 := by
    have : s * (a * w + s * H ^ 2) = 0 := by rw [hw]; linear_combination hC
    exact (mul_eq_zero.1 this).resolve_left s0.ne'
  have a2 : 0 < a ^ 2 := by
    have : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact lt_irrefl _ hab
    positivity
  have e : (R 0 - A 0) * (R 0 - B 0) + (X 1 + s * H - A 1) ^ 2 = (w - a) * (w - b) + (1 - s) ^ 2 * H ^ 2 := by rw [ha, hb, hw, hH]; ring
  rw [e]
  have e2 : a ^ 2 * ((w - a) * (w - b) + (1 - s) ^ 2 * H ^ 2) = (s * H ^ 2 + a ^ 2) * (s * H ^ 2 + a * b) + a ^ 2 * (1 - s) ^ 2 * H ^ 2 := by
    have h1 : a * w = - (s * H ^ 2) := by linarith
    have : a ^ 2 * ((w - a) * (w - b)) = (a * w - a ^ 2) * (a * w - a * b) := by ring
    rw [mul_add, this, h1]; ring
  have h2 : (s * H ^ 2 + a ^ 2) * (s * H ^ 2 + a * b) ≤ (s * H ^ 2 + a ^ 2) * ((s - 1) * H ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : (s * H ^ 2 + a ^ 2) * ((s - 1) * H ^ 2) + a ^ 2 * (1 - s) ^ 2 * H ^ 2 = - ((1 - s) * s * H ^ 2 * (H ^ 2 + a ^ 2)) := by ring
  have h4 : 0 ≤ (1 - s) * s * H ^ 2 * (H ^ 2 + a ^ 2) := by have := sub_pos.2 s1; positivity
  have h5 : a ^ 2 * ((w - a) * (w - b) + (1 - s) ^ 2 * H ^ 2) ≤ 0 := by rw [e2]; linarith
  by_contra h
  push Not at h
  have := mul_pos a2 h
  linarith

end Inner

/-! ## A robot that sees one full semicircle over the ends of its view -/

section Full

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f i j l r x y z : Fin n}

/-- **Off the circle only from a rational place**, in the frame of the robot `i` that sees one full semicircle. -/
theorem sixGoalInside_frame {q : Config n} {a b : Fin n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i)) (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst)) {X : P}
    (eX : midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = X) (hX : ¬ OnCirc (q a) (q b) X) : FiveSingleBlindRat (q a) (q b) (q i) := by
  have hA : ∀ y, ¬ Above (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, h4⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact absurd h.2 (not_lt.2 h4)
  have hLo : ∀ y, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, _, h5⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact h5 h.1
  unfold midRule5By at eX
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC] at eX
  unfold circleRule5By at eX
  rw [ite_eq_left (Or.inl hLo)] at eX
  have cO := (cp_low (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm hab hC hlt).1
  have cN := chart_n (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm
  have rat : 0 < (chart (viewAt (q a) (q b) (q i) (globalView col q i))).idx (chart (viewAt (q a) (q b) (q i) (globalView col q i))).me ∨
      0 < (chart (viewAt (q a) (q b) (q i) (globalView col q i))).code (chart (viewAt (q a) (q b) (q i) (globalView col q i))).me → FiveSingleBlindRat (q a) (q b) (q i) := fun h => by
    rw [idx_num cN, code_num cN] at h
    exact sixGoalUnseen_rat hm cO h
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => rw [h] at eX; exact absurd (eX ▸ hC) hX
  | project =>
    refine rat (Or.inr ?_)
    unfold act3 at h
    split_ifs at h with c1 c2 c3 c4 c5 c6
    all_goals first
      | exact Nat.pos_of_ne_zero (And.right (And.right (by assumption)))
      | (exfalso; unfold View.pack at h; split_ifs at h)
      | (exfalso; unfold lead3 leadTwo3 leadOne3 at h; split_ifs at h)
      | (exfalso; unfold follow3 at h; split_ifs at h)
      | (exfalso; unfold unled3 goIn3 at h; split_ifs at h)
  | jump r =>
    obtain ⟨g1, g2, -⟩ := act3_jump h
    exact rat (Or.inl (g1.1.1.2.2 g2.1.1 g2.1.2))
  | go v =>
    rw [h] at eX
    exfalso
    obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
    have hi : i ∈ Bod q a b := mem_bod.2 ⟨ia, ib, hC⟩
    have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
      rcases hall _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) with h | h | h
      · rw [h]; exact ca
      · rw [h]; exact cb
      · exact h.1
    have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
      by_cases e : j = i
      · rw [e]; exact hlt
      obtain ⟨j1, j2, j3⟩ := mem_bod.1 hj
      rcases hall _ (mem_vis.2 ⟨j, e, long_sees_circ hq hC si j3 e, rfl⟩) with h | h | h
      · exact absurd (hq h) j1
      · exact absurd (hq h) j2
      · exact h.2
    have eN : (viewAt (q a) (q b) (q i) (globalView col q i)).n = (Num q m a b).n := view_num hm hq hl hab hC si
    have H := reads_cv (col := col) hm hq hl hab hi si hlow
    have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 := fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
    rcases H.act_prot hm hN0 (bod_lt (q := q) hm ((cN.trans eN).trans (num_n hm))) h with h' | ⟨hT, -, -⟩
    · refine hX ?_
      rw [← eX]
      replace h' : v = cp (Num q m a b) (q a) (q b) (q i) := h'
      rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
      have hR := (radius_pos' hab).ne'
      have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) v = Program.unit (q a) (q b) (q i) := by
        rw [h']; exact bend_back hm _
      have : Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) v)) = q i := by
        rw [h3]
        refine P_ext ?_ ?_
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      exact (congrArg (OnCirc (q a) (q b)) this).mpr hC
    · have := (go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT).1
      rw [eX] at this
      exact hX this

/-- **A robot that sees one full semicircle over the ends `l`, `r` of its view**, in the plane: its step is short or it goes along the circle; and it leaves the circle only from a rational place. -/
theorem sixGoalInside_full (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p z) (n2 : ¬ Outer (-1) p z) (T : SixGoalCircleTo p z l r (step5 χ n m col τ s p z))
    (low : p z 1 < p l 1) (hC : OnCirc (p l) (p r) (p z)) (all : ∀ y, y ≠ z → SeesOpaque p z y → y ≠ l → y ≠ r → OnCirc (p l) (p r) (p y) ∧ p y 1 < p l 1)
    (hm : step5 χ n m col τ s p z ≠ p z) :
    ((∀ i, p i 0 ≠ p z 0 → |step5 χ n m col τ s p z 0 - p z 0| < |p i 0 - p z 0| / 3) ∨ OnCirc (p l) (p r) (step5 χ n m col τ s p z)) ∧
      (¬ OnCirc (p l) (p r) (step5 χ n m col τ s p z) → FiveSingleBlindRat (p l) (p r) (p z)) := by
  have hσ : z ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  have e1 : step5 χ n m col τ s p z = Program.flip (s z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)) := by
    rw [← dest5 (hs z)]; exact ite_eq_left hσ
  have hx : Program.flip (s z) (step5 χ n m col τ s p z) = rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) := by
    rw [e1]; exact Program.flip_flip (hs z) _
  have hq := fl_inj (hs z) hp
  have sv : ∀ i, SeesOpaque (fl (s z) p) z i ↔ SeesOpaque p z i := fun i => sees_flip (hs z) p z i
  have hT := fivePairRounds_mid (col := col) (hs z) hp n1 n2
  have k0 : ∀ i, fl (s z) p i = Program.flip (s z) (p i) := fun i => rfl
  have s0 : s z ≠ 0 := by rcases hs z with h | h <;> rw [h] <;> norm_num
  have sabs : |s z| = 1 := by rcases hs z with h | h <;> rw [h] <;> norm_num
  obtain ⟨a, b, hAB⟩ : ∃ a b, (s z = 1 ∧ a = l ∧ b = r) ∨ (s z = -1 ∧ a = r ∧ b = l) := by
    rcases hs z with h | h
    · exact ⟨l, r, Or.inl ⟨h, rfl, rfl⟩⟩
    · exact ⟨r, l, Or.inr ⟨h, rfl, rfl⟩⟩
  have mem : ∀ i, i ≠ z → SeesOpaque p z i → fl (s z) p i ∈ (globalView col (fl (s z) p) z).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have T1 := T.ll; have T2 := T.rr; have T3 := T.lev
  have sa : SeesOpaque p z a ∧ a ≠ z := by rcases hAB with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h]; exacts [⟨T.sl, T.nl⟩, ⟨T.sr, T.nr⟩]
  have sb : SeesOpaque p z b ∧ b ≠ z := by rcases hAB with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]; exacts [⟨T.sr, T.nr⟩, ⟨T.sl, T.nl⟩]
  have ca : s z * p a 0 < s z * p z 0 := by rcases hAB with ⟨h, h', -⟩ | ⟨h, h', -⟩ <;> rw [h, h'] <;> linarith
  have cb : s z * p z 0 < s z * p b 0 := by rcases hAB with ⟨h, -, h'⟩ | ⟨h, -, h'⟩ <;> rw [h, h'] <;> linarith
  have lab : p a 1 = p b 1 := by rcases hAB with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;> rw [h, h']; exacts [T3, T3.symm]
  have la : p a 1 = p l 1 := by rcases hAB with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h]; exact T3.symm
  have oa : ∀ y, y ≠ z → SeesOpaque p z y → s z * p a 0 < s z * p y 0 ∨ (p y 0 = p a 0 ∧ p a 1 ≤ p y 1) := fun y y1 y2 => by
    rcases hAB with ⟨h, h', -⟩ | ⟨h, h', -⟩ <;> rw [h, h']
    · exact (T.outl y y1 y2).imp (fun h => by linarith) id
    · exact (T.outr y y1 y2).imp (fun h => by linarith) id
  have ob : ∀ y, y ≠ z → SeesOpaque p z y → s z * p y 0 < s z * p b 0 ∨ (p y 0 = p b 0 ∧ p b 1 ≤ p y 1) := fun y y1 y2 => by
    rcases hAB with ⟨h, -, h'⟩ | ⟨h, -, h'⟩ <;> rw [h, h']
    · exact (T.outr y y1 y2).imp (fun h => by linarith) id
    · exact (T.outl y y1 y2).imp (fun h => by linarith) id
  have eL : leftEnd ((globalView col (fl (s z) p) z).image Prod.fst) = fl (s z) p a := by
    have hne : ((globalView col (fl (s z) p) z).image Prod.fst).Nonempty := ⟨_, mem a sa.2 sa.1⟩
    obtain ⟨h1, h2⟩ := left_mem hne
    obtain ⟨L, L1, L2, L3⟩ := mem_vis.1 h1
    have k1 := h2 _ (mem a sa.2 sa.1)
    have k2 := fun h => left_low (mem a sa.2 sa.1) h
    rw [← L3] at k1 k2 ⊢
    simp only [flip_zero', flip_one'] at k1 k2
    rcases oa L L1 ((sv L).1 L2) with h | ⟨h, h'⟩
    · exact absurd k1 (not_le.2 h)
    · rw [k0, k0, show p L = p a from P_ext h (le_antisymm (k2 (by rw [h])) h')]
  have eR : rightEnd ((globalView col (fl (s z) p) z).image Prod.fst) = fl (s z) p b := by
    have hne : ((globalView col (fl (s z) p) z).image Prod.fst).Nonempty := ⟨_, mem a sa.2 sa.1⟩
    obtain ⟨h1, h2⟩ := right_mem hne
    obtain ⟨L, L1, L2, L3⟩ := mem_vis.1 h1
    have k1 := h2 _ (mem b sb.2 sb.1)
    have k2 := fun h => right_low (mem b sb.2 sb.1) h
    rw [← L3] at k1 k2 ⊢
    simp only [flip_zero', flip_one'] at k1 k2
    rcases ob L L1 ((sv L).1 L2) with h | ⟨h, h'⟩
    · exact absurd k1 (not_le.2 h)
    · rw [k0, k0, show p L = p b from P_ext h (le_antisymm (k2 (by rw [h])) h')]
  have cv : ∀ y, OnCirc (fl (s z) p a) (fl (s z) p b) (Program.flip (s z) y) ↔ OnCirc (p l) (p r) y := fun y => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs z)]
    rcases hAB with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap T3.symm
  have rv : ∀ y, FiveSingleBlindRat (fl (s z) p a) (fl (s z) p b) (Program.flip (s z) y) ↔ FiveSingleBlindRat (p l) (p r) y := fun y => by
    rw [k0, k0, fiveQuiet_rat_flip (hs z)]
    rcases hAB with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_rat_swap T3.symm
  have hall : AllCirc (fl (s z) p a) (fl (s z) p b) ((globalView col (fl (s z) p) z).image Prod.fst) := fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a
    · left; rw [ka]
    by_cases kb : k = b
    · right; left; rw [kb]
    obtain ⟨h1, h2⟩ := all k k1 ((sv k).1 k2) (by rcases hAB with ⟨-, h, -⟩ | ⟨-, -, h⟩ <;> rw [← h] <;> assumption) (by rcases hAB with ⟨-, -, h⟩ | ⟨-, h, -⟩ <;> rw [← h] <;> assumption)
    exact Or.inr (Or.inr ⟨(cv _).2 h1, by simp only [flip_one']; rw [la]; exact h2⟩)
  have eX : midRule5By χ (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) (globalView col (fl (s z) p) z) ((globalView col (fl (s z) p) z).image Prod.fst) = Program.flip (s z) (step5 χ n m col τ s p z) := by
    rw [hx]; unfold rule5By; rw [ite_eq_right hT, eL, eR]
  have g1 : fl (s z) p a 1 = fl (s z) p b 1 := by simpa only [flip_one'] using lab
  have g2 : fl (s z) p a 0 < fl (s z) p b 0 := by simp only [flip_zero']; linarith
  have g3 : fl (s z) p z 1 < fl (s z) p a 1 := by simp only [flip_one']; rw [la]; exact low
  refine ⟨?_, fun h => (rv _).1 (sixGoalInside_frame (Fin.pos (col z)) hq g1 g2 sa.2.symm sb.2.symm g3 ((cv _).2 hC) hall eX fun h' => h ((cv _).1 h'))⟩
  rcases sixGoalUnseen_frame (Fin.pos (col z)) hq g1 g2 sa.2.symm sb.2.symm ((sv a).2 sa.1) ((sv b).2 sb.1) g3 ((cv _).2 hC) hall eX with M | M | ⟨M, -⟩
  · exact absurd (by rw [e1, ← hx, M]; exact Program.flip_flip (hs z) _) hm
  · left
    intro r hr'
    have h1 := FiveDistinct.horiz_all (col := col) hq (i := z) (r := r) (by simp only [flip_zero']; exact fun h => hr' (mul_left_cancel₀ s0 h))
    simp only [flip_zero', ← mul_sub, abs_mul, sabs, one_mul] at M h1
    linarith
  · exact Or.inr ((cv _).1 M)

/-- **What a robot `x` sees that moves and sees neither end**, seen from the side `o`: `k` and `r` are the ends of its view on the sides of `e` and `f`; `h` and `h'` hide `e` and `f` from it. -/
structure SixGoalInsideTo (o : ℝ) (p : Config n) (e f x k r h h' : Fin n) (y : P) : Prop where
  sk : SeesOpaque p x k
  sr : SeesOpaque p x r
  nk : k ≠ x
  nr : r ≠ x
  ck : o * p x 0 < o * p k 0
  cr : o * p r 0 < o * p x 0
  lev : p k 1 = p r 1
  outk : ∀ v, v ≠ x → SeesOpaque p x v → o * p v 0 < o * p k 0 ∨ (p v 0 = p k 0 ∧ p k 1 ≤ p v 1)
  outr : ∀ v, v ≠ x → SeesOpaque p x v → o * p r 0 < o * p v 0 ∨ (p v 0 = p r 0 ∧ p r 1 ≤ p v 1)
  nh : h ≠ x ∧ h ≠ e ∧ h ≠ f
  nh' : h' ≠ x ∧ h' ≠ e ∧ h' ≠ f
  sh : SeesOpaque p x h
  sh' : SeesOpaque p x h'
  B : StageInside.Between p x h e
  B' : StageInside.Between p x h' f
  ch : o * p x 0 < o * p h 0
  ch' : o * p h' 0 < o * p x 0
  lh : p x 1 < p h 1
  lh' : p x 1 < p h' 1
  kind : p x 1 = p k 1 ∨ (p x 1 < p k 1 ∧ InDisc (p k) (p r) (p x) ∧ (∀ v, v ≠ x → SeesOpaque p x v → v ≠ k → v ≠ r → p v 1 < p k 1) ∧
    (SixGoalCircleShort p x k r y ∨ (OnCirc (p k) (p r) (p x) ∧ (∀ v, v ≠ x → SeesOpaque p x v → v ≠ k → v ≠ r → OnCirc (p k) (p r) (p v)) ∧
      ((∀ i, p i 0 ≠ p x 0 → |y 0 - p x 0| < |p i 0 - p x 0| / 3) ∨ OnCirc (p k) (p r) y) ∧ (¬ OnCirc (p k) (p r) y → FiveSingleBlindRat (p k) (p r) (p x)))))

theorem sixGoalInside_to (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (xe : x ≠ e) (xf : x ≠ f) (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f)
    (hm : step5 χ n m col τ s p x ≠ p x) : ∃ k r h h', SixGoalInsideTo o p e f x k r h h' (step5 χ n m col τ s p x) := by
  have xl := H.low x xe xf
  obtain ⟨x1, x2⟩ := H.strict xe xf
  obtain ⟨n1, n2⟩ := mid_not_outer H xe xf
  obtain ⟨h, z1, z2, B, sh⟩ := StageInside.nearest hp na
  obtain ⟨h', z1', z2', B', sh'⟩ := StageInside.nearest hp nb
  have ch := sixGoalCircle_betweenCol B x2
  have ch' := sixGoalCircle_betweenCol (o := -o) B' (by linarith)
  have up : p x 1 < p h 1 := by obtain ⟨t, t0, t1, -, e1⟩ := B; rw [e1]; nlinarith
  have up' : p x 1 < p h' 1 := by obtain ⟨t, t0, t1, -, e1⟩ := B'; rw [e1, H.lev]; nlinarith
  have hf : h ≠ f := fun e => by rw [e] at ch; linarith [ch.1]
  have he' : h' ≠ e := fun e => by rw [e] at ch'; linarith [ch'.1]
  have kindOf : ∀ {l r : Fin n}, SixGoalCircleTo p x l r (step5 χ n m col τ s p x) → p x 1 = p l 1 ∨ (p x 1 < p l 1 ∧ InDisc (p l) (p r) (p x) ∧ (∀ v, v ≠ x → SeesOpaque p x v → v ≠ l → v ≠ r → p v 1 < p l 1) ∧
      (SixGoalCircleShort p x l r (step5 χ n m col τ s p x) ∨ (OnCirc (p l) (p r) (p x) ∧ (∀ v, v ≠ x → SeesOpaque p x v → v ≠ l → v ≠ r → OnCirc (p l) (p r) (p v)) ∧
        ((∀ i, p i 0 ≠ p x 0 → |step5 χ n m col τ s p x 0 - p x 0| < |p i 0 - p x 0| / 3) ∨ OnCirc (p l) (p r) (step5 χ n m col τ s p x)) ∧
          (¬ OnCirc (p l) (p r) (step5 χ n m col τ s p x) → FiveSingleBlindRat (p l) (p r) (p x))))) := fun {l r} T => by
    refine T.kind.imp id fun ⟨g1, g2, g3, g4⟩ => ⟨g1, g2, g3, ?_⟩
    by_cases hc : OnCirc (p l) (p r) (p x) → ∃ w, w ≠ x ∧ w ≠ l ∧ w ≠ r ∧ SeesOpaque p x w ∧ ¬ OnCirc (p l) (p r) (p w)
    · exact Or.inl (g4 hc)
    · push Not at hc
      obtain ⟨c1, c2⟩ := hc
      have F := sixGoalInside_full hp hs n1 n2 T g1 c1 (fun v v1 v2 v3 v4 => ⟨c2 v v1 v3 v4 v2, g3 v v1 v2 v3 v4⟩) hm
      exact Or.inr ⟨c1, fun v v1 v2 v3 v4 => c2 v v1 v3 v4 v2, F⟩
  rcases H.ho with rfl | rfl
  · obtain ⟨l, r, T⟩ := sixGoalCircle_view (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 ⟨h', z1', sh', by linarith [ch'.1]⟩ ⟨h, z1, sh, by linarith [ch.1]⟩ ⟨h, z1, sh, up⟩ hm
    have T1 := T.ll; have T2 := T.rr
    refine ⟨r, l, h, h', T.sr, T.sl, T.nr, T.nl, by linarith, by linarith, T.lev.symm, fun v v1 v2 => (T.outr v v1 v2).imp (fun h => by linarith) id, fun v v1 v2 => (T.outl v v1 v2).imp (fun h => by linarith) id,
      ⟨z1, z2, hf⟩, ⟨z1', he', z2'⟩, sh, sh', B, B', ch.1, by linarith [ch'.1], up, up', ?_⟩
    have cs := fun y => fiveEndlessRun_circ_swap (Y := y) T.lev
    refine (kindOf T).imp (fun h => h.trans T.lev) fun ⟨g1, g2, g3, g4⟩ => ⟨by rw [← T.lev]; exact g1, (fiveQuiet_disc_swap T.lev).1 g2, fun v v1 v2 v3 v4 => by rw [← T.lev]; exact g3 v v1 v2 v4 v3, ?_⟩
    exact g4.imp (fun h => h.swap T.lev) fun ⟨d1, d2, d3, d4⟩ => ⟨(cs _).1 d1, fun v v1 v2 v3 v4 => (cs _).1 (d2 v v1 v2 v4 v3), d3.imp id (cs _).1, fun h => (fiveQuiet_rat_swap T.lev).1 (d4 fun h' => h ((cs _).1 h'))⟩
  · obtain ⟨l, r, T⟩ := sixGoalCircle_view (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 ⟨h, z1, sh, by linarith [ch.1]⟩ ⟨h', z1', sh', by linarith [ch'.1]⟩ ⟨h, z1, sh, up⟩ hm
    have T1 := T.ll; have T2 := T.rr
    exact ⟨l, r, h, h', T.sl, T.sr, T.nl, T.nr, by linarith, by linarith, T.lev, fun v v1 v2 => (T.outl v v1 v2).imp (fun h => by linarith) id, fun v v1 v2 => (T.outr v v1 v2).imp (fun h => by linarith) id,
      ⟨z1, z2, hf⟩, ⟨z1', he', z2'⟩, sh, sh', B, B', ch.1, by linarith [ch'.1], up, up', kindOf T⟩

end Full

/-! ## A robot that sees neither end makes a short step -/

section Hidden

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b c e f g h h' i j k l r x z A : Fin n} {y : P}

theorem sixGoalInside_opp (H : Pair o p e f) (xe : x ≠ e) (xf : x ≠ f) : (p e 0 - p x 0) * (p f 0 - p x 0) < 0 := by
  obtain ⟨h1, h2⟩ := H.strict xe xf
  rcases H.ho with rfl | rfl <;> nlinarith

/-- **Not both ends of the view are hiders of the ends** if the one on the side of `f` is the robot outside. -/
theorem SixGoalInsideTo.apart (T : SixGoalInsideTo o p e f x k r h h' y) (H : Pair o p e f) (hp : Function.Injective p) (xe : x ≠ e) (xf : x ≠ f) (out : ¬ InDisc (p e) (p f) (p z))
    (kh : k = h) (rh : r = h') (rz : r = z) : False := by
  subst kh rh rz
  obtain ⟨g1, g2, -⟩ := T.kind.resolve_left T.lh.ne
  obtain ⟨t, t0, t1, a0, a1⟩ := T.B
  obtain ⟨t', t0', t1', b0, b1⟩ := T.B'
  have D := (sixGoalInside_homothety H.lev.symm (H.low x xe xf) t0 t1 a0 a1 b0 b1 T.lev g2).1
  exact out (seg_in D (le_of_eq (circ_ends H.lev.symm).2) (hp.ne xf) t0' t1' b0 b1).1

/-- **The step of a robot that sees neither end is short**: `x` has one robot `A` on the side of `e`, and of any two robots on the side of `f` one is the robot `z` outside the disc. -/
theorem SixGoalInsideTo.short (T : SixGoalInsideTo o p e f x k r h h' y) (H : Pair o p e f) (hp : Function.Injective p) (xe : x ≠ e) (xf : x ≠ f) (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f)
    (out : ¬ InDisc (p e) (p f) (p z)) (up : ∀ v, v ≠ e → v ≠ f → o * p x 0 < o * p v 0 → v = A)
    (dn : ∀ v w, v ≠ e → v ≠ f → w ≠ e → w ≠ f → o * p v 0 < o * p x 0 → o * p w 0 < o * p x 0 → v ≠ w → v = z ∨ w = z)
    (sz : InDisc (p e) (p f) (p x) → SeesOpaque p x z ∨ ∀ l, l ≠ z → l ≠ e → l ≠ f → ¬ StageInside.Between p x l f) : ∀ i, p i 0 ≠ p x 0 → |y 0 - p x 0| < |p i 0 - p x 0| / 3 := by
  have ke : k ≠ e := fun h => na (h ▸ T.sk)
  have kf : k ≠ f := fun h => nb (h ▸ T.sk)
  have re : r ≠ e := fun h => na (h ▸ T.sr)
  have rf' : r ≠ f := fun h => nb (h ▸ T.sr)
  have kh : k = h := (up k ke kf T.ck).trans (up h T.nh.2.1 T.nh.2.2 T.ch).symm
  subst kh
  obtain ⟨g1, g2, g3, g4⟩ := T.kind.resolve_left T.lh.ne
  rcases g4 with g4 | ⟨d1, d2, d3, -⟩
  · exact g4.short
  exfalso
  have xl := H.low x xe xf
  obtain ⟨t, t0, t1, a0, a1⟩ := T.B
  obtain ⟨t', t0', t1', b0, b1⟩ := T.B'
  have cf := le_of_eq (circ_ends H.lev.symm).2
  obtain ⟨cA, cB⟩ := circ_ends (q := p) T.lev
  have opp := sixGoalInside_opp H xe xf
  by_cases rh : r = h'
  · subst rh
    obtain ⟨D, D'⟩ := sixGoalInside_homothety H.lev.symm xl t0 t1 a0 a1 b0 b1 T.lev g2
    have key : SeesOpaque p x z → False := fun hz => by
      by_cases zx : z = x
      · exact out (zx ▸ D)
      by_cases zk : z = k
      · exact out (D' d1 _ (zk ▸ cA))
      by_cases zr : z = r
      · exact out (D' d1 _ (zr ▸ cB))
      exact out (D' d1 _ (d2 z zx hz zk zr))
    rcases sz D with hz | hz
    · exact key hz
    · by_cases rz : r = z
      · exact key (rz ▸ T.sr)
      · exact hz r rz re rf' T.B'
  · by_cases D : InDisc (p e) (p f) (p x)
    · rcases dn r h' re rf' T.nh'.2.1 T.nh'.2.2 T.cr T.ch' rh with rfl | rfl
      · exact out (sixGoalInside_inner H.lev.symm xl opp t0 t1 a0 a1 T.lev D d1)
      · exact out (seg_in D cf (hp.ne xf) t0' t1' b0 b1).1
    · have hk : h' ≠ k := fun h => by have h1 := T.ch'; have h2 := T.ck; rw [h] at h1; linarith
      exact sixGoalInside_loose H.lev.symm xl opp t0 a0 a1 t0' b0 b1 T.lev (g3 h' T.nh'.1 T.sh' hk (Ne.symm rh)) D d1 (d2 h' T.nh'.1 T.sh' hk (Ne.symm rh))

end Hidden

/-! ## Rounds after a round with the three others on the circle -/

section After

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b c e f g h i j k l r x z : Fin n} {y : P}

/-- A step to `y` that is short against the columns of all robots, or none. -/
def SixGoalInsideNear (p : Config n) (j : Fin n) (y : P) : Prop := y = p j ∨ ∀ i, p i 0 ≠ p j 0 → |y 0 - p j 0| < |p i 0 - p j 0| / 3

theorem sixGoalInside_order (ho : o = 1 ∨ o = -1) (hi : SixGoalInsideNear p i (q i)) (hj : SixGoalInsideNear p j (q j)) (h : o * p i 0 < o * p j 0) : o * q i 0 < o * q j 0 := by
  have h' : p j 0 ≠ p i 0 := fun e => by rw [e] at h; exact lt_irrefl _ h
  exact sixGoalCircle_order ho h (hi.imp (fun h => by rw [h]) fun h => h j h') (hj.imp (fun h => by rw [h]) fun h => h i h'.symm)

/-- **Four robots between the ends**, `z` outside the disc. -/
structure SixGoalInsideBase (o : ℝ) (p : Config n) (e f z a b c : Fin n) : Prop where
  pair : Pair o p e f
  zi : z ≠ e ∧ z ≠ f
  ai : a ≠ e ∧ a ≠ f
  bi : b ≠ e ∧ b ≠ f
  ci : c ≠ e ∧ c ≠ f
  all : ∀ j, j ≠ e → j ≠ f → j = z ∨ j = a ∨ j = b ∨ j = c
  out : ¬ InDisc (p e) (p f) (p z)
  az : a ≠ z
  bz : b ≠ z
  cz : c ≠ z
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

/-- **A round in which the ends and `z` rest.** -/
structure SixGoalInsideRound (χ : Choice) (col : Fin n → Fin m) (τ : Set (Fin n)) (s : Fin n → ℝ) (o : ℝ) (p q : Config n) (e f z : Fin n) : Prop where
  hp : Function.Injective p
  hq : Function.Injective q
  hs : ∀ i, s i = 1 ∨ s i = -1
  pair : Pair o q e f
  ee : q e = p e
  ef : q f = p f
  zz : q z = p z
  es : q = step5 χ n m col τ s p

theorem SixGoalInsideRound.swap (R : SixGoalInsideRound χ col τ s o p q e f z) : SixGoalInsideRound χ col τ s (-o) p q f e z := ⟨R.hp, R.hq, R.hs, Pair.swap R.pair, R.ef, R.ee, R.zz, R.es⟩

namespace SixGoalInsideBase

variable (S : SixGoalInsideBase o p e f z a b c)
include S

theorem swap : SixGoalInsideBase (-o) p f e z a b c :=
  ⟨Pair.swap S.pair, S.zi.symm, S.ai.symm, S.bi.symm, S.ci.symm, fun j h h' => S.all j h' h, fun h => S.out ((fiveQuiet_disc_swap S.pair.lev).1 h), S.az, S.bz, S.cz, S.ab, S.ac, S.bc⟩

theorem ba : SixGoalInsideBase o p e f z b a c :=
  ⟨S.pair, S.zi, S.bi, S.ai, S.ci, fun j h h' => by have := S.all j h h'; clear * - this; tauto, S.out, S.bz, S.az, S.cz, S.ab.symm, S.bc, S.ac⟩

theorem cb : SixGoalInsideBase o p e f z a c b :=
  ⟨S.pair, S.zi, S.ai, S.ci, S.bi, fun j h h' => by have := S.all j h h'; clear * - this; tauto, S.out, S.az, S.cz, S.bz, S.ac, S.ab, S.bc.symm⟩

theorem next (R : SixGoalInsideRound χ col τ s o p q e f z) : SixGoalInsideBase o q e f z a b c :=
  ⟨R.pair, S.zi, S.ai, S.bi, S.ci, S.all, by rw [R.ee, R.ef, R.zz]; exact S.out, S.az, S.bz, S.cz, S.ab, S.ac, S.bc⟩

/-- Who has nobody in the columns from its own to that of `j` sees `j`. -/
theorem sees (hp : Function.Injective p) (ie : i ≠ e) (jf : i ≠ f) (hij : o * p i 0 ≤ o * p j 0) (no : ∀ l, l ≠ e → l ≠ f → l ≠ i → l ≠ j → o * p i 0 ≤ o * p l 0 → o * p l 0 ≤ o * p j 0 → False) :
    SeesOpaque p i j := by
  by_contra hn
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp S.pair (S.pair.low i ie jf) hn
  obtain ⟨h1, h2⟩ := sixGoalUnseen_weak B hij
  exact no l le lf l1 l2 h1 h2

/-- The same with strict columns. -/
theorem seesCol (hp : Function.Injective p) (ie : i ≠ e) (jf : i ≠ f) (hij : o * p i 0 < o * p j 0) (no : ∀ l, l ≠ e → l ≠ f → l ≠ i → l ≠ j → o * p i 0 < o * p l 0 → o * p l 0 < o * p j 0 → False) :
    SeesOpaque p i j := by
  by_contra hn
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp S.pair (S.pair.low i ie jf) hn
  obtain ⟨h1, h2⟩ := sixGoalCircle_betweenCol B hij
  exact no l le lf l1 l2 h1 h2

/-- The robot next to the end `e` has no reason to sink. -/
theorem noReason (ie : i ≠ e) (jf : i ≠ f) (top : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * p v 0 < o * p i 0) : ¬ FiveQuietReason p i := by
  have hs := S.pair.strict ie jf
  have lo := S.pair.low i ie jf
  have tp : ∀ v, o * p i 0 < o * p v 0 → v = e := fun v hv => by
    by_contra ve
    by_cases vf : v = f
    · rw [vf] at hv; linarith
    by_cases vi : v = i
    · rw [vi] at hv; linarith
    linarith [top v ve vf vi]
  rintro (⟨v, vb, -, v0, -⟩ | ⟨v, v', -, -, l1, l2, v0, v1⟩)
  · have v0' : o * p v 0 = o * p i 0 := by rw [v0]
    by_cases ve : v = e
    · rw [ve] at v0'; linarith
    by_cases vf : v = f
    · rw [vf] at v0'; linarith
    linarith [top v ve vf vb]
  · rcases S.pair.ho with rfl | rfl
    · have := tp v' (by linarith); rw [this] at l2; linarith
    · have := tp v (by linarith); rw [this] at l1; linarith

/-- The robot next to the end `e` sees `e`. -/
theorem topSees (hp : Function.Injective p) (ie : i ≠ e) (jf : i ≠ f) (top : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * p v 0 < o * p i 0) : SeesOpaque p i e :=
  S.seesCol hp ie jf (S.pair.strict ie jf).2 fun l le lf li _ h1 _ => by linarith [top l le lf li]

/-- **The move of the robot next to the end `e`**, for every choice: near and in the disc; or it is on the circle and so is everybody in its sight. -/
theorem top (hχ : Chooser χ) (R : SixGoalInsideRound χ col τ s o p q e f z) (ie : i ≠ e) (jf : i ≠ f) (top : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * p v 0 < o * p i 0) (D : InDisc (p e) (p f) (p i)) :
    (SixGoalInsideNear p i (q i) ∧ InDisc (p e) (p f) (q i)) ∨ (OnCirc (p e) (p f) (p i) ∧ (∀ k, k ≠ e → k ≠ f → k ≠ i → SeesOpaque p i k → OnCirc (p e) (p f) (p k)) ∧ OnCirc (p e) (p f) (q i)) := by
  by_cases hm : q i = p i
  · exact Or.inl ⟨Or.inl hm, by rw [hm]; exact D⟩
  have es := R.es
  rw [es] at hm ⊢
  rcases sixGoalUnseen_kind hχ R.hp S.pair R.hs ie jf (Or.inl (S.topSees R.hp ie jf top)) hm with ⟨-, -, M⟩ | ⟨h1, h2, h3, h4 | ⟨h4, -⟩⟩
  · refine Or.inl ⟨Or.inr M.short, ?_⟩
    rcases M.kind with ⟨-, -, h2 | h2⟩ | ⟨-, h2, -⟩
    exacts [le_of_eq h2, absurd h2.1 (S.noReason ie jf top), h2]
  · exact Or.inl ⟨Or.inr h4, h3⟩
  · exact Or.inr ⟨h1, h2, h4⟩

/-- **The move of a robot of the circle that sees `z` and an end**, for every choice. -/
theorem seer (hχ : Chooser χ) (R : SixGoalInsideRound χ col τ s o p q e f z) (ie : i ≠ e) (jf : i ≠ f) (iz : i ≠ z) (so : SeesOpaque p i e ∨ SeesOpaque p i f) (sz : SeesOpaque p i z)
    (hC : OnCirc (p e) (p f) (p i)) : q i = p i ∨ (SixGoalCircleMove p e f z i (q i) ∧ q i 0 ≠ p i 0) := by
  by_cases hm : q i = p i
  · exact Or.inl hm
  · have es := R.es
    rw [es] at hm ⊢; exact Or.inr (sixGoalUnseen_mover hχ R.hp S.pair R.hs ie jf iz S.zi S.out so sz (fun h => absurd hC h) hm)

/-- A robot of the circle sees both ends if the others are on the circle. -/
theorem onSees (hp : Function.Injective p) (ie : i ≠ e) (jf : i ≠ f) (hC : OnCirc (p e) (p f) (p i)) (on : ∀ v, v ≠ e → v ≠ f → v ≠ i → InDisc (p e) (p f) (p v) → OnCirc (p e) (p f) (p v)) :
    SeesOpaque p i e ∧ SeesOpaque p i f := by
  obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
  constructor <;> by_contra hn <;> obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp S.pair (S.pair.low i ie jf) hn
  · obtain ⟨d1, d2⟩ := SixGoalUnseenState.inside hp (le_of_eq hC) (le_of_eq ce) ie B
    exact d2 (on l le lf l1 d1)
  · obtain ⟨d1, d2⟩ := SixGoalUnseenState.inside hp (le_of_eq hC) (le_of_eq cf) jf B
    exact d2 (on l le lf l1 d1)

end SixGoalInsideBase

/-- **All three others on the circle.** -/
structure SixGoalInsideOn (o : ℝ) (p : Config n) (e f z a b c : Fin n) : Prop extends SixGoalInsideBase o p e f z a b c where
  onA : OnCirc (p e) (p f) (p a)
  onB : OnCirc (p e) (p f) (p b)
  onC : OnCirc (p e) (p f) (p c)

/-- **`z` at the side of `f`** of all others; `a`, next to it, is on the circle, and `c`, next to `e`, is in the disc. -/
structure SixGoalInsideSide (o : ℝ) (p : Config n) (e f z a b c : Fin n) : Prop extends SixGoalInsideBase o p e f z a b c where
  c1 : o * p z 0 ≤ o * p a 0
  c2 : o * p a 0 < o * p b 0
  c3 : o * p b 0 < o * p c 0
  onA : OnCirc (p e) (p f) (p a)
  inC : InDisc (p e) (p f) (p c)

/-- **`z` between `a` and `b`, `c`**; `a` does not hide `f` from it, or `b` is on the circle and does not hide `e` from it. -/
structure SixGoalInsideMid (o : ℝ) (p : Config n) (e f z a b c : Fin n) : Prop extends SixGoalInsideBase o p e f z a b c where
  c1 : o * p a 0 < o * p z 0
  c2 : o * p z 0 < o * p b 0
  c3 : o * p b 0 < o * p c 0
  onA : OnCirc (p e) (p f) (p a)
  inC : InDisc (p e) (p f) (p c)
  alt : turn (p f) (p a) (p z) ≠ 0 ∨ (OnCirc (p e) (p f) (p b) ∧ turn (p e) (p b) (p z) ≠ 0)

/-- **The places after a round with all three others on the circle**, up to the next move of `z`. -/
def SixGoalInsideDone (o : ℝ) (p : Config n) (e f z : Fin n) : Prop :=
  ∃ a b c, SixGoalInsideOn o p e f z a b c ∨ SixGoalInsideSide o p e f z a b c ∨ SixGoalInsideSide (-o) p f e z a b c ∨ SixGoalInsideMid o p e f z a b c ∨ SixGoalInsideMid (-o) p f e z a b c

theorem SixGoalInsideOn.swap (S : SixGoalInsideOn o p e f z a b c) : SixGoalInsideOn (-o) p f e z a b c := by
  have cs := fun y => fiveEndlessRun_circ_swap (Y := y) S.pair.lev.symm
  exact ⟨S.toSixGoalInsideBase.swap, (cs _).1 S.onA, (cs _).1 S.onB, (cs _).1 S.onC⟩

theorem SixGoalInsideDone.swap (S : SixGoalInsideDone o p e f z) : SixGoalInsideDone (-o) p f e z := by
  obtain ⟨a, b, c, S | S | S | S | S⟩ := S
  · exact ⟨a, b, c, Or.inl S.swap⟩
  · exact ⟨a, b, c, Or.inr (Or.inr (Or.inl (by rwa [neg_neg])))⟩
  · exact ⟨a, b, c, Or.inr (Or.inl S)⟩
  · exact ⟨a, b, c, Or.inr (Or.inr (Or.inr (Or.inr (by rwa [neg_neg]))))⟩
  · exact ⟨a, b, c, Or.inr (Or.inr (Or.inr (Or.inl S)))⟩

/-- **The round of a place with `z` at the side**, put together. -/
theorem sixGoalInside_put (S : SixGoalInsideBase o p e f z a b c) (R : SixGoalInsideRound χ col τ s o p q e f z) (c1 : o * p z 0 ≤ o * p a 0) (c2 : o * p a 0 < o * p b 0) (c3 : o * p b 0 < o * p c 0)
    (onA : OnCirc (p e) (p f) (p a)) (MA : q a = p a ∨ (SixGoalCircleMove p e f z a (q a) ∧ q a 0 ≠ p a 0)) (sB : SixGoalInsideNear p b (q b)) (sC : SixGoalInsideNear p c (q c))
    (inC : InDisc (p e) (p f) (q c)) : SixGoalInsideDone o q e f z := by
  have ho := S.pair.ho
  have sA : SixGoalInsideNear p a (q a) := MA.imp id fun h => h.1.short
  have sZ : SixGoalInsideNear p z (q z) := Or.inl R.zz
  have onA' : OnCirc (q e) (q f) (q a) := by
    rw [R.ee, R.ef]; rcases MA with h | h
    · rw [h]; exact onA
    · exact h.1.circ
  have inC' : InDisc (q e) (q f) (q c) := by rw [R.ee, R.ef]; exact inC
  have d2 := sixGoalInside_order ho sA sB c2
  have d3 := sixGoalInside_order ho sB sC c3
  have d4 := sixGoalInside_order ho sZ sB (lt_of_le_of_lt c1 c2)
  refine ⟨a, b, c, ?_⟩
  by_cases d1 : o * q z 0 ≤ o * q a 0
  · exact Or.inr (Or.inl ⟨S.next R, d1, d2, d3, onA', inC'⟩)
  · push Not at d1
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨S.next R, d1, d4, d3, onA', inC', Or.inl ?_⟩)))
    rcases MA with h | ⟨M, -⟩
    · rw [h, R.zz] at d1; linarith
    · have := M.off f z S.ai.2.symm S.az.symm S.zi.2.symm M.sf M.sz
      rw [R.ef, R.zz]; intro h; apply this; unfold turn at h ⊢; linarith

theorem SixGoalInsideSide.next (hχ : Chooser χ) (S : SixGoalInsideSide o p e f z a b c) (R : SixGoalInsideRound χ col τ s o p q e f z) (no : ¬ SixGoalInsideOn o p e f z a b c) :
    SixGoalInsideDone o q e f z := by
  have B := S.toSixGoalInsideBase
  have hp := R.hp
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  obtain ⟨-, cf⟩ := circ_ends S.pair.lev.symm
  have af : SeesOpaque p a f := by
    by_contra hn
    obtain ⟨l, le, lf, l1, l2, Bt⟩ := sixGoalCircle_hider hp S.pair (S.pair.low a S.ai.1 S.ai.2) hn
    have := (sixGoalCircle_betweenCol (o := -o) Bt (by linarith [(S.pair.strict S.ai.1 S.ai.2).1])).1
    rcases S.all l le lf with rfl | rfl | rfl | rfl
    exacts [S.out (SixGoalUnseenState.inside hp (le_of_eq S.onA) (le_of_eq cf) S.ai.2 Bt).1, l1 rfl, by linarith, by linarith]
  have az : SeesOpaque p a z := StageInside.sees_symm (B.sees hp S.zi.1 S.zi.2 c1 fun l le lf l1 l2 h1 h2 => by
    rcases S.all l le lf with rfl | rfl | rfl | rfl
    exacts [l1 rfl, l2 rfl, by linarith, by linarith])
  have MA := B.seer hχ R S.ai.1 S.ai.2 S.az (Or.inr af) az S.onA
  have bc : SeesOpaque p b c := B.seesCol hp S.bi.1 S.bi.2 c3 fun l le lf l1 l2 h1 h2 => by
    rcases S.all l le lf with rfl | rfl | rfl | rfl
    exacts [by linarith, by linarith, l1 rfl, l2 rfl]
  have TC := (B.top hχ R S.ci.1 S.ci.2 (fun v ve vf vc => by rcases S.all v ve vf with rfl | rfl | rfl | rfl; exacts [by linarith, by linarith, by linarith, absurd rfl vc]) S.inC).resolve_right
    fun ⟨h1, h2, _⟩ => no ⟨B, S.onA, h2 b S.bi.1 S.bi.2 S.bc (StageInside.sees_symm bc), h1⟩
  refine sixGoalInside_put B R c1 c2 c3 S.onA MA ?_ TC.1 TC.2
  by_cases hm : q b = p b
  · exact Or.inl hm
  right
  have es := R.es
  rw [es] at hm ⊢
  by_cases so : SeesOpaque p b e ∨ SeesOpaque p b f
  · rcases sixGoalUnseen_kind hχ hp S.pair R.hs S.bi.1 S.bi.2 so hm with ⟨-, -, M⟩ | ⟨h1, h2, -⟩
    · exact M.short
    · exact absurd ⟨B, S.onA, h1, h2 c S.ci.1 S.ci.2 S.bc.symm bc⟩ no
  · obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, r, h, h', T⟩ := sixGoalInside_to hχ hp S.pair R.hs S.bi.1 S.bi.2 na nb hm
    refine T.short (A := c) (z := z) S.pair hp S.bi.1 S.bi.2 na nb S.out (fun v ve vf hv => ?_) (fun v w ve vf we wf hv hw vw => ?_) fun D => Or.inr fun l lz le lf Bt => ?_
    · rcases S.all v ve vf with rfl | rfl | rfl | rfl
      exacts [by linarith, by linarith, by linarith, rfl]
    · rcases S.all v ve vf with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases S.all w we wf with rfl | rfl | rfl | rfl
        exacts [Or.inr rfl, absurd rfl vw, by linarith, by linarith]
      · linarith
      · linarith
    · have := (sixGoalCircle_betweenCol (o := -o) Bt (by linarith [(S.pair.strict S.bi.1 S.bi.2).1])).1
      rcases S.all l le lf with rfl | rfl | rfl | rfl
      exacts [lz rfl, (SixGoalUnseenState.inside hp D (le_of_eq cf) S.bi.2 Bt).2 S.onA, by linarith, by linarith]

theorem SixGoalInsideMid.next (hχ : Chooser χ) (S : SixGoalInsideMid o p e f z a b c) (R : SixGoalInsideRound χ col τ s o p q e f z) (no : ¬ SixGoalInsideOn o p e f z a b c) :
    SixGoalInsideDone o q e f z := by
  have B := S.toSixGoalInsideBase
  have hp := R.hp
  have ho := S.pair.ho
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  obtain ⟨-, cf⟩ := circ_ends S.pair.lev.symm
  have af : SeesOpaque p a f := by
    by_contra hn
    obtain ⟨l, le, lf, l1, l2, Bt⟩ := sixGoalCircle_hider hp S.pair (S.pair.low a S.ai.1 S.ai.2) hn
    have := (sixGoalCircle_betweenCol (o := -o) Bt (by linarith [(S.pair.strict S.ai.1 S.ai.2).1])).1
    rcases S.all l le lf with rfl | rfl | rfl | rfl
    exacts [by linarith, l1 rfl, by linarith, by linarith]
  have az : SeesOpaque p a z := B.seesCol hp S.ai.1 S.ai.2 c1 fun l le lf l1 l2 h1 h2 => by
    rcases S.all l le lf with rfl | rfl | rfl | rfl
    exacts [l2 rfl, l1 rfl, by linarith, by linarith]
  have bz : SeesOpaque p b z := StageInside.sees_symm (B.seesCol hp S.zi.1 S.zi.2 c2 fun l le lf l1 l2 h1 h2 => by
    rcases S.all l le lf with rfl | rfl | rfl | rfl
    exacts [l1 rfl, by linarith, l2 rfl, by linarith])
  have MA := B.seer hχ R S.ai.1 S.ai.2 S.az (Or.inr af) az S.onA
  have bc : SeesOpaque p b c := B.seesCol hp S.bi.1 S.bi.2 c3 fun l le lf l1 l2 h1 h2 => by
    rcases S.all l le lf with rfl | rfl | rfl | rfl
    exacts [by linarith, by linarith, l1 rfl, l2 rfl]
  have TC := (B.top hχ R S.ci.1 S.ci.2 (fun v ve vf vc => by rcases S.all v ve vf with rfl | rfl | rfl | rfl; exacts [by linarith, by linarith, by linarith, absurd rfl vc]) S.inC).resolve_right
    fun ⟨h1, h2, _⟩ => no ⟨B, S.onA, h2 b S.bi.1 S.bi.2 S.bc (StageInside.sees_symm bc), h1⟩
  have sB : SixGoalInsideNear p b (q b) := by
    by_cases hm : q b = p b
    · exact Or.inl hm
    right
    have es := R.es
    rw [es] at hm ⊢
    by_cases so : SeesOpaque p b e ∨ SeesOpaque p b f
    · rcases sixGoalUnseen_kind hχ hp S.pair R.hs S.bi.1 S.bi.2 so hm with ⟨-, -, M⟩ | ⟨h1, h2, -⟩
      · exact M.short
      · exact absurd (le_of_eq (h2 z S.zi.1 S.zi.2 S.bz.symm bz)) S.out
    · obtain ⟨na, nb⟩ := not_or.1 so
      obtain ⟨k, r, h, h', T⟩ := sixGoalInside_to hχ hp S.pair R.hs S.bi.1 S.bi.2 na nb hm
      refine T.short (A := c) (z := z) S.pair hp S.bi.1 S.bi.2 na nb S.out (fun v ve vf hv => ?_) (fun v w ve vf we wf hv hw vw => ?_) fun D => Or.inl bz
      · rcases S.all v ve vf with rfl | rfl | rfl | rfl
        exacts [by linarith, by linarith, by linarith, rfl]
      · rcases S.all v ve vf with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · rcases S.all w we wf with rfl | rfl | rfl | rfl
          exacts [Or.inr rfl, absurd rfl vw, by linarith, by linarith]
        · linarith
        · linarith
  have sA : SixGoalInsideNear p a (q a) := MA.imp id fun h => h.1.short
  have sZ : SixGoalInsideNear p z (q z) := Or.inl R.zz
  have E := R.ee; have F := R.ef; have Z := R.zz
  refine ⟨a, b, c, Or.inr (Or.inr (Or.inr (Or.inl ⟨B.next R, sixGoalInside_order ho sA sZ c1, sixGoalInside_order ho sZ sB c2, sixGoalInside_order ho sB TC.1 c3, ?_, by rw [E, F]; exact TC.2, ?_⟩)))⟩
  · rw [E, F]; rcases MA with h | h
    · rw [h]; exact S.onA
    · exact h.1.circ
  rw [E, F, Z]
  rcases MA with h | ⟨M, -⟩
  swap
  · left
    have := M.off f z S.ai.2.symm S.az.symm S.zi.2.symm M.sf M.sz
    intro h; apply this; unfold turn at h ⊢; linarith
  rcases S.alt with h1 | ⟨h1, h2⟩
  · left; rw [h]; exact h1
  right
  have bf : SeesOpaque p b f := by
    by_contra hn
    obtain ⟨l, le, lf, l1, l2, Bt⟩ := sixGoalCircle_hider hp S.pair (S.pair.low b S.bi.1 S.bi.2) hn
    have := (sixGoalCircle_betweenCol (o := -o) Bt (by linarith [(S.pair.strict S.bi.1 S.bi.2).1])).1
    obtain ⟨i1, i2⟩ := SixGoalUnseenState.inside hp (le_of_eq h1) (le_of_eq cf) S.bi.2 Bt
    rcases S.all l le lf with rfl | rfl | rfl | rfl
    exacts [S.out i1, i2 S.onA, l1 rfl, by linarith]
  rcases B.seer hχ R S.bi.1 S.bi.2 S.bz (Or.inr bf) bz h1 with h' | ⟨M, -⟩
  · rw [h']; exact ⟨h1, h2⟩
  · refine ⟨M.circ, ?_⟩
    have := M.off e z S.bi.1.symm S.bz.symm S.zi.1.symm M.se M.sz
    intro h; apply this; unfold turn at h ⊢; linarith

/-- The round of three robots of the circle in the order `a`, `b`, `c` with `z` not beyond `b`. -/
theorem SixGoalInsideOn.sorted (hχ : Chooser χ) (S : SixGoalInsideOn o p e f z a b c) (R : SixGoalInsideRound χ col τ s o p q e f z) (c2 : o * p a 0 < o * p b 0) (c3 : o * p b 0 < o * p c 0)
    (c1 : o * p z 0 ≤ o * p b 0) : SixGoalInsideDone o q e f z := by
  have B := S.toSixGoalInsideBase
  have hp := R.hp
  have ho := S.pair.ho
  have E := R.ee; have F := R.ef; have Z := R.zz
  have on : ∀ v, v ≠ e → v ≠ f → InDisc (p e) (p f) (p v) → OnCirc (p e) (p f) (p v) := fun v ve vf hv => by
    rcases S.all v ve vf with rfl | rfl | rfl | rfl
    exacts [absurd hv S.out, S.onA, S.onB, S.onC]
  have circ : ∀ {i}, OnCirc (p e) (p f) (p i) → (q i = p i ∨ (SixGoalCircleMove p e f z i (q i) ∧ q i 0 ≠ p i 0)) → OnCirc (p e) (p f) (q i) := fun h h' => by
    rcases h' with h' | h'
    · rw [h']; exact h
    · exact h'.1.circ
  have seer : ∀ i, i ≠ e → i ≠ f → i ≠ z → OnCirc (p e) (p f) (p i) → SeesOpaque p i z → q i = p i ∨ (SixGoalCircleMove p e f z i (q i) ∧ q i 0 ≠ p i 0) := fun i ie jf iz hC sz =>
    B.seer hχ R ie jf iz (Or.inl (B.onSees hp ie jf hC fun v v1 v2 _ => on v v1 v2).1) sz hC
  -- a robot of the circle that does not see `z`
  have diver : ∀ i, i ≠ e → i ≠ f → OnCirc (p e) (p f) (p i) → (SixGoalInsideNear p i (q i) ∧ InDisc (p e) (p f) (q i)) ∨ OnCirc (p e) (p f) (q i) := fun i ie jf hC => by
    by_cases hm : q i = p i
    · exact Or.inr (by rw [hm]; exact hC)
    have es := R.es
    rw [es] at hm ⊢
    rcases sixGoalUnseen_kind hχ hp S.pair R.hs ie jf (Or.inl (B.onSees hp ie jf hC fun v v1 v2 _ => on v v1 v2).1) hm with ⟨-, -, M⟩ | ⟨-, -, h3, h4 | ⟨h4, -⟩⟩
    · refine Or.inl ⟨Or.inr M.short, ?_⟩
      rcases M.kind with ⟨h, -⟩ | ⟨-, h2, -⟩
      exacts [absurd hC h, h2]
    · exact Or.inl ⟨Or.inr h4, h3⟩
    · exact Or.inr h4
  have allOn : OnCirc (p e) (p f) (q a) → OnCirc (p e) (p f) (q b) → OnCirc (p e) (p f) (q c) → SixGoalInsideDone o q e f z := fun h1 h2 h3 =>
    ⟨a, b, c, Or.inl ⟨B.next R, by rw [E, F]; exact h1, by rw [E, F]; exact h2, by rw [E, F]; exact h3⟩⟩
  have three := fiveQuiet_three S.onA S.onB S.onC (hp.ne S.ab) (hp.ne S.ac) (hp.ne S.bc)
  -- who hides `z`
  have hidden : ∀ i, i ≠ e → i ≠ f → o * p z 0 < o * p i 0 → ¬ SeesOpaque p i z → ∃ l, l ≠ e ∧ l ≠ f ∧ l ≠ z ∧ o * p z 0 < o * p l 0 ∧ o * p l 0 < o * p i 0 ∧ turn (p z) (p l) (p i) = 0 := fun i ie jf hi hn => by
    obtain ⟨l, le, lf, l1, l2, Bt⟩ := sixGoalCircle_hider hp S.pair (S.pair.low i ie jf) hn
    have := sixGoalCircle_betweenCol (o := -o) Bt (by linarith)
    have t := fiveQuiet_between_turn Bt
    exact ⟨l, le, lf, l2, by linarith, by linarith, by unfold turn at t ⊢; linarith⟩
  have col0 : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → p i 0 ≠ p j 0 := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have az : SeesOpaque p a z := by
    rcases le_or_gt (o * p z 0) (o * p a 0) with h | h
    · exact StageInside.sees_symm (B.sees hp S.zi.1 S.zi.2 h fun l le lf l1 l2 h1 h2 => by
        rcases S.all l le lf with rfl | rfl | rfl | rfl
        exacts [l1 rfl, l2 rfl, by linarith, by linarith])
    · exact B.seesCol hp S.ai.1 S.ai.2 h fun l le lf l1 l2 h1 h2 => by
        rcases S.all l le lf with rfl | rfl | rfl | rfl
        exacts [l2 rfl, l1 rfl, by linarith, by linarith]
  have MA := seer a S.ai.1 S.ai.2 S.az S.onA az
  have sA : SixGoalInsideNear p a (q a) := MA.imp id fun h => h.1.short
  have sZ : SixGoalInsideNear p z (q z) := Or.inl Z
  by_cases bz : SeesOpaque p b z
  · have MB := seer b S.bi.1 S.bi.2 S.bz S.onB bz
    have sB : SixGoalInsideNear p b (q b) := MB.imp id fun h => h.1.short
    by_cases cz : SeesOpaque p c z
    · exact allOn (circ S.onA MA) (circ S.onB MB) (circ S.onC (seer c S.ci.1 S.ci.2 S.cz S.onC cz))
    rcases diver c S.ci.1 S.ci.2 S.onC with ⟨sC, dC⟩ | h
    swap
    · exact allOn (circ S.onA MA) (circ S.onB MB) h
    rcases le_or_gt (o * p z 0) (o * p a 0) with h | h
    · exact sixGoalInside_put B R h c2 c3 S.onA MA sB sC dC
    obtain ⟨l, le, lf, lz, l1, l2, lt⟩ := hidden c S.ci.1 S.ci.2 (by linarith) cz
    have lb : l = b := by
      rcases S.all l le lf with rfl | rfl | rfl | rfl
      exacts [absurd rfl lz, by linarith, rfl, by linarith]
    subst lb
    refine ⟨a, l, c, Or.inr (Or.inr (Or.inr (Or.inl ⟨B.next R, sixGoalInside_order ho sA sZ h, sixGoalInside_order ho sZ sB l1, sixGoalInside_order ho sB sC c3, by rw [E, F]; exact circ S.onA MA,
      by rw [E, F]; exact dC, Or.inr ⟨by rw [E, F]; exact circ S.onB MB, ?_⟩⟩)))⟩
    rw [E, Z]
    rcases MB with h' | ⟨M, -⟩
    · rw [h']
      intro h1
      have h2 := (sixGoalInside_line2 lt (show turn (p z) (p l) (p e) = 0 by unfold turn at h1 ⊢; linarith) (col0 l1)).2
      exact fiveQuiet_three S.onB S.onC (circ_ends S.pair.lev.symm).1 (hp.ne S.bc) (hp.ne S.bi.1) (hp.ne S.ci.1) h2
    · have := M.off e z S.bi.1.symm S.bz.symm S.zi.1.symm M.se M.sz
      intro h; apply this; unfold turn at h ⊢; linarith
  · -- `a` hides `z` from `b`, so `c` sees `z`
    have zb : o * p z 0 < o * p b 0 := by
      refine lt_of_le_of_ne c1 fun h => bz (StageInside.sees_symm (B.sees hp S.zi.1 S.zi.2 c1 fun l le lf l1 l2 h1 h2 => ?_))
      rcases S.all l le lf with rfl | rfl | rfl | rfl
      exacts [l1 rfl, by linarith, l2 rfl, by linarith]
    obtain ⟨l, le, lf, lz, l1, l2, lt⟩ := hidden b S.bi.1 S.bi.2 zb bz
    have la : l = a := by
      rcases S.all l le lf with rfl | rfl | rfl | rfl
      exacts [absurd rfl lz, rfl, by linarith, by linarith]
    subst la
    have cz : SeesOpaque p c z := by
      by_contra cz
      obtain ⟨k, ke, kf, kz, k1, k2, kt⟩ := hidden c S.ci.1 S.ci.2 (by linarith) cz
      rcases S.all k ke kf with rfl | rfl | rfl | rfl
      · exact kz rfl
      · exact three (sixGoalInside_line2 lt kt (col0 l1)).2
      · have := (sixGoalInside_line2 kt (show turn (p z) (p k) (p l) = 0 by unfold turn at lt ⊢; linarith) (col0 k1)).2
        exact three (by unfold turn at this ⊢; linarith)
      · linarith
    have MC := seer c S.ci.1 S.ci.2 S.cz S.onC cz
    rcases diver b S.bi.1 S.bi.2 S.onB with ⟨sB, -⟩ | h
    · exact sixGoalInside_put B R l1.le c2 c3 S.onA MA sB (MC.imp id fun h => h.1.short) (le_of_eq (circ S.onC MC))
    · exact allOn (circ S.onA MA) h (circ S.onC MC)

theorem SixGoalInsideOn.next (hχ : Chooser χ) (S : SixGoalInsideOn o p e f z a b c) (R : SixGoalInsideRound χ col τ s o p q e f z) : SixGoalInsideDone o q e f z := by
  have key : ∀ {a b c : Fin n}, SixGoalInsideOn o p e f z a b c → o * p a 0 < o * p b 0 → o * p b 0 < o * p c 0 → SixGoalInsideDone o q e f z := fun {a b c} S h1 h2 => by
    rcases le_or_gt (o * p z 0) (o * p b 0) with h | h
    · exact S.sorted hχ R h1 h2 h
    · have S' := S.swap
      have := SixGoalInsideDone.swap (SixGoalInsideOn.sorted hχ (a := c) (b := b) (c := a) ⟨S'.toSixGoalInsideBase.ba.cb.ba, S'.onC, S'.onB, S'.onA⟩ R.swap (by linarith) (by linarith) (by linarith))
      rwa [neg_neg] at this
  have ne : ∀ {i j}, i ≠ j → i ≠ e → i ≠ f → j ≠ e → j ≠ f → OnCirc (p e) (p f) (p i) → OnCirc (p e) (p f) (p j) → o * p i 0 < o * p j 0 ∨ o * p j 0 < o * p i 0 := fun {i j} ij ie jf je jf' hi hj => by
    refine lt_or_gt_of_ne fun h => ij (R.hp (sixGoalUnseen_column hi hj (S.pair.low i ie jf) (S.pair.low j je jf') ?_))
    rcases S.pair.ho with rfl | rfl <;> linarith
  have B := S.toSixGoalInsideBase
  rcases ne S.ab S.ai.1 S.ai.2 S.bi.1 S.bi.2 S.onA S.onB with h1 | h1 <;> rcases ne S.bc S.bi.1 S.bi.2 S.ci.1 S.ci.2 S.onB S.onC with h2 | h2 <;>
    rcases ne S.ac S.ai.1 S.ai.2 S.ci.1 S.ci.2 S.onA S.onC with h3 | h3
  · exact key S h1 h2
  · linarith
  · exact key ⟨B.cb, S.onA, S.onC, S.onB⟩ h3 h2
  · exact key ⟨B.cb.ba, S.onC, S.onA, S.onB⟩ h3 h1
  · exact key ⟨B.ba, S.onB, S.onA, S.onC⟩ h1 h3
  · exact key ⟨B.ba.cb, S.onB, S.onC, S.onA⟩ h2 h3
  · linarith
  · exact key ⟨B.ba.cb.ba, S.onC, S.onB, S.onA⟩ h2 h1

/-- **`SixGoalInsideDone` stays** in every round in which the ends and `z` rest, for every choice. -/
theorem SixGoalInsideDone.next (hχ : Chooser χ) (S : SixGoalInsideDone o p e f z) (R : SixGoalInsideRound χ col τ s o p q e f z) : SixGoalInsideDone o q e f z := by
  obtain ⟨a, b, c, S⟩ := S
  by_cases no : SixGoalInsideOn o p e f z a b c
  · exact no.next hχ R
  have no' : ¬ SixGoalInsideOn (-o) p f e z a b c := fun h => no (by have := h.swap; rwa [neg_neg] at this)
  rcases S with S | S | S | S | S
  · exact absurd S no
  · exact S.next hχ R no
  · have := (S.next hχ R.swap no').swap; rwa [neg_neg] at this
  · exact S.next hχ R no
  · have := (S.next hχ R.swap no').swap; rwa [neg_neg] at this

/-- **If `z` moves then all three others are on the circle**, for every choice. -/
theorem SixGoalInsideDone.on (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (S : SixGoalInsideDone o p e f z) (hm : step5 χ n m col τ s p z ≠ p z) :
    ∃ a b c, SixGoalInsideOn o p e f z a b c := by
  have side : ∀ {o e f a b c}, SixGoalInsideSide o p e f z a b c → False := fun {o e f a b c} S => by
    obtain ⟨g, k, h, h', -, ⟨kz, ke, kf⟩, -, -, -, -, -, k1, -⟩ := sixGoalUnseen_view hχ hp S.pair hs S.zi S.out hm
    have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
    rcases S.all k ke kf with rfl | rfl | rfl | rfl
    exacts [kz rfl, by linarith, by linarith, by linarith]
  have mid : ∀ {o e f a b c}, SixGoalInsideMid o p e f z a b c → False := fun {o e f a b c} S => by
    obtain ⟨g, k, h, h', ⟨gz, ge, gf⟩, ⟨kz, ke, kf⟩, ⟨hz, he, hf⟩, ⟨hz', he', hf'⟩, B, B', -, k1, k2, k3, s1, s2, no⟩ := sixGoalUnseen_view hχ hp S.pair hs S.zi S.out hm
    have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
    have b1 := (sixGoalCircle_betweenCol B (S.pair.strict S.zi.1 S.zi.2).2).1
    have b2 := (sixGoalCircle_betweenCol (o := -o) B' (by linarith [(S.pair.strict S.zi.1 S.zi.2).1])).1
    have dn : ∀ v, v ≠ e → v ≠ f → o * p v 0 < o * p z 0 → v = a := fun v ve vf hv => by
      rcases S.all v ve vf with rfl | rfl | rfl | rfl
      exacts [by linarith, rfl, by linarith, by linarith]
    have up : ∀ v, v ≠ e → v ≠ f → o * p z 0 < o * p v 0 → v = b ∨ v = c := fun v ve vf hv => by
      rcases S.all v ve vf with rfl | rfl | rfl | rfl
      exacts [by linarith, by linarith, Or.inl rfl, Or.inr rfl]
    have t1 := fiveQuiet_between_turn B
    have t2 := fiveQuiet_between_turn B'
    have ha := dn h' he' hf' (by linarith)
    have ka := dn k ke kf k1
    rcases S.alt with t | ⟨-, t⟩
    · rw [ha] at t2; exact t (by unfold turn at t2 ⊢; linarith)
    · rcases up h he hf b1 with hb | hc
      · rw [hb] at t1; exact t (by unfold turn at t1 ⊢; linarith)
      · rcases up g ge gf k2 with gb | gc
        · have := (k3 h hz s1).2; rw [hc, gb] at this; linarith
        · exact no ⟨gc.trans hc.symm, ka.trans ha.symm⟩
  obtain ⟨a, b, c, S | S | S | S | S⟩ := S
  exacts [⟨a, b, c, S⟩, (side S).elim, (side S).elim, (mid S).elim, (mid S).elim]

end After

/-! ## Rounds before a round with the three others on the circle -/

section Before

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b c e f g h i j k l r x z : Fin n} {y : P}

/-- Two places in one column on one line with a place of another column are one. -/
theorem sixGoalInside_same {A X Y : P} (h : X 0 = Y 0) (ha : A 0 ≠ X 0) (t : turn A X Y = 0) : X = Y := by
  unfold turn at t
  rw [← h] at t
  refine P_ext h ?_
  have := (mul_eq_zero.1 (by linear_combination -t : (X 0 - A 0) * (X 1 - Y 1) = 0)).resolve_left (sub_ne_zero.2 ha.symm)
  linarith

theorem sixGoalInside_col {i j : Fin n} (h : o * p i 0 < o * p j 0) : p i 0 ≠ p j 0 := fun h' => by rw [h'] at h; exact lt_irrefl _ h

/-- Between, from a line and the order of the columns, against `o`. -/
theorem sixGoalInside_between (t : turn (p i) (p l) (p j) = 0) (h1 : o * p l 0 < o * p i 0) (h2 : o * p j 0 < o * p l 0) : StageInside.Between p i l j :=
  sixGoalCircle_betweenOf (o := -o) t (by linarith) (by linarith)

/-- **Who hides a robot is seen**, and is between the ends. -/
theorem SixGoalInsideBase.nearest (S : SixGoalInsideBase o p e f z a b c) (hp : Function.Injective p) (ie : i ≠ e) (jf : i ≠ f) (h : ¬ SeesOpaque p i j) :
    ∃ l, l ≠ e ∧ l ≠ f ∧ l ≠ i ∧ l ≠ j ∧ StageInside.Between p i l j ∧ SeesOpaque p i l := by
  have H := S.pair
  have h1 := H.low i ie jf
  obtain ⟨l, l1, l2, l3, l4⟩ := StageInside.nearest hp h
  have hj : p j 1 ≤ p e 1 := by
    by_cases je : j = e
    · rw [je]
    by_cases jf : j = f
    · rw [jf, H.lev]
    · exact (H.low j je jf).le
  have : p l 1 < p e 1 := by
    obtain ⟨t, t0, t1, -, e⟩ := l3
    rw [e]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 hj), mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]
  exact ⟨l, fun h => by rw [h] at this; exact lt_irrefl _ this, fun h => by rw [h, H.lev] at this; exact lt_irrefl _ this, l1, l2, l3, l4⟩

/-- **A robot of the circle that sees only robots of the circle**: everybody in the disc is on the circle. -/
theorem SixGoalInsideBase.full (S : SixGoalInsideBase o p e f z a b c) (hp : Function.Injective p) (ie : i ≠ e) (jf : i ≠ f) (hC : OnCirc (p e) (p f) (p i))
    (hs : ∀ k, k ≠ e → k ≠ f → k ≠ i → SeesOpaque p i k → OnCirc (p e) (p f) (p k)) (ve : j ≠ e) (vf : j ≠ f) (D : InDisc (p e) (p f) (p j)) : OnCirc (p e) (p f) (p j) := by
  by_cases ji : j = i
  · rw [ji]; exact hC
  by_cases sj : SeesOpaque p i j
  · exact hs j ve vf ji sj
  · obtain ⟨l, le, lf, l1, l2, B, sl⟩ := S.nearest hp ie jf sj
    exact absurd (hs l le lf l1 sl) (SixGoalUnseenState.inside hp (le_of_eq hC) D (Ne.symm ji) B).2

/-- **The state before that round**: `g` next to `e` and `k` next to `f` are in the disc, `z` and `h` between them; if `h` is outside the disc then one of the two lines that a move of `z` needs is missing. -/
structure SixGoalInsideState (o : ℝ) (p : Config n) (e f z g h k : Fin n) : Prop extends SixGoalInsideBase o p e f z g h k where
  c1 : o * p k 0 < o * p z 0
  c2 : o * p k 0 < o * p h 0
  c3 : o * p z 0 < o * p g 0
  c4 : o * p h 0 < o * p g 0
  inG : InDisc (p e) (p f) (p g)
  inK : InDisc (p e) (p f) (p k)
  hd1 : ¬ InDisc (p e) (p f) (p h) → o * p z 0 ≤ o * p h 0 → turn (p f) (p k) (p z) ≠ 0 ∨ turn (p e) (p h) (p z) ≠ 0
  hd2 : ¬ InDisc (p e) (p f) (p h) → o * p h 0 ≤ o * p z 0 → turn (p e) (p g) (p z) ≠ 0 ∨ turn (p f) (p h) (p z) ≠ 0

namespace SixGoalInsideState

variable (S : SixGoalInsideState o p e f z g h k)
include S

theorem swap : SixGoalInsideState (-o) p f e z k h g := by
  have ds := fun y => fiveQuiet_disc_swap (y := y) S.pair.lev.symm
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3; have c4 := S.c4
  exact ⟨S.toSixGoalInsideBase.swap.ba.cb.ba, by linarith, by linarith, by linarith, by linarith, (ds _).1 S.inK, (ds _).1 S.inG,
    fun h1 h2 => S.hd2 (fun h => h1 ((ds _).1 h)) (by linarith), fun h1 h2 => S.hd1 (fun h => h1 ((ds _).1 h)) (by linarith)⟩

theorem topG : ∀ v, v ≠ e → v ≠ f → v ≠ g → o * p v 0 < o * p g 0 := fun v ve vf vg => by
  have c1 := S.c1; have c3 := S.c3
  rcases S.all v ve vf with rfl | rfl | rfl | rfl
  exacts [S.c3, absurd rfl vg, S.c4, by linarith]

theorem kz (hp : Function.Injective p) (hz : o * p z 0 ≤ o * p h 0) : SeesOpaque p k z :=
  S.seesCol hp S.ci.1 S.ci.2 S.c1 fun l le lf l1 l2 h1 h2 => by
    have c3 := S.c3
    rcases S.all l le lf with rfl | rfl | rfl | rfl
    exacts [l2 rfl, by linarith, by linarith, l1 rfl]

theorem hz (hp : Function.Injective p) (hz : o * p z 0 ≤ o * p h 0) : SeesOpaque p h z :=
  StageInside.sees_symm (S.sees hp S.zi.1 S.zi.2 hz fun l le lf l1 l2 h1 h2 => by
    have c1 := S.c1; have c4 := S.c4
    rcases S.all l le lf with rfl | rfl | rfl | rfl
    exacts [l1 rfl, by linarith, l2 rfl, by linarith])

theorem ge (hp : Function.Injective p) : SeesOpaque p g e := S.topSees hp S.ai.1 S.ai.2 S.topG

theorem kf (hp : Function.Injective p) : SeesOpaque p k f := S.swap.ge hp

theorem fullG (hp : Function.Injective p) (hC : OnCirc (p e) (p f) (p g)) (hs : ∀ k, k ≠ e → k ≠ f → k ≠ g → SeesOpaque p g k → OnCirc (p e) (p f) (p k)) : SixGoalInsideOn o p e f z g h k := by
  have B := S.toSixGoalInsideBase
  have F := fun {j} => B.full (j := j) hp S.ai.1 S.ai.2 hC hs
  refine ⟨B, hC, ?_, F S.ci.1 S.ci.2 S.inK⟩
  by_cases sh : SeesOpaque p g h
  · exact hs h S.bi.1 S.bi.2 S.ab.symm sh
  exfalso
  obtain ⟨l, le, lf, l1, l2, Bt, sl⟩ := B.nearest hp S.ai.1 S.ai.2 sh
  have c4 := S.c4; have c2 := S.c2
  have := (sixGoalCircle_betweenCol (o := -o) Bt (by linarith)).2
  rcases S.all l le lf with rfl | rfl | rfl | rfl
  exacts [S.out (le_of_eq (hs l le lf l1 sl)), l1 rfl, l2 rfl, by linarith]

variable (hχ : Chooser χ) (R : SixGoalInsideRound χ col τ s o p q e f z) (no : ¬ SixGoalInsideOn o p e f z g h k)

include hχ R no

theorem moveG : SixGoalInsideNear p g (q g) ∧ InDisc (p e) (p f) (q g) :=
  (S.top hχ R S.ai.1 S.ai.2 S.topG S.inG).resolve_right fun ⟨h1, h2, _⟩ => no (S.fullG R.hp h1 h2)

omit S hχ R in
theorem noSwap : ¬ SixGoalInsideOn (-o) p f e z k h g := fun S' => no (by
  have T := S'.swap
  rw [neg_neg] at T
  exact ⟨T.toSixGoalInsideBase.ba.cb.ba, T.onC, T.onB, T.onA⟩)

theorem moveK : SixGoalInsideNear p k (q k) ∧ InDisc (p e) (p f) (q k) := by
  obtain ⟨h1, h2⟩ := S.swap.moveG hχ R.swap (noSwap no)
  exact ⟨h1, (fiveQuiet_disc_swap S.pair.lev.symm).2 h2⟩

omit no in
/-- `k` that moves goes off the line of `f` and `z`. -/
theorem offK (hz : o * p z 0 ≤ o * p h 0) : q k = p k ∨ turn (p f) (q k) (p z) ≠ 0 := by
  by_cases hm : q k = p k
  · exact Or.inl hm
  right
  have es := R.es
  rw [es] at hm ⊢
  have sz := S.kz R.hp hz
  rcases sixGoalUnseen_kind hχ R.hp S.pair R.hs S.ci.1 S.ci.2 (Or.inr (S.kf R.hp)) hm with ⟨-, sf, M⟩ | ⟨-, h2, -⟩
  · have := M.off f z S.ci.2.symm S.cz.symm S.zi.2.symm sf sz
    intro h; apply this; unfold turn at h ⊢; linarith
  · exact absurd (le_of_eq (h2 z S.zi.1 S.zi.2 S.cz.symm sz)) S.out

/-- `h` makes a near step; and it goes off the line of `e` and `z`, or `k` is off the line of `f` and `z`. -/
theorem moveH' (hz : o * p z 0 ≤ o * p h 0) : SixGoalInsideNear p h (q h) ∧ (q h = p h ∨ turn (p e) (q h) (p z) ≠ 0 ∨ turn (p f) (p k) (p z) ≠ 0) := by
  by_cases hm : q h = p h
  · exact ⟨Or.inl hm, Or.inl hm⟩
  have hp := R.hp
  have es := R.es
  rw [es] at hm ⊢
  have sz := S.hz hp hz
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3; have c4 := S.c4
  by_cases so : SeesOpaque p h e ∨ SeesOpaque p h f
  · rcases sixGoalUnseen_kind hχ hp S.pair R.hs S.bi.1 S.bi.2 so hm with ⟨se, -, M⟩ | ⟨-, h2, -⟩
    · refine ⟨Or.inr M.short, Or.inr (Or.inl ?_)⟩
      have := M.off e z S.bi.1.symm S.bz.symm S.zi.1.symm se sz
      intro h; apply this; unfold turn at h ⊢; linarith
    · exact absurd (le_of_eq (h2 z S.zi.1 S.zi.2 S.bz.symm sz)) S.out
  obtain ⟨na, nb⟩ := not_or.1 so
  obtain ⟨A, r, h1, h', T⟩ := sixGoalInside_to hχ hp S.pair R.hs S.bi.1 S.bi.2 na nb hm
  have up : ∀ v, v ≠ e → v ≠ f → o * p h 0 < o * p v 0 → v = g := fun v ve vf hv => by
    rcases S.all v ve vf with rfl | rfl | rfl | rfl
    exacts [by linarith, rfl, by linarith, by linarith]
  have dn : ∀ v, v ≠ e → v ≠ f → o * p v 0 < o * p h 0 → v = z ∨ v = k := fun v ve vf hv => by
    rcases S.all v ve vf with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, by linarith, by linarith, Or.inr rfl]
  refine ⟨Or.inr (T.short (A := g) (z := z) S.pair hp S.bi.1 S.bi.2 na nb S.out up (fun v w ve vf we wf hv hw vw => ?_) fun _ => Or.inl sz), Or.inr (Or.inr fun t => ?_)⟩
  · rcases dn v ve vf hv with rfl | rfl
    · exact Or.inl rfl
    · rcases dn w we wf hw with rfl | rfl
      exacts [Or.inr rfl, absurd rfl vw]
  have fk : p f 0 ≠ p k 0 := sixGoalInside_col (S.pair.strict S.ci.1 S.ci.2).1
  have fz : p f 0 ≠ p z 0 := sixGoalInside_col (S.pair.strict S.zi.1 S.zi.2).1
  have fh : p f 0 ≠ p h 0 := sixGoalInside_col (S.pair.strict S.bi.1 S.bi.2).1
  have t2 := fiveQuiet_between_turn T.B'
  -- `f`, `k`, `z`, `h` are on one line
  have line : turn (p h) (p z) (p k) = 0 ∧ turn (p f) (p z) (p h) = 0 := by
    rcases dn h' T.nh'.2.1 T.nh'.2.2 T.ch' with e1 | e1 <;> rw [e1] at t2
    · have h1 : turn (p f) (p z) (p h) = 0 := by unfold turn at t2 ⊢; linarith
      have := (sixGoalInside_line2 (show turn (p f) (p z) (p k) = 0 by unfold turn at t ⊢; linarith) h1 fz).2
      exact ⟨by unfold turn at this ⊢; linarith, h1⟩
    · have := sixGoalInside_line2 t (show turn (p f) (p k) (p h) = 0 by unfold turn at t2 ⊢; linarith) fk
      exact ⟨by have := this.2; unfold turn at this ⊢; linarith, this.1⟩
  have zh : o * p z 0 < o * p h 0 := by
    refine lt_of_le_of_ne hz fun h0 => S.bz.symm (hp (sixGoalInside_same (A := p f) ?_ fz line.2))
    rcases S.pair.ho with rfl | rfl <;> linarith
  have nk : ¬ SeesOpaque p h k := sixGoalCircle_hides S.bz.symm S.cz.symm (sixGoalInside_between line.1 zh c1)
  have e1 : h' = z := (dn h' T.nh'.2.1 T.nh'.2.2 T.ch').resolve_right fun h => nk (h ▸ T.sh')
  have e2 : r = z := (dn r (fun h => na (h ▸ T.sr)) (fun h => nb (h ▸ T.sr)) T.cr).resolve_right fun h => nk (h ▸ T.sr)
  exact T.apart S.pair hp S.bi.1 S.bi.2 S.out ((up A (fun h => na (h ▸ T.sk)) (fun h => nb (h ▸ T.sk)) T.ck).trans (up h1 T.nh.2.1 T.nh.2.2 T.ch).symm) (e2.trans e1.symm) e2

theorem moveH : SixGoalInsideNear p h (q h) := by
  rcases le_total (o * p z 0) (o * p h 0) with h | h
  · exact (S.moveH' hχ R no h).1
  · exact (S.swap.moveH' hχ R.swap (noSwap no) (by linarith)).1

theorem hd1' (h1 : ¬ InDisc (q e) (q f) (q h)) (h2 : o * q z 0 ≤ o * q h 0) : turn (q f) (q k) (q z) ≠ 0 ∨ turn (q e) (q h) (q z) ≠ 0 := by
  have hz : o * p z 0 ≤ o * p h 0 := by
    by_contra h'
    have := sixGoalInside_order (q := q) S.pair.ho (S.moveH hχ R no) (Or.inl R.zz : SixGoalInsideNear p z (q z)) (not_le.1 h')
    linarith
  rw [R.ee, R.ef] at h1
  rw [R.ee, R.ef, R.zz]
  have keep : turn (p f) (p k) (p z) ≠ 0 → turn (p f) (q k) (p z) ≠ 0 := fun h => by
    rcases S.offK hχ R hz with h' | h'
    · rw [h']; exact h
    · exact h'
  rcases (S.moveH' hχ R no hz).2 with h' | h' | h'
  · rw [h'] at h1 ⊢; exact (S.hd1 h1 hz).imp keep id
  · exact Or.inr h'
  · exact Or.inl (keep h')

/-- **The state stays** in every round in which the ends and `z` rest, unless the three others are on the circle, for every choice. -/
theorem next : SixGoalInsideState o q e f z g h k := by
  have ho := S.pair.ho
  have sZ : SixGoalInsideNear p z (q z) := Or.inl R.zz
  obtain ⟨sG, dG⟩ := S.moveG hχ R no
  obtain ⟨sK, dK⟩ := S.moveK hχ R no
  have sH := S.moveH hχ R no
  refine ⟨S.toSixGoalInsideBase.next R, sixGoalInside_order ho sK sZ S.c1, sixGoalInside_order ho sK sH S.c2, sixGoalInside_order ho sZ sG S.c3, sixGoalInside_order ho sH sG S.c4,
    by rw [R.ee, R.ef]; exact dG, by rw [R.ee, R.ef]; exact dK, S.hd1' hχ R no, fun h1 h2 => ?_⟩
  exact S.swap.hd1' hχ R.swap (noSwap no) (fun h => h1 ((fiveQuiet_disc_swap R.pair.lev.symm).2 h)) (by linarith)

/-- **Backwards from a place where `z` can move**: `h` and `k` rested; `g` rested, or it went from no irrational place of the circle to one. -/
theorem back (h2 : o * q z 0 ≤ o * q h 0) (tf : turn (q f) (q k) (q z) = 0) (te : turn (q e) (q h) (q z) = 0) :
    o * p z 0 ≤ o * p h 0 ∧ q k = p k ∧ q h = p h ∧ (q g = p g ∨ (¬ SixGoalCircleIrr p e f g ∧ SixGoalCircleIrr q e f g)) := by
  have hp := R.hp
  have hz : o * p z 0 ≤ o * p h 0 := by
    by_contra h'
    have := sixGoalInside_order (q := q) S.pair.ho (S.moveH hχ R no) (Or.inl R.zz : SixGoalInsideNear p z (q z)) (not_le.1 h')
    linarith
  rw [R.ef, R.zz] at tf
  rw [R.ee, R.zz] at te
  have ek : q k = p k := (S.offK hχ R hz).resolve_right (not_not.2 tf)
  rw [ek] at tf
  have eh : q h = p h := by
    rcases (S.moveH' hχ R no hz).2 with h | h | h
    exacts [h, absurd te h, absurd tf h]
  rw [eh] at te
  refine ⟨hz, ek, eh, ?_⟩
  by_cases hm : q g = p g
  · exact Or.inl hm
  right
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3; have c4 := S.c4
  have inH : InDisc (p e) (p f) (p h) := by
    by_contra h
    exact (S.hd1 h hz).elim (fun h => h tf) fun h => h te
  have eh0 : p e 0 ≠ p h 0 := (sixGoalInside_col (S.pair.strict S.bi.1 S.bi.2).2).symm
  have ez0 : p e 0 ≠ p z 0 := (sixGoalInside_col (S.pair.strict S.zi.1 S.zi.2).2).symm
  have zh : o * p z 0 < o * p h 0 := by
    refine lt_of_le_of_ne hz fun h0 => S.bz (hp (sixGoalInside_same (A := p e) ?_ eh0 te))
    rcases S.pair.ho with rfl | rfl <;> linarith
  have irr : ∀ {j}, SixGoalCircleIrr q e f j ↔ OnCirc (p e) (p f) (q j) ∧ ¬ FiveSingleBlindRat (p e) (p f) (q j) := by unfold SixGoalCircleIrr; rw [R.ee, R.ef]
  have nr := S.noReason S.ai.1 S.ai.2 S.topG
  rw [irr]
  have es := R.es
  rw [es] at hm ⊢
  by_cases sz : SeesOpaque p g z
  · obtain ⟨M, -⟩ := sixGoalUnseen_mover hχ hp S.pair R.hs S.ai.1 S.ai.2 S.az S.zi S.out (Or.inl (S.ge hp)) sz (fun _ => nr) hm
    refine ⟨fun hI => ?_, M.circ, M.irr⟩
    obtain ⟨u, ug, -, uo, ut⟩ := M.block hI
    obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
    have uz : u = z := by
      by_contra uz
      by_cases ue : u = e
      · rw [ue] at uo; exact uo (le_of_eq ce)
      by_cases uf : u = f
      · rw [uf] at uo; exact uo (le_of_eq cf)
      rcases S.all u ue uf with h | h | h | h
      exacts [uz h, ug h, uo (h ▸ inH), uo (h ▸ S.inK)]
    rw [uz] at ut
    rcases ut with t | t
    · have := (sixGoalInside_line2 t (show turn (p e) (p z) (p h) = 0 by unfold turn at te ⊢; linarith) ez0).2
      exact sixGoalCircle_hides S.ab.symm S.bz (sixGoalInside_between (o := o) (p := p) (i := g) (l := h) (j := z) (by unfold turn at this ⊢; linarith) c4 zh) sz
    · have B := sixGoalInside_between (o := o) (p := p) (i := g) (l := z) (j := f) (by unfold turn at t ⊢; linarith) c3 (S.pair.strict S.zi.1 S.zi.2).1
      exact S.out (SixGoalUnseenState.inside hp S.inG (le_of_eq cf) S.ai.2 B).1
  · -- then `e`, `g`, `h`, `z` are on one line
    obtain ⟨l, le, lf, l1, l2, Bt⟩ := sixGoalCircle_hider hp S.pair (S.pair.low g S.ai.1 S.ai.2) sz
    have hc := (sixGoalCircle_betweenCol (o := -o) Bt (by linarith)).2
    have lh : l = h := by
      rcases S.all l le lf with rfl | rfl | rfl | rfl
      exacts [absurd rfl l2, absurd rfl l1, rfl, by linarith]
    rw [lh] at Bt
    have t := fiveQuiet_between_turn Bt
    have t' := (sixGoalInside_line2 (show turn (p z) (p h) (p g) = 0 by unfold turn at t ⊢; linarith) (show turn (p z) (p h) (p e) = 0 by unfold turn at te ⊢; linarith) (sixGoalInside_col zh)).2
    have nC : ¬ OnCirc (p e) (p f) (p g) := (SixGoalUnseenState.inside hp inH (le_of_eq (circ_ends S.pair.lev.symm).1) S.bi.1
      (sixGoalCircle_betweenOf (o := o) t' c4 (S.pair.strict S.ai.1 S.ai.2).2)).2
    refine ⟨fun h => nC h.1, ?_⟩
    rcases sixGoalUnseen_kind hχ hp S.pair R.hs S.ai.1 S.ai.2 (Or.inl (S.ge hp)) hm with ⟨-, -, M⟩ | ⟨h1, -⟩
    · have hC : OnCirc (p e) (p f) (step5 χ n m col τ s p g) := by
        rcases M.kind with ⟨-, -, h2 | h2⟩ | ⟨h1, -⟩
        exacts [h2, absurd h2.1 nr, absurd h1 nC]
      exact ⟨hC, M.rat hC⟩
    · exact absurd h1 nC

end SixGoalInsideState

end Before

/-! ## The rounds in which `z` moves -/

section Move

variable {n m : ℕ} {p p1 q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b c e f g h i j k l r x z : Fin n} {y y' : P}

/-- **The shape of a move of `z`** to `y`, with the three others in the disc: `h` hides `e` from it, `k` hides `f`; `g` and `k` are the ends of its view and level. -/
structure SixGoalInsideShape (o : ℝ) (p : Config n) (e f z g h k : Fin n) (y : P) : Prop extends SixGoalInsideState o p e f z g h k where
  zh : o * p z 0 < o * p h 0
  lev : p g 1 = p k 1
  hl : p h 1 < p g 1
  zl : p z 1 < p h 1
  te : turn (p e) (p h) (p z) = 0
  tf : turn (p f) (p k) (p z) = 0
  sg : SeesOpaque p z g
  sh : SeesOpaque p z h
  sk : SeesOpaque p z k
  inH : InDisc (p e) (p f) (p h)
  only : ∀ v, v ≠ z → SeesOpaque p z v → v = g ∨ v = h ∨ v = k
  go : SixGoalCircleShort p z g k y ∨ (OnCirc (p g) (p k) (p z) ∧ OnCirc (p g) (p k) (p h) ∧
    ((∀ i, p i 0 ≠ p z 0 → |y 0 - p z 0| < |p i 0 - p z 0| / 3) ∨ OnCirc (p g) (p k) y) ∧ (¬ OnCirc (p g) (p k) y → FiveSingleBlindRat (p g) (p k) (p z)))

/-- **`z` outside that moves sees neither end**, for every choice. -/
theorem SixGoalInsideBase.blind (S : SixGoalInsideBase o p e f z a b c) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : step5 χ n m col τ s p z ≠ p z) :
    ¬ SeesOpaque p z e ∧ ¬ SeesOpaque p z f := by
  constructor <;> intro h <;>
    exact S.out (fiveQuiet_move hχ hp S.pair hs S.zi.1 S.zi.2 (by first | exact Or.inl h | exact Or.inr h) (fun h => absurd (le_of_eq h) S.out) hm).2.2.disc

theorem SixGoalInsideState.shape' (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (S : SixGoalInsideState o p e f z g h k) (hm : step5 χ n m col τ s p z ≠ p z)
    (hz : o * p z 0 ≤ o * p h 0) : SixGoalInsideShape o p e f z g h k (step5 χ n m col τ s p z) := by
  obtain ⟨na, nb⟩ := S.toSixGoalInsideBase.blind hχ hp hs hm
  obtain ⟨A, r, H, h', T⟩ := sixGoalInside_to hχ hp S.pair hs S.zi.1 S.zi.2 na nb hm
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3; have c4 := S.c4
  have dn : ∀ v, v ≠ e → v ≠ f → o * p v 0 < o * p z 0 → v = k := fun v ve vf hv => by
    rcases S.all v ve vf with rfl | rfl | rfl | rfl
    exacts [by linarith, by linarith, by linarith, rfl]
  have up : ∀ v, v ≠ e → v ≠ f → o * p z 0 < o * p v 0 → v = g ∨ (v = h ∧ o * p z 0 < o * p h 0) := fun v ve vf hv => by
    rcases S.all v ve vf with rfl | rfl | rfl | rfl
    exacts [by linarith, Or.inl rfl, Or.inr ⟨rfl, hv⟩, by linarith]
  have er := dn r (fun h => na (h ▸ T.sr)) (fun h => nb (h ▸ T.sr)) T.cr
  have eh' := dn h' T.nh'.2.1 T.nh'.2.2 T.ch'
  have cf := le_of_eq (circ_ends S.pair.lev.symm).2
  have apart : A ≠ H := fun h => by
    subst h
    have e1 : r = h' := er.trans eh'.symm
    subst e1
    obtain ⟨g1, g2, -⟩ := T.kind.resolve_left T.lh.ne
    obtain ⟨t, t0, t1, a0, a1⟩ := T.B
    obtain ⟨t', t0', t1', b0, b1⟩ := T.B'
    exact S.out (sixGoalInside_homothety S.pair.lev.symm (S.pair.low z S.zi.1 S.zi.2) t0 t1 a0 a1 b0 b1 T.lev g2).1
  have uA := up A (fun h => na (h ▸ T.sk)) (fun h => nb (h ▸ T.sk)) T.ck
  have uH := up H T.nh.2.1 T.nh.2.2 T.ch
  have : A = g ∧ H = h ∧ o * p z 0 < o * p h 0 := by
    rcases uA with h1 | ⟨h1, h2⟩ <;> rcases uH with h3 | ⟨h3, h4⟩
    · exact absurd (h1.trans h3.symm) apart
    · exact ⟨h1, h3, h4⟩
    · exfalso
      rcases T.outk H T.nh.1 T.sh with h | ⟨h, -⟩
      · rw [h1, h3] at h; linarith
      · rw [h1, h3] at h; rw [h] at c4; exact lt_irrefl _ c4
    · exact absurd (h1.trans h3.symm) apart
  obtain ⟨e1, e2, zh⟩ := this
  subst e1 e2 er
  subst eh'
  have kd := T.kind.resolve_left (by rw [T.lev]; exact T.lh'.ne)
  obtain ⟨g1, g2, g3, g4⟩ := kd
  have te : turn (p e) (p H) (p z) = 0 := by have := fiveQuiet_between_turn T.B; unfold turn at this ⊢; linarith
  have tf : turn (p f) (p h') (p z) = 0 := by have := fiveQuiet_between_turn T.B'; unfold turn at this ⊢; linarith
  refine ⟨S, zh, T.lev, g3 H T.nh.1 T.sh S.ab.symm S.bc, T.lh, te, tf, T.sk, T.sh, T.sr, ?_, fun v vz sv => ?_, g4.imp id fun ⟨d1, d2, d3⟩ => ⟨d1, d2 H T.nh.1 T.sh S.ab.symm S.bc, d3⟩⟩
  · by_contra h
    exact (S.hd1 h hz).elim (fun h => h tf) fun h => h te
  · exact (S.all v (fun h => na (h ▸ sv)) (fun h => nb (h ▸ sv))).resolve_left vz

/-- **A move of `z` in the state** has the shape, from one of the two sides, for every choice. -/
theorem SixGoalInsideState.shape (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (S : SixGoalInsideState o p e f z g h k) (hm : step5 χ n m col τ s p z ≠ p z) :
    SixGoalInsideShape o p e f z g h k (step5 χ n m col τ s p z) ∨ SixGoalInsideShape (-o) p f e z k h g (step5 χ n m col τ s p z) := by
  rcases le_total (o * p z 0) (o * p h 0) with h | h
  · exact Or.inl (S.shape' hχ hp hs hm h)
  · exact Or.inr (S.swap.shape' hχ hp hs hm (by linarith))

/-- **The first move**: if `z` moves and the three others are in the disc then the state holds, for a fit order of them, for every choice. -/
theorem SixGoalInsideBase.start (S : SixGoalInsideBase o p e f z a b c) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : step5 χ n m col τ s p z ≠ p z)
    (iA : InDisc (p e) (p f) (p a)) (iB : InDisc (p e) (p f) (p b)) (iC : InDisc (p e) (p f) (p c)) : ∃ g h k, SixGoalInsideState o p e f z g h k := by
  obtain ⟨na, nb⟩ := S.blind hχ hp hs hm
  obtain ⟨A, r, H, h', T⟩ := sixGoalInside_to hχ hp S.pair hs S.zi.1 S.zi.2 na nb hm
  have t1 := T.ck; have t2 := T.cr; have t3 := T.ch; have t4 := T.ch'
  have inn : ∀ v, v ≠ z → v ≠ e → v ≠ f → InDisc (p e) (p f) (p v) := fun v vz ve vf => by
    rcases (S.all v ve vf).resolve_left vz with rfl | rfl | rfl <;> assumption
  have Ai : A ≠ e ∧ A ≠ f := ⟨fun h => na (h ▸ T.sk), fun h => nb (h ▸ T.sk)⟩
  have ri : r ≠ e ∧ r ≠ f := ⟨fun h => na (h ▸ T.sr), fun h => nb (h ▸ T.sr)⟩
  have ne : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨g1, g2, g3, -⟩ := T.kind.resolve_left (by
    intro h
    by_cases AH : A = H
    · have := T.lh; rw [← AH] at this; exact this.ne h
    by_cases rh : r = h'
    · have := T.lh'; rw [← rh, ← T.lev] at this; exact this.ne h
    have q1 := S.all A Ai.1 Ai.2; have q2 := S.all r ri.1 ri.2; have q3 := S.all H T.nh.2.1 T.nh.2.2; have q4 := S.all h' T.nh'.2.1 T.nh'.2.2
    have w1 := T.nk; have w2 := T.nr; have w3 := T.nh.1; have w4 := T.nh'.1
    have w5 := ne (t2.trans t1); have w6 := ne (t2.trans t3); have w7 := ne (t4.trans t1); have w8 := ne (t4.trans t3)
    clear * - q1 q2 q3 q4 w1 w2 w3 w4 w5 w6 w7 w8 AH rh
    omega)
  -- all robots, once three are known
  have mk : ∀ u v w, u ≠ e ∧ u ≠ f → v ≠ e ∧ v ≠ f → w ≠ e ∧ w ≠ f → u ≠ z → v ≠ z → w ≠ z → u ≠ v → u ≠ w → v ≠ w → SixGoalInsideBase o p e f z u v w := fun u v w hu hv hw uz vz wz uv uw vw => by
    refine ⟨S.pair, S.zi, hu, hv, hw, fun j je jf => ?_, S.out, uz, vz, wz, uv, uw, vw⟩
    have q1 := S.all u hu.1 hu.2; have q2 := S.all v hv.1 hv.2; have q3 := S.all w hw.1 hw.2; have q4 := S.all j je jf
    clear * - q1 q2 q3 q4 uz vz wz uv uw vw
    omega
  by_cases AH : A = H
  · by_cases rh : r = h'
    · exfalso
      subst AH rh
      obtain ⟨t, t0, t1, a0, a1⟩ := T.B
      obtain ⟨t', t0', t1', b0, b1⟩ := T.B'
      exact S.out (sixGoalInside_homothety S.pair.lev.symm (S.pair.low z S.zi.1 S.zi.2) t0 t1 a0 a1 b0 b1 T.lev g2).1
    · subst AH
      have lt : o * p r 0 < o * p h' 0 := (T.outr h' T.nh'.1 T.sh').resolve_right fun h => by
        have := g3 h' T.nh'.1 T.sh' (ne (t4.trans t1)) (Ne.symm rh); rw [T.lev] at this; linarith [h.2]
      have B := mk A h' r Ai T.nh'.2 ri T.nk T.nh'.1 T.nr (ne (t4.trans t1)).symm (ne (t2.trans t1)).symm (Ne.symm rh)
      have iH := inn h' T.nh'.1 T.nh'.2.1 T.nh'.2.2
      exact ⟨A, h', r, B, t2, lt, t1, t4.trans t1, inn A T.nk Ai.1 Ai.2, inn r T.nr ri.1 ri.2, fun h => absurd iH h, fun h => absurd iH h⟩
  · have lt : o * p H 0 < o * p A 0 := (T.outk H T.nh.1 T.sh).resolve_right fun h => by
      have := g3 H T.nh.1 T.sh (Ne.symm AH) (ne (t2.trans t3)).symm; linarith [h.2]
    have B := mk A H r Ai T.nh.2 ri T.nk T.nh.1 T.nr AH (ne (t2.trans t1)).symm (ne (t2.trans t3)).symm
    have iH := inn H T.nh.1 T.nh.2.1 T.nh.2.2
    exact ⟨A, H, r, B, t2, t2.trans t3, t1, lt, inn A T.nk Ai.1 Ai.2, inn r T.nr ri.1 ri.2, fun h => absurd iH h, fun h => absurd iH h⟩

namespace SixGoalInsideShape

variable (S : SixGoalInsideShape o p e f z g h k y)
include S

/-- Nobody in sight of `z` is as low as `z`. -/
theorem lowest (v : Fin n) (vz : v ≠ z) (sv : SeesOpaque p z v) : p z 1 < p v 1 := by
  have h1 := S.zl; have h2 := S.hl; have h3 := S.lev
  rcases S.only v vz sv with rfl | rfl | rfl <;> linarith

theorem kg : SeesOpaque p k g := by
  refine Distinct.sees_of fun l l1 l2 t t0 t1 e0 e1 => ?_
  have B : StageInside.Between p k l g := ⟨t, t0, t1, by linarith, by linarith⟩
  have h1 := S.zl; have h2 := S.hl; have h3 := S.lev
  have le1 : p l 1 = p g 1 := by obtain ⟨t, -, -, -, e⟩ := B; rw [e, S.lev]; ring
  have lo := S.pair.low g S.ai.1 S.ai.2
  have le : l ≠ e := fun h => by rw [h] at le1; linarith
  have lf : l ≠ f := fun h => by rw [h, S.pair.lev] at le1; linarith
  rcases S.all l le lf with rfl | rfl | rfl | rfl
  exacts [by linarith, l2 rfl, by linarith, l1 rfl]

theorem he (hp : Function.Injective p) : SeesOpaque p h e := by
  by_contra hn
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp S.pair (S.pair.low h S.bi.1 S.bi.2) hn
  have hc := (sixGoalCircle_betweenCol B (S.pair.strict S.bi.1 S.bi.2).2).1
  have c2 := S.c2; have zh := S.zh
  have lg : l = g := by
    rcases S.all l le lf with rfl | rfl | rfl | rfl
    exacts [by linarith, rfl, absurd rfl l1, by linarith]
  subst lg
  have t := fiveQuiet_between_turn B
  have te := S.te
  have := (sixGoalInside_line2 (show turn (p e) (p h) (p z) = 0 from te) (show turn (p e) (p h) (p l) = 0 by unfold turn at t ⊢; linarith)
    (sixGoalInside_col (S.pair.strict S.bi.1 S.bi.2).2).symm).2
  exact sixGoalCircle_hides S.bz S.ab.symm (sixGoalCircle_betweenOf (o := o) (p := p) (i := z) (l := h) (j := l) (by unfold turn at this ⊢; linarith) S.zh S.c4) S.sg

variable (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
include hχ hp hs

/-- **The three others in the round of a move of `z`**: each rests or goes to an irrational place of the circle. -/
theorem movers (jz : j ≠ z) (je : j ≠ e) (jf : j ≠ f) : step5 χ n m col τ s p j = p j ∨ (SixGoalCircleMove p e f z j (step5 χ n m col τ s p j) ∧ step5 χ n m col τ s p j 0 ≠ p j 0) := by
  by_cases hm : step5 χ n m col τ s p j = p j
  · exact Or.inl hm
  right
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3; have c4 := S.c4; have zh := S.zh; have h1 := S.zl; have h2 := S.hl; have h3 := S.lev
  have st := S.toSixGoalInsideState
  rcases (S.all j je jf).resolve_left jz with rfl | rfl | rfl
  · exact sixGoalUnseen_mover hχ hp S.pair hs je jf jz S.zi S.out (Or.inl (st.ge hp)) (StageInside.sees_symm S.sg) (fun _ => S.noReason je jf st.topG) hm
  · refine sixGoalUnseen_mover hχ hp S.pair hs je jf jz S.zi S.out (Or.inl (S.he hp)) (StageInside.sees_symm S.sh) (fun _ => ?_) hm
    have lo := S.pair.low j je jf
    have lf := S.pair.lev
    rintro (⟨v, vb, -, v0, -⟩ | ⟨v, -, -, -, l1, -, v0, -⟩)
    · have v0' : o * p v 0 = o * p j 0 := by rw [v0]
      obtain ⟨d1, d2⟩ := S.pair.strict je jf
      by_cases ve : v = e
      · rw [ve] at v0'; linarith
      by_cases vf : v = f
      · rw [vf] at v0'; linarith
      rcases S.all v ve vf with rfl | rfl | rfl | rfl
      exacts [by linarith, by linarith, vb rfl, by linarith]
    · by_cases ve : v = e
      · rw [ve] at l1; linarith
      by_cases vf : v = f
      · rw [vf] at l1; linarith
      rcases S.all v ve vf with rfl | rfl | rfl | rfl
      exacts [by linarith, by linarith, lt_irrefl _ v0, by linarith]
  · exact sixGoalUnseen_mover hχ hp S.pair hs je jf jz S.zi S.out (Or.inr (st.kf hp)) (StageInside.sees_symm S.sk) (fun _ => st.swap.noReason jf je st.swap.topG) hm

/-- `g` at an irrational place of the circle rests. -/
theorem irrG (hI : SixGoalCircleIrr p e f g) : step5 χ n m col τ s p g = p g := by
  rcases S.movers (col := col) (τ := τ) hχ hp hs S.az S.ai.1 S.ai.2 with h1 | ⟨M, -⟩
  · exact h1
  exfalso
  obtain ⟨u, ug, -, uo, ut⟩ := M.block hI
  obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
  have uz : u = z := by
    by_contra uz
    by_cases ue : u = e
    · rw [ue] at uo; exact uo (le_of_eq ce)
    by_cases uf : u = f
    · rw [uf] at uo; exact uo (le_of_eq cf)
    rcases S.all u ue uf with h | h | h | h
    exacts [uz h, ug h, uo (h ▸ S.inH), uo (h ▸ S.inK)]
  rw [uz] at ut
  have te := S.te
  rcases ut with t | t
  · have := (sixGoalInside_line2 t (show turn (p e) (p z) (p h) = 0 by unfold turn at te ⊢; linarith) (sixGoalInside_col (S.pair.strict S.zi.1 S.zi.2).2).symm).2
    exact sixGoalCircle_hides S.bz S.ab.symm (sixGoalCircle_betweenOf (o := o) (p := p) (i := z) (l := h) (j := g) (by unfold turn at this ⊢; linarith) S.zh S.c4) S.sg
  · have B := sixGoalInside_between (o := o) (p := p) (i := g) (l := z) (j := f) (by unfold turn at t ⊢; linarith) S.c3 (S.pair.strict S.zi.1 S.zi.2).1
    exact S.out (SixGoalUnseenState.inside hp S.inG (le_of_eq cf) S.ai.2 B).1

/-- **What changes of `g` and `k` in the round of a move of `z`.** -/
theorem change : (SixGoalCircleIrr p e f g → step5 χ n m col τ s p g = p g) ∧
    (∀ j, j = g ∨ j = k → step5 χ n m col τ s p j ≠ p j → OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∧ ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p j)) ∧
      (step5 χ n m col τ s p k ≠ p k → step5 χ n m col τ s p k 1 ≠ p g 1) := by
  refine ⟨S.irrG hχ hp hs, fun j hj hm => ?_, fun hm => ?_⟩
  · have M := ((S.movers (col := col) (τ := τ) hχ hp hs (j := j) (by rcases hj with rfl | rfl; exacts [S.az, S.cz]) (by rcases hj with rfl | rfl; exacts [S.ai.1, S.ci.1])
      (by rcases hj with rfl | rfl; exacts [S.ai.2, S.ci.2])).resolve_left hm).1
    exact ⟨M.circ, M.irr⟩
  · have M := ((S.movers (col := col) (τ := τ) hχ hp hs S.cz S.ci.1 S.ci.2).resolve_left hm).1
    exact (M.lev g S.ac S.kg).symm

theorem nearH : SixGoalInsideNear p h (step5 χ n m col τ s p h) :=
  (S.movers hχ hp hs S.bz S.bi.1 S.bi.2).imp id fun h => h.1.short

/-- **The places after the round of a move of `z`**: the state, or `z` is at the side of the others. -/
theorem land (hy : y = step5 χ n m col τ s p z) (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) (out : ¬ InDisc (q e) (q f) (q z)) :
    SixGoalInsideState o q e f z g h k ∨ SixGoalInsideDone o q e f z := by
  have ho := S.pair.ho
  have mv := fun {j} (jz : j ≠ z) (je : j ≠ e) (jf : j ≠ f) => S.movers (col := col) (τ := τ) hχ hp hs jz je jf
  rw [← es] at mv hy
  have B : SixGoalInsideBase o q e f z g h k := ⟨H, S.zi, S.ai, S.bi, S.ci, S.all, out, S.az, S.bz, S.cz, S.ab, S.ac, S.bc⟩
  have near : ∀ {j}, j ≠ z → j ≠ e → j ≠ f → SixGoalInsideNear p j (q j) := fun jz je jf => (mv jz je jf).imp id fun h => h.1.short
  have ins : ∀ {j}, j ≠ z → j ≠ e → j ≠ f → InDisc (p e) (p f) (p j) → InDisc (q e) (q f) (q j) := fun jz je jf hj => by
    rw [ee, ef]
    rcases mv jz je jf with h | h
    · rw [h]; exact hj
    · exact le_of_eq h.1.circ
  have iG := ins S.az S.ai.1 S.ai.2 S.inG
  have iH := ins S.bz S.bi.1 S.bi.2 S.inH
  have iK := ins S.cz S.ci.1 S.ci.2 S.inK
  have sG := near S.az S.ai.1 S.ai.2
  have sH := near S.bz S.bi.1 S.bi.2
  have sK := near S.cz S.ci.1 S.ci.2
  have kh := sixGoalInside_order ho sK sH S.c2
  have hg := sixGoalInside_order ho sH sG S.c4
  have fin : o * q k 0 < o * q z 0 → o * q z 0 < o * q g 0 → SixGoalInsideState o q e f z g h k := fun h1 h2 => ⟨B, h1, kh, h2, hg, iG, iK, fun h => absurd iH h, fun h => absurd iH h⟩
  have nearZ : (∀ i, p i 0 ≠ p z 0 → |y 0 - p z 0| < |p i 0 - p z 0| / 3) → SixGoalInsideState o q e f z g h k := fun h => by
    have sZ : SixGoalInsideNear p z (q z) := Or.inr (by rw [← hy]; exact h)
    exact fin (sixGoalInside_order ho sK sZ S.c1) (sixGoalInside_order ho sZ sG S.c3)
  rcases S.go with hO | ⟨-, -, hO | hO, -⟩
  · exact Or.inl (nearZ hO.short)
  · exact Or.inl (nearZ hO)
  obtain ⟨w1, w2⟩ := sixGoalInside_cols S.lev ho (le_of_eq hO) (S.c1.trans S.c3)
  have not : ∀ {j}, InDisc (p e) (p f) (p j) → y ≠ p j := fun hj h => by rw [ee, ef, ← hy, h] at out; exact out hj
  have o0 : o ≠ 0 := by rcases ho with h | h <;> rw [h] <;> norm_num
  have l1 : o * p k 0 < o * q z 0 := by
    rw [← hy]
    refine lt_of_le_of_ne w1 fun h0 => not S.inK (sixGoalInside_atEnd S.lev.symm ((fiveEndlessRun_circ_swap S.lev).1 hO) (mul_left_cancel₀ o0 h0.symm))
  have l2 : o * q z 0 < o * p g 0 := by
    rw [← hy]
    refine lt_of_le_of_ne w2 fun h0 => not S.inG (sixGoalInside_atEnd S.lev hO (mul_left_cancel₀ o0 h0))
  rcases lt_or_ge (o * q k 0) (o * q z 0) with k1 | k1
  swap
  · have M := ((mv S.cz S.ci.1 S.ci.2).resolve_left fun h => by rw [h] at k1; linarith).1
    exact Or.inr ⟨k, h, g, Or.inr (Or.inl ⟨B.ba.cb.ba, k1, kh, hg, by rw [ee, ef]; exact M.circ, iG⟩)⟩
  rcases lt_or_ge (o * q z 0) (o * q g 0) with g1 | g1
  · exact Or.inl (fin k1 g1)
  · have M := ((mv S.az S.ai.1 S.ai.2).resolve_left fun h => by rw [h] at g1; linarith).1
    exact Or.inr ⟨g, h, k, Or.inr (Or.inr (Or.inl ⟨B.swap, by linarith, by linarith, by linarith, (fiveEndlessRun_circ_swap H.lev.symm).1 (by rw [ee, ef]; exact M.circ), (fiveQuiet_disc_swap H.lev.symm).1 iK⟩))⟩

end SixGoalInsideShape

/-! ## The number that falls from move to move -/

/-- One for a robot that is not at an irrational place of the circle. -/
def sixGoalInsideOpen (p : Config n) (e f j : Fin n) : ℕ := if SixGoalCircleIrr p e f j then 0 else 1

/-- **The rank of a place of `z`** while `g` and `k` rest: 2 or 1 or 0 on the circle over them; off it, 3 if the line of `f` and `k` meets the circle at an irrational place, and 0 if not. -/
def sixGoalInsideRank (p : Config n) (f z g h k : Fin n) : ℕ :=
  if OnCirc (p g) (p k) (p z) then (if OnCirc (p g) (p k) (p h) then 2 else if FiveSingleBlindRat (p g) (p k) (p z) then 1 else 0)
  else if ∃ Y, OnCirc (p g) (p k) Y ∧ Y 1 < p g 1 ∧ turn (p f) (p k) Y = 0 ∧ ¬ FiveSingleBlindRat (p g) (p k) Y then 3 else 0

/-- **The number that falls from one move of `z` to the next**; it is at most 11. -/
def sixGoalInsideBill (p : Config n) (e f z g h k : Fin n) : ℕ := 4 * (sixGoalInsideOpen p e f g + sixGoalInsideOpen p e f k) + sixGoalInsideRank p f z g h k

theorem sixGoalInside_rank3 : sixGoalInsideRank p f z g h k ≤ 3 := by unfold sixGoalInsideRank; split_ifs <;> omega

theorem sixGoalInside_open1 : sixGoalInsideOpen p e f j ≤ 1 := by unfold sixGoalInsideOpen; split_ifs <;> omega

theorem sixGoalInside_bill11 : sixGoalInsideBill p e f z g h k ≤ 11 := by
  have h1 := sixGoalInside_rank3 (p := p) (f := f) (z := z) (g := g) (h := h) (k := k)
  have h2 := sixGoalInside_open1 (p := p) (e := e) (f := f) (j := g)
  have h3 := sixGoalInside_open1 (p := p) (e := e) (f := f) (j := k)
  unfold sixGoalInsideBill; omega

theorem sixGoalInside_openEq (h : q j = p j) (ee : q e = p e) (ef : q f = p f) : sixGoalInsideOpen q e f j = sixGoalInsideOpen p e f j := by
  unfold sixGoalInsideOpen SixGoalCircleIrr; rw [h, ee, ef]

theorem sixGoalInside_openSwap (hl : p e 1 = p f 1) : sixGoalInsideOpen p f e j = sixGoalInsideOpen p e f j := by
  have : SixGoalCircleIrr p f e j ↔ SixGoalCircleIrr p e f j := by
    unfold SixGoalCircleIrr; rw [fiveEndlessRun_circ_swap hl, fiveQuiet_rat_swap hl]
  unfold sixGoalInsideOpen; simp only [this]

theorem sixGoalInside_open0 (h : SixGoalCircleIrr p e f j) : sixGoalInsideOpen p e f j = 0 := ite_eq_left h

theorem sixGoalInside_openN (h : ¬ SixGoalCircleIrr p e f j) : sixGoalInsideOpen p e f j = 1 := ite_eq_right h

/-- **From one move of `z` to the next the number falls**: `p` the places in the round of a move, `p1` one round later, `q` in the round of the next move; `z` moves in between only once. -/
theorem sixGoalInside_drop (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : p1 = step5 χ n m col τ s p) (hm : p1 z ≠ p z) (Q : SixGoalInsideShape o q e f z g h k y')
    (ee : q e = p e) (ef : q f = p f) (e1 : p1 e = p e) (f1 : p1 f = p f) (zz : q z = p1 z) (kk : q k = p1 k) (hh : q h = p1 h)
    (gg : q g = p1 g ∨ (¬ SixGoalCircleIrr p1 e f g ∧ SixGoalCircleIrr q e f g)) :
    (SixGoalInsideShape o p e f z g h k (p1 z) → sixGoalInsideBill q e f z g h k < sixGoalInsideBill p e f z g h k) ∧
      (SixGoalInsideShape (-o) p f e z k h g (p1 z) → sixGoalInsideBill q e f z g h k < sixGoalInsideBill p f e z k h g) := by
  have irr1 : ∀ {j}, SixGoalCircleIrr p1 e f j ↔ OnCirc (p e) (p f) (p1 j) ∧ ¬ FiveSingleBlindRat (p e) (p f) (p1 j) := by unfold SixGoalCircleIrr; rw [e1, f1]
  have irrQ : ∀ {j}, q j = p1 j → (SixGoalCircleIrr q e f j ↔ SixGoalCircleIrr p1 e f j) := fun h => by unfold SixGoalCircleIrr; rw [h, ee, ef, e1, f1]
  have irrP : ∀ {j}, p1 j = p j → (SixGoalCircleIrr p1 e f j ↔ SixGoalCircleIrr p e f j) := fun h => by unfold SixGoalCircleIrr; rw [h, e1, f1]
  have lvQ := Q.lev
  have r3 := sixGoalInside_rank3 (p := q) (f := f) (z := z) (g := g) (h := h) (k := k)
  have oG := sixGoalInside_open1 (p := p) (e := e) (f := f) (j := g)
  have oK := sixGoalInside_open1 (p := p) (e := e) (f := f) (j := k)
  -- a place that is not one of the irrational ones becomes one
  have up : ¬ SixGoalCircleIrr p e f g → SixGoalCircleIrr q e f g → (SixGoalCircleIrr p e f k → SixGoalCircleIrr q e f k) →
      sixGoalInsideOpen q e f g + sixGoalInsideOpen q e f k + 1 ≤ sixGoalInsideOpen p e f g + sixGoalInsideOpen p e f k := fun h1 h2 h3 => by
    rw [sixGoalInside_openN h1, sixGoalInside_open0 h2]
    by_cases h4 : SixGoalCircleIrr p e f k
    · rw [sixGoalInside_open0 h4, sixGoalInside_open0 (h3 h4)]
    · rw [sixGoalInside_openN h4]; have := sixGoalInside_open1 (p := q) (e := e) (f := f) (j := k); omega
  have up' : ¬ SixGoalCircleIrr p e f k → SixGoalCircleIrr q e f k → (SixGoalCircleIrr p e f g → SixGoalCircleIrr q e f g) →
      sixGoalInsideOpen q e f g + sixGoalInsideOpen q e f k + 1 ≤ sixGoalInsideOpen p e f g + sixGoalInsideOpen p e f k := fun h1 h2 h3 => by
    rw [sixGoalInside_openN h1, sixGoalInside_open0 h2]
    by_cases h4 : SixGoalCircleIrr p e f g
    · rw [sixGoalInside_open0 h4, sixGoalInside_open0 (h3 h4)]
    · rw [sixGoalInside_openN h4]; have := sixGoalInside_open1 (p := q) (e := e) (f := f) (j := g); omega
  have gI : SixGoalCircleIrr p1 e f g → q g = p1 g := fun h => gg.resolve_right fun h' => h'.1 h
  have gM : SixGoalCircleIrr p1 e f g → SixGoalCircleIrr q e f g := fun h => (irrQ (gI h)).2 h
  constructor <;> intro S <;> obtain ⟨C1, C2, C3⟩ := S.change (col := col) (τ := τ) hχ hp hs <;> rw [← es] at C1 C2 C3
  · -- the same side
    by_cases same : q g = p g ∧ q k = p k
    swap
    · have := (show sixGoalInsideOpen q e f g + sixGoalInsideOpen q e f k + 1 ≤ sixGoalInsideOpen p e f g + sixGoalInsideOpen p e f k by
        have qg : q g ≠ p g := fun h => by
          have h1 : q k ≠ p k := fun h' => same ⟨h, h'⟩
          rw [kk] at h1 lvQ
          exact C3 h1 (by rw [← lvQ, h])
        have kI : SixGoalCircleIrr p e f k → SixGoalCircleIrr q e f k := fun h => (irrQ kk).2 (by
          by_cases h1 : p1 k = p k
          · exact (irrP h1).2 h
          · exact irr1.2 (C2 k (Or.inr rfl) h1))
        by_cases h1 : p1 g = p g
        · have h2 := gg.resolve_left fun h => qg (h.trans h1)
          exact up (fun h => h2.1 ((irrP h1).2 h)) h2.2 kI
        · exact up (fun h => h1 (C1 h)) (gM (irr1.2 (C2 g (Or.inl rfl) h1))) kI)
      unfold sixGoalInsideBill; omega
    obtain ⟨sg, sk⟩ := same
    have hy : p1 z = q z := zz.symm
    have zlow := S.zl; have zl' := Q.zl; have hl' := Q.hl; have hl := S.hl
    unfold sixGoalInsideBill
    rw [sixGoalInside_openEq sg ee ef, sixGoalInside_openEq sk ee ef]
    refine Nat.add_lt_add_left ?_ _
    have tfQ := Q.tf
    rw [ef, sk] at tfQ
    unfold sixGoalInsideRank
    rw [sg, sk, ef]
    by_cases on : OnCirc (p g) (p k) (p z)
    · have rat : ¬ OnCirc (p g) (p k) (q z) → FiveSingleBlindRat (p g) (p k) (p z) := fun h => by
        rcases S.go with G | ⟨-, -, -, G⟩
        · exact (G.rat on).resolve_right fun ⟨v, v1, v2, v3⟩ => absurd (S.lowest v v1 v2) (not_lt.2 v3)
        · exact G (by rw [hy]; exact h)
      have lk : p f 1 ≠ p k 1 := by have := S.pair.low k S.ci.1 S.ci.2; rw [S.pair.lev]; exact this.ne'
      have uniq : ∀ Y, OnCirc (p g) (p k) Y → Y 1 < p g 1 → turn (p f) (p k) Y = 0 → Y = p z := fun Y h1 h2 h3 =>
        sixGoalInside_second S.lev lk h1 on h2 (by linarith) h3 S.tf
      have off : ¬ OnCirc (p g) (p k) (q z) := fun h => hm (hy.trans (uniq _ h (by rw [← sg]; linarith) tfQ))
      rw [ite_eq_left on, ite_eq_right off, ite_eq_right (fun ⟨Y, h1, h2, h3, h4⟩ => h4 (by rw [uniq Y h1 h2 h3]; exact rat off)), ite_eq_left (rat off)]
      split_ifs <;> omega
    · have G : SixGoalCircleShort p z g k (p1 z) := S.go.resolve_right fun h => on h.1
      have on' : OnCirc (p g) (p k) (p1 z) := (G.down on).resolve_right fun ⟨v, v1, v2, v3⟩ => absurd (S.lowest v v1 v2) (not_lt.2 v3)
      have ex : ∃ Y, OnCirc (p g) (p k) Y ∧ Y 1 < p g 1 ∧ turn (p f) (p k) Y = 0 ∧ ¬ FiveSingleBlindRat (p g) (p k) Y := ⟨p1 z, on', by rw [hy, ← sg]; linarith, by rw [hy]; exact tfQ, G.irr on'⟩
      rw [ite_eq_right on, ite_eq_left (show OnCirc (p g) (p k) (q z) by rw [zz]; exact on'), ite_eq_left ex]
      split_ifs <;> omega
  · -- the other side
    have hl0 : p e 1 = p f 1 := S.pair.lev
    have cs := fun y => fiveEndlessRun_circ_swap (Y := y) hl0
    have rs := fun y => fiveQuiet_rat_swap (y := y) hl0
    have sw : ∀ {j}, SixGoalCircleIrr p f e j ↔ SixGoalCircleIrr p e f j := fun {j} => by unfold SixGoalCircleIrr; rw [cs, rs]
    have C2' : ∀ j, j = k ∨ j = g → p1 j ≠ p j → SixGoalCircleIrr p1 e f j := fun j hj h => by
      obtain ⟨h1, h2⟩ := C2 j hj h
      exact irr1.2 ⟨(cs _).2 h1, fun h' => h2 ((rs _).1 h')⟩
    by_cases same : q g = p g ∧ q k = p k
    swap
    · have := (show sixGoalInsideOpen q e f g + sixGoalInsideOpen q e f k + 1 ≤ sixGoalInsideOpen p e f g + sixGoalInsideOpen p e f k by
        by_cases k1 : p1 k = p k
        · have kI : SixGoalCircleIrr p e f k → SixGoalCircleIrr q e f k := fun h => (irrQ kk).2 ((irrP k1).2 h)
          have qg : q g ≠ p g := fun h => same ⟨h, kk.trans k1⟩
          by_cases g1 : p1 g = p g
          · have h2 := gg.resolve_left fun h => qg (h.trans g1)
            exact up (fun h => h2.1 ((irrP g1).2 h)) h2.2 kI
          · exfalso
            have h3 := gI (C2' g (Or.inr rfl) g1)
            exact C3 g1 (by rw [← h3, lvQ, kk, k1])
        · refine up' (fun h => k1 (C1 (sw.2 h))) ((irrQ kk).2 (C2' k (Or.inl rfl) k1)) fun h => ?_
          by_cases g1 : p1 g = p g
          · exact gM ((irrP g1).2 h)
          · exact gM (C2' g (Or.inr rfl) g1))
      have o1 := sixGoalInside_openSwap (j := g) hl0
      have o2 := sixGoalInside_openSwap (j := k) hl0
      unfold sixGoalInsideBill; rw [o1, o2]; omega
    obtain ⟨sg, sk⟩ := same
    unfold sixGoalInsideBill
    rw [sixGoalInside_openEq sg ee ef, sixGoalInside_openEq sk ee ef, sixGoalInside_openSwap (j := g) hl0, sixGoalInside_openSwap (j := k) hl0, add_comm (sixGoalInsideOpen p e f k)]
    refine Nat.add_lt_add_left ?_ _
    have nH := S.nearH (col := col) (τ := τ) hχ hp hs
    rw [← es] at nH
    have zh := S.zh; have zh' := Q.zh
    have far : ¬ ∀ i, p i 0 ≠ p z 0 → |p1 z 0 - p z 0| < |p i 0 - p z 0| / 3 := fun h => by
      have := sixGoalInside_order (q := p1) S.pair.ho (Or.inr h : SixGoalInsideNear p z (p1 z)) nH S.zh
      rw [zz, hh] at zh'; linarith
    have G := S.go.resolve_left fun h => far h.short
    obtain ⟨d1, d2, d3, -⟩ := G
    have d3 := d3.resolve_left far
    have w := fun y => fiveEndlessRun_circ_swap (Y := y) S.lev
    have zlow := S.zl; have hl := S.hl; have zl' := Q.zl; have hl' := Q.hl
    unfold sixGoalInsideRank
    rw [ite_eq_left d1, ite_eq_left d2, sg, sk]
    have offH : ¬ OnCirc (p g) (p k) (q h) := fun hO => by
      refine sixGoalInside_twice (o := -o) (A := p g) (B := p k) (X := p z) (U := p h) (Y := q z) (V := q h) S.lev.symm ((w _).1 d1) ((w _).1 d2) (by rw [zz]; exact (w _).1 d3) hO zlow (by rw [← S.lev]; exact hl)
        zl' (by rw [← sg]; exact hl') S.pair.ho zh (by linarith) ?_
      rw [hh]
      exact nH.imp (fun h => by rw [h]) fun h => h z (sixGoalInside_col zh)
    rw [ite_eq_left (show OnCirc (p g) (p k) (q z) by rw [zz]; exact (w _).1 d3), ite_eq_right offH]
    split_ifs <;> omega

end Move

/-! ## The count -/

section Count

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {o : ℝ} {y' : P} {a b e f g h i j k z : Fin n} {u v T r t t' : ℕ}

/-- Six robots: four are between the ends. -/
theorem sixGoalInside_card {a b : Fin 6} (hab : a ≠ b) : (fiveQuietInner a b).card = 4 := by
  have h : fiveQuietInner a b = (Finset.univ.erase a).erase b := by
    ext j
    rw [fiveQuiet_inner]
    simp [and_comm]
  rw [h, Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (by simp)]
  simp

/-- The four robots between the ends by name. -/
theorem sixGoalInside_base (four : (fiveQuietInner a b).card = 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) p a b) (out : ¬ InDisc (p a) (p b) (p z)) :
    ∃ x y w, SixGoalInsideBase (-1) p a b z x y w := by
  have h3 : ((fiveQuietInner a b).erase z).card = 3 := by rw [Finset.card_erase_of_mem hz, four]
  obtain ⟨x, y, w, xy, xw, yw, E⟩ := Finset.card_eq_three.1 h3
  have mem : ∀ j, j ∈ (fiveQuietInner a b).erase z ↔ j = x ∨ j = y ∨ j = w := fun j => by rw [E]; simp
  have inn : ∀ j, (j = x ∨ j = y ∨ j = w) → j ≠ z ∧ j ≠ a ∧ j ≠ b := fun j hj => by
    have := Finset.mem_erase.1 ((mem j).2 hj)
    exact ⟨this.1, fiveQuiet_inner.1 this.2⟩
  obtain ⟨x1, x2⟩ := inn x (Or.inl rfl)
  obtain ⟨y1, y2⟩ := inn y (Or.inr (Or.inl rfl))
  obtain ⟨w1, w2⟩ := inn w (Or.inr (Or.inr rfl))
  refine ⟨x, y, w, H, fiveQuiet_inner.1 hz, x2, y2, w2, fun j ja jb => ?_, out, x1, y1, w1, xy, xw, yw⟩
  by_cases jz : j = z
  · exact Or.inl jz
  · exact Or.inr ((mem j).1 (Finset.mem_erase.2 ⟨jz, fiveQuiet_inner.2 ⟨ja, jb⟩⟩))

/-- **The window**: in the rounds from `u` to before `T` the ends `e`, `f` rest and are a `Pair`, and `z` is outside their disc. -/
structure SixGoalInsideWindow (o : ℝ) (c : ℕ → Config n) (e f z : Fin n) (u T : ℕ) : Prop where
  pair : ∀ r, u ≤ r → r < T → Pair o (c r) e f
  re : ∀ r, u ≤ r → r < T → c r e = c u e
  rf' : ∀ r, u ≤ r → r < T → c r f = c u f
  out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r e) (c r f) (c r z)

theorem SixGoalInsideWindow.swap (W : SixGoalInsideWindow o c e f z u T) : SixGoalInsideWindow (-o) c f e z u T :=
  ⟨fun r h1 h2 => Pair.swap (W.pair r h1 h2), W.rf', W.re, fun r h1 h2 h => W.out r h1 h2 ((fiveQuiet_disc_swap (W.pair r h1 h2).lev).1 h)⟩

theorem SixGoalInsideWindow.round (W : SixGoalInsideWindow o c e f z u T) (hr : Run (step5 χ) col σ c) (h1 : u ≤ r) (h2 : r + 1 < T) (zz : c (r + 1) z = c r z) :
    ∃ s, SixGoalInsideRound χ col (σ r) s o (c r) (c (r + 1)) e f z := by
  obtain ⟨s, hs, es⟩ := hr.step r
  exact ⟨s, hr.inj r, hr.inj (r + 1), hs, W.pair (r + 1) (by omega) h2, (W.re (r + 1) (by omega) h2).trans (W.re r h1 (by omega)).symm,
    (W.rf' (r + 1) (by omega) h2).trans (W.rf' r h1 (by omega)).symm, zz, es⟩

/-- **While `z` rests the state stays**, or the three others were on the circle in a round, for every choice. -/
theorem sixGoalInside_track (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (W : SixGoalInsideWindow o c e f z u T) (ut : u ≤ t) (S : SixGoalInsideState o (c t) e f z g h k) :
    ∀ r, t ≤ r → r < T → (∀ x, t ≤ x → x < r → c (x + 1) z = c x z) →
      (∀ x, t ≤ x → x ≤ r → SixGoalInsideState o (c x) e f z g h k ∧ (x < r → ¬ SixGoalInsideOn o (c x) e f z g h k)) ∨ SixGoalInsideDone o (c r) e f z := by
  intro r h1
  induction r, h1 using Nat.le_induction with
  | base =>
    intro _ _
    refine Or.inl fun x x1 x2 => ?_
    obtain rfl : x = t := by omega
    exact ⟨S, fun h => absurd h (lt_irrefl _)⟩
  | succ r h1 ih =>
    intro h2 rest
    obtain ⟨s, R⟩ := W.round hr (by omega) h2 (rest r h1 (by omega))
    rcases ih (by omega) fun x x1 x2 => rest x x1 (by omega) with A | D
    · by_cases no : SixGoalInsideOn o (c r) e f z g h k
      · exact Or.inr (SixGoalInsideDone.next hχ ⟨g, h, k, Or.inl no⟩ R)
      left
      intro x x1 x2
      rcases x2.eq_or_lt with rfl | x3
      · exact ⟨(A r h1 le_rfl).1.next hχ R no, fun h => absurd h (lt_irrefl _)⟩
      · refine ⟨(A x x1 (by omega)).1, fun _ => ?_⟩
        rcases (show x ≤ r by omega).eq_or_lt with rfl | x4
        · exact no
        · exact (A x x1 (by omega)).2 x4
    · exact Or.inr (D.next hχ R)

/-- **Backwards from the next move of `z`** to the round after the last one, for every choice. -/
theorem sixGoalInside_back (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (W : SixGoalInsideWindow o c e f z u T) (ut : u ≤ t) (tT : t' < T) (rest : ∀ x, t ≤ x → x < t' → c (x + 1) z = c x z)
    (A : ∀ x, t ≤ x → x ≤ t' → SixGoalInsideState o (c x) e f z g h k ∧ (x < t' → ¬ SixGoalInsideOn o (c x) e f z g h k)) (Q : SixGoalInsideShape o (c t') e f z g h k y') :
    ∀ d r, r + d = t' → t ≤ r → o * c r z 0 ≤ o * c r h 0 ∧ turn (c r f) (c r k) (c r z) = 0 ∧ turn (c r e) (c r h) (c r z) = 0 ∧ c t' z = c r z ∧ c t' k = c r k ∧ c t' h = c r h ∧
      (c t' g = c r g ∨ (¬ SixGoalCircleIrr (c r) e f g ∧ SixGoalCircleIrr (c t') e f g)) := by
  intro d
  induction d with
  | zero =>
    intro r h1 _
    obtain rfl : r = t' := by omega
    exact ⟨Q.zh.le, Q.tf, Q.te, rfl, rfl, rfl, Or.inl rfl⟩
  | succ d ih =>
    intro r h1 h2
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ih (r + 1) (by omega) (by omega)
    obtain ⟨s, R⟩ := W.round hr (by omega) (by omega) (rest r h2 (by omega))
    obtain ⟨S, no⟩ := A r h2 (by omega)
    obtain ⟨d1, d2, d3, d4⟩ := S.back hχ R (no (by omega)) b1 b2 b3
    rw [R.ef, R.zz, d2] at b2
    rw [R.ee, R.zz, d3] at b3
    refine ⟨d1, b2, b3, b4.trans R.zz, b5.trans d2, b6.trans d3, ?_⟩
    rcases d4 with d4 | ⟨d4, d5⟩ <;> rcases b7 with b7 | ⟨b7, b8⟩
    · exact Or.inl (b7.trans d4)
    · refine Or.inr ⟨fun h => b7 ?_, b8⟩
      unfold SixGoalCircleIrr at h ⊢
      rw [R.ee, R.ef, d4]; exact h
    · refine Or.inr ⟨d4, ?_⟩
      have e1 := (W.re t' (by omega) tT).trans (W.re (r + 1) (by omega) (by omega)).symm
      have f1 := (W.rf' t' (by omega) tT).trans (W.rf' (r + 1) (by omega) (by omega)).symm
      unfold SixGoalCircleIrr at d5 ⊢
      rw [e1, f1, b7]; exact d5
    · exact absurd d5 b7

/-- **The number falls from a move of `z` in the round `t` to the next one in the round `t'`**, for every choice. -/
theorem sixGoalInside_fall (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (W : SixGoalInsideWindow o c e f z u T) (ut : u ≤ t) (tt : t < t') (tT : t' < T) (hm : c (t + 1) z ≠ c t z)
    (rest : ∀ x, t + 1 ≤ x → x < t' → c (x + 1) z = c x z)
    (A : ∀ x, t + 1 ≤ x → x ≤ t' → SixGoalInsideState o (c x) e f z g h k ∧ (x < t' → ¬ SixGoalInsideOn o (c x) e f z g h k)) (Q : SixGoalInsideShape o (c t') e f z g h k y') :
    (SixGoalInsideShape o (c t) e f z g h k (c (t + 1) z) → sixGoalInsideBill (c t') e f z g h k < sixGoalInsideBill (c t) e f z g h k) ∧
      (SixGoalInsideShape (-o) (c t) f e z k h g (c (t + 1) z) → sixGoalInsideBill (c t') e f z g h k < sixGoalInsideBill (c t) f e z k h g) := by
  obtain ⟨-, -, -, b4, b5, b6, b7⟩ := sixGoalInside_back hχ hr W (by omega) tT rest A Q (t' - (t + 1)) (t + 1) (by omega) le_rfl
  obtain ⟨s, hs, es⟩ := hr.step t
  have E := fun r (h1 : u ≤ r) (h2 : r < T) => (W.re r h1 h2).trans (W.re t ut (by omega)).symm
  have F := fun r (h1 : u ≤ r) (h2 : r < T) => (W.rf' r h1 h2).trans (W.rf' t ut (by omega)).symm
  exact sixGoalInside_drop hχ (hr.inj t) hs es hm Q (E t' (by omega) tT) (F t' (by omega) tT) (E (t + 1) (by omega) (by omega)) (F (t + 1) (by omega) (by omega)) b4 b5 b6 b7

/-- The rounds of a window that begins with a move. -/
theorem sixGoalInside_steps (tT : t < T) (hm : c (t + 1) z ≠ c t z) : (sixGoalCircleSteps c z t T).card = (sixGoalCircleSteps c z (t + 1) T).card + 1 := by
  have h : sixGoalCircleSteps c z t T = insert t (sixGoalCircleSteps c z (t + 1) T) := by
    ext x
    unfold sixGoalCircleSteps
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases h1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨⟨h, h2⟩, h3⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨le_rfl, tT⟩, hm⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  rw [h, Finset.card_insert_of_notMem]
  intro h
  have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h).1).1
  omega

/-- **After a move of `z` whose number is at most `N` it moves at most `N + 4` times**, for every choice. -/
theorem sixGoalInside_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hz : z ∈ fiveQuietInner a b) (W : SixGoalInsideWindow (-1) c a b z u T) :
    ∀ N t g h k, u ≤ t → t < T → c (t + 1) z ≠ c t z →
      ((SixGoalInsideShape (-1) (c t) a b z g h k (c (t + 1) z) ∧ sixGoalInsideBill (c t) a b z g h k ≤ N) ∨
        (SixGoalInsideShape (-(-1)) (c t) b a z k h g (c (t + 1) z) ∧ sixGoalInsideBill (c t) b a z k h g ≤ N)) → (sixGoalCircleSteps c z (t + 1) T).card ≤ N + 4 := by
  have few : ∀ v, u ≤ v → v < T → c (v + 1) z ≠ c v z → (∃ x y w, SixGoalInsideOn (-1) (c v) a b z x y w) → (sixGoalCircleSteps c z (v + 1) T).card ≤ 3 := fun v h1 h2 hm ⟨x, y, w, O⟩ => by
    have h4 := sixGoalUnseen_fewMoves (T := T) hχ hr four.le hz (W.pair v h1 h2)
      (fun r a1 a2 => ⟨(W.re r (by omega) a2).trans (W.re v h1 h2).symm, (W.rf' r (by omega) a2).trans (W.rf' v h1 h2).symm⟩) (fun r a1 a2 => W.out r (by omega) a2) hm
      fun j hj jz => by
        obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
        rcases (O.all j ja jb).resolve_left jz with rfl | rfl | rfl
        exacts [O.onA, O.onB, O.onC]
    have := sixGoalInside_steps h2 hm
    omega
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro t g h k ut tT hm Sh
    obtain ⟨w, hw⟩ : ∃ w, w = (sixGoalCircleSteps c z (t + 1) T).card := ⟨_, rfl⟩
    rw [← hw]
    rcases w with _ | w
    · omega
    obtain ⟨t', a1, a2, a3, a4, a5⟩ := sixGoalCircle_first (w := w) hw.le
    have rest : ∀ x, t + 1 ≤ x → x < t' → c (x + 1) z = c x z := fun x x1 x2 => (a4 (x + 1) (by omega) (by omega)).trans (a4 x x1 (by omega)).symm
    obtain ⟨s, hs, es⟩ := hr.step t
    have H1 := W.pair (t + 1) (by omega) (by omega)
    have E1 := (W.re (t + 1) (by omega) (by omega)).trans (W.re t ut tT).symm
    have F1 := (W.rf' (t + 1) (by omega) (by omega)).trans (W.rf' t ut tT).symm
    have O1 := W.out (t + 1) (by omega) (by omega)
    have land : SixGoalInsideState (-1) (c (t + 1)) a b z g h k ∨ SixGoalInsideDone (-1) (c (t + 1)) a b z := by
      rcases Sh with ⟨S, -⟩ | ⟨S, -⟩
      · exact S.land hχ (hr.inj t) hs (by rw [es]) es H1 E1 F1 O1
      · have W' := W.swap
        refine (S.land hχ (hr.inj t) hs (by rw [es]) es (W'.pair (t + 1) (by omega) (by omega)) F1 E1 (W'.out (t + 1) (by omega) (by omega))).imp (fun h => ?_) fun h => ?_
        · have := h.swap; rwa [neg_neg] at this
        · have := h.swap; rwa [neg_neg] at this
    have track : (∀ x, t + 1 ≤ x → x ≤ t' → SixGoalInsideState (-1) (c x) a b z g h k ∧ (x < t' → ¬ SixGoalInsideOn (-1) (c x) a b z g h k)) ∨ SixGoalInsideDone (-1) (c t') a b z := by
      rcases land with S | D
      · exact sixGoalInside_track hχ hr W (by omega) S t' a1 a2 rest
      · right
        have go : ∀ r, t + 1 ≤ r → r ≤ t' → SixGoalInsideDone (-1) (c r) a b z := by
          intro r h1
          induction r, h1 using Nat.le_induction with
          | base => exact fun _ => D
          | succ r h1 ih' =>
            intro h2
            obtain ⟨s, R⟩ := W.round hr (by omega) (by omega) (rest r h1 (by omega))
            exact (ih' (by omega)).next hχ R
        exact go t' a1 le_rfl
    obtain ⟨s', hs', es'⟩ := hr.step t'
    rcases track with A | D
    swap
    · have := few t' (by omega) a2 a3 (D.on (m := m) (col := col) (τ := σ t') hχ (hr.inj t') hs' (by rw [← es']; exact a3))
      omega
    have sh := (A t' a1 le_rfl).1.shape (m := m) (col := col) (τ := σ t') hχ (hr.inj t') hs' (by rw [← es']; exact a3)
    rw [← es'] at sh
    rcases sh with Q | Q
    · obtain ⟨f1, f2⟩ := sixGoalInside_fall hχ hr W ut (by omega) a2 hm rest A Q
      have lt : sixGoalInsideBill (c t') a b z g h k < N := by
        rcases Sh with ⟨S, l⟩ | ⟨S, l⟩
        · exact (f1 S).trans_le l
        · exact (f2 S).trans_le l
      have := ih _ lt t' g h k (by omega) a2 a3 (Or.inl ⟨Q, le_rfl⟩)
      omega
    · obtain ⟨f1, f2⟩ := sixGoalInside_fall hχ hr W.swap ut (by omega) a2 hm rest
        (fun x x1 x2 => ⟨(A x x1 x2).1.swap, fun x3 => SixGoalInsideState.noSwap ((A x x1 x2).2 x3)⟩) Q
      have lt : sixGoalInsideBill (c t') b a z k h g < N := by
        rcases Sh with ⟨S, l⟩ | ⟨S, l⟩
        · exact (f2 (by rwa [neg_neg])).trans_le l
        · exact (f1 S).trans_le l
      have := ih _ lt t' g h k (by omega) a2 a3 (Or.inr ⟨Q, le_rfl⟩)
      omega

/-- **At most sixteen moves**, for every choice and with nothing asked of what the others see: four robots between the ends of a `Pair` (six robots: `sixGoalInside_card`); the ends rest and `z` is outside
their disc in the rounds from `u` to before `T`; in the round `u` `z` moves and no other robot between the ends is outside the disc.  Then `z` moves in at most sixteen of these rounds. -/
theorem sixGoalInside_fewMoves (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z)) (hm : c (u + 1) z ≠ c u z)
    (inn : ∀ j ∈ fiveQuietInner a b, j ≠ z → InDisc (c u a) (c u b) (c u j)) : (sixGoalCircleSteps c z u T).card ≤ 16 := by
  rcases le_or_gt T u with uT | uT
  · have : sixGoalCircleSteps c z u T = ∅ := by unfold sixGoalCircleSteps; rw [Finset.Ico_eq_empty (by omega)]; rfl
    rw [this]; simp
  have W : SixGoalInsideWindow (-1) c a b z u T := ⟨sixGoalUnseen_pairs hχ hr H rest, fun r h1 h2 => (rest r h1 h2).1, fun r h1 h2 => (rest r h1 h2).2, out⟩
  obtain ⟨x, y, w, B⟩ := sixGoalInside_base four hz H (out u le_rfl uT)
  have mem : ∀ {j}, j ≠ z → j ≠ a ∧ j ≠ b → InDisc (c u a) (c u b) (c u j) := fun jz h => inn _ (fiveQuiet_inner.2 h) jz
  obtain ⟨s, hs, es⟩ := hr.step u
  have hm' := hm
  rw [es] at hm'
  obtain ⟨g, h, k, S⟩ := B.start hχ (hr.inj u) hs hm' (mem B.az B.ai) (mem B.bz B.bi) (mem B.cz B.ci)
  have sh := S.shape hχ (hr.inj u) hs hm'
  rw [← es] at sh
  have := sixGoalInside_count hχ hr four hz W 11 u g h k le_rfl uT hm (sh.imp (fun h => ⟨h, sixGoalInside_bill11⟩) fun h => ⟨h, sixGoalInside_bill11⟩)
  rw [sixGoalInside_steps uT hm]
  omega

/-- The rounds of a window in which `z` moves while another robot between the ends is outside the disc. -/
def sixGoalInsideSecond (c : ℕ → Config n) (a b z : Fin n) (u T : ℕ) : Finset ℕ :=
  (sixGoalCircleSteps c z u T).filter fun r => ∃ j ∈ fiveQuietInner a b, j ≠ z ∧ ¬ InDisc (c r a) (c r b) (c r j)

/-- **The moves of `z` in any window** in which the ends rest and `z` is outside: at most sixteen more than those made while a second robot between the ends is outside, for every choice. -/
theorem sixGoalInside_secondBill (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z)) :
    ((sixGoalCircleSteps c z u T) \ (sixGoalInsideSecond c a b z u T)).card ≤ 16 ∧ (sixGoalCircleSteps c z u T).card ≤ (sixGoalInsideSecond c a b z u T).card + 16 := by
  have key : ((sixGoalCircleSteps c z u T) \ (sixGoalInsideSecond c a b z u T)).card ≤ 16 := by
    rcases ((sixGoalCircleSteps c z u T) \ (sixGoalInsideSecond c a b z u T)).eq_empty_or_nonempty with h0 | h0
    · rw [h0]; simp
    obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image _ (fun r => r) h0
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    obtain ⟨h5, h6⟩ := Finset.mem_Ico.1 h3
    refine (Finset.card_le_card (t := sixGoalCircleSteps c z t T) fun r hr' => ?_).trans
      (sixGoalInside_fewMoves hχ hr four hz (sixGoalUnseen_pairs hχ hr H rest t h5 h6)
        (fun r a1 a2 => ⟨(rest r (by omega) a2).1.trans (rest t h5 h6).1.symm, (rest r (by omega) a2).2.trans (rest t h5 h6).2.symm⟩) (fun r a1 a2 => out r (by omega) a2) h4
        fun j hj jz => by_contra fun hn => h2 (Finset.mem_filter.2 ⟨h1, j, hj, jz, hn⟩))
    have := hmin r hr'
    obtain ⟨r1, r2⟩ := Finset.mem_filter.1 (Finset.mem_sdiff.1 hr').1
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨this, (Finset.mem_Ico.1 r1).2⟩, r2⟩
  refine ⟨key, ?_⟩
  have := Finset.card_le_card_sdiff_add_card (s := sixGoalCircleSteps c z u T) (t := sixGoalInsideSecond c a b z u T)
  omega

/-- **No endless run of such moves**: if the ends rest and `z` is outside in all rounds from `u` on, and in the round `u` `z` moves with no other robot between the ends outside the disc, then from some round
on `z` rests. -/
theorem sixGoalInside_restsAtLast (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → ¬ InDisc (c r a) (c r b) (c r z)) (hm : c (u + 1) z ≠ c u z)
    (inn : ∀ j ∈ fiveQuietInner a b, j ≠ z → InDisc (c u a) (c u b) (c u j)) : ∃ v, u ≤ v ∧ ∀ r, v ≤ r → c (r + 1) z = c r z := by
  by_contra hno
  push Not at hno
  have many : ∀ w, ∃ T, u ≤ T ∧ w ≤ (sixGoalCircleSteps c z u T).card := by
    intro w
    induction w with
    | zero => exact ⟨u, le_rfl, Nat.zero_le _⟩
    | succ w ih =>
      obtain ⟨T, h1, h2⟩ := ih
      obtain ⟨r, r1, r2⟩ := hno T h1
      refine ⟨r + 1, by omega, h2.trans_lt (Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩)⟩
      · obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
        obtain ⟨x3, x4⟩ := Finset.mem_Ico.1 x1
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨x3, by omega⟩, x2⟩
      · have := h (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, r2⟩ : r ∈ sixGoalCircleSteps c z u (r + 1))
        have := (Finset.mem_Ico.1 (Finset.mem_filter.1 this).1).2
        omega
  obtain ⟨T, -, hT⟩ := many 17
  have := sixGoalInside_fewMoves (T := T) hχ hr four hz H (fun r h1 _ => rest r h1) (fun r h1 _ => out r h1) hm inn
  omega

end Count

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalInside
