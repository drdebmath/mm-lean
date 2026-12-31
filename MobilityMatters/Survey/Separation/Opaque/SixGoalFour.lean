module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalTops

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, one robot on one side of the top robot and four on the other

Hub task #7478 (continues #7472, `Opaque/SixGoalTops.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**`SixGoalFewRoundsLevels χ 6 5` is proved for every start (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`), so level ends follow within 180 epochs from every start of six robots (`sixGoalTwoTops_level`); `Goal3` for six robots stays OPEN.**  Proved here is a **part** of item (1) of the task.  Let `z` be a highest robot with a single robot `f` on one side
and up to four robots on the other.  The single robot has no departure.  For the other side there is **at most one departure before the ends are level, if in the round of the first departure the whole side is in the closed disc over `z` and
the end that leaves** (hypothesis `disc`).  `disc` is a hypothesis on the run and **not** a consequence of the others (`sixGoalFour_outside`); in the search it held in about a quarter of the departures.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of the side `o` (`1` or `-1`).
`Level p`: the ends are level.  `FiveLosses.DepartsAt o p q`: the end of the side `o` goes inwards in this round (a departure).  "On a side" means: strictly further out than `z`.  `SixGoalPassingAlone p t` (#7459): the end `t` is alone on top.
`SixGoalTurnsRound χ col τ s p q` (#7467) is "Round" in the table: `Chooser χ`, one round of `step5` from `p` to `q`, both with distinct positions, `Broad p`, `p` not `Level`.
`SixGoalFourBase o p z f e` is "Base": `z` is a highest robot, `f` is the only robot on the side `-o` and lower than `z`, all others are on the side `o`, `e` is its end, and only `e` may be on the level of `z`.
`SixGoalFourMark o p z f e g` is "Mark": `g ≠ e` is strictly the closest robot of the side to `z`, and it is inside the next disc over `z` and `e` with a margin.  `SixGoalFourDead` is "Dead": Base with Mark, or `z` and `f` are the two top robots, or
an end is alone on top.

| source | Lean name | status |
|---|---|---|
| p. 23, `Goal3` for six robots in `K` epochs | `FiveCircleFlag.FiveCircleFlagGoal χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| **the ends go inwards at at most five top levels before level ends**, every start | `sixGoalTwoTops_levels` (`SixGoalFewRoundsLevels χ 6 5`, in `SixGoalTwoTops`) | PROVED for `n = 6`, hypothesis: `Chooser χ` (in the definition: `Run`, no level ends) |
| **(1) the single robot of a side has no departure** | `sixGoalFour_single` | PROVED for every `n`, hypotheses: Round, nobody is higher than `z`, `f` is the only robot on its side, all others are on the other side |
| a round without a departure: Base lasts and `z` rests, or `z` and `f` are the top robots, or an end is alone on top | `SixGoalFourBase.next` | PROVED for every `n`, hypotheses: Round, Base, not `Level` after it, no departure of the side `o` |
| with a marker the side has no departure; the marker rests, or sinks from the level of `f` | `SixGoalFourMark.stays`, `SixGoalFourMark.sink` | PROVED for every `n`, hypotheses: Round, Base, Mark |
| nobody passes the marker; Mark lasts | `SixGoalFourMark.pass`, `SixGoalFourMark.next` | PROVED for `n ≤ 6`, hypotheses: Round, Base, Mark; for `next` also: `z` rests, Base after the round |
| **(1) what replaces `SixGoalSteepIn.three`: when `e` goes inwards and the side is in the closed disc, all of it is on the circle** | `sixGoalFour_all` | PROVED for every `n`, hypotheses: distinct positions, `e` on the level of `z`, `FiveGoalGo` (what the end sees when it goes inwards), `SixGoalFourDisc` |
| then the other robots of the side rest, and `e` lands on the old circle | `SixGoalFourBase.rest`, `SixGoalFourBase.land` | PROVED for every `n`, hypotheses: Round, Base, `FiveGoalGo`, `p e 1 = p z 1`; for `rest` also `SixGoalFourDisc` |
| **after such a departure: Dead** | `SixGoalFourBase.leave` | PROVED for every `n`, hypotheses: Round, Base, `SixGoalFourDisc`, the departure, not `Level` after the round |
| Dead has no departure; Dead lasts | `SixGoalFourDead.last`, `SixGoalFourDead.next` | PROVED, the first for every `n`, the second for `n ≤ 6`, hypotheses: Round, Dead; for `next` also not `Level` after the round |
| **(1) at most one departure before level ends** | `sixGoalFour_one` | PROVED for `n ≤ 6`, hypotheses: `Chooser χ`, `Run`, Base in round `r`, no level ends in the rounds from `r` to `T - 1`, and **`disc`: in the round of the first departure the side is in the closed disc** |
| the same as a count of top levels; fewer than `4 (2 n + 3)` epochs without level ends (60 for six robots) | `sixGoalFour_levels`, `sixGoalFour_epochs` | PROVED for `n ≤ 6`, the same hypotheses, `disc` included; for `_epochs` also `Epochs σ N t r` |
| with a marker in round `r`: no departure before level ends | `sixGoalFour_flat` | PROVED for `n ≤ 6`, hypotheses: `Chooser χ`, `Run`, Base and Mark in round `r`, no level ends in the rounds from `r` to `T - 1` (no `disc`) |
| Base holds if `z` is lone, `f` is alone on its side, all others are on the other side | `sixGoalFour_base` | PROVED for every `n`, hypotheses: distinct positions, somebody is on the side `o` |
| the hypotheses of `sixGoalFour_one` can be met with a departure, and the bound 1 is reached | `sixGoalFour_example` | PROVED for every `Chooser χ` (six robots, two colours, `T = 1`: one round of a run) |
| **the conclusion of `SixGoalSteepIn.all` fails with four robots on the side** | `sixGoalFour_outside` | PROVED for every `Chooser χ` (six robots, two colours, one round of a run): `e` goes inwards, a robot of the side is outside the disc and hidden from `e` |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## What replaces `three`

`SixGoalSteepIn.three` (at most three robots on the side) gave that the robots of the side see each other and the end, and so that all are on the circle at a departure.  With four this fails: a robot outside the disc can be hidden from `e` behind
the robot on the heir place, and `f` behind the same one.  With `disc` it holds for every number of robots: the closed disc is strictly convex, so a robot between two of its points is strictly inside, and `e` never goes inwards when it sees such a robot.

## The argument for `sixGoalFour_one`

1. *The single robot.*  At its departure its partner is `z`, and a robot is on the heir place, strictly between them.  Nobody is there.
2. *The departure.*  All of the side is on the circle, each sees `z`, `e` and the heir place, and rests (`sixGoalTops_arc`).  `e` lands on the circle in its outer half.  `e` does not see `f`, so `f` is deep (`sixGoalTops_hidden`), and if `z` sinks, it sinks to the
   old level of nobody.  Then `z` is lone, or `z` and `f` are on top, or an end is alone on top as in `sixGoalTops_lone`.
3. *The marker.*  Let `g` be the closest robot of the side after the round.  The new end climbs outwards by three times its rise, so the next disc over `z` is at least four times as wide as the new end is far, plus three times its depth.  This puts `g` strictly
   inside, also after one more step of `g` (`sixGoalFour_start`).
4. *It stays so.*  `g` sees `z` and `f`, so it can sink only from the level of `f`, and after this it is lower than `f` for good.  Nobody passes it: a long move of `j` over `g` along a circle would need `z`, `f`, `g`, `j`, the end, one more robot between `g` and `j`
   and one more further out than `j`, seven robots (`SixGoalFourMark.seven`; the only place that uses `n ≤ 6`).
5. *With a robot strictly inside the disc* the end sees one strictly inside, and does not go inwards.

## The search before the proof, by kinds

A scratch program in Python, the one of #7472 with new starts (eight processes of 40 or 45 seconds, about 6 CPU-minutes; NOT exact: 1500 bits, two numbers count as equal when they agree to many digits, the free places are samples), six robots.  This is evidence, not a proof.

| kind of start | departures before level ends | largest number in one run | changes of the top robot in one run |
|---|---|---|---|
| (1) one robot on one side, four on the other | 3445 | 1 | at most 1 |
| (2) two top robots between the ends | 551 | 1 | none seen |
| (3) another robot in the column of `z` | 770 | 1 | none seen |

In 805 of the 3445 departures of kind (1) the whole side was on the circle (this is `disc`); in all others one or two robots of the side were outside the disc and hidden from `e`.  A second count (1686 of these departures) asked for the robot of the side closest
to `z`: it was on the circle in 731, outside in 955, and it rested in the round of the departure in all of them.

## A plan for the case without `disc` (by hand, NOT proved)

* *The closest robot `g` is on the circle, others are hidden outside the disc.*  `g` sees `z`, `f` and `e`, so it should rest, and `sixGoalFour_start` applies to it as here.  To show: the hidden robots do not come to the new level of `z` and do not pass `g`.
* *The closest robot is outside the disc.*  Then it can stay outside the next disc too, so it is no marker.  A second departure needs the two other robots of the side on or outside a disc at least three times as wide.  To show: before the end has climbed they do not sink so far.

## NOT FORMALISED here, in one list

* `SixGoalFewRoundsLevels χ 6 K` for `K < 5`, or `Goal3` for six robots.  Proved elsewhere: `SixGoalFewRoundsLevels χ 6 5` (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`) and level ends within 180 epochs from every start (`sixGoalTwoTops_level`).
* Item (1) without `disc`: a bound when at the first departure a robot of the side is outside the disc.
* Item (2): two or more top robots between the ends, also for exactly two (search only).
* Item (3): another robot in the column of `z` (search only).
* A run in Lean with a departure that meets the hypotheses of `sixGoalTops_two`: its start has `z` lone, so the end must first climb and a robot must come to the heir place.  `sixGoalFour_example` starts at the climbed end.
* Starts still missing for a `K` for all starts: these three, the starts of #7472 with two top robots, one of them an end, and a robot of the side outside the disc, and one robot on a side together with one of these.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalFour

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
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside (fiveInside_neg)
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveFar (FiveFarBrief fiveFarWidth)
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole (fiveFourWhole_cos fiveFourWhole_turn)
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoalFewRounds
open MobilityMatters.Survey.Separation.Opaque.SixGoalDrops
open MobilityMatters.Survey.Separation.Opaque.SixGoalSteep

open MobilityMatters.Survey.Separation.Opaque.SixGoalPassing
open MobilityMatters.Survey.Separation.Opaque.SixGoalTurns
open MobilityMatters.Survey.Separation.Opaque.SixGoalTops

noncomputable section

open Classical

/-! ## The numbers -/

section Numbers

variable {v v' Q Q' P P' W s d X H η : ℝ} {F F' : Prop}

/-- **The margin of the marker `g`**: `v`, `Q` are its distance and its depth below `z`; `P` is the width that the next disc has at least.  `g` is strictly inside this disc, and as long as it can still sink (`F`) it is so
far inside that one sinking step does not bring it out. -/
def SixGoalFourNum (v Q P : ℝ) (F : Prop) : Prop := 3 * v ≤ P ∧ Q ^ 2 < v * (P - v) ∧ (F → 4 * v ≤ P ∧ (Q + v / 3) ^ 2 < 2 * v / 3 * (P - 2 * v / 3))

theorem SixGoalFourNum.mono (N : SixGoalFourNum v Q P F) (v0 : 0 < v) (hP : P ≤ P') (hF : F' → F) : SixGoalFourNum v Q P' F' := by
  obtain ⟨h1, h2, h3⟩ := N
  refine ⟨by linarith, h2.trans_le (mul_le_mul_of_nonneg_left (by linarith) v0.le), fun h => ?_⟩
  obtain ⟨h4, h5⟩ := h3 (hF h)
  exact ⟨by linarith, h5.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by linarith))⟩

/-- One sinking step by less than a third of the way to `z`. -/
theorem SixGoalFourNum.sink (N : SixGoalFourNum v Q P F) (hF : F) (v0 : 0 < v) (Q0 : 0 ≤ Q) (h1 : 2 * v / 3 ≤ v') (h2 : v' ≤ 4 * v / 3) (h3 : Q ≤ Q') (h4 : Q' ≤ Q + v / 3) (hF' : ¬ F') :
    SixGoalFourNum v' Q' P F' := by
  obtain ⟨-, -, h⟩ := N
  obtain ⟨h5, h6⟩ := h hF
  refine ⟨by linarith, ?_, fun h' => absurd h' hF'⟩
  have a1 : Q' ^ 2 ≤ (Q + v / 3) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ P - v' - 2 * v / 3 by linarith)]

/-- The stronger inequality is enough. -/
theorem sixGoalFour_num (v0 : 0 < v) (Q0 : 0 ≤ Q) (h1 : 4 * v ≤ P) (h2 : (Q + v / 3) ^ 2 < 2 * v / 3 * (P - 2 * v / 3)) : SixGoalFourNum v Q P F := by
  refine ⟨by linarith, ?_, fun _ => ⟨h1, h2⟩⟩
  nlinarith [mul_nonneg Q0 v0.le, mul_nonneg v0.le (show 0 ≤ P - 4 * v by linarith), mul_pos v0 v0]

/-- **The margin just after a departure from a circle of width `W`**, with the marker at `s`, the new end at `X`, both on the circle; `z` has moved by `s - v` towards the marker and sunk by `η`. -/
theorem sixGoalFour_start (s0 : 0 < s) (sX : s < X) (XW : X ≤ W) (hX : W ≤ 2 * X) (d0 : 0 < d) (hd : d ^ 2 = s * (W - s)) (H0 : 0 < H) (hH : H ^ 2 = X * (W - X)) (η0 : 0 ≤ η) (ηd : η ≤ d)
    (h : (2 * s / 3 ≤ v ∧ 3 * η ≤ s) ∨ (W ≤ 2 * s ∧ s - W / 4 ≤ v ∧ 4 * η ≤ W)) :
    (d - η + v / 3) ^ 2 < 2 * v / 3 * (4 * (v + (X - s)) + 3 * (H - η) - 2 * v / 3) := by
  have hW := sixGoalTurns_deep hX XW H0 hH
  have v0 : 0 < v := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> linarith
  have a1 : 2 * v / 3 * (4 * v + 3 * (W - s) - 3 * η - 2 * v / 3) ≤ 2 * v / 3 * (4 * (v + (X - s)) + 3 * (H - η) - 2 * v / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine lt_of_lt_of_le ?_ a1
  have Ws : 0 ≤ W - s := by linarith
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) Ws, sq_nonneg (d - v), mul_nonneg η0 (show 0 ≤ v - 2 * η by linarith), mul_nonneg η0 (sub_nonneg.2 ηd), mul_pos v0 v0,
      mul_nonneg v0.le (show 0 ≤ v - 2 * η by linarith)]
  · have d2 : 2 * d ≤ W := by nlinarith [sq_nonneg (W - 2 * s)]
    have b1 := mul_nonneg (show 0 ≤ 2 * v - s by linarith) Ws
    by_cases hη : 3 * η ≤ v
    · nlinarith [mul_nonneg (show 0 ≤ 2 * v - d by linarith) (show 0 ≤ v - 3 * η by linarith), mul_pos v0 v0, mul_nonneg η0 v0.le, mul_nonneg η0 (show 0 ≤ v - η by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.2 ηd) (show 0 ≤ 3 * η - v by linarith), mul_pos v0 v0, sq_nonneg (v - η)]

/-- Between two different points of the closed disc one is strictly inside. -/
theorem sixGoalFour_convex {x y x' y' t : ℝ} (t0 : 0 < t) (t1 : t < 1) (h : y ^ 2 ≤ x * (W - x)) (h' : y' ^ 2 ≤ x' * (W - x')) (ne : x ≠ x' ∨ y ≠ y') :
    (y + t * (y' - y)) ^ 2 < (x + t * (x' - x)) * (W - (x + t * (x' - x))) := by
  have a1 : 0 < (x - x') ^ 2 + (y - y') ^ 2 := by
    rcases ne with ne | ne
    · linarith [sq_pos_of_ne_zero (sub_ne_zero.2 ne), sq_nonneg (y - y')]
    · linarith [sq_pos_of_ne_zero (sub_ne_zero.2 ne), sq_nonneg (x - x')]
  have a2 := mul_pos (mul_pos t0 (sub_pos.2 t1)) a1
  have a3 := mul_nonneg (sub_pos.2 t1).le (sub_nonneg.2 h)
  have a4 := mul_nonneg t0.le (sub_nonneg.2 h')
  nlinarith

end Numbers

/-! ## One round -/

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f g h i j k l w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

/-- **The setting**: `z` is a highest robot, `f` is the only robot on the other side and lower than `z`, all others are on the side `o`; `e` is the end of this side, and only `e` may be on the level of `z`. -/
structure SixGoalFourBase (o : ℝ) (p : Config n) (z f e : Fin n) : Prop where
  he : Outer o p e
  xe : o * p z 0 < o * p e 0
  top : ∀ l, p l 1 ≤ p z 1
  one : ∀ l, l ≠ z → l ≠ f → o * p z 0 < o * p l 0
  xf : o * p f 0 < o * p z 0
  lf : p f 1 < p z 1
  low : ∀ l, l ≠ z → l ≠ e → p l 1 < p z 1

/-- `z` and the single robot `f` of the other side are the two top robots. -/
structure SixGoalFourUp (o : ℝ) (p : Config n) (z f : Fin n) : Prop where
  xe : ∃ a, o * p z 0 < o * p a 0
  one : ∀ l, l ≠ z → l ≠ f → o * p z 0 < o * p l 0
  xf : o * p f 0 < o * p z 0
  lf : p f 1 = p z 1
  low : ∀ l, l ≠ z → l ≠ f → p l 1 < p z 1

theorem sixGoalFour_left (one : ∀ l, l ≠ z → l ≠ f → o * p z 0 < o * p l 0) (xf : o * p f 0 < o * p z 0) : Outer (-o) p f := fun j hj => by
  left
  by_cases h : j = z
  · rw [h]; linarith
  · linarith [one j h hj]

/-- **The single robot of a side has no departure**, for every number of robots: nobody is on its heir place. -/
theorem sixGoalFour_single (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (top : ∀ l, p l 1 ≤ p z 1) (one : ∀ l, l ≠ z → l ≠ f → o * p z 0 < o * p l 0)
    (xf : o * p f 0 < o * p z 0) : ¬ FiveLosses.DepartsAt (-o) p q := by
  rintro ⟨f', hf', hlt⟩
  obtain rfl := outer_unique hf' (sixGoalFour_left one xf)
  rw [V.eq] at hlt
  obtain ⟨c, h, G⟩ := fiveGoal_go V.ch V.hp V.hb V.hs V.hL (fiveInside_neg ho) hf' hlt
  have fM : p f' 1 = p z 1 := le_antisymm (top _) (G.top z)
  have zf : z ≠ f' := fun h => by rw [h] at xf; exact lt_irrefl _ xf
  obtain ⟨k, kf, sk, t, t0, t1, e0, e1⟩ := Distinct.exists_sees V.hp zf
  have kc : k = c := by
    by_contra hne
    have := G.low k kf hne sk
    rw [fM, sub_self, mul_zero] at e1
    linarith
  rw [kc] at e0
  have c0 : o * p c 0 - o * p f' 0 = t * (o * p z 0 - o * p f' 0) := by linear_combination o * e0
  have cz : c = z := by
    by_contra hne
    have := one c hne G.ce
    nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_pos.2 xf).le]
  have x1 := G.x1
  have x2 := G.x2
  have xc := G.xc
  rw [cz] at x1 xc
  by_cases hz : h = z
  · rw [hz] at x2; linarith
  · linarith [one h hz G.he]

/-- A top robot between the ends rests, or it sinks, and then somebody else is on its level. -/
theorem sixGoalFour_moves (V : SixGoalTurnsRound χ col τ s p q) (top : ∀ l, p l 1 ≤ p z 1) (n1 : ¬ Outer 1 p z) (n2 : ¬ Outer (-1) p z) (hz : q z ≠ p z) :
    FiveFirstPairSunk p z (q z) ∧ ∃ w, w ≠ z ∧ p w 1 = p z 1 := by
  have hσ : z ∈ τ := by by_contra h'; exact hz (V.round.idle z h')
  obtain ⟨a, c, K, hK⟩ := fiveGoal_high (fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ (Or.inl rfl)) top
  rw [← V.eq] at hK
  rcases hK with ⟨h', -⟩ | ⟨h', h2⟩
  · exact absurd h' hz
  · exact ⟨h', h2.elim (fun h2 => ⟨a, K.na, h2.symm⟩) fun h2 => ⟨c, K.nb, h2.symm⟩⟩

theorem sixGoalFour_col (one : ∀ l, l ≠ z → l ≠ f → o * p z 0 < o * p l 0) (xf : o * p f 0 < o * p z 0) (l : Fin n) (lz : l ≠ z) : p l 0 ≠ p z 0 := fun h => by
  by_cases lf : l = f
  · rw [← lf, h] at xf; exact lt_irrefl _ xf
  · have := one l lz lf; rw [h] at this; exact lt_irrefl _ this

theorem SixGoalFourBase.hf (B : SixGoalFourBase o p z f e) : Outer (-o) p f := sixGoalFour_left B.one B.xf

theorem SixGoalFourBase.nz (_ : SixGoalFourBase o p z f e) (hl : o * p z 0 < o * p l 0) : l ≠ z := fun h => by rw [h] at hl; exact lt_irrefl _ hl

theorem SixGoalFourBase.nf (B : SixGoalFourBase o p z f e) (hl : o * p z 0 < o * p l 0) : l ≠ f := fun h => by rw [h] at hl; exact lt_asymm hl B.xf

theorem SixGoalFourBase.mid (B : SixGoalFourBase o p z f e) (ho : o = 1 ∨ o = -1) (le : l ≠ e) (lf : l ≠ f) : ¬ Outer 1 p l ∧ ¬ Outer (-1) p l := fiveGoal_mid ho B.he B.hf le lf

theorem SixGoalFourBase.zmid (B : SixGoalFourBase o p z f e) (ho : o = 1 ∨ o = -1) : ¬ Outer 1 p z ∧ ¬ Outer (-1) p z :=
  B.mid ho (B.nz B.xe).symm fun h => by have := B.xf; rw [← h] at this; exact lt_irrefl _ this

/-- **A round without a departure**: the setting lasts and `z` rests, or both `z` and `f` are the top robots, or an end is alone on top. -/
theorem SixGoalFourBase.next (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) (hd : ¬ FiveLosses.DepartsAt o p q) :
    (q z = p z ∧ SixGoalFourBase o q z f e) ∨ SixGoalFourUp o q z f ∨ ∃ t, SixGoalPassingAlone q t := by
  have ez := B.nz B.xe
  have ef := B.nf B.xe
  by_cases hz : q z = p z
  swap
  · right; right
    obtain ⟨T, w, wz, lw⟩ := sixGoalFour_moves V B.top (B.zmid ho).1 (B.zmid ho).2 hz
    have we : w = e := by by_contra h; exact (B.low w wz h).ne lw
    rw [we] at lw
    have h1 := hL'
    have h2 := hd
    have T1 := T.1
    rw [V.eq] at h1 h2 T1
    refine ⟨e, ?_⟩
    rw [V.eq]
    refine sixGoalPassing_alone V.ch V.hp V.hb V.hs V.hL h1 ho B.he (fun l => by rw [lw]; exact B.top l) (fun l hl => ?_) h2
    rw [lw]
    by_cases h3 : l = z
    · rw [h3]; exact Or.inr T1
    · exact Or.inl (B.low l h3 hl)
  have S := V.stay B.top hz
  have below : ∀ l, q l 1 ≤ q z 1 := fun l => by rw [hz, V.eq]; exact sixGoalFewRounds_below V.ch V.hp V.hb V.hs V.hL B.top l
  obtain ⟨oe, -⟩ := sixGoal_outer V.round V.hb ho B.he hd
  have one : ∀ l, l ≠ z → l ≠ f → o * q z 0 < o * q l 0 := fun l h1 h2 => S o ho l (B.one l h1 h2)
  have xf : o * q f 0 < o * q z 0 := by linarith [S (-o) (fiveInside_neg ho) f (by linarith [B.xf])]
  have low : ∀ l, l ≠ z → l ≠ e → l ≠ f → q l 1 < q z 1 := fun l h1 h2 h3 => by
    rw [hz]
    rcases V.inner B.top ho B.he B.hf h2 h3 with h' | h'
    · rw [h']; exact B.low l h1 h2
    · exact h'
  rcases lt_or_eq_of_le (below f) with hf | hf
  · exact Or.inl ⟨hz, oe, one e ez ef, below, one, xf, hf, fun l h1 h2 => by
      by_cases h3 : l = f
      · rw [h3]; exact hf
      · exact low l h1 h2 h3⟩
  refine Or.inr (Or.inl ⟨⟨e, one e ez ef⟩, one, xf, hf, fun l h1 h2 => ?_⟩)
  by_cases h3 : l = e
  · rw [h3]
    refine lt_of_le_of_ne (below e) fun h4 => hL' ?_
    exact fiveGoal_level ho oe (sixGoalFour_left one xf) ef.symm (fun j => by rw [h4]; exact below j) (hf.trans h4.symm)
  · exact low l h1 h3 h2

/-- With `z` and `f` on top no end goes inwards. -/
theorem SixGoalFourUp.stays (U : SixGoalFourUp o p z f) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : (¬ FiveLosses.DepartsAt o p q) ∧ ¬ FiveLosses.DepartsAt (-o) p q := by
  have top : ∀ l, p l 1 ≤ p z 1 := fun l => by
    by_cases h1 : l = z
    · rw [h1]
    by_cases h2 : l = f
    · rw [h2, U.lf]
    · exact (U.low l h1 h2).le
  refine ⟨fun hd => ?_, sixGoalFour_single V ho top U.one U.xf⟩
  obtain ⟨e, he⟩ := exists_outer V.hp z ho
  obtain ⟨a, ha⟩ := U.xe
  have xe := ha.trans_le (he.le a)
  exact absurd ((V.leaves ho he hd).1 z) (not_le.2 (U.low e (fun h => by rw [h] at xe; exact lt_irrefl _ xe) fun h => by rw [h] at xe; exact lt_asymm xe U.xf))

theorem SixGoalFourUp.next (U : SixGoalFourUp o p z f) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) :
    SixGoalFourUp o q z f ∨ ∃ t, SixGoalPassingAlone q t := by
  obtain ⟨hd, hd'⟩ := U.stays V ho
  have top : ∀ l, p l 1 ≤ p z 1 := fun l => by
    by_cases h1 : l = z
    · rw [h1]
    by_cases h2 : l = f
    · rw [h2, U.lf]
    · exact (U.low l h1 h2).le
  have hf := sixGoalFour_left U.one U.xf
  obtain ⟨e, he⟩ := exists_outer V.hp z ho
  obtain ⟨a, ha⟩ := U.xe
  have xe := ha.trans_le (he.le a)
  have ez : e ≠ z := fun h => by rw [h] at xe; exact lt_irrefl _ xe
  have ef : e ≠ f := fun h => by rw [h] at xe; exact lt_asymm xe U.xf
  have zf : z ≠ f := fun h => by have := U.xf; rw [h] at this; exact lt_irrefl _ this
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho he hf ez.symm zf
  have ho' := fiveInside_neg ho
  by_cases hz : q z = p z
  swap
  · right
    have T1 := (sixGoalFour_moves V top n1 n2 hz).1.1
    have h1 := hL'
    rw [V.eq] at h1 hd' T1
    refine ⟨f, ?_⟩
    rw [V.eq]
    refine sixGoalPassing_alone V.ch V.hp V.hb V.hs V.hL h1 ho' hf (fun l => by rw [U.lf]; exact top l) (fun l hl => ?_) hd'
    rw [U.lf]
    by_cases h3 : l = z
    · rw [h3]; exact Or.inr T1
    · exact Or.inl (U.low l h3 hl)
  left
  have S := V.stay top hz
  have below : ∀ l, q l 1 ≤ q z 1 := fun l => by rw [hz, V.eq]; exact sixGoalFewRounds_below V.ch V.hp V.hb V.hs V.hL top l
  obtain ⟨oe, -⟩ := sixGoal_outer V.round V.hb ho he hd
  obtain ⟨of, -⟩ := sixGoal_outer V.round V.hb ho' hf hd'
  have lf : q f 1 = q z 1 := by
    rw [hz, ← U.lf]
    rcases V.round.top (-o) f ho' V.hb hf (fun ⟨j, h⟩ => not_le.2 h (by rw [U.lf]; exact top j)) with h | ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]
    · exact h
    · exact absurd ⟨f, hf, h⟩ hd'
  have one : ∀ l, l ≠ z → l ≠ f → o * q z 0 < o * q l 0 := fun l h1 h2 => S o ho l (U.one l h1 h2)
  refine ⟨⟨e, one e ez ef⟩, one, by linarith [S (-o) ho' f (by linarith [U.xf])], lf, fun l h1 h2 => ?_⟩
  by_cases h3 : l = e
  · rw [h3]
    refine lt_of_le_of_ne (below e) fun h4 => hL' ?_
    exact fiveGoal_level ho oe of ef.symm (fun j => by rw [h4]; exact below j) (lf.trans h4.symm)
  rw [hz]
  rcases V.inner top ho he hf h3 h2 with h' | h'
  · rw [h']; exact U.low l h1 h2
  · exact h'

/-! ## The marker -/

/-- What `P` is: four times the distance and three times the depth of a low end `e`, or the width of the disc over `z` and `e`. -/
def SixGoalFourWidth (o : ℝ) (p : Config n) (z e : Fin n) (P : ℝ) : Prop :=
  (p e 1 < p z 1 ∧ P = 4 * (o * p e 0 - o * p z 0) + 3 * (p z 1 - p e 1)) ∨ (p e 1 = p z 1 ∧ P = o * p e 0 - o * p z 0)

/-- **The marker `g`**: the robot of the side closest to `z`, not the end, with its margin.  It can sink only while it is not lower than `f`. -/
structure SixGoalFourMark (o : ℝ) (p : Config n) (z f e g : Fin n) : Prop where
  xg : o * p z 0 < o * p g 0
  ge : g ≠ e
  ord : ∀ l, o * p z 0 < o * p l 0 → l ≠ g → o * p g 0 < o * p l 0
  num : ∃ P, SixGoalFourWidth o p z e P ∧ SixGoalFourNum (o * p g 0 - o * p z 0) (p z 1 - p g 1) P (p f 1 ≤ p g 1)

/-- **The marker is strictly inside the disc once the end is on the level of `z`.** -/
theorem SixGoalFourMark.inside (M : SixGoalFourMark o p z f e g) (le : p e 1 = p z 1) : (p z 1 - p g 1) ^ 2 < (o * p g 0 - o * p z 0) * (o * p e 0 - o * p g 0) := by
  obtain ⟨P, h | h, N⟩ := M.num
  · exact absurd le h.1.ne
  · have := N.2.1
    rw [h.2] at this
    linarith

/-- What the end sees when it goes inwards. -/
theorem SixGoalFourBase.go (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q) :
    p e 1 = p z 1 ∧ ∃ h, FiveGoalGo m o p e z h (q e) := by
  obtain ⟨e', he', hlt⟩ := hd
  obtain rfl := outer_unique he' B.he
  rw [V.eq] at hlt
  obtain ⟨c, h, G⟩ := fiveGoal_go V.ch V.hp V.hb V.hs V.hL ho he' hlt
  have le : p e' 1 = p z 1 := le_antisymm (B.top _) (G.top z)
  have cz : c = z := by
    by_contra hne
    exact (B.low c hne G.ce).ne (G.lc.trans le)
  rw [cz, ← V.eq] at G
  exact ⟨le, h, G⟩

/-- **With the marker no end goes inwards**, for every number of robots. -/
theorem SixGoalFourMark.stays (M : SixGoalFourMark o p z f e g) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : ¬ FiveLosses.DepartsAt o p q := fun hd => by
  obtain ⟨le, h, G⟩ := B.go V ho hd
  obtain ⟨k, ke, hk, h1⟩ := sixGoalDrops_seen (o := o) (M := p z 1) (a := o * p z 0) (c := o * p e 0) (j := e) V.hp M.ge (by rw [le]; simp) (M.inside le)
  have := G.circ k ke hk
  rw [le] at this
  exact h1.ne this

/-- **The marker rests, or it sinks from the level of `f`**, for every number of robots on the side: it sees `z` and `f`. -/
theorem SixGoalFourMark.sink (M : SixGoalFourMark o p z f e g) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) :
    q g = p g ∨ (FiveFirstPairSunk p g (q g) ∧ p f 1 = p g 1) := by
  by_cases hσ : g ∈ τ
  swap
  · exact Or.inl (V.round.idle g hσ)
  have hp := V.hp
  have xg := M.xg
  have gz := B.nz xg
  have gf := B.nf xg
  have lg := B.low g gz M.ge
  obtain ⟨n1, n2⟩ := B.mid ho M.ge gf
  have notside : ∀ k, k ≠ g → o * p k 0 < o * p g 0 → k = z ∨ k = f := fun k h1 h2 => by
    by_contra h3
    obtain ⟨h3, h4⟩ := not_or.1 h3
    exact lt_asymm h2 (M.ord k (B.one k h3 h4) h1)
  have sz : SeesOpaque p g z := by
    by_contra hno
    obtain ⟨k, k1, k2, x1, x2, -⟩ := sixGoalSteep_hider (o := -o) hp (by linarith) hno
    rcases notside k k1 (by linarith) with h' | h'
    · exact k2 h'
    · rw [h'] at x2; linarith [B.xf]
  have sf : SeesOpaque p g f := by
    by_contra hno
    obtain ⟨k, k1, k2, x1, x2, -, t, t0, t1, -, e1⟩ := sixGoalSteep_hider (o := -o) hp (by linarith [B.xf]) hno
    rcases notside k k1 (by linarith) with h' | h'
    · rw [h'] at e1
      nlinarith [mul_pos t0 (sub_pos.2 B.lf), mul_pos (sub_pos.2 t1) (sub_pos.2 lg)]
    · exact k2 h'
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) V.ch hp V.hb V.hs n1 n2 hσ ho
  rw [← V.eq] at hK
  have af : a = f := by
    by_contra hne
    rcases K.left f gf.symm sf with h' | ⟨h', -⟩
    · rcases B.hf a hne with h2 | ⟨h2, -⟩
      · linarith
      · rw [h2] at h'; exact lt_irrefl _ h'
    · by_cases az : a = z
      · rw [az] at h'; exact sixGoalFour_col B.one B.xf f (fun h => by have := B.xf; rw [h] at this; exact lt_irrefl _ this) h'
      · have := B.one a az hne; rw [← h'] at this; exact lt_asymm this B.xf
  have cz : c ≠ z := fun h' => by
    have x0 := M.ord e B.xe M.ge.symm
    have : ∃ k, k ≠ g ∧ SeesOpaque p g k ∧ o * p g 0 < o * p k 0 := by
      by_cases se : SeesOpaque p g e
      · exact ⟨e, M.ge.symm, se, x0⟩
      · obtain ⟨k, k1, -, x1, -, sk, -⟩ := sixGoalSteep_hider hp x0 se
        exact ⟨k, k1, sk, x1⟩
    obtain ⟨k, k1, sk, xk⟩ := this
    rcases K.right k k1 sk with h2 | ⟨h2, -⟩
    · rw [h'] at h2; linarith
    · rw [h'] at h2; rw [h2] at xk; linarith
  rw [af] at hK
  rcases hK with ⟨S, h1, -⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h0, -, -, h2⟩
  · exact Or.inr ⟨S, h1.symm⟩
  · exact absurd (h1 z gz.symm sz) (not_le.2 lg)
  · exact Or.inl h1
  · exfalso
    rcases h2 z gz.symm sz with h3 | h3 | h3
    · have := B.xf; rw [← h3] at this; exact lt_irrefl _ this
    · exact cz h3.symm
    · exact lt_asymm h3 B.lf

/-! ## Nobody comes to the marker -/

/-- The moves of the program for the side `o`, as `sixGoalPassing_kind`, with the columns of a long move strictly between the two level robots: `sixGoalPassing_kindStrict`, kept in `SixGoalPassing`. -/
theorem sixGoalFour_kind (ho : o = 1 ∨ o = -1) (K : Kind5 m p col l x) :
    (∀ r, p r 0 ≠ p l 0 → |x 0 - p l 0| < |p r 0 - p l 0| / 3) ∨ ((∀ r, o * p r 0 ≤ o * p l 0) ∧ o * p l 0 ≤ o * x 0) ∨ ((∀ r, o * p l 0 ≤ o * p r 0) ∧ o * x 0 ≤ o * p l 0) ∨
      ∃ A B, SixGoalPassingPair o p l A B x ∧ o * p A 0 < o * x 0 :=
  sixGoalPassing_kindStrict ho K

/-- **Seven robots**: no long move of `j` along a circle over the marker and another robot while the marker is on the level of `f`; there are at most six robots. -/
theorem SixGoalFourMark.seven {A B : Fin n} (n6 : n ≤ 6) (M : SixGoalFourMark o p z f e g) (B0 : SixGoalFourBase o p z f e) (hp : Function.Injective p) (hL : ¬ Level p) (ho : o = 1 ∨ o = -1)
    (lg : p f 1 = p g 1) (hj : o * p z 0 < o * p j 0) (jg : j ≠ g) (je : j ≠ e) (Q : SixGoalPassingPair o p j A B x) (Ag : A = g) : False := by
  have xg := M.xg
  have xf := B0.xf
  have jz := B0.nz hj
  have jf := B0.nf hj
  have lj := B0.low j jz je
  have gj := M.ord j hj jg
  rw [Ag] at Q
  have rj := Q.range (Or.inl rfl)
  have side : ∀ {l}, o * p g 0 ≤ o * p l 0 → o * p z 0 < o * p l 0 := fun h => xg.trans_le h
  -- who is in sight towards `z` and towards `f`
  obtain ⟨k, kj, sk, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hp jz.symm
  obtain ⟨k', kj', sk', t', t0', t1', e0', e1'⟩ := Distinct.exists_sees hp jf.symm
  have k0 : o * p k 0 - o * p j 0 = t * (o * p z 0 - o * p j 0) := by linear_combination o * e0
  have k0' : o * p k' 0 - o * p j 0 = t' * (o * p f 0 - o * p j 0) := by linear_combination o * e0'
  have rk := (Q.range (Or.inr ⟨kj, sk⟩)).1
  have rk' := (Q.range (Or.inr ⟨kj', sk'⟩)).1
  have xk : o * p k 0 < o * p j 0 := by nlinarith [mul_pos t0 (sub_pos.2 hj)]
  have xk' : o * p k' 0 < o * p j 0 := by nlinarith [mul_pos t0' (show 0 < o * p j 0 - o * p f 0 by linarith)]
  have kk : k ≠ k' := fun h => by
    rw [← h] at k0' e1'
    have g0 : t' < t := by
      by_contra hno
      nlinarith [mul_pos t0' (sub_pos.2 xf), mul_nonneg (sub_nonneg.2 (not_lt.1 hno)) (sub_pos.2 hj).le]
    nlinarith [mul_pos t0' (sub_pos.2 B0.lf), mul_pos (sub_pos.2 g0) (sub_pos.2 lj)]
  obtain ⟨w, wg, xw, wj⟩ : ∃ w, w ≠ g ∧ o * p g 0 ≤ o * p w 0 ∧ o * p w 0 < o * p j 0 := by
    by_cases h : k = g
    · exact ⟨k', fun h' => kk (h.trans h'.symm), rk', xk'⟩
    · exact ⟨k, h, rk, xk⟩
  -- a robot further out than `j` that is not the end
  have je' : o * p j 0 ≤ o * p e 0 := B0.he.le j
  obtain ⟨r, rj', re, xr⟩ : ∃ r, r ≠ j ∧ r ≠ e ∧ o * p j 0 ≤ o * p r 0 := by
    have circB : ∀ i, i = j ∨ (i ≠ j ∧ SeesOpaque p j i) → o * p i 0 = o * p B 0 → i = B := fun i hi h => by
      have h1 := Q.on i hi
      rw [h, sub_self, mul_zero] at h1
      have h2 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
      exact hp (P_ext (by rcases ho with rfl | rfl <;> linarith) (by linarith [Q.lev]))
    have jB : B ≠ j := fun h => by
      obtain ⟨i, ij, si, u, u0, u1, d0, d1⟩ := Distinct.exists_sees hp je.symm
      have i0 : o * p i 0 - o * p j 0 = u * (o * p e 0 - o * p j 0) := by linear_combination o * d0
      have i1 := (Q.range (Or.inr ⟨ij, si⟩)).2
      rw [h] at i1
      have i2 : o * p i 0 = o * p j 0 := le_antisymm i1 (by nlinarith [mul_nonneg u0.le (sub_nonneg.2 je')])
      exact ij ((circB i (Or.inr ⟨ij, si⟩) (by rw [h]; exact i2)).trans h)
    by_cases Be : B = e
    swap
    · exact ⟨B, jB, Be, rj.2⟩
    by_contra hno
    push Not at hno
    have str : ∀ i, i ≠ e → o * p i 0 < o * p e 0 := fun i ie => by
      rcases B0.he i ie with h | ⟨h, -⟩
      · exact h
      · exfalso
        have h' : o * p i 0 = o * p e 0 := by rw [h]
        by_cases ij : i = j
        · rw [ij] at h'
          exact jB (circB j (Or.inl rfl) (by rw [Be]; exact h')).symm
        · linarith [hno i ij ie]
    have str' : ∀ i, i ≠ f → o * p f 0 < o * p i 0 := fun i hi => by
      by_cases iz : i = z
      · rw [iz]; exact xf
      · exact xf.trans (B0.one i iz hi)
    have ef := B0.nf B0.xe
    have lev : p e 1 = p f 1 := by rw [← Be, ← Q.lev, lg]
    rcases ho with rfl | rfl
    · exact hL ⟨f, e, ⟨by linarith [str' e ef], fun i i1 i2 => ⟨by linarith [str' i i1], by linarith [str i i2]⟩⟩, lev.symm⟩
    · exact hL ⟨e, f, ⟨by linarith [str' e ef], fun i i1 i2 => ⟨by linarith [str i i1], by linarith [str' i i2]⟩⟩, lev⟩
  have sw := side xw
  have sr := hj.trans_le xr
  have hcard : ({z, f, g, w, j, e, r} : Finset (Fin n)).card = 7 := by
    have ne : ∀ {x y : Fin n}, o * p x 0 < o * p y 0 → x ≠ y := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using re.symm
    · simpa using ⟨je, rj'.symm⟩
    · simpa using ⟨ne wj, ne (wj.trans_le je'), ne (wj.trans_le xr)⟩
    · simpa using ⟨wg.symm, ne gj, M.ge, ne (gj.trans_le xr)⟩
    · simpa using ⟨ne (xf.trans xg), ne (xf.trans sw), jf.symm, ne (xf.trans B0.xe), ne (xf.trans sr)⟩
    · simpa using ⟨(ne xf).symm, ne xg, ne sw, jz.symm, ne B0.xe, ne sr⟩
  have := hcard ▸ Finset.card_le_univ ({z, f, g, w, j, e, r} : Finset (Fin n))
  rw [Fintype.card_fin] at this
  omega

/-- **Nobody passes the marker** in a round in which `z` rests, for at most six robots. -/
theorem SixGoalFourMark.pass (n6 : n ≤ 6) (M : SixGoalFourMark o p z f e g) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1)
    (hj : o * p z 0 < o * p j 0) (jg : j ≠ g) : o * q g 0 < o * q j 0 := by
  have hp := V.hp
  have K := M.sink B V ho
  have gj := M.ord j hj jg
  have third : ∀ r, o * p g 0 < o * p r 0 → 3 * (o * q g 0 - o * p g 0) < o * p r 0 - o * p g 0 := fun r hr => by
    rcases K with h | ⟨S, -⟩
    · rw [h]; linarith
    · exact (sixGoalSteep_sunk ho S hr).1
  have tj := third j gj
  by_cases je : j = e
  · have := (sixGoal_outer V.round V.hb ho B.he (M.stays B V ho)).2
    rw [je] at tj gj ⊢; linarith
  have jz := B.nz hj
  have Kj := kind_step (col := col) (τ := τ) V.ch hp V.hs j
  rw [← V.eq] at Kj
  rcases sixGoalFour_kind ho Kj with K1 | ⟨-, K1⟩ | ⟨K1, -⟩ | ⟨A, C, Q, xA⟩
  · have hcol : p g 0 ≠ p j 0 := fun h' => by rw [h'] at gj; exact lt_irrefl _ gj
    linarith [(fiveGoal_abs (fiveInside_neg ho) (K1 g hcol) (by linarith)).1]
  · linarith
  · exact absurd (K1 z) (not_le.2 hj)
  have rj := Q.range (Or.inl rfl)
  rcases lt_trichotomy (o * p A 0) (o * p z 0) with h1 | h1 | h1
  · exact (sixGoalPassing_above hp Q jz.symm h1 (hj.trans_le rj.2) (B.top A)).elim
  · exfalso
    have Az : A = z := by
      by_contra hne
      exact sixGoalFour_col B.one B.xf A hne (by rcases ho with rfl | rfl <;> linarith)
    have on := Q.on
    have lev := Q.lev
    have ab := Q.ab
    rw [Az] at on lev ab
    have Ce : C = e := by
      by_contra hne
      exact (B.low C (B.nz ab) hne).ne lev.symm
    rw [Ce] at on lev
    obtain ⟨k, kj, sk, hk⟩ := sixGoalDrops_seen (o := o) (M := p z 1) (a := o * p z 0) (c := o * p e 0) hp jg.symm (on j (Or.inl rfl)).le (M.inside lev.symm)
    exact hk.ne (on k (Or.inr ⟨kj, sk⟩))
  by_cases Ag : A = g
  swap
  · linarith [third A (M.ord A h1 Ag), M.ord A h1 Ag]
  rcases K with h | ⟨-, lg⟩
  · rw [h, ← Ag]; exact xA
  · exact (M.seven n6 B hp V.hL ho lg hj jg je Q Ag).elim

/-- **One round with the marker**: it stays the closest robot, with its margin. -/
theorem SixGoalFourMark.next (n6 : n ≤ 6) (M : SixGoalFourMark o p z f e g) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1)
    (hz : q z = p z) (B' : SixGoalFourBase o q z f e) : SixGoalFourMark o q z f e g := by
  have hd := M.stays B V ho
  have S := V.stay B.top hz
  have xg := M.xg
  obtain ⟨-, hout⟩ := sixGoal_outer V.round V.hb ho B.he hd
  refine ⟨S o ho g xg, M.ge, fun l hl lg => M.pass n6 B V ho (S.back (sixGoalFour_col B.one B.xf) ho hl) lg, ?_⟩
  obtain ⟨P, hP, N⟩ := M.num
  -- the width
  obtain ⟨P', hP', PP⟩ : ∃ P', SixGoalFourWidth o q z e P' ∧ P ≤ P' := by
    rcases hP with ⟨le, hP⟩ | ⟨le, hP⟩
    · have C := sixGoalPassing_climb (col := col) (τ := τ) V.ch V.hp V.hb V.hs ho B.he B.xe B.top (fun l hl => by
        by_cases h : l = e
        · rw [h]; exact le
        · exact B.low l (B.nz hl) h) ⟨f, B.xf⟩
      rw [← V.eq] at C
      rcases lt_or_eq_of_le (B'.top e) with h | h
      · refine ⟨_, Or.inl ⟨h, rfl⟩, ?_⟩
        rw [hP, hz]
        rcases C with C | ⟨c1, c2, -⟩
        · rw [C]
        · linarith
      · refine ⟨_, Or.inr ⟨h, rfl⟩, ?_⟩
        rw [hP, hz]
        rw [hz] at h
        rcases C with C | ⟨-, -, c3⟩
        · rw [C] at h; exact absurd h le.ne
        · exact c3 h
    · have h : q e 1 = q z 1 := by
        rw [hz, ← le]
        rcases V.round.top o e ho V.hb B.he (fun ⟨j, h⟩ => not_le.2 h (by rw [le]; exact B.top j)) with h' | ⟨-, h'⟩ | ⟨h', -⟩
        · rw [h']
        · exact h'
        · linarith
      exact ⟨_, Or.inr ⟨h, rfl⟩, by rw [hP, hz]; linarith⟩
  refine ⟨P', hP', ?_⟩
  have v0 := sub_pos.2 xg
  have lg := B.low g (B.nz xg) M.ge
  have fup : p f 1 ≤ q f 1 := by
    by_cases hσ : f ∈ τ
    · obtain ⟨-, ⟨j, h1, h2⟩, -⟩ := V.round.climb (-o) f (fiveInside_neg ho) V.hb B.hf hσ ⟨z, B.lf⟩
      rw [h2]; exact h1.le
    · rw [V.round.idle f hσ]
  rw [hz]
  rcases M.sink B V ho with h | ⟨T, h⟩
  · rw [h]
    exact N.mono v0 PP fun h' => fup.trans h'
  · obtain ⟨t1, t2, t3⟩ := sixGoalSteep_sunk (o := -o) (k := z) (fiveInside_neg ho) T (by linarith)
    have T1 := T.1
    exact (N.sink h.le v0 (sub_pos.2 lg).le (by linarith) (by linarith) (by linarith) (by linarith) (F' := q f 1 ≤ q g 1) (by linarith)).mono (by linarith) PP id

/-! ## The round of a departure with the whole side in the closed disc -/

/-- The robots of the side `o` of `z` are in the closed disc over `z` and `e`. -/
def SixGoalFourDisc (o : ℝ) (p : Config n) (z e : Fin n) : Prop := ∀ l, o * p z 0 < o * p l 0 → (p z 1 - p l 1) ^ 2 ≤ (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0)

/-- **The replacement for `three`**: when `e` goes inwards and the side is in the closed disc, the whole side is on the circle, for every number of robots. -/
theorem sixGoalFour_all (D : SixGoalFourDisc o p z e) (hp : Function.Injective p) (le : p e 1 = p z 1) {y : P} (G : FiveGoalGo m o p e z h y)
    (hl : o * p z 0 < o * p l 0) : (p z 1 - p l 1) ^ 2 = (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0) := by
  refine le_antisymm (D l hl) (not_lt.1 fun hlt => ?_)
  have hne : l ≠ e := fun h => by rw [h, le] at hlt; simp at hlt
  obtain ⟨k, ke, hk, h1⟩ := sixGoalDrops_seen (o := o) (M := p z 1) (a := o * p z 0) (c := o * p e 0) (j := e) hp hne (by rw [le]; simp) hlt
  have := G.circ k ke hk
  rw [le] at this
  exact h1.ne this

/-- On a clean circle all robots of the side and `z` see each other. -/
theorem sixGoalFour_sees (hp : Function.Injective p) (C : ∀ l, o * p z 0 < o * p l 0 → (p z 1 - p l 1) ^ 2 = (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0)) (ho : o = 1 ∨ o = -1)
    (hj : j = z ∨ o * p z 0 < o * p j 0) (hl : l = z ∨ o * p z 0 < o * p l 0) (jl : j ≠ l) : SeesOpaque p j l := by
  by_contra hno
  obtain ⟨k, -, -, ⟨t, t0, t1, e0, e1⟩, -⟩ := StageInside.nearest hp hno
  have cl : ∀ i, (i = z ∨ o * p z 0 < o * p i 0) → 0 ≤ o * p i 0 - o * p z 0 ∧ (p i 1 - p z 1) ^ 2 ≤ (o * p i 0 - o * p z 0) * ((o * p e 0 - o * p z 0) - (o * p i 0 - o * p z 0)) := fun i hi => by
    rcases hi with rfl | hi
    · simp
    · exact ⟨by linarith, by linarith [C i hi]⟩
  obtain ⟨j0, j1⟩ := cl j hj
  obtain ⟨l0, l1⟩ := cl l hl
  have key := sixGoalFour_convex t0 t1 j1 l1 (by
    by_contra h
    push Not at h
    exact jl (hp (P_ext (by rcases ho with rfl | rfl <;> linarith [h.1]) (by linarith [h.2]))))
  have a0 : (o * p j 0 - o * p z 0) + t * ((o * p l 0 - o * p z 0) - (o * p j 0 - o * p z 0)) = o * p k 0 - o * p z 0 := by rw [e0]; ring
  have a1 : (p j 1 - p z 1) + t * ((p l 1 - p z 1) - (p j 1 - p z 1)) = p k 1 - p z 1 := by rw [e1]; ring
  rw [a0, a1] at key
  have k0 : 0 ≤ o * p k 0 - o * p z 0 := by rw [← a0]; nlinarith [mul_nonneg t0.le l0, mul_nonneg (sub_pos.2 t1).le j0]
  have k1 : 0 < o * p k 0 - o * p z 0 := lt_of_le_of_ne k0 fun h => by rw [← h] at key; nlinarith [sq_nonneg (p k 1 - p z 1)]
  linarith [C k (by linarith)]

/-- **In this round the other robots of the side rest**, for every number of robots. -/
theorem SixGoalFourBase.rest (B : SixGoalFourBase o p z f e) (D : SixGoalFourDisc o p z e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (le : p e 1 = p z 1) {y : P}
    (G : FiveGoalGo m o p e z h y) (hl : o * p z 0 < o * p l 0) (ne : l ≠ e) : q l = p l := by
  have hp := V.hp
  have C := fun i hi => sixGoalFour_all (l := i) D hp le G hi
  have lz := B.nz hl
  have ll := B.low l lz ne
  have xl : o * p l 0 < o * p e 0 := fiveGoal_strict B.he (fun j => by rw [le]; exact B.top j) ne
  have xh : o * p z 0 < o * p h 0 := by linarith [G.x1, G.x2, G.xc]
  have sz := sixGoalFour_sees hp C ho (Or.inr hl) (Or.inl rfl) lz
  have se := sixGoalFour_sees hp C ho (Or.inr hl) (Or.inr B.xe) ne
  have sh : l = h ∨ SeesOpaque p l h := or_iff_not_imp_left.2 fun h' => sixGoalFour_sees hp C ho (Or.inr hl) (Or.inr xh) h'
  rw [V.eq]
  by_cases hσ : l ∈ τ
  swap
  · exact ite_eq_right hσ
  obtain ⟨n1, n2⟩ := B.mid ho ne (B.nf hl)
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) V.ch hp V.hb V.hs n1 n2 hσ ho
  have ce : c = e := fiveGoal_hull_outer K B.he (Ne.symm ne) se
  rw [ce] at K hK
  rcases hK with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [le] at h1; exact absurd h1 ll.ne
  · have := h1 e (Ne.symm ne) se
    rw [le] at this; exact absurd ll (not_lt.2 this)
  · exact h1
  have az : a = z := by
    by_contra hne
    refine (B.low a hne fun h' => ?_).ne (h1.trans le)
    rw [h'] at K
    rcases K.left z lz.symm sz with h2 | ⟨h2, -⟩
    · linarith [B.xe]
    · have := B.xe; rw [h2] at this; exact lt_irrefl _ this
  rw [az] at K
  refine sixGoalTops_arc hp V.hs n1 n2 ho K le.symm hl xl (by rw [le]; exact ll) (by rw [le]; exact C l hl) G.heir sh fun r r1 r2 => ?_
  by_cases rz : r = z
  · exact Or.inl rz
  rw [le]
  refine Or.inr (Or.inr (C r ?_))
  rcases K.left r r1 r2 with h' | h'
  · exact h'
  · exact absurd h'.1 (sixGoalFour_col B.one B.xf r rz)

/-- **The end lands on the old circle**, for every number of robots. -/
theorem SixGoalFourBase.land (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (le : p e 1 = p z 1) (G : FiveGoalGo m o p e z h (q e)) :
    (p z 1 - q e 1) ^ 2 = (o * q e 0 - o * p z 0) * (o * p e 0 - o * q e 0) := by
  have x1 := G.x1
  have x2 := G.x2
  have xe := B.xe
  have xhe := B.he.le h
  have hh : p h 0 ≠ p e 0 := fun h' => by
    exact absurd (fiveGoal_strict B.he (fun j => by rw [le]; exact B.top j) G.he) (by rw [h']; exact lt_irrefl _)
  have ze := (B.nz B.xe).symm
  have K := kind_step (col := col) (τ := τ) V.ch V.hp V.hs e
  rw [← V.eq] at K
  generalize q e = x at K x1 x2 ⊢
  rcases K with K | ⟨K, K0⟩ | ⟨K, K0⟩ | ⟨-, K1, -, -, -, -, -⟩ | ⟨a, c, hac, xac, hi, si, hlow, hx, -⟩
  · rw [K] at x2; linarith
  · exfalso
    rcases ho with rfl | rfl
    · rcases K z ze with h | ⟨h, -⟩ <;> linarith
    · linarith
  · exfalso
    rcases ho with rfl | rfl
    · linarith
    · rcases K z ze with h | ⟨h, -⟩ <;> linarith
  · exfalso
    have := (fiveGoal_abs (fiveInside_neg ho) (K1 h hh) (by linarith [lt_of_le_of_ne xhe fun h' => hh (by rcases ho with rfl | rfl <;> linarith)])).1
    linarith
  have ea : e = a ∨ e = c := by
    by_contra hno
    obtain ⟨n1, n2⟩ := not_or.1 hno
    have := hlow e (mem_bod.2 ⟨n1, n2, hi⟩)
    rw [le] at this
    exact absurd (B.top a) (not_le.2 this)
  have other : ∀ i, i ≠ e → p i 1 = p e 1 → i = z := fun i h1 h2 => by
    by_contra h3
    exact (B.low i h3 h1).ne (h2.trans le)
  rcases ea with rfl | rfl
  · have cz := other c (fun h => by rw [h] at xac; exact lt_irrefl _ xac) hac.symm
    rw [cz] at hx
    have := (fiveGoal_circ ho le xe).1 hx
    rwa [le] at this
  · have az := other a (fun h => by rw [h] at xac; exact lt_irrefl _ xac) hac
    rw [az] at hx
    have := (fiveGoal_circ (fiveInside_neg ho) le.symm (by linarith)).1 hx
    linarith

/-- **The single robot was lower than the new place of `z`**: `e` does not see it. -/
theorem SixGoalFourBase.hidden (B : SixGoalFourBase o p z f e) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (le : p e 1 = p z 1) {y : P} (G : FiveGoalGo m o p e z h y)
    (T : FiveFirstPairSunk p z (q z)) : p f 1 < q z 1 := by
  have xe := B.xe
  have xf := B.xf
  have no : ¬ SeesOpaque p e f := fun sk => by
    nlinarith [G.circ f (B.nf xe).symm sk, sq_nonneg (p e 1 - p f 1), mul_pos (sub_pos.2 xf) (show 0 < o * p e 0 - o * p f 0 by linarith)]
  obtain ⟨k, k1, k2, x1, x2, sk, t, t0, t1, e0, e1⟩ := sixGoalSteep_hider (o := -o) hp (by linarith) no
  have D0 : 0 < p e 1 - p f 1 := by rw [le]; linarith [B.lf]
  have dk : p e 1 - p k 1 = t * (p e 1 - p f 1) := by rw [e1]; ring
  have ck := G.circ k k1 sk
  have b0 : 0 < o * p e 0 - o * p k 0 := by linarith
  have a0 : 0 < o * p k 0 - o * p z 0 := by
    have h1 := pow_pos (mul_pos t0 D0) 2
    rw [← dk, ck] at h1
    exact (pos_iff_pos_of_mul_pos h1).2 b0
  have h1 := sixGoalTops_hidden (t := t) (c := o * p z 0 - o * p f 0) a0 b0 (by linarith) D0 (by rw [e0]; ring) (by rw [← dk]; exact ck)
  have h2 := (sixGoalSteep_sunk ho T (show o * p z 0 < o * p k 0 by linarith)).2.2
  rw [le] at h1
  linarith

/-- The side on a circle over `a` and `w` below the level `M`, `z` a little lower than `M`, `e` lower than `z`, nobody on the level of `z`: if `z` is not the lone top robot, an end is. -/
theorem sixGoalFour_top {M a w : ℝ} (hq : Function.Injective q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) (side : ∀ l, l ≠ z → l ≠ f → o * q z 0 < o * q l 0) (of : Outer (-o) q f)
    (xfq : o * q f 0 < o * q z 0) (oe : Outer o q i) (xe' : o * q z 0 < o * q i 0)
    (circ : ∀ l, o * q z 0 < o * q l 0 → (M - q l 1) ^ 2 = (o * q l 0 - a) * (w - o * q l 0) ∧ q l 1 < M) (near : ∀ l, o * q z 0 < o * q l 0 → l ≠ e → 3 * (M - q z 1) < o * q l 0 - a)
    (eq1 : q e 1 < q z 1) (ne : ∀ l, l ≠ z → q l 1 ≠ q z 1) (lone : ¬ ∀ l, l ≠ z → q l 1 < q z 1) : ∃ t, SixGoalPassingAlone q t := by
  push Not at lone
  obtain ⟨u, uz, hu⟩ := lone
  obtain ⟨t, -, ht⟩ := Finset.univ.exists_max_image (fun l => q l 1) ⟨z, Finset.mem_univ z⟩
  have ht : ∀ l, q l 1 ≤ q t 1 := fun l => ht l (Finset.mem_univ l)
  have tz : q z 1 < q t 1 := (lt_of_le_of_ne hu (ne u uz).symm).trans_le (ht u)
  have E : ∀ l, q l 1 = q t 1 → l = i ∨ l = f := fun l hlt => by
    by_contra hno
    obtain ⟨lh, lf⟩ := not_or.1 hno
    have hl1 : q z 1 < q l 1 := by rw [hlt]; exact tz
    have hl := side l (fun h => by rw [h] at hl1; exact lt_irrefl _ hl1) lf
    obtain ⟨c1, d1⟩ := circ l hl
    obtain ⟨c2, d2⟩ := circ i xe'
    have h3 := near l hl fun h => by rw [h] at hl1; exact lt_asymm hl1 eq1
    have oh := oe.le l
    have h4 : (M - q l 1) ^ 2 < (o * q l 0 - a) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    have h5 : w - o * q l 0 < o * q l 0 - a := by
      rw [c1, sq] at h4
      exact lt_of_mul_lt_mul_left h4 (by linarith)
    have h6 : (M - q i 1) ^ 2 ≤ (M - q l 1) ^ 2 := by
      rw [c1, c2]
      nlinarith [mul_nonneg (sub_nonneg.2 oh) (show 0 ≤ (o * q l 0 - a) + (o * q i 0 - a) - (w - a) by linarith)]
    have h7 : q i 1 = q l 1 := le_antisymm (by rw [hlt]; exact ht i) (by
      have := abs_le_of_sq_le_sq h6 (by linarith)
      linarith [le_abs_self (M - q i 1)])
    have h8 : (o * q i 0 - o * q l 0) * ((o * q l 0 - a) + (o * q i 0 - a) - (w - a)) = 0 := by
      rw [h7] at c2
      linear_combination c2 - c1
    have h9 := (mul_eq_zero.1 h8).resolve_right (by linarith : (0 : ℝ) < _).ne'
    exact lh (hq (P_ext (by rcases ho with rfl | rfl <;> linarith) h7.symm))
  have ef : f ≠ i := fun h => by rw [h] at xfq; exact lt_asymm xfq xe'
  refine ⟨t, ?_, fun l lt => lt_of_le_of_ne (ht l) fun hl => ?_⟩
  · rcases E t rfl with h | h
    · rw [h]; exact ⟨o, ho, oe⟩
    · rw [h]; exact ⟨-o, fiveInside_neg ho, of⟩
  · rcases E l hl with h1 | h1 <;> rcases E t rfl with h2 | h2
    · exact lt (h1.trans h2.symm)
    · exact hL' (fiveGoal_level ho oe of ef (fun j => by rw [← h1, hl]; exact ht j) (by rw [← h2, ← h1, hl]))
    · exact hL' (fiveGoal_level ho oe of ef (fun j => by rw [← h2]; exact ht j) (by rw [← h2, ← h1, hl]))
    · exact lt (h1.trans h2.symm)

/-- The state from which on no end goes inwards before level ends. -/
def SixGoalFourDead (o : ℝ) (p : Config n) (z f : Fin n) : Prop := (∃ e g, SixGoalFourBase o p z f e ∧ SixGoalFourMark o p z f e g) ∨ SixGoalFourUp o p z f ∨ ∃ t, SixGoalPassingAlone p t

/-- **After a departure with the side in the closed disc there is no other one**: the closest robot of the side is then a marker, for every number of robots. -/
theorem SixGoalFourBase.leave (B : SixGoalFourBase o p z f e) (D : SixGoalFourDisc o p z e) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1)
    (hd : FiveLosses.DepartsAt o p q) : SixGoalFourDead o q z f := by
  obtain ⟨le, h, G⟩ := B.go V ho hd
  have hp := V.hp
  have C := fun i hi => sixGoalFour_all (l := i) D hp le G hi
  have rest := fun l hl ne => B.rest (l := l) D V ho le G hl ne
  have land := B.land V ho le G
  have x1 := G.x1
  have x2 := G.x2
  have xe := B.xe
  have xf := B.xf
  have xh : o * p z 0 < o * p h 0 := by linarith
  have hee := G.he
  have ho' := fiveInside_neg ho
  -- how far `z` moves
  have Z : q z = p z ∨ (FiveFirstPairSunk p z (q z) ∧ q z ≠ p z) := or_iff_not_imp_left.2 fun hz => ⟨(sixGoalFour_moves V B.top (B.zmid ho).1 (B.zmid ho).2 hz).1, hz⟩
  have near : ∀ k, o * p z 0 < o * p k 0 → 3 * (o * q z 0 - o * p z 0) < o * p k 0 - o * p z 0 ∧ 3 * (p z 1 - q z 1) < o * p k 0 - o * p z 0 := fun k hk => by
    rcases Z with hz | ⟨T, -⟩
    · rw [hz]; constructor <;> linarith
    · obtain ⟨t1, -, t3⟩ := sixGoalSteep_sunk ho T hk
      exact ⟨t1, t3⟩
  have η0 : q z 1 ≤ p z 1 := by
    rcases Z with hz | ⟨T, -⟩
    · rw [hz]
    · exact T.1.le
  -- the side after the round: on the old circle and below its level
  have circ : ∀ l, o * p z 0 < o * p l 0 → (p z 1 - q l 1) ^ 2 = (o * q l 0 - o * p z 0) * (o * p e 0 - o * q l 0) ∧ q l 1 < p z 1 ∧ o * p z 0 < o * q l 0 := fun l hl => by
    by_cases h1 : l = e
    · rw [h1]
      exact ⟨land, by linarith [G.dep], by linarith⟩
    · rw [rest l hl h1]
      exact ⟨C l hl, B.low l (B.nz hl) h1, hl⟩
  have side : ∀ l, l ≠ z → l ≠ f → o * q z 0 < o * q l 0 := fun l h1 h2 => by
    have hl := B.one l h1 h2
    by_cases h3 : l = e
    · rw [h3]; linarith [(near e xe).1]
    · rw [rest l hl h3]; linarith [(near l hl).1]
  obtain ⟨of, xf'⟩ := sixGoal_outer V.round V.hb ho' B.hf (sixGoalFour_single V ho B.top B.one xf)
  have xfq : o * q f 0 < o * q z 0 := by
    rcases Z with hz | ⟨T, -⟩
    · rw [hz]; linarith
    · linarith [(sixGoalSteep_sunk ho' T (show -o * p z 0 < -o * p f 0 by linarith)).1]
  have back : ∀ l, o * q z 0 < o * q l 0 → o * p z 0 < o * p l 0 := fun l hl => B.one l (fun h => by rw [h] at hl; exact lt_irrefl _ hl) fun h => by rw [h] at hl; exact lt_asymm hl xfq
  have ez := B.nz xe
  have ef := B.nf xe
  have eq1 : q e 1 < q z 1 := by linarith [G.dep, (near e xe).2]
  obtain ⟨e', oe⟩ := exists_outer V.hq z ho
  have xe' : o * q z 0 < o * q e' 0 := (side e ez ef).trans_le (oe.le e)
  have pe' := back e' xe'
  -- with everybody of the side lower than `z` the closest robot is a marker
  have mark : (∀ l, l ≠ z → l ≠ f → q l 1 < q z 1) → q f 1 < q z 1 → SixGoalFourDead o q z f := fun low hf => by
    have hz' : ∀ l, l ≠ z → q l 1 < q z 1 := fun l lz => by
      by_cases h1 : l = f
      · rw [h1]; exact hf
      · exact low l lz h1
    have top' : ∀ l, q l 1 ≤ q z 1 := fun l => by
      by_cases h1 : l = z
      · rw [h1]
      · exact (hz' l h1).le
    have B' : SixGoalFourBase o q z f e' := ⟨oe, xe', top', side, xfq, hf, fun l lz _ => hz' l lz⟩
    obtain ⟨g, hg, hmin⟩ := (Finset.univ.filter fun l => o * q z 0 < o * q l 0).exists_min_image (fun l => o * q l 0) ⟨e, by simpa using side e ez ef⟩
    have xg : o * q z 0 < o * q g 0 := by simpa using hg
    have hmin : ∀ l, o * q z 0 < o * q l 0 → o * q g 0 ≤ o * q l 0 := fun l hl => hmin l (by simpa using hl)
    have pg := back g xg
    obtain ⟨c1, d1, s1⟩ := circ g pg
    obtain ⟨c2, d2, s2⟩ := circ e' pe'
    have qh := rest h xh hee
    have ge : o * q g 0 ≤ o * q e 0 := hmin e (side e ez ef)
    have he' : o * p h 0 ≤ o * q e' 0 := by rw [← qh]; exact oe.le h
    have gne : g ≠ e' := fun h' => by rw [h'] at ge; linarith
    refine Or.inl ⟨e', g, B', xg, gne, fun l hl lg => lt_of_le_of_ne (hmin l hl) fun h' => ?_, _, Or.inl ⟨hz' e' (B'.nz xe'), rfl⟩, ?_⟩
    · obtain ⟨c3, d3, -⟩ := circ l (back l hl)
      rw [← h', ← c1] at c3
      have := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 c3
      exact lg (V.hq (P_ext (by rcases ho with rfl | rfl <;> linarith) (by linarith)))
    have lg := hz' g (B'.nz xg)
    have le' := hz' e' (B'.nz xe')
    have xw : o * q e' 0 ≤ o * p e 0 := by
      by_contra hno
      nlinarith [sq_nonneg (p z 1 - q e' 1), mul_pos (sub_pos.2 s2) (sub_pos.2 (not_le.1 hno))]
    have key := sixGoalFour_start (s := o * q g 0 - o * p z 0) (X := o * q e' 0 - o * p z 0) (W := o * p e 0 - o * p z 0) (d := p z 1 - q g 1) (H := p z 1 - q e' 1) (η := p z 1 - q z 1)
      (v := o * q g 0 - o * q z 0) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [c1]; ring) (by linarith) (by rw [c2]; ring) (by linarith) (by linarith) (by
        by_cases h1 : g = e
        · right
          obtain ⟨-, c1', -⟩ := fiveFourWhole_cos G.hm
          obtain ⟨g1, -⟩ := G.heir
          unfold fiveFarWidth at g1
          have g3 := mul_lt_mul_of_pos_left c1' (show 0 < o * p e 0 - o * p z 0 by linarith)
          have hN := near h xh
          rw [h1]
          exact ⟨by linarith, by linarith [hN.1], by linarith [hN.2]⟩
        · left
          have hN := near g pg
          rw [rest g pg h1]
          exact ⟨by linarith [hN.1], by linarith [hN.2]⟩)
    refine sixGoalFour_num (by linarith) (by linarith) (by linarith) ?_
    convert key using 2 <;> ring
  rcases Z with hz | ⟨T, hz⟩
  · -- `z` rests
    have low : ∀ l, l ≠ z → l ≠ f → q l 1 < q z 1 := fun l h1 h2 => by rw [hz]; exact (circ l (B.one l h1 h2)).2.1
    have bf : q f 1 ≤ q z 1 := by rw [hz, V.eq]; exact sixGoalFewRounds_below V.ch hp V.hb V.hs V.hL B.top f
    rcases lt_or_eq_of_le bf with h1 | h1
    · exact mark low h1
    · exact Or.inr (Or.inl ⟨⟨e, side e ez ef⟩, side, xfq, h1, low⟩)
  -- `z` sinks: its new level was the level of nobody
  have T1 := T.1
  have hidden := B.hidden hp ho le G T
  have old : ∀ l, p l 1 ≠ q z 1 := fun l => by
    by_cases h1 : l = z
    · rw [h1]; exact T1.ne'
    by_cases h2 : l = f
    · rw [h2]; exact hidden.ne
    exact ((sixGoalTops_level V B.top (B.zmid ho).1 (B.zmid ho).2 h1 (sixGoalFour_sees hp C ho (Or.inl rfl) (Or.inr (B.one l h1 h2)) (Ne.symm h1))).resolve_left hz).symm
  have ne : ∀ l, l ≠ z → q l 1 ≠ q z 1 := fun l lz => by
    by_cases h1 : l = e
    · rw [h1]; exact eq1.ne
    by_cases h2 : l = f
    swap
    · rw [rest l (B.one l lz h2) h1]; exact old l
    rw [h2]
    by_cases hσ : f ∈ τ
    swap
    · rw [V.round.idle f hσ]; exact old f
    obtain ⟨-, ⟨j, -, h3⟩, -⟩ := V.round.climb (-o) f ho' V.hb B.hf hσ ⟨z, B.lf⟩
    rw [h3]; exact old j
  by_cases lone : ∀ l, l ≠ z → q l 1 < q z 1
  · exact mark (fun l h1 _ => lone l h1) (lone f fun h => by rw [h] at xf; exact lt_irrefl _ xf)
  exact Or.inr (Or.inr (sixGoalFour_top (e := e) (a := o * p z 0) (w := o * p e 0) V.hq hL' ho side of xfq oe xe' (fun l hl => ⟨(circ l (back l hl)).1, (circ l (back l hl)).2.1⟩)
    (fun l hl h1 => by rw [rest l (back l hl) h1]; exact (near l (back l hl)).2) eq1 ne lone))

/-- **In this state no end goes inwards**, for every number of robots. -/
theorem SixGoalFourDead.last (H : SixGoalFourDead o p z f) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : ¬ Departure p q := fun h => by
  obtain ⟨o', ho', h⟩ := sixGoalTops_departure.1 h
  have split : o' = o ∨ o' = -o := by rcases ho' with rfl | rfl <;> rcases ho with rfl | rfl <;> simp
  rcases H with ⟨e, g, B, M⟩ | U | ⟨t, A⟩
  · rcases split with rfl | rfl
    · exact M.stays B V ho h
    · exact sixGoalFour_single V ho B.top B.one B.xf h
  · rcases split with rfl | rfl
    · exact (U.stays V ho).1 h
    · exact (U.stays V ho).2 h
  · rw [V.eq] at h
    exact A.stays V.ch V.hp V.hb V.hs V.hL ho' h

/-- **The state lasts**, for at most six robots. -/
theorem SixGoalFourDead.next (n6 : n ≤ 6) (H : SixGoalFourDead o p z f) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) : SixGoalFourDead o q z f := by
  rcases H with ⟨e, g, B, M⟩ | U | ⟨t, A⟩
  · rcases B.next V hL' ho (M.stays B V ho) with ⟨hz, B'⟩ | U | A
    · exact Or.inl ⟨e, g, B', M.next n6 B V ho hz B'⟩
    · exact Or.inr (Or.inl U)
    · exact Or.inr (Or.inr A)
  · exact Or.inr (U.next V hL' ho)
  · refine Or.inr (Or.inr ⟨t, ?_⟩)
    rw [V.eq] at hL' ⊢
    exact A.next V.ch V.hp V.hb V.hs V.hL hL'

end Round

/-! ## Runs -/

section Runs

variable {n m r T N : ℕ} {p : Config n} {col : Fin n → Fin m} {e f g z : Fin n} {o : ℝ} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t : ℕ → ℕ}

/-- The setting for a lone top robot `z` with the single robot `f` on one side and all others on the other side. -/
theorem sixGoalFour_base (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (first : ∀ l, l ≠ z → p l 1 < p z 1) (xf : o * p f 0 < o * p z 0) (one : ∀ l, l ≠ z → l ≠ f → o * p z 0 < o * p l 0)
    (some : ∃ a, o * p z 0 < o * p a 0) : ∃ e, SixGoalFourBase o p z f e := by
  obtain ⟨e, he⟩ := exists_outer hp z ho
  obtain ⟨a, ha⟩ := some
  refine ⟨e, he, ha.trans_le (he.le a), fun l => ?_, one, xf, first f fun h => by rw [h] at xf; exact lt_irrefl _ xf, fun l h _ => first l h⟩
  by_cases h : l = z
  · rw [h]
  · exact (first l h).le

theorem SixGoalFourBase.broad (B : SixGoalFourBase o p z f e) : Broad p := by
  rcases lt_or_gt_of_ne (sixGoalFour_col B.one B.xf e (B.nz B.xe)) with h | h
  · exact ⟨e, z, h⟩
  · exact ⟨z, e, h⟩

/-- **No departure from the state on**, before level ends. -/
theorem sixGoalFour_dead (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (ho : o = 1 ∨ o = -1) (H : SixGoalFourDead o (c r) z f)
    (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) {k : ℕ} (h1 : r ≤ k) (h2 : k < T) : SixGoalFourDead o (c k) z f ∧ ¬ Departure (c k) (c (k + 1)) := by
  have key : SixGoalFourDead o (c k) z f := by
    induction k, h1 using Nat.le_induction with
    | base => exact H
    | succ k h1 ih =>
      obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL h1 (by omega)
      exact (ih (by omega)).next n6 V (hL (k + 1) (by omega) h2) ho
  obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL h1 h2
  exact ⟨key, key.last V ho⟩

/-- **At most one departure before level ends, with one robot on one side of `z` and up to four on the other**: in round `r` the robot `z` is a highest one, `f` is the only robot on one side of it, all others are on the side `o` and lower than
`z` except perhaps its end `e`; and `disc`: in the round of the *first* departure the robots of the side `o` are in the closed disc over `z` and the end that leaves. -/
theorem sixGoalFour_one (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (B : SixGoalFourBase o (c r) z f e) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k))
    (disc : ∀ k e', r ≤ k → k < T → (∀ i, r ≤ i → i < k → ¬ Departure (c i) (c (i + 1))) → Outer o (c k) e' → o * c (k + 1) e' 0 < o * c k e' 0 → SixGoalFourDisc o (c k) z e') :
    (departures c r T).card ≤ 1 := by
  have hb := B.broad
  have split : ∀ o' : ℝ, (o' = 1 ∨ o' = -1) → o' = o ∨ o' = -o := fun o' h => by rcases h with rfl | rfl <;> rcases ho with rfl | rfl <;> simp
  have key : ∀ k, r ≤ k → k < T → ((∃ e, SixGoalFourBase o (c k) z f e) ∧ ∀ i, r ≤ i → i < k → ¬ Departure (c i) (c (i + 1))) ∨ (SixGoalFourDead o (c k) z f ∧ (departures c r k).card ≤ 1) := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => Or.inl ⟨⟨e, B⟩, fun i h1 h2 => by omega⟩
    | succ k h1 ih =>
      intro h2
      obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL h1 (by omega)
      have hL' := hL (k + 1) (by omega) h2
      rcases ih (by omega) with ⟨⟨e, B⟩, no⟩ | ⟨H, h0⟩
      swap
      · exact Or.inr ⟨H.next n6 V hL' ho, by rw [(sixGoalTops_more (c := c) h1).2 (H.last V ho)]; exact h0⟩
      have h0 : (departures c r k).card = 0 := by
        rw [Finset.card_eq_zero]
        exact Finset.filter_eq_empty_iff.2 fun i hi => no i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2
      have h3 := (sixGoalTops_more (c := c) h1).1
      by_cases hd : FiveLosses.DepartsAt o (c k) (c (k + 1))
      · have hd' := hd
        obtain ⟨e', he', hlt⟩ := hd'
        obtain rfl := outer_unique he' B.he
        exact Or.inr ⟨B.leave (disc k e' h1 (by omega) no he' hlt) V hL' ho hd, by omega⟩
      have nd : ¬ Departure (c k) (c (k + 1)) := fun h => by
        obtain ⟨o', ho', h⟩ := sixGoalTops_departure.1 h
        rcases split o' ho' with rfl | rfl
        · exact hd h
        · exact sixGoalFour_single V ho B.top B.one B.xf h
      rcases B.next V hL' ho hd with ⟨-, B'⟩ | H
      · refine Or.inl ⟨⟨e, B'⟩, fun i a1 a2 => ?_⟩
        by_cases h : i = k
        · rw [h]; exact nd
        · exact no i a1 (by omega)
      · exact Or.inr ⟨Or.inr H, by omega⟩
  rcases Nat.lt_or_ge r T with rT | rT
  swap
  · unfold departures
    rw [Finset.Ico_eq_empty_of_le rT]; simp
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  have h1 := sixGoalTops_more (c := c) (show r ≤ k by omega)
  rcases key k (by omega) (by omega) with ⟨-, no⟩ | ⟨H, h0⟩
  · have h0 : (departures c r k).card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.filter_eq_empty_iff.2 fun i hi => no i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2
    omega
  · obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL (k := k) (by omega) (by omega)
    rw [h1.2 (H.last V ho)]; exact h0


/-- The same bound for the count of `SixGoalFewRoundsLevels`: departures at at most one top level. -/
theorem sixGoalFour_levels (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (B : SixGoalFourBase o (c r) z f e) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k))
    (disc : ∀ k e', r ≤ k → k < T → (∀ i, r ≤ i → i < k → ¬ Departure (c i) (c (i + 1))) → Outer o (c k) e' → o * c (k + 1) e' 0 < o * c k e' 0 → SixGoalFourDisc o (c k) z e') :
    ((departures c r T).image fun k => sixGoalFewRoundsTop (c k)).card ≤ 1 :=
  Finset.card_image_le.trans (sixGoalFour_one n6 hχ hr ho B hL disc)

/-- **Level ends in fewer than `4 (2 n + 3)` epochs** from such a round, for at most six robots (60 epochs for six), with the same hypothesis `disc`. -/
theorem sixGoalFour_epochs (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : Epochs σ N t r) (ho : o = 1 ∨ o = -1) (B : SixGoalFourBase o (c (t 0)) z f e)
    (hL : ∀ k, t 0 ≤ k → k < t N → ¬ Level (c k))
    (disc : ∀ k e', t 0 ≤ k → k < t N → (∀ i, t 0 ≤ i → i < k → ¬ Departure (c i) (c (i + 1))) → Outer o (c k) e' → o * c (k + 1) e' 0 < o * c k e' 0 → SixGoalFourDisc o (c k) z e') :
    N < 4 * (2 * n + 3) := by
  have := sixGoalFewRounds_count n6 hχ hr z hE hL (sixGoalFour_levels n6 hχ hr ho B hL disc)
  omega

/-- **With a marker at the start there is no departure before level ends**, without the hypothesis `disc`. -/
theorem sixGoalFour_flat (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (B : SixGoalFourBase o (c r) z f e) (M : SixGoalFourMark o (c r) z f e g)
    (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) : (departures c r T).card = 0 := by
  rw [Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.2 fun k hk =>
    (sixGoalFour_dead n6 hχ hr B.broad ho (Or.inl ⟨e, g, B, M⟩) hL (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2).2

end Runs

/-! ## Two example runs -/

section Goes

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {a b j : Fin n}

/-- **The left end goes inside**, for every choice: `FiveNextPair.fiveNextPair_goes` (and its proof) with `hR` asked only of the robots in sight, so a hidden robot may be further out than the partner `b`. -/
theorem sixGoalFour_goes (χ : Choice) (hl : q a 1 = q b 1) (hL : ∀ l, l ≠ a → q a 0 < q l 0) (hR : ∀ l, l ≠ a → l ≠ b → SeesOpaque q a l → q l 0 < q b 0)
    (hab : a ≠ b) (sb : SeesOpaque q a b) (hS : ∀ l, l ≠ a → l ≠ b → SeesOpaque q a l → q l 1 < q a 1 ∧ OnCirc (q a) (q b) (q l))
    (ja : j ≠ a) (sj : SeesOpaque q a j) (hj : Program.unit (q a) (q b) (q j) = polar (-1) (brk m) 1)
    (hc : ∃ l l', l ≠ a ∧ l' ≠ a ∧ SeesOpaque q a l ∧ SeesOpaque q a l' ∧ col l ≠ col l') : q a 0 < rule5By χ (q a) (globalView col q a) 0 := by
  have hm : 0 < m := Fin.pos (col a)
  have hlt := hL b hab.symm
  have hB : q b ∈ (globalView col q a).image Prod.fst := mem_vis.2 ⟨b, hab.symm, sb, rfl⟩
  have hT : LeftTerm (q a) ((globalView col q a).image Prod.fst) := by
    intro x hx; obtain ⟨l, h1, -, rfl⟩ := mem_vis.1 hx; exact Or.inl (hL l h1)
  have hE : rightEnd ((globalView col q a).image Prod.fst) = q b :=
    InnerPoint.rightEnd_eq hB fun x hx hne => by
      obtain ⟨l, h1, h2, rfl⟩ := mem_vis.1 hx; exact hR l h1 (fun e => hne (by rw [e])) h2
  have hV : ∀ l, l ≠ a → SeesOpaque q a l → (Program.unit (q a) (q b) (q l), col l) ∈
      (viewAt (q a) (q b) (q a) (globalView col q a)).seen := fun l h1 h2 =>
    Finset.mem_image.2 ⟨(q l, col l), Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩, rfl⟩
  have hLv : Leaves3 (q a) (q b) (q a) (globalView col q a) ((globalView col q a).image Prod.fst) (-1) := by
    refine ⟨hl, fun x hx h3 h4 => ?_, ?_, ?_⟩
    · obtain ⟨l, h1, h2, rfl⟩ := mem_vis.1 hx
      exact hS l h1 (fun e => h4 (by rw [e])) h2
    · obtain ⟨l, l', h1, h2, h3, h4, h5⟩ := hc
      exact Finset.one_lt_card.2 ⟨col l, Finset.mem_image.2 ⟨_, hV l h1 h3, rfl⟩, col l',
        Finset.mem_image.2 ⟨_, hV l' h2 h4, rfl⟩, h5⟩
    · have e := FourRise.heir_plane hm (viewAt (q a) (q b) (q a) (globalView col q a)) (Or.inr rfl)
      have hlow : (heirPt (chart (viewAt (q a) (q b) (q a) (globalView col q a))) (-1)).2 < 0 := by
        have h0 := RevisedThree.alpha_bounds (D := chart (viewAt (q a) (q b) (q a) (globalView col q a))) hm
        exact (polar_low (Or.inr rfl) h0.1 h0.2.le).2
      refine ⟨(bend (unwarp (viewAt (q a) (q b) (q a) (globalView col q a))) (Program.unit (q a) (q b) (q j)), col j),
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, hV j ja sj, rfl⟩, ?_, ?_⟩, by simp only; rw [hj]; exact e⟩
      · intro h; simp only at h; rw [hj, e] at h; rw [h] at hlow; norm_num [endL] at hlow
      · intro h; simp only at h; rw [hj, e] at h; rw [h] at hlow; norm_num [endR] at hlow
  have hcol : (∀ x ∈ (globalView col q a).image Prod.fst, x 0 ≠ q a 0) ∧ ∀ x ∈ (globalView col q a).image Prod.fst, x 1 ≤ q a 1 := by
    constructor <;> intro x hx <;> obtain ⟨l, h1, h2, rfl⟩ := mem_vis.1 hx
    · exact (hL l h1).ne'
    · by_cases lb : l = b
      · rw [lb, hl]
      · exact (hS l h1 lb h2).1.le
  have hW : ¬ Wide5 (q a) (q b) ((globalView col q a).image Prod.fst) := by
    rintro ⟨-, x, hx, h1, h2⟩
    obtain ⟨l, h3, h4, rfl⟩ := mem_vis.1 hx
    by_cases lb : l = b
    · rw [lb, hl] at h1; exact lt_irrefl _ h1
    · exact h2 (le_of_eq (hS l h3 lb h4).2)
  have G := (end_go (col := col) hm (Or.inl ⟨rfl, rfl, rfl⟩) hlt hLv).1
  have e : rule5By χ (q a) (globalView col q a) = perform3 (viewAt (q a) (q b) (q a) (globalView col q a)) (q a) (q b) (q a)
      ((globalView col q a).image Prod.fst) (.go ((chart (viewAt (q a) (q b) (q a) (globalView col q a))).grid (-1)
        (freeIdx (chart (viewAt (q a) (q b) (q a) (globalView col q a))) (-1)))) := by
    unfold rule5By endRule5
    rw [ite_eq_left (Or.inl hT), ite_eq_left hcol, ite_eq_left hT, hE, ite_eq_right hW]
    unfold endDest3
    exact ite_eq_left hLv
  rw [e]; linarith

end Goes

section Example

open FourRise (brk_two)

variable {χ : Choice} {w : Config 6} {C S : ℝ}

/-- **The places of the examples**, with `C`, `S` the cosine and the sine of the heir angle for two colours: the end `0` and the top robot `1`, `2` on the heir place, `5` on the circle, the single robot `4` behind `2` as seen from the end,
and `3` on the circle or behind `2` too. -/
structure SixGoalFourPlaces (w : Config 6) (C S : ℝ) : Prop where
  c0 : 0 < C
  c1 : C < 1 / 2
  s1 : 4 / 5 < S
  sc : S ^ 2 + C ^ 2 = 1
  q0 : w 0 0 = -1 ∧ w 0 1 = 0
  q1 : w 1 0 = 1 ∧ w 1 1 = 0
  q2 : w 2 0 = -C ∧ w 2 1 = -S
  q3 : (w 3 0 = 3 / 5 ∧ w 3 1 = -4 / 5) ∨ (w 3 0 = 1 - 2 * C ∧ w 3 1 = -2 * S)
  q4 : w 4 0 = 3 - 4 * C ∧ w 4 1 = -4 * S
  q5 : w 5 0 = 0 ∧ w 5 1 = -1

theorem sixGoalFour_six (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

theorem SixGoalFourPlaces.three (H : SixGoalFourPlaces w C S) : 0 < w 3 0 ∧ w 3 0 < 1 ∧ w 3 1 < -1 / 2 := by
  have := H.c0; have := H.c1; have := H.s1
  rcases H.q3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem SixGoalFourPlaces.inj (H : SixGoalFourPlaces w C S) : Function.Injective w := by
  obtain ⟨r1, r2, r4⟩ := H.three
  obtain ⟨c0, c1, s1, -, q0, q1, q2, -, q4, q5⟩ := H
  have key : ∀ i j : Fin 6, i < j → w i ≠ w j := fun i j hij h => by
    have g0 := congrArg (fun q : P => q 0) h
    have g1 := congrArg (fun q : P => q 1) h
    simp only at g0 g1
    rcases sixGoalFour_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalFour_six j with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact absurd hij (by decide)
      | (simp only [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q4.1, q4.2, q5.1, q5.2] at g0 g1; linarith)
  intro i j h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key i j h1)
  · exact h1
  · exact absurd h.symm (key j i h1)

theorem SixGoalFourPlaces.left (H : SixGoalFourPlaces w C S) (i : Fin 6) (hi : i ≠ 0) : w 0 0 < w i 0 := by
  have := H.c0; have := H.c1; have := H.three.1
  rw [H.q0.1]
  rcases sixGoalFour_six i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hi
  · rw [H.q1.1]; norm_num
  · rw [H.q2.1]; linarith
  · linarith
  · rw [H.q4.1]; linarith
  · rw [H.q5.1]; norm_num

theorem SixGoalFourPlaces.low (H : SixGoalFourPlaces w C S) (i : Fin 6) (h0 : i ≠ 0) (h1 : i ≠ 1) : w i 1 < 0 := by
  have := H.s1; have := H.three.2.2
  rcases sixGoalFour_six i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rw [H.q2.2]; linarith
  · linarith
  · rw [H.q4.2]; linarith
  · rw [H.q5.2]; norm_num

theorem SixGoalFourPlaces.between (H : SixGoalFourPlaces w C S) (i : Fin 6) (h1 : i ≠ 1) (h4 : i ≠ 4) : w i 0 < 1 := by
  have := H.c0; have := H.three.2.1
  rcases sixGoalFour_six i with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [H.q0.1]; norm_num
  · exact absurd rfl h1
  · rw [H.q2.1]; linarith
  · linarith
  · exact absurd rfl h4
  · rw [H.q5.1]; norm_num

theorem SixGoalFourPlaces.base (H : SixGoalFourPlaces w C S) : SixGoalFourBase (-1) w 1 4 0 := by
  have := H.c1
  have q1 := H.q1
  refine ⟨fun i hi => Or.inl (by linarith [H.left i hi]), by linarith [H.left 1 (by simp)], fun i => ?_, fun i h1 h4 => by linarith [H.between i h1 h4], by rw [H.q4.1, q1.1]; linarith,
    by rw [q1.2]; exact H.low 4 (by simp) (by simp), fun i h1 h0 => by rw [q1.2]; exact H.low i h0 h1⟩
  rw [q1.2]
  by_cases h0 : i = 0
  · rw [h0, H.q0.2]
  by_cases h1 : i = 1
  · rw [h1, q1.2]
  exact (H.low i h0 h1).le

theorem SixGoalFourPlaces.level (H : SixGoalFourPlaces w C S) : ¬ Level w := by
  rintro ⟨a, b, ⟨h1, h2⟩, h3⟩
  have := H.s1
  have q1 := H.q1
  have B := H.base
  have a0 : a = 0 := by
    by_contra h
    rcases eq_or_ne (0 : Fin 6) b with h' | h'
    · rw [← h'] at h1; linarith [H.left a h]
    · linarith [(h2 0 (Ne.symm h) h').1, H.left a h]
  have b4 : b = 4 := by
    by_contra h
    have b1 : w b 0 < w 4 0 := by
      by_cases hb : b = 1
      · rw [hb]; linarith [B.xf]
      · linarith [B.one b hb h, B.xf]
    linarith [(h2 4 (by rw [a0]; simp) (Ne.symm h)).2]
  rw [a0, b4, H.q0.2, H.q4.2] at h3
  linarith

/-- `2` hides who is on its ray from the end. -/
theorem SixGoalFourPlaces.hide (H : SixGoalFourPlaces w C S) {k : Fin 6} {t : ℝ} (k2 : k ≠ 2) (t0 : 0 < t) (t1 : t < 1) (e0 : -C = -1 + t * (w k 0 + 1)) (e1 : -S = t * w k 1) : ¬ SeesOpaque w 0 k := fun h => by
  refine h 2 (by simp) (Ne.symm k2) ⟨1 - t, t, by linarith, by linarith, by ring, ?_⟩
  refine P_ext ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, H.q0.1, H.q2.1]; linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, H.q0.2, H.q2.2]; linarith

theorem SixGoalFourPlaces.four (H : SixGoalFourPlaces w C S) : ¬ SeesOpaque w 0 4 :=
  H.hide (t := 1 / 4) (by simp) (by norm_num) (by norm_num) (by rw [H.q4.1]; ring) (by rw [H.q4.2]; ring)

theorem SixGoalFourPlaces.circ (H : SixGoalFourPlaces w C S) (i : Fin 6) (i0 : i ≠ 0) (i1 : i ≠ 1) (si : SeesOpaque w 0 i) : w i 0 ^ 2 + w i 1 ^ 2 = 1 := by
  rcases sixGoalFour_six i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl i0
  · exact absurd rfl i1
  · rw [H.q2.1, H.q2.2]; linarith [H.sc]
  · rcases H.q3 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]; norm_num
    · exact absurd si (H.hide (t := 1 / 2) (by simp) (by norm_num) (by norm_num) (by rw [a]; ring) (by rw [b]; ring))
  · exact absurd si H.four
  · rw [H.q5.1, H.q5.2]; norm_num

theorem SixGoalFourPlaces.sees (H : SixGoalFourPlaces w C S) {k : Fin 6} (k0 : k ≠ 0) (hk : w k 0 ^ 2 + w k 1 ^ 2 = 1) : SeesOpaque w 0 k := by
  by_contra hno
  obtain ⟨l, l0, l1, ⟨t, t0, t1, e0, e1⟩, sl⟩ := StageInside.nearest H.inj hno
  have xk := H.left k k0
  rw [H.q0.1] at e0 xk
  rw [H.q0.2] at e1
  have hl : w l 0 ^ 2 + w l 1 ^ 2 = 1 := by
    by_cases l2 : l = 1
    · rw [l2, H.q1.1, H.q1.2]; norm_num
    · exact H.circ l l0 l2 sl
  rw [e0, e1] at hl
  have h5 : t * (1 - t) * (w k 0 + 1) = 0 := by linear_combination t ^ 2 / 2 * hk - 1 / 2 * hl
  exact (mul_pos (mul_pos t0 (sub_pos.2 t1)) (by linarith)).ne' h5

theorem SixGoalFourPlaces.goes {col : Fin 6 → Fin 2} (H : SixGoalFourPlaces w (Real.cos (brk 2)) (Real.sin (brk 2))) (hc : col 1 ≠ col 2) : w 0 0 < rule5By χ (w 0) (globalView col w 0) 0 := by
  have q0 := H.q0
  have q1 := H.q1
  have s1 : SeesOpaque w 0 1 := H.sees (by simp) (by rw [q1.1, q1.2]; norm_num)
  have s2 : SeesOpaque w 0 2 := H.sees (by simp) (by rw [H.q2.1, H.q2.2]; linarith [H.sc])
  have hr : radius (w 0) (w 1) = 1 := by rw [radius_of (by rw [q0.1, q1.1]; norm_num), q0.1, q1.1]; norm_num
  have hM : midX (w 0) (w 1) = 0 := by unfold midX; rw [q0.1, q1.1]; norm_num
  refine sixGoalFour_goes (col := col) χ (a := 0) (b := 1) (j := 2) (by rw [q0.2, q1.2]) H.left (fun i i0 i1 si => ?_) (by simp) s1 (fun i i0 i1 si => ⟨by rw [q0.2]; exact H.low i i0 i1, ?_⟩) (by simp) s2 ?_
    ⟨1, 2, by simp, by simp, s1, s2, hc⟩
  · rw [q1.1]; exact H.between i i1 fun h => H.four (h ▸ si)
  · unfold OnCirc
    rw [hr, hM, q0.2]
    linear_combination H.circ i i0 i1 si
  · refine Prod.ext ?_ ?_ <;> simp only [Program.unit, polar] <;> rw [hr]
    · rw [hM, H.q2.1]; ring
    · rw [q0.2, H.q2.2]; ring

/-- The places, with the robot `3` at `u`. -/
def sixGoalFourStart (u : P) : Config 6 :=
  ![!₂[-1, 0], !₂[1, 0], !₂[-Real.cos (brk 2), -Real.sin (brk 2)], u, !₂[3 - 4 * Real.cos (brk 2), -4 * Real.sin (brk 2)], !₂[0, -1]]

theorem sixGoalFour_places {u : P} (hu : (u 0 = 3 / 5 ∧ u 1 = -4 / 5) ∨ (u 0 = 1 - 2 * Real.cos (brk 2) ∧ u 1 = -2 * Real.sin (brk 2))) :
    SixGoalFourPlaces (sixGoalFourStart u) (Real.cos (brk 2)) (Real.sin (brk 2)) := by
  obtain ⟨c0, c1, s1⟩ := fiveFourWhole_cos (m := 2) (by norm_num)
  exact ⟨c0, c1, s1, Real.sin_sq_add_cos_sq _, by simp [sixGoalFourStart], by simp [sixGoalFourStart], by simp [sixGoalFourStart], by simpa [sixGoalFourStart] using hu, by simp [sixGoalFourStart], by simp [sixGoalFourStart]⟩

/-- A run from these places in which the end goes inwards in round `0`. -/
theorem SixGoalFourPlaces.run (H : SixGoalFourPlaces w (Real.cos (brk 2)) (Real.sin (brk 2))) (hχ : Chooser χ) :
    ∃ (col : Fin 6 → Fin 2) (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) col σ c ∧ c 0 = w ∧ -1 * c 1 0 0 < -1 * c 0 0 0 := by
  let col : Fin 6 → Fin 2 := ![0, 0, 1, 1, 0, 1]
  have hs : ∀ i : Fin 6, (fun _ => 1 : Fin 6 → ℝ) i = 1 ∨ (fun _ => 1 : Fin 6 → ℝ) i = -1 := fun _ => Or.inl rfl
  have tw : Twice col := by
    intro i
    rcases sixGoalFour_six i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨3, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩
  have hr := fiveNextPair_isRun (col := col) hχ tw (fiveNextPair_sched (A := {0}) ⟨0, by simp⟩) (s := fun _ _ => 1) (fun _ => hs) H.inj
  have efl : fl 1 w = w := by
    funext i; exact P_ext (by rw [flip_zero', one_mul]) (by rw [flip_one'])
  have G := H.goes (χ := χ) (col := col) (by simp [col])
  refine ⟨col, _, _, hr, rfl, ?_⟩
  have e1 : fiveNextPairRun χ col (fiveNextPairSched {0}) (fun _ _ => 1) w 1 0 = Program.flip 1 (rule5By χ (fl 1 w 0) (globalView col (fl 1 w) 0)) := by
    rw [← dest5 (Or.inl rfl)]; exact ite_eq_left (by simp [fiveNextPairSched])
  show -1 * fiveNextPairRun χ col (fiveNextPairSched {0}) (fun _ _ => 1) w 1 0 0 < -1 * w 0 0
  rw [e1, flip_zero', one_mul, efl]
  linarith

/-- **The hypotheses of `sixGoalFour_one` can be met with a departure, and its bound is reached**, for every `Chooser χ`: six robots, two colours, four of them on one side, `T = 1`. -/
theorem sixGoalFour_example (hχ : Chooser χ) : ∃ (col : Fin 6 → Fin 2) (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) col σ c ∧ SixGoalFourBase (-1) (c 0) 1 4 0 ∧
    (∀ k, 0 ≤ k → k < 1 → ¬ Level (c k)) ∧ (∀ k e', 0 ≤ k → k < 1 → (∀ i, 0 ≤ i → i < k → ¬ Departure (c i) (c (i + 1))) → Outer (-1) (c k) e' → -1 * c (k + 1) e' 0 < -1 * c k e' 0 → SixGoalFourDisc (-1) (c k) 1 e') ∧
    (departures c 0 1).card = 1 := by
  have H := sixGoalFour_places (u := !₂[3 / 5, -4 / 5]) (Or.inl (by simp))
  obtain ⟨col, σ, c, hr, h0, hd⟩ := H.run hχ
  rw [← h0] at H
  have B := H.base
  refine ⟨col, σ, c, hr, B, fun k _ h => ?_, fun k e' _ h _ he' _ => ?_, ?_⟩
  · obtain rfl : k = 0 := by omega
    exact H.level
  · obtain rfl : k = 0 := by omega
    obtain rfl := outer_unique he' B.he
    intro l hl
    have l4 := B.nf hl
    have l1 := B.nz hl
    rw [H.q1.1, H.q1.2, H.q0.1]
    rcases sixGoalFour_six l with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [H.q0.1, H.q0.2]; norm_num
    · exact absurd rfl l1
    · rw [H.q2.1, H.q2.2]; nlinarith [H.sc]
    · have h3 : c 0 3 0 = 3 / 5 ∧ c 0 3 1 = -4 / 5 := by rw [h0]; simp [sixGoalFourStart]
      rw [h3.1, h3.2]; norm_num
    · exact absurd rfl l4
    · rw [H.q5.1, H.q5.2]; norm_num
  · have : Departure (c 0) (c (0 + 1)) := ⟨-1, 0, Or.inr rfl, B.he, hd⟩
    unfold departures
    rw [Finset.filter_true_of_mem fun r hr => by
      obtain rfl : r = 0 := by simpa using hr
      exact this]
    simp

/-- **With four robots on the side `SixGoalSteepIn.all` fails**, for every `Chooser χ`: six robots, `z` and the end `e` are the top robots, four robots are on the side, and `e` goes inwards although a robot of the side is outside the disc over `z` and `e`
and hidden from `e`.  So the hypothesis `disc` of `sixGoalFour_one` does not follow from the others. -/
theorem sixGoalFour_outside (hχ : Chooser χ) : ∃ (col : Fin 6 → Fin 2) (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6) (z f e l : Fin 6), Run (step5 χ) col σ c ∧ SixGoalFourBase (-1) (c 0) z f e ∧ c 0 e 1 = c 0 z 1 ∧
    ¬ Level (c 0) ∧ FiveLosses.DepartsAt (-1) (c 0) (c 1) ∧ -1 * c 0 z 0 < -1 * c 0 l 0 ∧ ¬ SeesOpaque (c 0) e l ∧
    (-1 * c 0 l 0 - -1 * c 0 z 0) * (-1 * c 0 e 0 - -1 * c 0 l 0) < (c 0 z 1 - c 0 l 1) ^ 2 := by
  have H := sixGoalFour_places (u := !₂[1 - 2 * Real.cos (brk 2), -2 * Real.sin (brk 2)]) (Or.inr (by simp))
  obtain ⟨col, σ, c, hr, h0, hd⟩ := H.run hχ
  rw [← h0] at H
  have h3 : c 0 3 0 = 1 - 2 * Real.cos (brk 2) ∧ c 0 3 1 = -2 * Real.sin (brk 2) := by rw [h0]; simp [sixGoalFourStart]
  have B := H.base
  refine ⟨col, σ, c, 1, 4, 0, 3, hr, B, by rw [H.q0.2, H.q1.2], H.level, ⟨0, B.he, hd⟩, B.one 3 (by simp) (by simp), H.hide (t := 1 / 2) (by simp) (by norm_num) (by norm_num) (by rw [h3.1]; ring) (by rw [h3.2]; ring), ?_⟩
  rw [H.q0.1, H.q1.1, H.q1.2, h3.1, h3.2]
  nlinarith [H.sc, H.c0, H.c1]

end Example

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalFour
