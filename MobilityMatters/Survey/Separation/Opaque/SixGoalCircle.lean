module

public import MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots from a Pair, a later Departure and the moves of a robot outside

Hub task #7513 (continues #7501 and #7408), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1
(arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**PARTIAL.  All three items of the task are OPEN: a bound on the rounds with a `Departure` for six robots, a bound on the epochs without one, and `Goal3` from a `Pair`.**  Neither a bound nor a
run against one is given.  Proved are what the arrival of a robot on a heir place needs, for every number of robots; that the argument for five robots fails for six at one named step; and bounds on the
moves of a robot outside the disc, the step that fails: at most four in a window in which the ends rest **and every other robot between the ends that moves sees it** (also `SixGoalCircleFree` when it moves), and never five rounds in a row from a `Pair` with the other robots between the ends on the circle.
**The question of the coordinator, whether such moves can come in infinitely many rounds of a fair run without a `Departure`, is NOT decided**: the case left is named below.
`FiveCircleFlagGoal χ 6 K` stays OPEN for every `K`.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Pair (-1) p a b`: `a` (left) and
`b` (right) are the two ends, level, all others strictly lower.  `Departure p q`: an end goes inwards in this round.  "The circle" is the one over the ends, `W` their distance, `brk m` the angle of the
heir place, `m` the number of colours of the palette.  "Round" means: distinct positions, `Pair`, and every robot has its view as it is or turned over (`s i = ±1`).

| source | Lean name | status |
|---|---|---|
| (1) a bound on the rounds with a `Departure`, six robots, a start from a `Pair`, no full semicircle | no name | OPEN, neither proved nor refuted |
| (2) a bound on the epochs from a `Pair` without a `Departure`, six robots | no name | OPEN, not attempted |
| (3) `Goal3` within a fixed number of epochs from a `Pair`, six robots | no name | OPEN |
| a long move to the height of a heir place needs everybody of the circle on a grid point or deeper | `sixGoalCircle_told`, `sixGoalCircle_frame`, `sixGoalCircle_heirMove` | PROVED for every `n`, hypotheses: Round, a move of the kind `FiveQuietFull` that ends there |
| a robot of the circle as deep as the heir places hides from the disc only what is deeper than `W / 3` | `sixGoalCircle_horizon` | PROVED (plane geometry), hypotheses in the statement; `6 W ≤ 13 d` holds for two colours or more in the palette |
| the kinds of a move of a robot that sees an end | `sixGoalCircle_kind` | PROVED for every `n`, hypotheses: `Chooser χ`, Round, the robot sees an end and moves |
| **somebody comes to a heir place only if everybody between the ends is deeper than `W / 3`** | `sixGoalCircle_arrive` | PROVED for every `n`, hypotheses: `Chooser χ`, Round, `2 ≤ m`, the robot that comes moves and sees an end |
| with two robots outside the disc a robot that makes such a long move is on one line with both of them and with the other robot of the circle | `sixGoalCircle_line` | PROVED, hypotheses: distinct positions, `Pair`, at most four robots between the ends, a move of the kind `FiveQuietFull` |
| an end that goes inwards has a robot of the circle on a heir place, and the palette has two colours | `sixGoalCircle_heir` | PROVED for every `n`, hypotheses: Round, `Departure` |
| a `Departure` right after a round in which the ends rest: its heir was there before, or it came without seeing an end, or everybody was deeper than `W / 3` | `sixGoalCircle_late` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, the same `Pair` before and after the round, on the same places |
| **six robots: a robot outside the disc, the only one, moves in every round in which it is active** | `sixGoalCircle_outside` | PROVED for every `χ` with `Chooser χ` (one state, not a run) |
| the shape of every move of a robot `z` outside the disc: of the others `g`, `h` are on one side and `k` on the other, `h` and `k` hide the ends, `g` and `k` are level, `h` is lower, `z` lowest | `sixGoalCircle_blind`, `SixGoalCircleBlind` | PROVED, hypotheses: `Chooser χ`, Round, at most four robots between the ends, `SixGoalCircleFree`: `z` is not on one circle with the three others over two level ones of them |
| from one such move to the next: `g` and `k` keep their places, or `g` comes to an irrational place of the circle and was at none before | `sixGoalCircle_between` | PROVED, hypotheses: `Chooser χ`, `Run`, `SixGoalCircleWindow`, the shape at both moves |
| **at most four rounds with a move of `z`** | `sixGoalCircle_fewBlind` | PROVED, hypotheses: `Chooser χ`, `Run`, at most four robots between the ends, `SixGoalCircleWindow` (in all its rounds: `Pair`, the ends rest, `z` is outside the disc, **every other robot between the ends that moves sees `z`**), `SixGoalCircleFree` in every round in which `z` moves |
| the same without `SixGoalCircleFree`, if `z` moves in the first round and the three others are on the circle then | `sixGoalCircle_fewOn` | PROVED, the other hypotheses as before |
| **`z` does not move in five rounds in a row** | `sixGoalCircle_fiveRounds` | PROVED, hypotheses: `Chooser χ`, `Run`, at most four robots between the ends (`sixGoalCircle_card`: six robots), a `Pair` with the three others on the circle at the start, the ends rest and `z` is outside in these rounds; nothing is asked of the moves of the others |
| a `Pair` stays one while the ends rest | `sixGoalCircle_pairRest` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run` |
| **`z` moves in at most `5 N + 4` rounds**, `N` the number of rounds in which another robot between the ends moves without seeing `z`; `N` itself is NOT bounded | `sixGoalCircle_unseenBill`, `sixGoalCircle_unseenCount`, `sixGoalCircleUnseen` | PROVED, hypotheses: `Chooser χ`, `Run`, at most four robots between the ends, a `Pair` at the start, the ends rest and `z` is outside the disc in all rounds of the window, `SixGoalCircleFree` in every round in which `z` moves; nothing is asked of what the others see |
| who comes to hide an end `e` from a resting `z` outside made this move without seeing `z` or without seeing `e` | `sixGoalCircle_notBetween`, `sixGoalCircle_hiderCame` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`; in the rounds of the window `Pair`, `z` outside the disc, `e` and `z` rest |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## Where the lemmas for five robots use the number

* `fiveDepartureCount_epochs`, `_goal`, `_soft`: through `FiveHidden.fiveHidden_epochs`, `fiveHidden_rd` and `FiveQuiet.fiveQuiet_third`, which count three robots between the ends.
* `FiveDepartureBoundInv.next`, `.run`: through `fiveOutside_landing` and `fiveQuiet_kind`, and these through `FiveQuiet.fiveQuiet_blind`: a robot that sees neither end sees only the two robots that hide
  the ends, so these are level and it is in the disc.  **With four robots this is false** (`sixGoalCircle_outside`): the left end of its view can be a robot that hides nothing.
* `FiveDepartureBoundInv.rest`: the outside robot, the robot that moves and the one that hides are all robots between the ends (`fiveQuiet_third`).  With four, a third robot of the circle is possible, and
  the two sharp robots on the line of the invariant need not be the ones of the move.
* `fiveDepartureBound_card`, `_both`, `_one`: `Fin 5` in `FiveDepartureBoundPhase` (`fiveDepartureBound_six`), `fiveDepartureCount_apex` and `fiveDepartureBound_fifth`.

## The argument

A long move to a heir place is made on a command that is given only when everybody in sight on the circle is on the grid or deeper.  So the robot that hides an outside robot is at least as deep as the heir
places, `12 / 13` of the radius or more.  Seen from the disc, what is behind such a place is beyond its tangent, and between the columns of the ends this is deeper than `W / 3`.  A robot strictly inside the
disc would be seen.  So nobody between the ends is less deep.

## The moves of a robot outside the disc

`z` is outside and moves.  Then it sees neither end, and its three companions are placed as in `SixGoalCircleBlind`.  All three see `z`, so none of them makes a long move; each one that moves lands at an
irrational place of the circle (`SixGoalCircleInv.move`).  As long as whoever moves sees `z`, the order of the columns stays, and no robot lands on the line from an end to `z`; so the two robots that hide the
ends at the next move of `z` have been there since the round after the last one.  `k` cannot have moved then, because a robot lands on the level of nobody in sight, and `g` moves at most once: at an irrational
place of the circle it leaves only if it hides a robot outside from an end, and it does not.  With `g` and `k` at rest `z` comes to an irrational place of the circle over them at its first or second move, and rests
there (`sixGoalCircle_twice`).  So of four steps from move to move one has a move of `g`, and two others would follow each other.

**The case left.**  A robot of the circle that does not see `z`, because another one of the circle is between them, takes its view for a full semicircle and makes a long move, which can change the order of the
columns and end at a rational place.  Then `g` can move once more.  No run is known that uses this again and again, and there is no proof against it.
Such moves are the only way to more than four moves of `z` (`sixGoalCircle_unseenBill`, under its hypotheses: five for each round with one, and four more).  So with the ends at rest and `z` outside, what is left
of the question is a bound on the rounds in which a robot moves that does not see `z`.  A robot that sees `z` and an end never lands on the line between them (`sixGoalCircle_hiderCame`), so the two hiders of
the next move of `z` were there right after the last one, or came by such a move, or came without seeing the end.

## The search before the proof

A scratch program in Python (four times 180 CPU-seconds, 1500 bits, NOT exact; the free places of the program are samples), about 153000 runs of six robots and two colours from a `Pair`: a robot on a
heir place and one, two or three robots hidden behind it or behind a second robot of the circle, both heir places taken, a robot hidden from both ends, and free places.  No run had two rounds with a
`Departure`, and all reached the full semicircle, after at most 4 epochs.  Random choices do not meet places that need a chosen `χ`.  This is no proof, and no theorem uses it.  There was no new search for the section on the robot outside.

## What is left, as a flat list

1. Items (1), (2) and (3).
2. For (1): the moves of an outside robot `z` in a window in which a robot moves that does not see `z` (a long move on what it takes for a full semicircle), or in which `z` itself makes a long move on one
   circle with the three others (`SixGoalCircleFree` fails); windows in which an end goes further out; a robot that goes into the disc and out again; and three robots of the circle with one outside, which can
   come to rational places one after the other.
3. For (1): the next `Pair` after a `Departure` of six robots: that nobody is on a heir place of the new circle.
4. For (2): `FiveHidden` and `FiveQuiet` for four robots between the ends.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalCircle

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

noncomputable section

open Classical

/-! ## Who comes to a heir place sees nobody that is higher -/

section Told

variable {n m : ℕ} {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i : Fin n} {u : ℝ × ℝ}

/-- **A long move that ends at the height of a heir place is made only if everybody on the circle is on a grid point or below all of them.** -/
theorem sixGoalCircle_told (H : Reads E w col B a b i) (hm : 0 < m) {g : Prop} (hN : ∀ j ∈ B, (w j).2 < 0) (hB : B.card < E.I)
    (hu : act3 E g = .go u) : u = w i ∨ u.2 < (heirPt E 1).2 ∨ GridB E w B := by
  by_cases hG : GridB E w B
  · exact Or.inr (Or.inr hG)
  rcases H.act_prot hm hN hB hu with h | ⟨-, -, hP⟩
  · exact Or.inl h
  rcases hP with ⟨h, -⟩ | ⟨hi, -, -, e, he, -, h2⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, hG', -⟩
  · unfold act3 at hu
    split_ifs at hu <;> exact absurd (H.heir_of h) ‹_›
  · refine Or.inr (Or.inl ?_)
    rw [h2]
    refine TwoGrid.grid_below_heir hm e 1 (Nat.succ_pos _) (le_trans ?_ hB.le)
    unfold Rk
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, fun h => lt_irrefl _ h.2⟩)
  all_goals exact absurd hG' hG

end Told

section Deep

variable {m : ℕ} {a b y : P} {D : View m}

/-- What is below the heir places in the chart is so in the plane. -/
theorem sixGoalCircle_deep (hm : 0 < m) (hab : a 0 < b 0) (hC : OnCirc a b y) (hl : y 1 < a 1) (hd : (cp D a b y).2 < -Real.sin (D.alpha / 2)) :
    radius a b * Real.sin (brk m) ≤ a 1 - y 1 := by
  have hR := radius_pos' hab
  by_contra hno
  have hno := not_le.1 hno
  have u2 : -(Program.unit a b y).2 = (a 1 - y 1) / radius a b := by unfold Program.unit; simp only; ring
  have h7 : -(Program.unit a b y).2 < Real.sin (brk m) := by rw [u2, div_lt_iff₀ hR]; linarith
  have h0 : 0 < -(Program.unit a b y).2 := by rw [u2]; exact div_pos (by linarith) hR
  obtain ⟨b0, b1⟩ := brk_bounds hm
  obtain ⟨a0, a1⟩ := RevisedThree.alpha_bounds (D := D) hm
  have hpi := Real.pi_pos
  have h8 : Real.arcsin (-(Program.unit a b y).2) < brk m := by
    rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith, b1.le⟩]; exact h7
  have h9 : 0 < Real.arcsin (-(Program.unit a b y).2) := Real.arcsin_pos.2 h0
  rw [fiveDepartureBound_unwarp hab hC hl] at hd
  generalize Real.arcsin (-(Program.unit a b y).2) = t at h8 h9 hd
  have b2 : 0 < brk m := by linarith
  have h10 : unwarp D t ≤ D.alpha / 2 := by
    unfold unwarp
    rw [ite_eq_left h8.le, ← mul_div_assoc, div_le_iff₀ b2]; nlinarith
  have h11 : 0 < unwarp D t := (unwarp_bounds hm h9 (by linarith)).1
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) a1.le h10
  linarith

end Deep

section Frame

variable {n m : ℕ} {col : Fin n → Fin m} {i : Fin n} {χ : Choice}

/-- **Who goes along the circle to the height of a heir place** has everybody of the circle at least as deep as the heir places; in its frame. -/
theorem sixGoalCircle_frame {q : Config n} {a b : Fin n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst))
    (hO : OnCirc (q a) (q b) (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst))) (hh : (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) 1 = q a 1 - radius (q a) (q b) * Real.sin (brk m)) :
    midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = q i ∨ ∀ j, j ≠ a → j ≠ b → OnCirc (q a) (q b) (q j) → radius (q a) (q b) * Real.sin (brk m) ≤ q a 1 - q j 1 := by
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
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
  unfold midRule5By at hO hh ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC] at hO hh ⊢
  unfold circleRule5By at hO hh ⊢
  rw [ite_eq_left (Or.inl hLo)] at hO hh ⊢
  have nr : ∀ {T : Finset P} {x : P}, q a ∈ T → q b ∈ T → Good T (q i) x → OnCirc (q a) (q b) x → x 1 = q a 1 - radius (q a) (q b) * Real.sin (brk m) → False := fun {T x} h1 h2 h3 h4 h5 => by
    obtain ⟨r, hr⟩ := fiveDepartureBound_ratHeir hm hab h5
    refine FourRise.good_no_ratPt h1 h2 hl hab h3 (FourRise.ratPt_of hab h4 ?_ hr)
    have := mul_pos (radius_pos' hab) (lt_trans (by norm_num) (fiveDepartureBound_sin hm))
    rw [h5]; linarith
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => exact Or.inl rfl
  | project =>
    rw [h] at hO hh
    exact (nr ha hb (slide_good hab ha hb hz hC hlt) hO hh).elim
  | jump r =>
    rw [h] at hO hh
    obtain ⟨hL', hU, hr⟩ := act3_jump h
    obtain ⟨r0, r1, r2⟩ := dive_strip hm hab _ hL' hU
    rw [← hr] at r0 r1 r2
    exact (nr (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) (dive_good hm hab ha hb hC hlt r0 r1 r2).1 hO hh).elim
  | go u =>
    rw [h] at hO hh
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
    have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab hC si)
    have H := reads_cv (col := col) hm hq hl hab hi si hlow
    have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 := fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
    have hB := bod_lt (q := q) hm (hN.trans (num_n hm))
    have hT0 : u = cp (Num q m a b) (q a) (q b) (q i) ∨ Target u := (H.act_prot hm hN0 hB h).imp id fun h => h.1
    rcases hT0 with h' | hT
    · left
      replace h' : u = cp (Num q m a b) (q a) (q b) (q i) := h'
      rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
      have hR := (radius_pos' hab).ne'
      have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
        rw [h']; exact bend_back hm _
      show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
      rw [h3]
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · obtain ⟨-, -, -, h4⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
      have eN : (viewAt (q a) (q b) (q i) (globalView col q i)).n = (Num q m a b).n := view_num hm hq hl hab hC si
      have e1 : (cv q col a b i).alpha = (viewAt (q a) (q b) (q i) (globalView col q i)).alpha := alpha_num (chart_n hm)
      have e2 : (cv q col a b i).alpha = (Num q m a b).alpha := alpha_num hN
      have hu := fiveDepartureBound_heirChart (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm hab hO hh
      rw [h4] at hu
      rcases sixGoalCircle_told H hm hN0 hB h with h' | h' | hG
      · left
        replace h' : u = cp (Num q m a b) (q a) (q b) (q i) := h'
        rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
        have hR := (radius_pos' hab).ne'
        have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
          rw [h']; exact bend_back hm _
        show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
          (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
        rw [h3]
        refine P_ext ?_ ?_
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · rw [TwoGrid.heir_snd, show (cv q col a b i).alpha = (viewAt (q a) (q b) (q i) (globalView col q i)).alpha from e1, hu] at h'
        right
        exact absurd h' (lt_irrefl _)
      · right
        intro j j1 j2 j3
        have hj : j ∈ Bod q a b := mem_bod.2 ⟨j1, j2, j3⟩
        refine sixGoalCircle_deep (D := Num q m a b) hm hab j3 (hlow j hj) ?_
        have := TwoGrid.below_heir (D := cv q col a b i) hm 1 (u := cp (Num q m a b) (q a) (q b) (q j)) (hG.2 j hj)
        rwa [TwoGrid.heir_snd, e2] at this

end Frame

section Plane

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b j k w z z' : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **The same in the plane.** -/
theorem sixGoalCircle_heirMove (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (F : FiveQuietFull p a b j (step5 χ n m col τ s p j)) (hj : j ∈ fiveQuietInner a b)
    (hm : step5 χ n m col τ s p j ≠ p j) (hO : OnCirc (p a) (p b) (step5 χ n m col τ s p j))
    (hh : step5 χ n m col τ s p j 1 = p a 1 - radius (p a) (p b) * Real.sin (brk m)) :
    ∀ k ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p k) → radius (p a) (p b) * Real.sin (brk m) ≤ p a 1 - p k 1 := by
  have sa := F.sa
  have sb := F.sb
  have hC := F.circ
  have hall := F.all
  have hσ : j ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hj
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have hx : Program.flip (s j) (step5 χ n m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by
    rw [e1]; exact Program.flip_flip (hs j) _
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs j)
  have hq := fl_inj (hs j) hp
  have ja : j ≠ a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : j ≠ b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have sa' : SeesOpaque p j a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb' : SeesOpaque p j b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hr := (mid5_sees (col := col) (χ := χ) B ja jb ((sv a').2 sa') ((sv b').2 sb')).1
  have k0 : ∀ i, fl (s j) p i = Program.flip (s j) (p i) := fun i => rfl
  have lev := H.lev.symm
  have cv : ∀ y, OnCirc (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ OnCirc (p a) (p b) y := fun y => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap lev.symm
  have dv : ∀ y, InDisc (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ InDisc (p a) (p b) y := fun y => by
    rw [k0, k0, fiveQuiet_disc_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_disc_swap lev.symm
  have rv : ∀ y, FiveSingleBlindRat (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ FiveSingleBlindRat (p a) (p b) y := fun y => by
    rw [k0, k0, fiveQuiet_rat_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_rat_swap lev.symm
  have a1 : p a' 1 = p a 1 := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exact lev.symm
  have hrad : radius (fl (s j) p a') (fl (s j) p b') = radius (p a) (p b) := by
    have h : radius (fl (s j) p a') (fl (s j) p b') = radius (p a') (p b') := by
      rw [k0, k0]; unfold radius; simp only [flip_zero']
      rw [← mul_sub, abs_mul]; rcases hs j with h | h <;> rw [h] <;> norm_num
    rw [h]; rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    unfold radius; rw [abs_sub_comm]
  have M := sixGoalCircle_frame (χ := χ) (col := col) (Fin.pos (col j)) hq B.level B.lt ja jb ((sv a').2 sa') ((sv b').2 sb') (low j ja jb) ((cv _).2 hC) (fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a'
    · left; rw [ka]
    by_cases kb : k = b'
    · right; left; rw [kb]
    refine Or.inr (Or.inr ⟨(cv _).2 (hall k (fiveQuiet_inner.2 ?_) k1 ((sv k).1 k2)), low k ka kb⟩)
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at ka <;> rw [h4] at kb
    · exact ⟨kb, ka⟩
    · exact ⟨ka, kb⟩) (by rw [← hr, ← hx]; exact (cv _).2 hO) (by
      rw [← hr, ← hx, hrad]; simp only [flip_one']; rw [hh, a1])
  rcases M with M | M
  · rw [← hr] at M
    exact absurd (by rw [e1, M]; exact Program.flip_flip (hs j) _) hm
  · intro k hk hCk
    obtain ⟨ka, kb⟩ := fiveQuiet_inner.1 hk
    have h := M k (by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption) (by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption) ((cv _).2 hCk)
    rw [hrad, k0, k0] at h
    simp only [flip_one'] at h
    rwa [a1] at h

/-- **A robot of the circle as deep as the heir places hides, from a place of the disc, only what is deeper than a third of the width.** -/
theorem sixGoalCircle_horizon {W x d x1 d1 x2 d2 t : ℝ} (W0 : 0 < W) (hy : d1 ^ 2 ≤ x1 * (W - x1)) (hw : d ^ 2 = x * (W - x)) (hd : 6 * W ≤ 13 * d) (z0 : 0 < x2) (z1 : x2 < W)
    (t0 : 0 < t) (t1 : t < 1) (e0 : x = x1 + t * (x2 - x1)) (e1 : d = d1 + t * (d2 - d1)) (ne : x1 ≠ x ∨ d1 ≠ d) : W < 3 * d2 := by
  -- the scalar product of the two places, seen from the middle of the ends
  have h1 : 0 < (x1 - x) ^ 2 + (d1 - d) ^ 2 := by
    rcases ne with h | h
    · have := sq_pos_of_ne_zero (sub_ne_zero.2 h); nlinarith [sq_nonneg (d1 - d)]
    · have := sq_pos_of_ne_zero (sub_ne_zero.2 h); nlinarith [sq_nonneg (x1 - x)]
  have h2 : W ^ 2 < (2 * x - W) * (2 * x2 - W) + 4 * d * d2 := by
    have a1 : t * ((2 * x - W) * (2 * x2 - W) + 4 * d * d2 - W ^ 2) = (1 - t) * (2 * ((x1 - x) ^ 2 + (d1 - d) ^ 2) + 2 * (x1 * (W - x1) - d1 ^ 2)) + (2 - 2 * t + 4 * t - 4 + 2 * t) * 0 +
        ((2 * x - W) * (2 * (t * x2)) + 4 * d * (t * d2) - (2 * x - W) * (2 * (x - (1 - t) * x1)) - 4 * d * (d - (1 - t) * d1)) +
        (2 + 2 * t) * (d ^ 2 - x * (W - x)) := by ring
    have a2 : t * x2 = x - (1 - t) * x1 := by linarith
    have a3 : t * d2 = d - (1 - t) * d1 := by linarith
    rw [a2, a3, hw] at a1
    have a4 : 0 < (1 - t) * (2 * ((x1 - x) ^ 2 + (d1 - d) ^ 2) + 2 * (x1 * (W - x1) - d1 ^ 2)) := mul_pos (by linarith) (by linarith)
    have a5 : 0 < t * ((2 * x - W) * (2 * x2 - W) + 4 * d * d2 - W ^ 2) := by rw [a1]; linarith
    linarith [(pos_iff_pos_of_mul_pos a5).1 t0]
  by_contra hno
  have hno := not_lt.1 hno
  have h3 : (2 * x - W) * (2 * x2 - W) ≤ |2 * x - W| * W := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have h4 : |2 * x - W| ^ 2 = W ^ 2 - 4 * d ^ 2 := by rw [sq_abs]; linarith
  have h5 := abs_nonneg (2 * x - W)
  generalize |2 * x - W| = q at h3 h4 h5
  have h6 : W * (3 * W) < W * (3 * q + 4 * d) := by nlinarith
  have h7 := lt_of_mul_lt_mul_left h6 W0.le
  have h8 : 0 < 3 * W - 4 * d := by nlinarith
  nlinarith

/-- **The kinds of a move of a robot that sees an end**, for every number of robots between the ends. -/
theorem sixGoalCircle_kind (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ∈ fiveQuietInner a b)
    (so : SeesOpaque p j a ∨ SeesOpaque p j b) (hm : step5 χ n m col τ s p j ≠ p j) :
    FiveQuietMove p a b j (step5 χ n m col τ s p j) ∨ FiveQuietFull p a b j (step5 χ n m col τ s p j) := by
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  by_cases h : OnCirc (p a) (p b) (p j) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k)
  · obtain ⟨sa, sb, -⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ hp H hs ja jb so).resolve_left hm
    exact Or.inr (fiveQuiet_circle hp H hs hj sa sb h.1 h.2 hm)
  · refine Or.inl (fiveQuiet_move hχ hp H hs ja jb so (fun hC => ?_) hm).2.2
    by_contra h'
    refine h ⟨hC, fun k hk k1 k2 => ?_⟩
    obtain ⟨ka, kb⟩ := fiveQuiet_inner.1 hk
    by_contra h3
    exact h' ⟨k, k1, ka, kb, k2, h3⟩

/-- A robot of the circle that sees only robots of the circle does not see a robot off it: a robot of the circle in sight is between them. -/
theorem sixGoalCircle_behind {x : P} (hp : Function.Injective p) (H : Pair (-1) p a b) (hj : j ∈ fiveQuietInner a b) (F : FiveQuietFull p a b j x) (hz : z ∈ fiveQuietInner a b)
    (nz : ¬ OnCirc (p a) (p b) (p z)) : ∃ w ∈ fiveQuietInner a b, w ≠ j ∧ w ≠ z ∧ OnCirc (p a) (p b) (p w) ∧ ¬ InDisc (p a) (p b) (p z) ∧ StageInside.Between p j w z := by
  have hab := fiveQuiet_lt H
  have zj : z ≠ j := fun h => nz (h ▸ F.circ)
  obtain ⟨w, hw, wj, wz, hB, sw⟩ := fiveQuiet_hider hp H (Or.inl (fiveQuiet_low H hj)) fun h => nz (F.all z hz zj h)
  have cw := F.all w hw wj sw
  exact ⟨w, hw, wj, wz, cw, fun hD => fiveDepartureBound_inside hab (le_of_eq F.circ) hD (fun h => zj (hp h).symm) hB cw, hB⟩

/-- **Somebody comes to a heir place only if everybody between the ends is deeper than a third of their distance**, for every number of robots and every choice.  The robot `j` that comes sees
an end. -/
theorem sixGoalCircle_arrive (h2 : 2 ≤ m) (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ∈ fiveQuietInner a b)
    (so : SeesOpaque p j a ∨ SeesOpaque p j b) (hm : step5 χ n m col τ s p j ≠ p j) (hO : OnCirc (p a) (p b) (step5 χ n m col τ s p j))
    (hh : step5 χ n m col τ s p j 1 = p a 1 - radius (p a) (p b) * Real.sin (brk m)) : ∀ k ∈ fiveQuietInner a b, p b 0 - p a 0 < 3 * (p a 1 - p k 1) := by
  have hab := fiveQuiet_lt H
  have hR := fiveDepartureBound_radius hab
  have hS := (fiveDepartureBound_sinTwo h2).1
  have F := (sixGoalCircle_kind hχ hp H hs hj so hm).resolve_left fun M => M.rat hO (fiveDepartureBound_ratHeir (by omega) hab hh)
  have D := sixGoalCircle_heirMove hp H hs F hj hm hO hh
  have D' : ∀ k ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p k) → 6 * (p b 0 - p a 0) ≤ 13 * (p a 1 - p k 1) := fun k hk hC => by
    have := D k hk hC; rw [hR] at this; nlinarith
  intro k hk
  by_cases hC : OnCirc (p a) (p b) (p k)
  · linarith [D' k hk hC]
  obtain ⟨w, hw, wj, -, cw, -, t, t0, t1, e0, e1⟩ := sixGoalCircle_behind hp H hj F hk hC
  have cj := (onCirc_iff hab).1 F.circ
  have cw' := (onCirc_iff hab).1 cw
  obtain ⟨k0, k1⟩ := fiveQuiet_strict H hk
  refine sixGoalCircle_horizon (x := p w 0 - p a 0) (d := p a 1 - p w 1) (x1 := p j 0 - p a 0) (d1 := p a 1 - p j 1) (x2 := p k 0 - p a 0) (d2 := p a 1 - p k 1) (t := t)
    (by linarith) (by linarith) (by linarith) (D' w hw cw) (by linarith) (by linarith) t0 t1 (by linarith) (by linarith) ?_
  by_contra hno
  obtain ⟨h3, h4⟩ := not_or.1 hno
  exact wj (hp (P_ext (by linarith [not_not.1 h3]) (by linarith [not_not.1 h4])))

/-- **With two robots outside the disc and at most four between the ends, who comes to a heir place is on one line with the two and with the only other robot of the circle.** -/
theorem sixGoalCircle_line {x : P} (hp : Function.Injective p) (H : Pair (-1) p a b) (four : (fiveQuietInner a b).card ≤ 4) (hj : j ∈ fiveQuietInner a b) (F : FiveQuietFull p a b j x)
    (hz : z ∈ fiveQuietInner a b) (hz' : z' ∈ fiveQuietInner a b) (zz : z ≠ z') (oz : ¬ InDisc (p a) (p b) (p z)) (oz' : ¬ InDisc (p a) (p b) (p z')) :
    ∃ w ∈ fiveQuietInner a b, w ≠ j ∧ OnCirc (p a) (p b) (p w) ∧ turn (p j) (p w) (p z) = 0 ∧ turn (p j) (p w) (p z') = 0 := by
  obtain ⟨w, hw, wj, wz, cw, -, B⟩ := sixGoalCircle_behind hp H hj F hz fun h => oz (le_of_eq h)
  obtain ⟨w', hw', wj', wz', cw', -, B'⟩ := sixGoalCircle_behind hp H hj F hz' fun h => oz' (le_of_eq h)
  refine ⟨w, hw, wj, cw, fiveQuiet_between_turn B, ?_⟩
  suffices h : w' = w by rw [← h]; exact fiveQuiet_between_turn B'
  by_contra hne
  have q1 : w ≠ z' := fun h => oz' (h ▸ le_of_eq cw)
  have q2 : w' ≠ z := fun h => oz (h ▸ le_of_eq cw')
  have q3 : j ≠ z := fun h => oz (h ▸ le_of_eq F.circ)
  have q4 : j ≠ z' := fun h => oz' (h ▸ le_of_eq F.circ)
  have hsub : ({j, w, w', z, z'} : Finset (Fin n)) ⊆ fiveQuietInner a b := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h5 : ({j, w, w', z, z'} : Finset (Fin n)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair zz]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h)
      exacts [wj h.symm, wj' h.symm, q3 h, q4 h]
  have := Finset.card_le_card hsub
  omega

end Plane

/-! ## A run: what a Departure needs that comes after a round of rest -/

section Rounds

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {a b e f : Fin n} {o : ℝ} {r : ℕ}

/-- An end that goes inwards has a robot of the circle at the height of the heir places. -/
theorem sixGoalCircle_heir {p : Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : Departure p (step5 χ n m col τ s p)) :
    2 ≤ m ∧ ∃ j ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p j) ∧ p j 1 = p a 1 - radius (p a) (p b) * Real.sin (brk m) := by
  have hab := fiveQuiet_lt H
  have hR := fiveDepartureBound_radius hab
  have hm : 0 < m := Fin.pos (col a)
  rcases fiveDepartures_who H h with h | h
  · obtain ⟨j, ja, jb, -, hh, -⟩ := fivePairRounds_heirs hp H hs h
    have h1 := (fiveAfterBoth_heir H hm hh).1
    refine ⟨fiveDepartureBound_colours hp H hs h, j, fiveQuiet_inner.2 ⟨ja, jb⟩, (onCirc_iff hab).2 ?_, ?_⟩
    · unfold fiveAfterBothIn at h1; linarith
    · rw [hh.2, hR]; unfold fiveFarWidth; ring
  · have h' : -(-1) * step5 χ n m col τ s p b 0 < -(-1) * p b 0 := by linarith
    obtain ⟨j, jb, ja, -, hh, -⟩ := fivePairRounds_heirs hp (Pair.swap H) hs h'
    have h1 := (fiveAfterBoth_heir (Pair.swap H) hm hh).1
    rw [fiveAfterBoth_swap H] at h1
    refine ⟨fiveDepartureBound_colours hp (Pair.swap H) hs h', j, fiveQuiet_inner.2 ⟨ja, jb⟩, (onCirc_iff hab).2 ?_, ?_⟩
    · unfold fiveAfterBothIn at h1; linarith
    · rw [hh.2, hR, H.lev]; unfold fiveFarWidth; ring

/-- **A Departure in the round after one in which the ends rest**, for every number of robots and every choice: its heir was on the heir place before, or it came there without seeing an end, or
all robots between the ends were deeper than a third of the distance of the ends. -/
theorem sixGoalCircle_late (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (H' : Pair (-1) (c (r + 1)) a b) (ea : c (r + 1) a = c r a) (eb : c (r + 1) b = c r b)
    (hd : Departure (c (r + 1)) (c (r + 2))) :
    ∃ j ∈ fiveQuietInner a b, OnCirc (c r a) (c r b) (c (r + 1) j) ∧ c (r + 1) j 1 = c r a 1 - radius (c r a) (c r b) * Real.sin (brk m) ∧
      (c (r + 1) j = c r j ∨ (¬ SeesOpaque (c r) j a ∧ ¬ SeesOpaque (c r) j b) ∨ ∀ k ∈ fiveQuietInner a b, c r b 0 - c r a 0 < 3 * (c r a 1 - c r k 1)) := by
  obtain ⟨s', hs', es'⟩ := hr.step (r + 1)
  rw [show r + 2 = r + 1 + 1 from rfl, es'] at hd
  obtain ⟨h2, j, hj, hC, hh⟩ := sixGoalCircle_heir (hr.inj (r + 1)) H' hs' hd
  rw [ea, eb] at hC hh
  refine ⟨j, hj, hC, hh, ?_⟩
  by_cases h1 : c (r + 1) j = c r j
  · exact Or.inl h1
  by_cases so : SeesOpaque (c r) j a ∨ SeesOpaque (c r) j b
  swap
  · exact Or.inr (Or.inl (not_or.1 so))
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at h1 hC hh
  exact Or.inr (Or.inr (sixGoalCircle_arrive h2 hχ (hr.inj r) H hs hj so h1 hC hh))

end Rounds

/-! ## Six robots: a robot outside the disc that moves -/

section Moves

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {q : Config n} {i u w : Fin n}

/-- **A robot below two level robots `u`, `w` that are the ends of its view, inside the disc over them, moves if all it sees has its own colour.** -/
theorem sixGoalCircle_moves (hχ : Chooser χ) (hq : Function.Injective q) (su : SeesOpaque q i u) (sw : SeesOpaque q i w) (hu : q u 0 < q i 0) (hw : q i 0 < q w 0) (lev : q u 1 = q w 1)
    (low : q i 1 < q u 1) (hD : InDisc (q u) (q w) (q i)) (hC : ¬ OnCirc (q u) (q w) (q i)) (left : ∀ k, k ≠ i → SeesOpaque q i k → k ≠ u → q u 0 < q k 0)
    (right : ∀ k, k ≠ i → SeesOpaque q i k → k ≠ w → q k 0 < q w 0) (top : ∀ k, k ≠ i → SeesOpaque q i k → k ≠ u → k ≠ w → q k 1 < q u 1)
    (one : ∀ k, k ≠ i → SeesOpaque q i k → col k = col i) : rule5By χ (q i) (globalView col q i) ≠ q i := by
  have hz := own_not (col := col) (i := i) hq
  have iu : u ≠ i := fun h => by rw [h] at hu; exact lt_irrefl _ hu
  have iw : w ≠ i := fun h => by rw [h] at hw; exact lt_irrefl _ hw
  have mu : q u ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨u, iu, su, rfl⟩
  have mw : q w ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨w, iw, sw, rfl⟩
  have hab := hu.trans hw
  have eL : leftEnd ((globalView col q i).image Prod.fst) = q u := by
    obtain ⟨h1, h2⟩ := left_mem ⟨_, mu⟩
    obtain ⟨k, k1, k2, k3⟩ := mem_vis.1 h1
    by_cases h : k = u
    · rw [← k3, h]
    · have h3 := h2 _ mu; rw [← k3] at h3; exact absurd (left k k1 k2 h) (not_lt.2 h3)
  have eR : rightEnd ((globalView col q i).image Prod.fst) = q w := by
    obtain ⟨h1, h2⟩ := right_mem ⟨_, mu⟩
    obtain ⟨k, k1, k2, k3⟩ := mem_vis.1 h1
    by_cases h : k = w
    · rw [← k3, h]
    · have h3 := h2 _ mw; rw [← k3] at h3; exact absurd (right k k1 k2 h) (not_lt.2 h3)
  have hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h _ mu with h | ⟨h, -⟩ <;> linarith
    · rcases h _ mw with h | ⟨h, -⟩ <;> linarith
  have hk : ¬ 1 < (viewAt (q u) (q w) (q i) (globalView col q i)).k := by
    rw [not_lt]
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    have key : ∀ x ∈ (viewAt (q u) (q w) (q i) (globalView col q i)).seen.image Prod.snd, x = col i := fun x hx => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hv
      unfold globalView at hv'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv'
      obtain ⟨-, k1, k2⟩ := Finset.mem_filter.1 hk
      exact one k k1 k2
    rw [key x hx, key y hy]
  have hc : ∃ x ∈ (globalView col q i).image Prod.fst, x 0 ≠ q i 0 := ⟨_, mu, hu.ne⟩
  unfold rule5By
  rw [ite_eq_right hT, eL, eR]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨lev, hab⟩), ite_eq_right low.ne, ite_eq_right, ite_eq_right hC]
  · unfold looseRule5By
    rw [ite_eq_right (not_not.2 hD), ite_eq_right fun h => hk h.2.1]
    intro h
    split_ifs at h
    · exact (sink_low (a := q u) (b := q w) hχ hc hz).1.ne (congrArg (fun x : P => x 1) h)
    · exact (down_low hχ hc hab hD hC low).2.ne (congrArg (fun x : P => x 1) h)
  · rintro (h | ⟨y, hy, h2, h3, h4⟩)
    · linarith
    · obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
      exact not_lt.2 h4 (top k k1 k2 (fun e => h2 (by rw [e])) fun e => h3 (by rw [e]))

/-- Who is strictly between two robots hides them from each other. -/
theorem sixGoalCircle_hides {k l : Fin n} (li : l ≠ i) (lk : l ≠ k) (h : StageInside.Between q i l k) : ¬ SeesOpaque q i k := fun hs => by
  obtain ⟨t, t0, t1, e0, e1⟩ := h
  refine hs l li lk ⟨1 - t, t, by linarith, t0, by ring, P_ext ?_ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [e0]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [e1]; ring

/-- The places: the ends are robots 0 and 1; robot 2 is outside their disc; robot 3 hides end 0 and robot 4 end 1 from it; robots 4 and 5 are level. -/
def sixGoalCirclePlaces : Config 6 := ![!₂[0, 0], !₂[150, 0], !₂[75, -90], !₂[60, -72], !₂[100, -60], !₂[30, -60]]

/-- The colours: one for the ends, one for the others. -/
def sixGoalCircleColours : Fin 6 → Fin 2 := ![0, 0, 1, 1, 1, 1]

/-- **A robot outside the disc moves in every round in which it is active**, for every choice: six robots on a `Pair`, all others in the disc.  With at most three robots between the ends it
rests (`FiveQuiet.fiveQuiet_stays`). -/
theorem sixGoalCircle_outside (hχ : Chooser χ) : Function.Injective sixGoalCirclePlaces ∧ Twice sixGoalCircleColours ∧ Pair (-1) sixGoalCirclePlaces 0 1 ∧
    (∀ k ∈ fiveQuietInner (0 : Fin 6) 1, InDisc (sixGoalCirclePlaces 0) (sixGoalCirclePlaces 1) (sixGoalCirclePlaces k) ↔ k ≠ 2) ∧
    ∀ (τ : Set (Fin 6)) (s : Fin 6 → ℝ), (∀ i, s i = 1 ∨ s i = -1) → 2 ∈ τ → step5 χ 6 2 sixGoalCircleColours τ s sixGoalCirclePlaces 2 ≠ sixGoalCirclePlaces 2 := by
  have v : (sixGoalCirclePlaces 0 = !₂[0, 0] ∧ sixGoalCirclePlaces 1 = !₂[150, 0]) ∧ sixGoalCirclePlaces 2 = !₂[75, -90] ∧ sixGoalCirclePlaces 3 = !₂[60, -72] ∧
      sixGoalCirclePlaces 4 = !₂[100, -60] ∧ sixGoalCirclePlaces 5 = !₂[30, -60] := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨v0, v1⟩, v2, v3, v4, v5⟩ := v
  have hp : Function.Injective sixGoalCirclePlaces := fun i j h => by
    have h0 := congrArg (fun x : P => x 0) h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [sixGoalCirclePlaces] at h0)
  have H : Pair (-1) sixGoalCirclePlaces 0 1 := by
    refine fiveSettledRun_pair ?_ ?_ fun j hj => ?_
    · rw [v0, v1]; simp
    · rw [v0, v1]; simp
    · obtain ⟨h0, h1⟩ := fiveQuiet_inner.1 hj
      fin_cases j <;> first | exact absurd rfl h0 | exact absurd rfl h1 | (simp [sixGoalCirclePlaces]; try norm_num)
  refine ⟨hp, by unfold Twice; decide, H, fun k hk => ?_, fun τ s hs hτ hstay => ?_⟩
  · rw [inDisc_iff (by rw [v0, v1]; simp)]
    obtain ⟨h0, h1⟩ := fiveQuiet_inner.1 hk
    fin_cases k <;> first | exact absurd rfl h0 | exact absurd rfl h1 | (simp [sixGoalCirclePlaces]; try norm_num)
  · have e1 : step5 χ 6 2 sixGoalCircleColours τ s sixGoalCirclePlaces 2 =
        Program.flip (s 2) (rule5By χ (fl (s 2) sixGoalCirclePlaces 2) (globalView sixGoalCircleColours (fl (s 2) sixGoalCirclePlaces) 2)) := by
      rw [← dest5 (hs 2)]; exact ite_eq_left hτ
    have hx : rule5By χ (fl (s 2) sixGoalCirclePlaces 2) (globalView sixGoalCircleColours (fl (s 2) sixGoalCirclePlaces) 2) = fl (s 2) sixGoalCirclePlaces 2 := by
      rw [e1] at hstay
      have := congrArg (Program.flip (s 2)) hstay
      rwa [Program.flip_flip (hs 2)] at this
    have hq := fl_inj (hs 2) hp
    have sv : ∀ i, SeesOpaque (fl (s 2) sixGoalCirclePlaces) 2 i ↔ SeesOpaque sixGoalCirclePlaces 2 i := fun i => sees_flip (hs 2) sixGoalCirclePlaces 2 i
    have n0 : ¬ SeesOpaque sixGoalCirclePlaces 2 0 := sixGoalCircle_hides (l := 3) (by decide) (by decide) ⟨1 / 5, by norm_num, by norm_num, by rw [v0, v2, v3]; norm_num, by rw [v0, v2, v3]; norm_num⟩
    have n1 : ¬ SeesOpaque sixGoalCirclePlaces 2 1 := sixGoalCircle_hides (l := 4) (by decide) (by decide) ⟨1 / 3, by norm_num, by norm_num, by rw [v1, v2, v4]; norm_num, by rw [v1, v2, v4]; norm_num⟩
    have s4 : SeesOpaque sixGoalCirclePlaces 2 4 := Distinct.sees_of fun l h1 h2 t t0 t1 e0 e1 => by
      fin_cases l <;> first | exact h1 rfl | exact h2 rfl | (simp [sixGoalCirclePlaces] at e0 e1; linarith)
    have s5 : SeesOpaque sixGoalCirclePlaces 2 5 := Distinct.sees_of fun l h1 h2 t t0 t1 e0 e1 => by
      fin_cases l <;> first | exact h1 rfl | exact h2 rfl | (simp [sixGoalCirclePlaces] at e0 e1; linarith)
    have who : ∀ k, k ≠ 2 → SeesOpaque (fl (s 2) sixGoalCirclePlaces) 2 k → k = 3 ∨ k = 4 ∨ k = 5 := fun k k1 k2 => by
      have k2 := (sv k).1 k2
      fin_cases k <;> first | exact absurd k2 n0 | exact absurd k2 n1 | exact absurd rfl k1 | simp
    have c1 : ∀ k, k ≠ 2 → SeesOpaque (fl (s 2) sixGoalCirclePlaces) 2 k → sixGoalCircleColours k = sixGoalCircleColours 2 := fun k k1 k2 => by
      rcases who k k1 k2 with rfl | rfl | rfl <;> rfl
    rcases hs 2 with h | h
    · refine sixGoalCircle_moves (col := sixGoalCircleColours) (u := 5) (w := 4) hχ hq ((sv 5).2 s5) ((sv 4).2 s4) ?_ ?_ ?_ ?_ ?_ ?_ (fun k k1 k2 k3 => ?_) (fun k k1 k2 k3 => ?_) (fun k k1 k2 k3 k4 => ?_) c1 hx
      · simp only [flip_zero', h, v2, v5]; norm_num
      · simp only [flip_zero', h, v2, v4]; norm_num
      · simp only [flip_one', v4, v5]; norm_num
      · simp only [flip_one', v2, v5]; norm_num
      · refine (inDisc_iff ?_).2 ?_ <;> simp only [flip_zero', flip_one', h, v2, v4, v5] <;> norm_num
      · rw [onCirc_iff] <;> simp only [flip_zero', flip_one', h, v2, v4, v5] <;> norm_num
      · rcases who k k1 k2 with rfl | rfl | rfl
        · simp only [flip_zero', h, v3, v5]; norm_num
        · simp only [flip_zero', h, v4, v5]; norm_num
        · exact absurd rfl k3
      · rcases who k k1 k2 with rfl | rfl | rfl
        · simp only [flip_zero', h, v3, v4]; norm_num
        · exact absurd rfl k3
        · simp only [flip_zero', h, v4, v5]; norm_num
      · rcases who k k1 k2 with rfl | rfl | rfl
        · simp only [flip_one', v3, v5]; norm_num
        · exact absurd rfl k4
        · exact absurd rfl k3
    · refine sixGoalCircle_moves (col := sixGoalCircleColours) (u := 4) (w := 5) hχ hq ((sv 4).2 s4) ((sv 5).2 s5) ?_ ?_ ?_ ?_ ?_ ?_ (fun k k1 k2 k3 => ?_) (fun k k1 k2 k3 => ?_) (fun k k1 k2 k3 k4 => ?_) c1 hx
      · simp only [flip_zero', h, v2, v4]; norm_num
      · simp only [flip_zero', h, v2, v5]; norm_num
      · simp only [flip_one', v4, v5]; norm_num
      · simp only [flip_one', v2, v4]; norm_num
      · refine (inDisc_iff ?_).2 ?_ <;> simp only [flip_zero', flip_one', h, v2, v4, v5] <;> norm_num
      · rw [onCirc_iff] <;> simp only [flip_zero', flip_one', h, v2, v4, v5] <;> norm_num
      · rcases who k k1 k2 with rfl | rfl | rfl
        · simp only [flip_zero', h, v3, v4]; norm_num
        · exact absurd rfl k3
        · simp only [flip_zero', h, v4, v5]; norm_num
      · rcases who k k1 k2 with rfl | rfl | rfl
        · simp only [flip_zero', h, v3, v5]; norm_num
        · simp only [flip_zero', h, v4, v5]; norm_num
        · exact absurd rfl k3
      · rcases who k k1 k2 with rfl | rfl | rfl
        · simp only [flip_one', v3, v4]; norm_num
        · exact absurd rfl k3
        · exact absurd rfl k4

end Moves

/-! ## The blind move of a robot outside the disc -/

section BlindShape

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h i j k l r z : Fin n} {x : P}

/-- **The move, in the frame**, of a robot with somebody in sight on its left, on its right and above it: the two ends of its view are level; it is on their level, or it is in the disc over them, all
others in sight are lower than these ends, and `FiveQuietTo` holds unless it sees one full semicircle. -/
theorem sixGoalCircle_viewFrame (hm : 0 < m) (hχ : Chooser χ) (hq : Function.Injective q)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)))
    (hL : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 < q i 0) (hR : ∃ y ∈ (globalView col q i).image Prod.fst, q i 0 < y 0)
    (hU : ∃ y ∈ (globalView col q i).image Prod.fst, q i 1 < y 1) (hne : rule5By χ (q i) (globalView col q i) ≠ q i) {A B : P} (eA : leftEnd ((globalView col q i).image Prod.fst) = A)
    (eB : rightEnd ((globalView col q i).image Prod.fst) = B) :
    A 0 < q i 0 ∧ q i 0 < B 0 ∧ A 1 = B 1 ∧ (q i 1 = A 1 ∨ (q i 1 < A 1 ∧ InDisc A B (q i) ∧ (∀ y ∈ (globalView col q i).image Prod.fst, y ≠ A → y ≠ B → y 1 < A 1) ∧
      ((OnCirc A B (q i) → ∃ w, Loose A B ((globalView col q i).image Prod.fst) w) →
        FiveQuietTo A B (q i) ((globalView col q i).image Prod.fst) (rule5By χ (q i) (globalView col q i))))) := by
  have hz := own_not (col := col) (i := i) hq
  obtain ⟨y0, hy0, yl⟩ := hL
  obtain ⟨y1, hy1, yr⟩ := hR
  obtain ⟨y2, hy2, yu⟩ := hU
  have hA := left_mem ⟨y0, hy0⟩
  have hB := right_mem ⟨y0, hy0⟩
  rw [eA] at hA
  rw [eB] at hB
  have a0 : A 0 < q i 0 := (hA.2 _ hy0).trans_lt yl
  have b0 : q i 0 < B 0 := yr.trans_le (hB.2 _ hy1)
  unfold rule5By at hne ⊢
  rw [ite_eq_right hT, eA, eB] at hne ⊢
  have key := hne
  unfold midRule5By at key
  by_cases c1 : A 1 = B 1 ∧ A 0 < B 0
  swap
  · rw [ite_eq_left c1] at key
    exact absurd (ite_eq_right fun h => by have := h.2 _ hy2; linarith) key
  refine ⟨a0, b0, c1.1, ?_⟩
  rw [ite_eq_right (not_not.2 c1)] at key
  by_cases c2 : q i 1 = A 1
  · exact Or.inl c2
  rw [ite_eq_right c2] at key
  by_cases c3 : A 1 < q i 1 ∨ ∃ y, Above A B ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c3] at key; exact absurd rfl key
  rw [ite_eq_right c3] at key
  obtain ⟨c4, c5⟩ := not_or.1 c3
  have hlt : q i 1 < A 1 := lt_of_le_of_ne (not_lt.1 c4) c2
  refine Or.inr ⟨hlt, ?_, fun y hy ya yb => ?_, fun hnc => fiveQuiet_frame hm hχ c1.1 c1.2 hA.1 hB.1 hz hlt hnc hne⟩
  · by_contra hD
    have hC : ¬ OnCirc A B (q i) := fun h => hD (le_of_eq h)
    rw [ite_eq_right hC] at key
    unfold looseRule5By at key
    rw [ite_eq_left hD] at key
    exact key rfl
  · by_contra h
    exact c5 ⟨y, hy, ya, yb, not_lt.1 h⟩

/-- **A step of the robot `z` to `x`** between the level robots `l`, `r` that are the ends of its view: short against the columns of all robots; from off their circle it goes on it, from their circle it
starts only at a rational place (both unless somebody in sight is not higher than `z`); and it does not end at a rational place of the circle. -/
structure SixGoalCircleShort (p : Config n) (z l r : Fin n) (x : P) : Prop where
  short : ∀ i, p i 0 ≠ p z 0 → |x 0 - p z 0| < |p i 0 - p z 0| / 3
  down : ¬ OnCirc (p l) (p r) (p z) → OnCirc (p l) (p r) x ∨ ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p y 1 ≤ p z 1
  rat : OnCirc (p l) (p r) (p z) → FiveSingleBlindRat (p l) (p r) (p z) ∨ ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p y 1 ≤ p z 1
  irr : OnCirc (p l) (p r) x → ¬ FiveSingleBlindRat (p l) (p r) x

theorem SixGoalCircleShort.swap (S : SixGoalCircleShort p z l r x) (hl : p l 1 = p r 1) : SixGoalCircleShort p z r l x := by
  have c := fun y => fiveEndlessRun_circ_swap (Y := y) hl
  have d := fun y => fiveQuiet_rat_swap (y := y) hl
  exact ⟨S.short, fun h => (S.down fun h' => h ((c _).1 h')).imp (c _).1 id, fun h => (S.rat ((c _).2 h)).imp (d _).1 id, fun h h' => S.irr ((c _).2 h) ((d _).2 h')⟩

/-- **What a robot `z` sees that moves and has somebody in sight on its left, on its right and above it**: `l` and `r` are the ends of its view. -/
structure SixGoalCircleTo (p : Config n) (z l r : Fin n) (x : P) : Prop where
  sl : SeesOpaque p z l
  sr : SeesOpaque p z r
  nl : l ≠ z
  nr : r ≠ z
  ll : p l 0 < p z 0
  rr : p z 0 < p r 0
  lev : p l 1 = p r 1
  outl : ∀ y, y ≠ z → SeesOpaque p z y → p l 0 < p y 0 ∨ (p y 0 = p l 0 ∧ p l 1 ≤ p y 1)
  outr : ∀ y, y ≠ z → SeesOpaque p z y → p y 0 < p r 0 ∨ (p y 0 = p r 0 ∧ p r 1 ≤ p y 1)
  kind : p z 1 = p l 1 ∨ (p z 1 < p l 1 ∧ InDisc (p l) (p r) (p z) ∧ (∀ y, y ≠ z → SeesOpaque p z y → y ≠ l → y ≠ r → p y 1 < p l 1) ∧
    ((OnCirc (p l) (p r) (p z) → ∃ w, w ≠ z ∧ w ≠ l ∧ w ≠ r ∧ SeesOpaque p z w ∧ ¬ OnCirc (p l) (p r) (p w)) → SixGoalCircleShort p z l r x))

/-- **`SixGoalCircleTo` for every choice.** -/
theorem sixGoalCircle_view (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p z) (n2 : ¬ Outer (-1) p z)
    (hL : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p y 0 < p z 0) (hR : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p z 0 < p y 0) (hU : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p z 1 < p y 1)
    (hm : step5 χ n m col τ s p z ≠ p z) : ∃ l r, SixGoalCircleTo p z l r (step5 χ n m col τ s p z) := by
  have hσ : z ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  have e1 : step5 χ n m col τ s p z = Program.flip (s z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)) := by
    rw [← dest5 (hs z)]; exact ite_eq_left hσ
  have hx : Program.flip (s z) (step5 χ n m col τ s p z) = rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) := by
    rw [e1]; exact Program.flip_flip (hs z) _
  have hne : rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) ≠ fl (s z) p z := fun h => hm (by rw [e1, h]; exact Program.flip_flip (hs z) _)
  have hq := fl_inj (hs z) hp
  have sv : ∀ i, SeesOpaque (fl (s z) p) z i ↔ SeesOpaque p z i := fun i => sees_flip (hs z) p z i
  have hT := fivePairRounds_mid (col := col) (hs z) hp n1 n2
  have k0 : ∀ i, fl (s z) p i = Program.flip (s z) (p i) := fun i => rfl
  have mem : ∀ i, i ≠ z → SeesOpaque p z i → fl (s z) p i ∈ (globalView col (fl (s z) p) z).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have s0 : s z ≠ 0 := by rcases hs z with h | h <;> rw [h] <;> norm_num
  have sabs : |s z| = 1 := by rcases hs z with h | h <;> rw [h] <;> norm_num
  obtain ⟨y1, z1, v1, l1⟩ := hL
  obtain ⟨y2, z2, v2, l2⟩ := hR
  obtain ⟨y3, z3, v3, l3⟩ := hU
  obtain ⟨L, L1, L2, L3⟩ := mem_vis.1 (left_mem ⟨_, mem y1 z1 v1⟩).1
  obtain ⟨R, R1, R2, R3⟩ := mem_vis.1 (right_mem ⟨_, mem y1 z1 v1⟩).1
  have F := sixGoalCircle_viewFrame (χ := χ) (col := col) (q := fl (s z) p) (i := z) (Fin.pos (col z)) hχ hq hT
    (by rcases hs z with h | h
        · exact ⟨_, mem y1 z1 v1, by simp only [flip_zero', h]; linarith⟩
        · exact ⟨_, mem y2 z2 v2, by simp only [flip_zero', h]; linarith⟩)
    (by rcases hs z with h | h
        · exact ⟨_, mem y2 z2 v2, by simp only [flip_zero', h]; linarith⟩
        · exact ⟨_, mem y1 z1 v1, by simp only [flip_zero', h]; linarith⟩)
    ⟨_, mem y3 z3 v3, by simpa only [flip_one'] using l3⟩ hne L3.symm R3.symm
  have oL : ∀ y, y ≠ z → SeesOpaque p z y → s z * p L 0 < s z * p y 0 ∨ (p y 0 = p L 0 ∧ p L 1 ≤ p y 1) := fun y h1 h2 => by
    have k1 := (left_mem ⟨_, mem y1 z1 v1⟩).2 _ (mem y h1 h2)
    have k2 := fun h => left_low (mem y h1 h2) h
    rw [← L3] at k1 k2
    simp only [flip_zero', flip_one'] at k1 k2
    rcases k1.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨mul_left_cancel₀ s0 h.symm, k2 h.symm⟩
  have oR : ∀ y, y ≠ z → SeesOpaque p z y → s z * p y 0 < s z * p R 0 ∨ (p y 0 = p R 0 ∧ p R 1 ≤ p y 1) := fun y h1 h2 => by
    have k1 := (right_mem ⟨_, mem y1 z1 v1⟩).2 _ (mem y h1 h2)
    have k2 := fun h => right_low (mem y h1 h2) h
    rw [← R3] at k1 k2
    simp only [flip_zero', flip_one'] at k1 k2
    rcases k1.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨mul_left_cancel₀ s0 h, k2 h⟩
  obtain ⟨f1, f2, f3, f4⟩ := F
  simp only [flip_zero'] at f1 f2
  simp only [flip_one'] at f3
  have f4 : p z 1 = p L 1 ∨ (p z 1 < p L 1 ∧ InDisc (p L) (p R) (p z) ∧ (∀ y, y ≠ z → SeesOpaque p z y → y ≠ L → y ≠ R → p y 1 < p L 1) ∧
      ((OnCirc (p L) (p R) (p z) → ∃ w, w ≠ z ∧ w ≠ L ∧ w ≠ R ∧ SeesOpaque p z w ∧ ¬ OnCirc (p L) (p R) (p w)) → SixGoalCircleShort p z L R (step5 χ n m col τ s p z))) := by
    rcases f4 with h | ⟨g1, g2, g3, g4⟩
    · left; simpa only [flip_one'] using h
    simp only [flip_one'] at g1
    have cv : ∀ y, OnCirc (fl (s z) p L) (fl (s z) p R) (Program.flip (s z) y) ↔ OnCirc (p L) (p R) y := fun y => fiveEndlessRun_circ_flip (hs z) _ _ _
    have rv : ∀ y, FiveSingleBlindRat (fl (s z) p L) (fl (s z) p R) (Program.flip (s z) y) ↔ FiveSingleBlindRat (p L) (p R) y := fun y => fiveQuiet_rat_flip (hs z) _ _ _
    have low : ∀ y, y ≠ z → SeesOpaque p z y → y ≠ L → y ≠ R → p y 1 < p L 1 := fun y h1 h2 h3 h4 => by
      have := g3 _ (mem y h1 h2) (hq.ne h3) (hq.ne h4)
      simpa only [flip_one'] using this
    refine Or.inr ⟨g1, (fiveQuiet_disc_flip (hs z) _ _ _).1 g2, low, fun hnc => ?_⟩
    have M := g4 fun h => by
      obtain ⟨w, w1, w2, w3, w4, w5⟩ := hnc ((cv _).1 h)
      exact ⟨_, mem w w1 w4, hq.ne w2, hq.ne w3, by simpa only [flip_one'] using low w w1 w4 w2 w3, fun h => w5 ((cv _).1 h)⟩
    rw [← hx] at M
    have m0 := M.short
    refine ⟨fun i hi => ?_, fun h => ?_, fun h => ?_, fun h h' => M.rat ((cv _).2 h) ((rv _).2 h')⟩
    · have h1 := FiveDistinct.horiz_all (col := col) hq (i := z) (r := i) (by simp only [flip_zero']; exact fun h => hi (mul_left_cancel₀ s0 h))
      simp only [flip_zero', ← mul_sub, abs_mul, sabs, one_mul] at m0 h1
      linarith
    · rcases M.kind with ⟨-, -, h2 | ⟨⟨y, hy, -, h2⟩ | ⟨⟨y, hy, h2, -⟩, -⟩, -⟩⟩ | ⟨h1, -⟩
      · exact Or.inl ((cv _).1 h2)
      · obtain ⟨y, y1, y2, rfl⟩ := mem_vis.1 hy
        exact Or.inr ⟨y, y1, (sv y).1 y2, by simpa only [flip_one'] using h2.le⟩
      · obtain ⟨y, y1, y2, rfl⟩ := mem_vis.1 hy
        exact Or.inr ⟨y, y1, (sv y).1 y2, by simpa only [flip_one'] using h2.le⟩
      · exact absurd ((cv _).1 h1) h
    · rcases M.kind with ⟨h1, -⟩ | ⟨-, -, -, h2 | ⟨y, hy, -, h2, -⟩⟩
      · exact absurd ((cv _).2 h) h1
      · exact Or.inl ((rv _).1 h2)
      · obtain ⟨y, y1, y2, rfl⟩ := mem_vis.1 hy.1
        exact Or.inr ⟨y, y1, (sv y).1 y2, by simpa only [flip_one'] using h2.le⟩
  have sL := (sv L).1 L2
  have sR := (sv R).1 R2
  rcases hs z with h | h
  · refine ⟨L, R, sL, sR, L1, R1, ?_, ?_, f3, fun y h1 h2 => ?_, fun y h1 h2 => ?_, f4⟩
    · rw [h] at f1; linarith
    · rw [h] at f2; linarith
    · have := oL y h1 h2; rw [h, one_mul, one_mul] at this; exact this
    · have := oR y h1 h2; rw [h, one_mul, one_mul] at this; exact this
  · refine ⟨R, L, sR, sL, R1, L1, ?_, ?_, f3.symm, fun y h1 h2 => ?_, fun y h1 h2 => ?_, ?_⟩
    · rw [h] at f2; linarith
    · rw [h] at f1; linarith
    · have := oR y h1 h2; rw [h] at this; exact this.imp (fun h => by linarith) id
    · have := oL y h1 h2; rw [h] at this; exact this.imp (fun h => by linarith) id
    · rcases f4 with h' | ⟨g1, g2, g3, g4⟩
      · exact Or.inl (h'.trans f3)
      · refine Or.inr ⟨by rw [← f3]; exact g1, (fiveQuiet_disc_swap f3).1 g2, fun y h1 h2 h3 h4 => by rw [← f3]; exact g3 y h1 h2 h4 h3, fun hnc => (g4 fun hC => ?_).swap f3⟩
        obtain ⟨w, w1, w2, w3, w4, w5⟩ := hnc ((fiveEndlessRun_circ_swap f3).1 hC)
        exact ⟨w, w1, w3, w2, w4, fun h => w5 ((fiveEndlessRun_circ_swap f3).1 h)⟩

/-- There are no five different robots among at most four. -/
theorem sixGoalCircle_five {S : Finset (Fin n)} (four : S.card ≤ 4) {a b c d e : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (ae : a ≠ e) (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) : False := by
  have hsub : ({a, b, c, d, e} : Finset (Fin n)) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h5 : ({a, b, c, d, e} : Finset (Fin n)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [ab, ac, ad, ae]), Finset.card_insert_of_notMem (by simp [bc, bd, be]), Finset.card_insert_of_notMem (by simp [cd, ce]), Finset.card_pair de]
  have := Finset.card_le_card hsub
  omega

/-- **`z` is not on one circle with the three others**, over two level ones of them: then a move of `z` is no long move along such a circle. -/
def SixGoalCircleFree (p : Config n) (a b z : Fin n) : Prop :=
  ∀ g ∈ fiveQuietInner a b, ∀ h ∈ fiveQuietInner a b, ∀ k ∈ fiveQuietInner a b, g ≠ z → h ≠ z → k ≠ z → g ≠ h → k ≠ h → g ≠ k → p g 1 = p k 1 →
    OnCirc (p g) (p k) (p z) → ¬ OnCirc (p g) (p k) (p h)

/-- **The shape of the blind move of the robot `z` outside the disc**, to `x`: seen from the end `e` of the side `o` the columns are those of `g`, `h`, `z`, `k`; `h` hides `e` from `z`, `k` hides `f`;
`g` and `k` are level, `h` is lower, and `z` still lower. -/
structure SixGoalCircleBlind (o : ℝ) (p : Config n) (e f z g h k : Fin n) (x : P) : Prop where
  pair : Pair o p e f
  gi : g ≠ e ∧ g ≠ f
  hi : h ≠ e ∧ h ≠ f
  ki : k ≠ e ∧ k ≠ f
  zi : z ≠ e ∧ z ≠ f
  all : ∀ j, j ≠ e → j ≠ f → j = z ∨ j = g ∨ j = h ∨ j = k
  c1 : o * p k 0 < o * p z 0
  c2 : o * p z 0 < o * p h 0
  c3 : o * p h 0 < o * p g 0
  lev : p g 1 = p k 1
  hl : p h 1 < p g 1
  zl : p z 1 < p h 1
  he : StageInside.Between p z h e
  kf : StageInside.Between p z k f
  sg : SeesOpaque p z g
  sh : SeesOpaque p z h
  sk : SeesOpaque p z k
  go : SixGoalCircleShort p z g k x

/-- **A robot outside the disc that moves**, with at most four robots between the ends, for every choice. -/
theorem sixGoalCircle_blind (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (four : (fiveQuietInner a b).card ≤ 4) (hs : ∀ i, s i = 1 ∨ s i = -1) (hz : z ∈ fiveQuietInner a b)
    (out : ¬ InDisc (p a) (p b) (p z)) (free : SixGoalCircleFree p a b z) (hm : step5 χ n m col τ s p z ≠ p z) :
    (∃ g h k, SixGoalCircleBlind (-1) p a b z g h k (step5 χ n m col τ s p z)) ∨ ∃ g h k, SixGoalCircleBlind 1 p b a z g h k (step5 χ n m col τ s p z) := by
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
  have hab := fiveQuiet_lt H
  have zl := fiveQuiet_low H hz
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  have ns : ¬ (SeesOpaque p z a ∨ SeesOpaque p z b) := fun so =>
    out (fiveQuiet_move hχ hp H hs za zb so (fun h => absurd (le_of_eq h) out) hm).2.2.disc
  obtain ⟨na, nb⟩ := not_or.1 ns
  obtain ⟨h, hh, hz', -, Bh, sh⟩ := fiveQuiet_hider hp H (Or.inl zl) na
  obtain ⟨k, hk, kz, -, Bk, sk⟩ := fiveQuiet_hider hp H (Or.inl zl) nb
  have Bh' := Bh
  have Bk' := Bk
  obtain ⟨t, t0, t1, u0, u1⟩ := Bh
  obtain ⟨t', t0', t1', w0, w1⟩ := Bk
  have lb := H.lev
  have h0 : p h 0 < p z 0 := by nlinarith
  have k0 : p z 0 < p k 0 := by nlinarith
  have h1 : p z 1 < p h 1 := by nlinarith
  have k1 : p z 1 < p k 1 := by nlinarith
  obtain ⟨n1, n2⟩ := mid_not_outer H za zb
  obtain ⟨l, r, T⟩ := sixGoalCircle_view (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 ⟨h, hz', sh, h0⟩ ⟨k, kz, sk, k0⟩ ⟨h, hz', sh, h1⟩ hm
  have hk' : h ≠ k := fun e => by rw [e] at h0; exact lt_asymm h0 k0
  have li : l ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ T.sl), fun e => nb (e ▸ T.sl)⟩
  have ri : r ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ T.sr), fun e => nb (e ▸ T.sr)⟩
  have lr : l ≠ r := fun e => by have := T.ll; rw [e] at this; exact lt_asymm this T.rr
  have lk : l ≠ k := fun e => by have := T.ll; rw [e] at this; exact lt_asymm this k0
  have rh : r ≠ h := fun e => by have := T.rr; rw [e] at this; exact lt_asymm this h0
  by_cases lh : l = h
  · subst lh
    obtain ⟨g1, g2, g3, g4⟩ := T.kind.resolve_left h1.ne
    by_cases rk : r = k
    · subst rk
      exact absurd ((inDisc_iff hab).2 (fiveQuiet_homo (x := p z) lb.symm zl t0 t1 u0 u1 w0 w1 T.lev ((inDisc_iff (h0.trans k0)).1 g2)).1) out
    · have kl := g3 k kz sk lk.symm (Ne.symm rk)
      have kr : p k 0 < p r 0 := (T.outr k kz sk).resolve_right fun h => by have := h.2; rw [← T.lev] at this; linarith
      right
      refine ⟨r, k, l, fiveSettledRun_right H, (fiveQuiet_inner.1 ri).symm, (fiveQuiet_inner.1 hk).symm, (fiveQuiet_inner.1 hh).symm, ⟨zb, za⟩, fun j jb ja => ?_, by linarith, by linarith, by linarith, T.lev.symm,
        by rw [← T.lev]; exact kl, k1, Bk', Bh', T.sr, sk, sh, (g4 fun hC => ⟨k, kz, lk.symm, Ne.symm rk, sk, ?_⟩).swap T.lev⟩
      · by_contra hj
        push Not at hj
        obtain ⟨j1, j2, j3, j4⟩ := hj
        exact sixGoalCircle_five four (fiveQuiet_inner.2 ⟨ja, jb⟩) hz ri hk hh j1 j2 j3 j4 T.nr.symm kz.symm hz'.symm rk lr.symm lk.symm
      · exact free l hh k hk r ri hz' kz T.nr lk rk lr T.lev hC
  · have rk : r = k := by
      by_contra rk
      exact sixGoalCircle_five four hz hh hk li ri hz'.symm kz.symm T.nl.symm T.nr.symm hk' (Ne.symm lh) rh.symm lk.symm (Ne.symm rk) lr
    subst rk
    obtain ⟨g1, g2, g3, g4⟩ := T.kind.resolve_left (by rw [T.lev]; exact k1.ne)
    have hl := g3 h hz' sh (Ne.symm lh) hk'
    have hr : p l 0 < p h 0 := (T.outl h hz' sh).resolve_right fun h => by have := h.2; linarith
    left
    refine ⟨l, h, r, H, fiveQuiet_inner.1 li, fiveQuiet_inner.1 hh, fiveQuiet_inner.1 hk, ⟨za, zb⟩, fun j ja jb => ?_, by linarith, by linarith, by linarith, T.lev, hl, h1, Bh', Bk', T.sl, sh, sk,
      g4 fun hC => ⟨h, hz', Ne.symm lh, hk', sh, ?_⟩⟩
    · by_contra hj
      push Not at hj
      obtain ⟨j1, j2, j3, j4⟩ := hj
      exact sixGoalCircle_five four (fiveQuiet_inner.2 ⟨ja, jb⟩) hz li hh hk j1 j2 j3 j4 T.nl.symm hz'.symm kz.symm lh lk hk'
    · exact free l li h hh r hk T.nl hz' kz lh hk'.symm lk T.lev hC

end BlindShape

/-! ## Between two blind moves, if every robot that moves sees the robot outside -/

section BlindRound

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h i j k l r z : Fin n} {x x' : P}

theorem sixGoalCircle_hider (hp : Function.Injective p) (H : Pair o p e f) (h1 : p i 1 < p e 1) (h : ¬ SeesOpaque p i j) :
    ∃ l, l ≠ e ∧ l ≠ f ∧ l ≠ i ∧ l ≠ j ∧ StageInside.Between p i l j := by
  obtain ⟨l, l1, l2, l3, -⟩ := StageInside.nearest hp h
  have hj : p j 1 ≤ p e 1 := by
    by_cases je : j = e
    · rw [je]
    by_cases jf : j = f
    · rw [jf, H.lev]
    · exact (H.low j je jf).le
  have : p l 1 < p e 1 := by
    obtain ⟨t, t0, t1, -, e⟩ := l3
    rw [e]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 hj), mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]
  exact ⟨l, fun h => by rw [h] at this; exact lt_irrefl _ this, fun h => by rw [h, H.lev] at this; exact lt_irrefl _ this, l1, l2, l3⟩

theorem sixGoalCircle_betweenCol (B : StageInside.Between p i l j) (hij : o * p i 0 < o * p j 0) : o * p i 0 < o * p l 0 ∧ o * p l 0 < o * p j 0 := by
  obtain ⟨t, t0, t1, e0, -⟩ := B
  have h1 : o * p l 0 = o * p i 0 + t * (o * p j 0 - o * p i 0) := by rw [e0]; ring
  have h2 := mul_pos t0 (sub_pos.2 hij)
  have h3 := mul_pos (sub_pos.2 t1) (sub_pos.2 hij)
  constructor <;> nlinarith

theorem sixGoalCircle_betweenOf (h : turn (p i) (p l) (p j) = 0) (h1 : o * p i 0 < o * p l 0) (h2 : o * p l 0 < o * p j 0) : StageInside.Between p i l j := by
  have h3 : 0 < o * p j 0 - o * p i 0 := by linarith
  have h4 : p j 0 - p i 0 ≠ 0 := fun h => by
    have : o * p j 0 - o * p i 0 = o * (p j 0 - p i 0) := by ring
    rw [this, h, mul_zero] at h3; exact lt_irrefl _ h3
  have ho : o ≠ 0 := fun h => by rw [h] at h3; simp at h3
  have e : (p l 0 - p i 0) / (p j 0 - p i 0) = (o * p l 0 - o * p i 0) / (o * p j 0 - o * p i 0) := by
    rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ ho]
  refine ⟨(p l 0 - p i 0) / (p j 0 - p i 0), ?_, ?_, ?_, ?_⟩
  · rw [e]; exact div_pos (by linarith) h3
  · rw [e, div_lt_one h3]; linarith
  · field_simp; ring
  · unfold turn at h
    field_simp
    linarith

/-- Order in one round: two robots that each step by less than a third of the way to the other column keep their order. -/
theorem sixGoalCircle_order {y y' v v' : ℝ} (ho : o = 1 ∨ o = -1) (h : o * y < o * v) (hy : y' = y ∨ |y' - y| < |v - y| / 3) (hv : v' = v ∨ |v' - v| < |y - v| / 3) : o * y' < o * v' := by
  have key : ∀ y y' v v' : ℝ, y < v → (y' = y ∨ |y' - y| < |v - y| / 3) → (v' = v ∨ |v' - v| < |y - v| / 3) → y' < v' := fun y y' v v' h hy hv => by
    have h1 : y' < y + (v - y) / 2 := by
      rcases hy with hy | hy
      · linarith
      · rw [abs_of_pos (sub_pos.2 h)] at hy; linarith [(abs_lt.1 hy).2]
    have h2 : v - (v - y) / 2 < v' := by
      rcases hv with hv | hv
      · linarith
      · rw [abs_of_neg (sub_neg.2 h)] at hv; linarith [(abs_lt.1 hv).1]
    linarith
  rcases ho with rfl | rfl
  · have := key y y' v v' (by linarith) hy hv; linarith
  · have := key v v' y y' (by linarith) hv hy; linarith

/-- **At an irrational place of the circle** over the ends `e`, `f`. -/
def SixGoalCircleIrr (p : Config n) (e f j : Fin n) : Prop := OnCirc (p e) (p f) (p j) ∧ ¬ FiveSingleBlindRat (p e) (p f) (p j)

/-- **What holds between two blind moves of `z`**: the order of the columns; `g` does not hide the end `e` from `h`; and `h` is not level with `g` if it is not on the circle. -/
structure SixGoalCircleInv (o : ℝ) (p : Config n) (e f z g h k : Fin n) : Prop where
  pair : Pair o p e f
  gi : g ≠ e ∧ g ≠ f
  hi : h ≠ e ∧ h ≠ f
  ki : k ≠ e ∧ k ≠ f
  zi : z ≠ e ∧ z ≠ f
  all : ∀ j, j ≠ e → j ≠ f → j = z ∨ j = g ∨ j = h ∨ j = k
  out : ¬ InDisc (p e) (p f) (p z)
  c1 : o * p k 0 < o * p z 0
  c2 : o * p z 0 < o * p h 0
  c3 : o * p h 0 < o * p g 0
  g0 : turn (p e) (p g) (p h) ≠ 0
  lv : ¬ OnCirc (p e) (p f) (p h) → p h 1 ≠ p g 1

/-- **A move to `x` of a robot `j` between the ends that sees `z`**: it lands at an irrational place of the circle. -/
structure SixGoalCircleMove (p : Config n) (e f z j : Fin n) (x : P) : Prop where
  se : SeesOpaque p j e
  sf : SeesOpaque p j f
  sz : SeesOpaque p j z
  short : ∀ i, p i 0 ≠ p j 0 → |x 0 - p j 0| < |p i 0 - p j 0| / 3
  off : ∀ v w, v ≠ j → w ≠ j → v ≠ w → SeesOpaque p j v → SeesOpaque p j w → turn (p v) (p w) x ≠ 0
  lev : ∀ v, v ≠ j → SeesOpaque p j v → p v 1 ≠ x 1
  circ : OnCirc (p e) (p f) x
  irr : ¬ FiveSingleBlindRat (p e) (p f) x
  block : SixGoalCircleIrr p e f j → ∃ u, u ≠ j ∧ SeesOpaque p j u ∧ ¬ InDisc (p e) (p f) (p u) ∧ (turn (p e) (p u) (p j) = 0 ∨ turn (p f) (p u) (p j) = 0)

/-- Right after its shape is known the invariant holds. -/
theorem SixGoalCircleBlind.inv (B : SixGoalCircleBlind o p e f z g h k x) (out : ¬ InDisc (p e) (p f) (p z)) : SixGoalCircleInv o p e f z g h k := by
  refine ⟨B.pair, B.gi, B.hi, B.ki, B.zi, B.all, out, B.c1, B.c2, B.c3, fun ht => ?_, fun _ => B.hl.ne⟩
  have hB := B.he
  obtain ⟨t, t0, t1, e0, e1⟩ := B.he
  have h1 : (1 - t) * ((p g 0 - p e 0) * (p z 1 - p e 1) - (p g 1 - p e 1) * (p z 0 - p e 0)) = 0 := by
    unfold turn at ht; rw [e0, e1] at ht; linarith
  have h2 := (mul_eq_zero.1 h1).resolve_left (by linarith)
  have h3 : turn (p z) (p h) (p g) = 0 := by
    unfold turn; rw [e0, e1]; linear_combination t * h2
  exact sixGoalCircle_hides (fun e => by have := B.c2; rw [e] at this; exact lt_irrefl _ this) (fun e => by have := B.c3; rw [e] at this; exact lt_irrefl _ this)
    (sixGoalCircle_betweenOf h3 B.c2 B.c3) B.sg

namespace SixGoalCircleInv

variable (I : SixGoalCircleInv o p e f z g h k)
include I

theorem ne : g ≠ z ∧ h ≠ z ∧ k ≠ z ∧ g ≠ h ∧ k ≠ h ∧ g ≠ k := by
  have h1 := I.c1; have h2 := I.c2; have h3 := I.c3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> linarith

theorem ge (hp : Function.Injective p) : SeesOpaque p g e := by
  by_contra hn
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp I.pair (I.pair.low g I.gi.1 I.gi.2) hn
  have h1 := (sixGoalCircle_betweenCol B (I.pair.strict I.gi.1 I.gi.2).2).1
  have := I.c1; have := I.c2; have := I.c3
  rcases I.all l le lf with rfl | rfl | rfl | rfl
  exacts [by linarith, absurd rfl l1, by linarith, by linarith]

theorem kf (hp : Function.Injective p) : SeesOpaque p k f := by
  by_contra hn
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp I.pair (I.pair.low k I.ki.1 I.ki.2) hn
  have h1 := (sixGoalCircle_betweenCol (o := -o) B (by linarith [(I.pair.strict I.ki.1 I.ki.2).1])).1
  have := I.c1; have := I.c2; have := I.c3
  rcases I.all l le lf with rfl | rfl | rfl | rfl
  exacts [by linarith, by linarith, by linarith, absurd rfl l1]

theorem he (hp : Function.Injective p) : SeesOpaque p h e := by
  by_contra hn
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp I.pair (I.pair.low h I.hi.1 I.hi.2) hn
  have h1 := (sixGoalCircle_betweenCol B (I.pair.strict I.hi.1 I.hi.2).2).1
  have := I.c1; have := I.c2; have := I.c3
  rcases I.all l le lf with rfl | rfl | rfl | rfl
  · linarith
  · refine I.g0 ?_
    have := fiveQuiet_between_turn B
    unfold turn at this ⊢; linarith
  · exact absurd rfl l1
  · linarith

theorem gh (hp : Function.Injective p) : SeesOpaque p g h := by
  by_contra hn
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp I.pair (I.pair.low g I.gi.1 I.gi.2) hn
  have h1 := (sixGoalCircle_betweenCol (o := -o) B (by linarith [I.c3])).2
  have := I.c1; have := I.c2
  rcases I.all l le lf with rfl | rfl | rfl | rfl
  exacts [by linarith, absurd rfl l1, absurd rfl l2, by linarith]

theorem noReason (hj : j = g ∨ j = h ∨ j = k) (hC : ¬ OnCirc (p e) (p f) (p j)) : ¬ FiveQuietReason p j := by
  have h1 := I.c1; have h2 := I.c2; have h3 := I.c3
  have je : j ≠ e ∧ j ≠ f := by rcases hj with rfl | rfl | rfl; exacts [I.gi, I.hi, I.ki]
  have hs := I.pair.strict je.1 je.2
  have lo := I.pair.low j je.1 je.2
  have key : ∀ y, p y 1 = p j 1 → y = z ∨ y = g ∨ y = h ∨ y = k := fun y hy =>
    I.all y (fun e => by rw [e] at hy; linarith) fun e => by rw [e, I.pair.lev] at hy; linarith
  rintro (⟨y, yj, -, y0, -⟩ | ⟨y, y', -, -, l1, l2, y0, y1⟩)
  · by_cases ye : y = e
    · rw [ye] at y0; rw [y0] at hs; exact lt_irrefl _ hs.2
    by_cases yf : y = f
    · rw [yf] at y0; rw [y0] at hs; exact lt_irrefl _ hs.1
    have y0' : o * p y 0 = o * p j 0 := by rw [y0]
    rcases I.all y ye yf with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> first | exact yj rfl | linarith
  · obtain ⟨v, v', l1, l2, v0, v1⟩ : ∃ v v', p v 1 = p j 1 ∧ p v' 1 = p j 1 ∧ o * p v 0 < o * p j 0 ∧ o * p j 0 < o * p v' 0 := by
      rcases I.pair.ho with rfl | rfl
      · exact ⟨y, y', l1, l2, by linarith, by linarith⟩
      · exact ⟨y', y, l2, l1, by linarith, by linarith⟩
    rcases hj with rfl | rfl | rfl
    · rcases key v' l2 with rfl | rfl | rfl | rfl <;> linarith
    · rcases key v' l2 with rfl | rfl | rfl | rfl
      · linarith
      · exact I.lv hC l2.symm
      · linarith
      · linarith
    · rcases key v l1 with rfl | rfl | rfl | rfl <;> linarith

/-- **The move of one of the three others that sees `z`**, for every choice. -/
theorem move (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j = g ∨ j = h ∨ j = k) (sz : SeesOpaque p j z) (hm : step5 χ n m col τ s p j ≠ p j) :
    SixGoalCircleMove p e f z j (step5 χ n m col τ s p j) := by
  obtain ⟨n1, n2, n3, -⟩ := I.ne
  have je : j ≠ e ∧ j ≠ f := by rcases hj with rfl | rfl | rfl; exacts [I.gi, I.hi, I.ki]
  have jz : z ≠ j := by rcases hj with rfl | rfl | rfl; exacts [n1.symm, n2.symm, n3.symm]
  have so : SeesOpaque p j e ∨ SeesOpaque p j f := by
    rcases hj with rfl | rfl | rfl
    exacts [Or.inl (I.ge hp), Or.inl (I.he hp), Or.inr (I.kf hp)]
  obtain ⟨se, sf, M⟩ := fiveQuiet_move hχ hp I.pair hs je.1 je.2 so (fun _ => ⟨z, jz, I.zi.1, I.zi.2, sz, fun h => I.out (le_of_eq h)⟩) hm
  have hC : OnCirc (p e) (p f) (step5 χ n m col τ s p j) := by
    rcases M.kind with ⟨h1, -, h2 | h2⟩ | ⟨-, -, h2 | h2, -⟩
    · exact h2
    · exact absurd h2.1 (I.noReason hj h1)
    · exact h2
    · exact absurd (h2 z jz sz I.zi.1 I.zi.2) I.out
  refine ⟨se, sf, sz, M.short, M.off, M.lev, hC, M.rat hC, fun hI => ?_⟩
  rcases M.kind with ⟨h1, -⟩ | ⟨-, -, -, h2 | h2⟩
  · exact absurd hI.1 h1
  · exact absurd h2 hI.2
  · exact h2

/-- **The invariant in one round** in which the ends rest and everybody that moves sees `z`. -/
theorem next (hp : Function.Injective p) (hq : Function.Injective q) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) (out : ¬ InDisc (q e) (q f) (q z))
    (hz : q z = p z ∨ ∀ i, p i 0 ≠ p z 0 → |q z 0 - p z 0| < |p i 0 - p z 0| / 3) (mv : ∀ j, j = g ∨ j = h ∨ j = k → q j = p j ∨ SixGoalCircleMove p e f z j (q j)) :
    SixGoalCircleInv o q e f z g h k := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := I.ne
  have ho := I.pair.ho
  have col : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → p j 0 ≠ p i 0 ∧ p i 0 ≠ p j 0 := fun h => ⟨fun e => by rw [e] at h; exact lt_irrefl _ h, fun e => by rw [e] at h; exact lt_irrefl _ h⟩
  have sh : ∀ j, j = z ∨ j = g ∨ j = h ∨ j = k → ∀ i, p i 0 ≠ p j 0 → q j 0 = p j 0 ∨ |q j 0 - p j 0| < |p i 0 - p j 0| / 3 := fun j hj i hi => by
    rcases hj with rfl | hj
    · exact hz.imp (fun h => by rw [h]) fun h => h i hi
    · exact (mv j hj).imp (fun h => by rw [h]) fun h => h.short i hi
  have ord : ∀ i j, (i = z ∨ i = g ∨ i = h ∨ i = k) → (j = z ∨ j = g ∨ j = h ∨ j = k) → o * p i 0 < o * p j 0 → o * q i 0 < o * q j 0 := fun i j hi hj h =>
    sixGoalCircle_order ho h (sh i hi j (col h).1) (sh j hj i (col h).2)
  refine ⟨H, I.gi, I.hi, I.ki, I.zi, I.all, out, ord k z (by simp) (by simp) I.c1, ord z h (by simp) (by simp) I.c2, ord h g (by simp) (by simp) I.c3, fun ht => ?_, fun hC => ?_⟩
  · rw [ee] at ht
    rcases mv g (by simp) with g1 | G <;> rcases mv h (by simp) with h1 | K
    · rw [g1, h1] at ht; exact I.g0 ht
    · rw [g1] at ht
      exact K.off e g I.hi.1.symm n4 I.gi.1.symm K.se (StageInside.sees_symm (I.gh hp)) ht
    · rw [h1] at ht
      refine G.off e h I.gi.1.symm n4.symm I.hi.1.symm G.se (I.gh hp) ?_
      unfold turn at ht ⊢; linarith
    · exact fiveQuiet_three (circ_ends I.pair.lev.symm).1 G.circ K.circ (by rw [← ee]; exact hq.ne I.gi.1.symm) (by rw [← ee]; exact hq.ne I.hi.1.symm) (hq.ne n4) ht
  · rw [ee, ef] at hC
    rcases mv h (by simp) with h1 | K
    · rw [h1] at hC ⊢
      rcases mv g (by simp) with g1 | G
      · rw [g1]; exact I.lv hC
      · exact G.lev h n4.symm (I.gh hp)
    · exact absurd K.circ hC

end SixGoalCircleInv

end BlindRound

section BlindRun

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {o : ℝ} {a b e f g h j k z g' h' k' : Fin n} {u T t t' : ℕ} {x x' : P}

/-- **The window**, the rounds from `u` to before `T`: the ends rest, level and above all others; `z` is outside their disc; every other robot between the ends that moves sees `z`. -/
structure SixGoalCircleWindow (o : ℝ) (c : ℕ → Config n) (e f z : Fin n) (u T : ℕ) : Prop where
  pair : ∀ r, u ≤ r → r < T → Pair o (c r) e f
  se : ∀ r, u ≤ r → r < T → c r e = c u e
  sf : ∀ r, u ≤ r → r < T → c r f = c u f
  out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r e) (c r f) (c r z)
  sees : ∀ r, u ≤ r → r < T → ∀ j, j ≠ e → j ≠ f → j ≠ z → c (r + 1) j ≠ c r j → SeesOpaque (c r) j z

/-- What the three others do in a round of the window. -/
theorem SixGoalCircleWindow.moves (W : SixGoalCircleWindow o c e f z u T) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) {r : ℕ} (h1 : u ≤ r) (h2 : r < T)
    (I : SixGoalCircleInv o (c r) e f z g h k) : ∀ j, j = g ∨ j = h ∨ j = k → c (r + 1) j = c r j ∨ SixGoalCircleMove (c r) e f z j (c (r + 1) j) := fun j hj => by
  by_cases hm : c (r + 1) j = c r j
  · exact Or.inl hm
  right
  obtain ⟨n1, n2, n3, -⟩ := I.ne
  have je : j ≠ e ∧ j ≠ f := by rcases hj with rfl | rfl | rfl; exacts [I.gi, I.hi, I.ki]
  have jz : j ≠ z := by rcases hj with rfl | rfl | rfl; exacts [n1, n2, n3]
  have sz := W.sees r h1 h2 j je.1 je.2 jz hm
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at hm ⊢
  exact I.move hχ (hr.inj r) hs hj sz hm

/-- **From one blind move of `z` to the next one**: the shape has the same robots in the same parts, and either `g` and `k` have the same places, or `g` has come to an irrational place of the circle and was
at none before. -/
theorem sixGoalCircle_between (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (W : SixGoalCircleWindow o c e f z u T) (ut : u ≤ t) (tt : t < t') (tT : t' < T)
    (B : SixGoalCircleBlind o (c t) e f z g h k (c (t + 1) z)) (still : ∀ r, t + 1 ≤ r → r ≤ t' → c r z = c (t + 1) z)
    (B' : (∃ g h k, SixGoalCircleBlind o (c t') e f z g h k x') ∨ ∃ g h k, SixGoalCircleBlind (-o) (c t') f e z g h k x') :
    SixGoalCircleBlind o (c t') e f z g h k x' ∧ ((c t' g = c t g ∧ c t' k = c t k) ∨ (¬ SixGoalCircleIrr (c t) e f g ∧ SixGoalCircleIrr (c t') e f g)) := by
  have E : ∀ r, t ≤ r → r ≤ t' → c r e = c t e := fun r h1 h2 => (W.se r (by omega) (by omega)).trans (W.se t ut (by omega)).symm
  have F : ∀ r, t ≤ r → r ≤ t' → c r f = c t f := fun r h1 h2 => (W.sf r (by omega) (by omega)).trans (W.sf t ut (by omega)).symm
  have inv : ∀ r, t ≤ r → r ≤ t' → SixGoalCircleInv o (c r) e f z g h k := by
    intro r h1
    induction r, h1 using Nat.le_induction with
    | base => exact fun _ => B.inv (W.out t ut (by omega))
    | succ r h1 ih =>
      intro h2
      have I := ih (by omega)
      refine I.next (hr.inj r) (hr.inj (r + 1)) (W.pair _ (by omega) (by omega)) ((E _ (by omega) h2).trans (E r h1 (by omega)).symm) ((F _ (by omega) h2).trans (F r h1 (by omega)).symm)
        (W.out _ (by omega) (by omega)) ?_ (W.moves hχ hr (by omega) (by omega) I)
      rcases h1.eq_or_lt with h | h
      · rw [← h]; exact Or.inr B.go.short
      · exact Or.inl ((still _ (by omega) h2).trans (still r h (by omega)).symm)
  have mv := fun r (h1 : t ≤ r) (h2 : r < t') => W.moves hχ hr (by omega) (by omega) (inv r h1 h2.le)
  have I' := inv t' tt.le le_rfl
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := I'.ne
  -- the robots have the same parts
  have B'' : SixGoalCircleBlind o (c t') e f z g h k x' := by
    have i1 := I'.c1; have i2 := I'.c2; have i3 := I'.c3
    rcases B' with ⟨g', h', k', B'⟩ | ⟨g', h', k', B'⟩
    · have b1 := B'.c1; have b2 := B'.c2; have b3 := B'.c3
      have ek : k' = k := by rcases I'.all k' B'.ki.1 B'.ki.2 with e | e | e | e <;> first | exact e | (rw [e] at b1; linarith)
      have eh : h' = h := by
        rcases I'.all h' B'.hi.1 B'.hi.2 with e | e | e | e
        · rw [e] at b2; linarith
        · rw [e] at b3
          rcases I'.all g' B'.gi.1 B'.gi.2 with e' | e' | e' | e' <;> rw [e'] at b3 <;> linarith
        · exact e
        · rw [e] at b2; linarith
      have eg : g' = g := by
        rw [eh] at b3
        rcases I'.all g' B'.gi.1 B'.gi.2 with e | e | e | e
        · rw [e] at b3; linarith
        · exact e
        · rw [e] at b3; linarith
        · rw [e] at b3; linarith
      rw [ek, eh, eg] at B'; exact B'
    · have b1 := B'.c1; have b2 := B'.c2; have b3 := B'.c3
      exfalso
      have eh : h' = k := by rcases I'.all h' B'.hi.2 B'.hi.1 with e | e | e | e <;> first | exact e | (rw [e] at b2; linarith)
      rw [eh] at b3
      rcases I'.all g' B'.gi.2 B'.gi.1 with e | e | e | e <;> rw [e] at b3 <;> linarith
  refine ⟨B'', ?_⟩
  -- the two that hide the ends rest once `z` has landed
  have rest : ∀ i d, (i = h ∧ d = e ∨ i = k ∧ d = f) → ∀ v r, r + v = t' → t + 1 ≤ r → c r i = c t' i := by
    intro i d hi v
    induction v with
    | zero => intro r h1 _; rw [show r = t' from h1]
    | succ v ih =>
      intro r h1 h2
      have hn := ih (r + 1) (by omega) (by omega)
      rcases mv r (by omega) (by omega) i (by rcases hi with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]) with h3 | M
      · rw [← h3]; exact hn
      exfalso
      have zz := (still r h2 (by omega)).trans (still t' (by omega) le_rfl).symm
      have sd : SeesOpaque (c r) i d := by rcases hi with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; exacts [M.se, M.sf]
      have di : d ≠ i := by rcases hi with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']; exacts [I'.hi.1.symm, I'.ki.2.symm]
      have zi : z ≠ i := by rcases hi with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exacts [n2.symm, n3.symm]
      have dz : d ≠ z := by rcases hi with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; exacts [I'.zi.1.symm, I'.zi.2.symm]
      have dd : c r d = c t' d := by
        rcases hi with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
        · exact (E r (by omega) (by omega)).trans (E t' (by omega) le_rfl).symm
        · exact (F r (by omega) (by omega)).trans (F t' (by omega) le_rfl).symm
      have hB : StageInside.Between (c t') z i d := by rcases hi with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']; exacts [B''.he, B''.kf]
      refine M.off d z di zi dz sd M.sz ?_
      rw [hn, dd, zz]
      have := fiveQuiet_between_turn hB
      unfold turn at this ⊢; linarith
  have rh := fun r (h1 : t + 1 ≤ r) (h2 : r ≤ t') => rest h e (Or.inl ⟨rfl, rfl⟩) (t' - r) r (by omega) h1
  have rk := fun r (h1 : t + 1 ≤ r) (h2 : r ≤ t') => rest k f (Or.inr ⟨rfl, rfl⟩) (t' - r) r (by omega) h1
  -- `h` hides `e` all the time
  have line : ∀ r, t ≤ r → r ≤ t' → StageInside.Between (c r) z h e := fun r h1 h2 => by
    rcases h1.eq_or_lt with e1 | h3
    · rw [← e1]; exact B.he
    · have := B''.he
      unfold StageInside.Between at this ⊢
      rwa [rh r h3 h2, E r h1 h2, still r h3 h2, ← still t' (by omega) le_rfl, ← E t' (by omega) le_rfl]
  have irr : ∀ r, t ≤ r → r < t' → c (r + 1) g ≠ c r g → SixGoalCircleIrr (c (r + 1)) e f g := fun r h1 h2 hm => by
    have M := (mv r h1 h2 g (by simp)).resolve_left hm
    unfold SixGoalCircleIrr
    rw [E (r + 1) (by omega) (by omega), F (r + 1) (by omega) (by omega), ← E r h1 h2.le, ← F r h1 h2.le]
    exact ⟨M.circ, M.irr⟩
  have keep : ∀ r, t ≤ r → r ≤ t' → SixGoalCircleIrr (c r) e f g → ∀ v, r + v ≤ t' → SixGoalCircleIrr (c (r + v)) e f g := by
    intro r h1 h2 hI v
    induction v with
    | zero => exact fun _ => hI
    | succ v ih =>
      intro h3
      have h4 := ih (by omega)
      by_cases hm : c (r + v + 1) g = c (r + v) g
      · unfold SixGoalCircleIrr at h4 ⊢
        rw [show r + (v + 1) = r + v + 1 from rfl, hm, E (r + v + 1) (by omega) (by omega), F (r + v + 1) (by omega) (by omega), ← E (r + v) (by omega) (by omega), ← F (r + v) (by omega) (by omega)]
        exact h4
      · exact irr (r + v) (by omega) (by omega) hm
  by_cases stay : ∀ r, t ≤ r → r ≤ t' → c r g = c t g
  · left
    refine ⟨stay t' tt.le le_rfl, ?_⟩
    rw [← rk (t + 1) le_rfl (by omega)]
    refine (mv t le_rfl tt k (by simp)).resolve_right fun M => ?_
    have skg : SeesOpaque (c t) k g := by
      by_contra hn
      obtain ⟨l, le, lf, l1, l2, D⟩ := sixGoalCircle_hider (hr.inj t) B.pair (B.pair.low k B.ki.1 B.ki.2) hn
      obtain ⟨w, -, -, -, w1⟩ := D
      rw [← B.lev, sub_self, mul_zero, add_zero] at w1
      have := B.hl; have := B.zl
      rcases B.all l le lf with rfl | rfl | rfl | rfl
      exacts [by linarith, absurd rfl l2, by linarith, absurd rfl l1]
    refine M.lev g n6 skg ?_
    rw [rk (t + 1) le_rfl (by omega), ← B''.lev, stay t' tt.le le_rfl]
  · right
    have hn : ¬ SixGoalCircleIrr (c t) e f g := fun hI => by
      refine stay fun r h1 => ?_
      induction r, h1 using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ r h1 ih =>
        intro h2
        have hg := ih (by omega)
        by_contra hm
        rw [← hg] at hm
        have I := inv r h1 (by omega)
        have M := (mv r h1 (by omega) g (by simp)).resolve_left hm
        have hI' : SixGoalCircleIrr (c r) e f g := by
          unfold SixGoalCircleIrr at hI ⊢; rwa [E r h1 (by omega), F r h1 (by omega), hg]
        obtain ⟨w, wg, sw, ow, tw⟩ := M.block hI'
        obtain ⟨ce, cf⟩ := circ_ends (q := c r) I.pair.lev.symm
        have we : w ≠ e := fun h => ow (by rw [h]; exact le_of_eq ce)
        have wf : w ≠ f := fun h => ow (by rw [h]; exact le_of_eq cf)
        have i1 := I.c1; have i2 := I.c2; have i3 := I.c3
        have hsg := I.pair.strict I.gi.1 I.gi.2
        have hsw := I.pair.strict we wf
        have wg' : o * c r w 0 < o * c r g 0 := by
          rcases I.all w we wf with e1 | e1 | e1 | e1
          · rw [e1]; linarith
          · exact absurd e1 wg
          · rw [e1]; linarith
          · rw [e1]; linarith
        rcases tw with tw | tw
        swap
        · -- between `f` and `g` is in the disc
          obtain ⟨v, v0, v1, d0, d1⟩ := sixGoalCircle_betweenOf (o := o) tw hsw.1 wg'
          exact ow (seg_in (le_of_eq cf) (le_of_eq hI'.1) ((hr.inj r).ne I.gi.2.symm) v0 v1 d0 d1).1
        rcases I.all w we wf with e1 | e1 | e1 | e1
        · -- `g` would be on the line from `e` to `z`
          rw [e1] at tw
          obtain ⟨v, v0, v1, d0, d1⟩ := line r h1 (by omega)
          refine I.g0 ?_
          unfold turn at tw ⊢
          rw [d0, d1]
          linear_combination (-(1 - v)) * tw
        · exact wg e1
        · rw [e1] at tw
          refine I.g0 ?_
          unfold turn at tw ⊢; linarith
        · -- `k` is outside, so it has not moved since `t`
          rw [e1] at tw ow
          have hk : c r k = c t k := by
            rcases h1.eq_or_lt with h3 | h3
            · rw [← h3]
            have h4 := (rk r h3 (by omega)).trans (rk (t + 1) le_rfl (by omega)).symm
            rcases mv t le_rfl tt k (by simp) with h5 | M'
            · exact h4.trans h5
            · exact absurd (le_of_eq (by rw [h4, E r h1 (by omega), F r h1 (by omega)]; exact M'.circ)) ow
          have hl : c r g 1 = c r k 1 := by rw [hg, hk]; exact B.lev
          have hlow := I.pair.low g I.gi.1 I.gi.2
          have h6 : (c r g 1 - c r e 1) * (c r k 0 - c r g 0) = 0 := by unfold turn at tw; rw [← hl] at tw; linarith
          have h7 := (mul_eq_zero.1 h6).resolve_left (by linarith)
          have h8 : c r k 0 = c r g 0 := by linarith
          rw [h8] at i1; linarith
    refine ⟨hn, ?_⟩
    push Not at stay
    obtain ⟨r, h1, h2, h3⟩ := stay
    obtain ⟨r', r1, r2, r3⟩ : ∃ r', t ≤ r' ∧ r' < t' ∧ c (r' + 1) g ≠ c r' g := by
      by_contra hno
      push Not at hno
      refine h3 ?_
      clear h3
      induction r, h1 using Nat.le_induction with
      | base => rfl
      | succ r h1 ih => exact (hno r h1 (by omega)).trans (ih (by omega))
    have := keep (r' + 1) (by omega) (by omega) (irr r' r1 r2 r3) (t' - (r' + 1)) (by omega)
    rwa [show r' + 1 + (t' - (r' + 1)) = t' by omega] at this

/-- **Not twice in a row with `g` and `k` on the same places**: the first or the second time `z` comes to an irrational place of the circle over them, and there it rests. -/
theorem sixGoalCircle_twice {p0 p1 p2 : Config n} {x2 : P} (B0 : SixGoalCircleBlind o p0 e f z g h k (p1 z)) (B1 : SixGoalCircleBlind o p1 e f z g h k (p2 z))
    (B2 : SixGoalCircleBlind o p2 e f z g h k x2) (g1 : p1 g = p0 g) (k1 : p1 k = p0 k) (g2 : p2 g = p1 g) (k2 : p2 k = p1 k) : False := by
  have up : ∀ {p : Config n} {x : P}, SixGoalCircleBlind o p e f z g h k x → ¬ ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p y 1 ≤ p z 1 := fun {p x} B ⟨y, y1, y2, y3⟩ => by
    have := B.zl; have := B.hl
    by_cases ye : y = e
    · rw [ye] at y3; linarith [B.pair.low z B.zi.1 B.zi.2]
    by_cases yf : y = f
    · rw [yf, B.pair.lev] at y3; linarith [B.pair.low z B.zi.1 B.zi.2]
    rcases B.all y ye yf with rfl | rfl | rfl | rfl
    exacts [y1 rfl, by linarith, by linarith, by linarith [B.lev]]
  have end1 : ¬ OnCirc (p0 g) (p0 k) (p1 z) := fun hC => by
    have h1 := B0.go.irr hC
    rw [← g1, ← k1] at h1 hC
    exact h1 ((B1.go.rat hC).resolve_right (up B1))
  have c0 : OnCirc (p1 g) (p1 k) (p2 z) := (B1.go.down (by rw [g1, k1]; exact end1)).resolve_right (up B1)
  have h1 := B1.go.irr c0
  rw [← g2, ← k2] at h1 c0
  exact h1 ((B2.go.rat c0).resolve_right (up B2))

end BlindRun

/-! ## How often the robot outside moves -/

section BlindCount

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {o : ℝ} {a b e f g h j k z : Fin n} {u v w T r : ℕ}

theorem SixGoalCircleWindow.swap (W : SixGoalCircleWindow o c e f z u T) : SixGoalCircleWindow (-o) c f e z u T :=
  ⟨fun r h1 h2 => Pair.swap (W.pair r h1 h2), W.sf, W.se, fun r h1 h2 h => W.out r h1 h2 ((fiveQuiet_disc_swap (W.pair r h1 h2).lev).1 h), fun r h1 h2 j je jf => W.sees r h1 h2 j jf je⟩

/-- The rounds from `v` to before `T` in which `z` moves. -/
def sixGoalCircleSteps (c : ℕ → Config n) (z : Fin n) (v T : ℕ) : Finset ℕ := (Finset.Ico v T).filter fun r => c (r + 1) z ≠ c r z

theorem sixGoalCircle_first (h : w + 1 ≤ (sixGoalCircleSteps c z v T).card) :
    ∃ t, v ≤ t ∧ t < T ∧ c (t + 1) z ≠ c t z ∧ (∀ r, v ≤ r → r ≤ t → c r z = c v z) ∧ w ≤ (sixGoalCircleSteps c z (t + 1) T).card := by
  have hne : ∃ t, t ∈ sixGoalCircleSteps c z v T := Finset.card_pos.1 (by omega)
  have ht := Nat.find_spec hne
  have hmin := fun r => Nat.find_min hne (m := r)
  generalize Nat.find hne = t at ht hmin
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
  refine ⟨t, h3, h4, h2, fun r r1 => ?_, ?_⟩
  · induction r, r1 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ r r1 ih =>
      intro r2
      rw [← ih (by omega)]
      by_contra hm
      exact hmin r (by omega) (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨r1, by omega⟩, hm⟩)
  · have hsub : sixGoalCircleSteps c z v T ⊆ insert t (sixGoalCircleSteps c z (t + 1) T) := fun r hr => by
      obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr
      obtain ⟨r3, r4⟩ := Finset.mem_Ico.1 r1
      rcases lt_trichotomy r t with h | h | h
      · exact absurd hr (hmin r h)
      · rw [h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h, r4⟩, r2⟩)
    have h5 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega

/-- **At most four blind moves**, if the shape of each is known: from one to the next `g` and `k` keep their places, but for one time, and never twice in a row. -/
theorem sixGoalCircle_four (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (W : SixGoalCircleWindow o c e f z u T)
    (sh : ∀ r, u ≤ r → r < T → c (r + 1) z ≠ c r z → (∃ g h k, SixGoalCircleBlind o (c r) e f z g h k (c (r + 1) z)) ∨ ∃ g h k, SixGoalCircleBlind (-o) (c r) f e z g h k (c (r + 1) z))
    {t : ℕ} (ut : u ≤ t) (B : SixGoalCircleBlind o (c t) e f z g h k (c (t + 1) z)) : (sixGoalCircleSteps c z (t + 1) T).card ≤ 3 := by
  by_contra hcard
  have go : ∀ {t w : ℕ}, u ≤ t → SixGoalCircleBlind o (c t) e f z g h k (c (t + 1) z) → w + 1 ≤ (sixGoalCircleSteps c z (t + 1) T).card →
      ∃ t', t < t' ∧ SixGoalCircleBlind o (c t') e f z g h k (c (t' + 1) z) ∧ w ≤ (sixGoalCircleSteps c z (t' + 1) T).card ∧
        (∀ r, t + 1 ≤ r → r ≤ t' → c r z = c (t + 1) z) ∧
        ((c t' g = c t g ∧ c t' k = c t k ∧ (SixGoalCircleIrr (c t) e f g → SixGoalCircleIrr (c t') e f g)) ∨ (¬ SixGoalCircleIrr (c t) e f g ∧ SixGoalCircleIrr (c t') e f g)) :=
    fun {t w} ut B hw => by
      obtain ⟨t', h1, h2, h3, h4, h5⟩ := sixGoalCircle_first hw
      obtain ⟨B', h6⟩ := sixGoalCircle_between hχ hr W ut (by omega) h2 B h4 (sh t' (by omega) h2 h3)
      refine ⟨t', by omega, B', h5, h4, h6.imp (fun h => ⟨h.1, h.2, fun hI => ?_⟩) id⟩
      unfold SixGoalCircleIrr at hI ⊢
      rwa [h.1, W.se t' (by omega) h2, W.sf t' (by omega) h2, ← W.se t ut (by omega), ← W.sf t ut (by omega)]
  have two : ∀ {t t' t'' : ℕ}, t < t' → t' < t'' → SixGoalCircleBlind o (c t) e f z g h k (c (t + 1) z) → SixGoalCircleBlind o (c t') e f z g h k (c (t' + 1) z) →
      SixGoalCircleBlind o (c t'') e f z g h k (c (t'' + 1) z) → (∀ r, t + 1 ≤ r → r ≤ t' → c r z = c (t + 1) z) → (∀ r, t' + 1 ≤ r → r ≤ t'' → c r z = c (t' + 1) z) →
      c t' g = c t g → c t' k = c t k → c t'' g = c t' g → c t'' k = c t' k → False := fun {t t' t''} h h' B0 B1 B2 s1 s2 g1 k1 g2 k2 =>
    sixGoalCircle_twice (p0 := c t) (p1 := c t') (p2 := c t'') (by rw [s1 t' h le_rfl]; exact B0) (by rw [s2 t'' h' le_rfl]; exact B1) B2 g1 k1 g2 k2
  obtain ⟨t1, h1, B1, w1, s1, g1⟩ := go (w := 3) ut B (by omega)
  obtain ⟨t2, h2, B2, w2, s2, g2⟩ := go (w := 2) (by omega) B1 w1
  obtain ⟨t3, h3, B3, w3, s3, g3⟩ := go (w := 1) (by omega) B2 w2
  obtain ⟨t4, h4, B4, -, s4, g4⟩ := go (w := 0) (by omega) B3 w3
  rcases g1 with ⟨a1, b1, i1⟩ | ⟨-, m1⟩
  · rcases g2 with ⟨a2, b2, -⟩ | ⟨-, m2⟩
    · exact two h1 h2 B B1 B2 s1 s2 a1 b1 a2 b2
    rcases g3 with ⟨a3, b3, i3⟩ | ⟨n3, -⟩
    · rcases g4 with ⟨a4, b4, -⟩ | ⟨n4, -⟩
      · exact two h3 h4 B2 B3 B4 s3 s4 a3 b3 a4 b4
      · exact n4 (i3 m2)
    · exact n3 m2
  · rcases g2 with ⟨a2, b2, i2⟩ | ⟨n2, -⟩
    · rcases g3 with ⟨a3, b3, -⟩ | ⟨n3, -⟩
      · exact two h2 h3 B1 B2 B3 s2 s3 a2 b2 a3 b3
      · exact n3 (i2 m1)
    · exact n2 m1

/-- **A robot outside the disc moves in at most four rounds of a window** in which the ends rest and every other robot between the ends that moves sees it, for every choice: at most four robots between
the ends.  `free`: when it moves it is not on one circle with the three others, over two level ones of them. -/
theorem sixGoalCircle_fewBlind (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (W : SixGoalCircleWindow (-1) c a b z u T)
    (free : ∀ r, u ≤ r → r < T → c (r + 1) z ≠ c r z → SixGoalCircleFree (c r) a b z) : (sixGoalCircleSteps c z u T).card ≤ 4 := by
  have sh : ∀ r, u ≤ r → r < T → c (r + 1) z ≠ c r z →
      (∃ g h k, SixGoalCircleBlind (-1) (c r) a b z g h k (c (r + 1) z)) ∨ ∃ g h k, SixGoalCircleBlind 1 (c r) b a z g h k (c (r + 1) z) := fun r h1 h2 h3 => by
    have h4 := free r h1 h2 h3
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at h3 ⊢
    exact sixGoalCircle_blind hχ (hr.inj r) (W.pair r h1 h2) four hs hz (W.out r h1 h2) h4 h3
  by_contra hcard
  obtain ⟨t, h1, h2, h3, -, h5⟩ := sixGoalCircle_first (w := 4) (c := c) (z := z) (v := u) (T := T) (by omega)
  rcases sh t h1 h2 h3 with ⟨g, h, k, B⟩ | ⟨g, h, k, B⟩
  · have := sixGoalCircle_four hχ hr W (fun r a1 a2 a3 => by rw [neg_neg]; exact sh r a1 a2 a3) h1 B
    omega
  · have W' := W.swap
    rw [neg_neg] at W'
    have := sixGoalCircle_four hχ hr W' (fun r a1 a2 a3 => (sh r a1 a2 a3).symm) h1 B
    omega

/-- If the three others are on the circle over the ends then `z`, outside, is not on one circle with them over two level ones. -/
theorem sixGoalCircle_freeOf (hp : Function.Injective p) (low : ∀ j ∈ fiveQuietInner a b, p j 1 < p a 1)
    (on : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (p a) (p b) (p j)) : SixGoalCircleFree p a b z := by
  intro g hg h hh k hk gz hz kz gh kh gk l1 _ hC
  have cg := on g hg gz
  have ch := on h hh hz
  have ck := on k hk kz
  have lg := low g hg
  unfold OnCirc at cg ch ck hC
  have e0 : midX (p g) (p k) = midX (p a) (p b) := by
    have h1 : (p g 0 - p k 0) * (p g 0 + p k 0 - 2 * midX (p a) (p b)) = 0 := by rw [← l1] at ck; linear_combination cg - ck
    have h2 := (mul_eq_zero.1 h1).resolve_left fun h => gk (hp (P_ext (by linarith) l1))
    unfold midX at h2 ⊢; linarith
  have e1 : radius (p g) (p k) ^ 2 = (p g 0 - midX (p a) (p b)) ^ 2 := by
    rw [← e0]; unfold radius midX; rw [div_pow, sq_abs]; ring
  rw [e0, e1] at hC
  have h3 : (p g 1 - p a 1) * (2 * (p h 1 - p g 1)) = 0 := by linear_combination ch - cg - hC
  have h4 := (mul_eq_zero.1 h3).resolve_left (by linarith)
  have h5 : p h 1 = p g 1 := by linarith
  have h6 : (p h 0 - p g 0) * (p h 0 + p g 0 - 2 * midX (p a) (p b)) = 0 := by rw [h5] at hC; linear_combination hC
  rcases mul_eq_zero.1 h6 with h7 | h7
  · exact gh (hp (P_ext (by linarith) h5.symm))
  · unfold midX at e0 h7
    exact kh (hp (P_ext (by linarith) (by rw [h5, l1])))

/-- **One round more**: the invariant, and the three others on the circle. -/
theorem sixGoalCircle_onNext (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (W : SixGoalCircleWindow o c e f z r (r + 1)) (H : Pair o (c (r + 1)) e f) (ee : c (r + 1) e = c r e)
    (ef : c (r + 1) f = c r f) (out : ¬ InDisc (c (r + 1) e) (c (r + 1) f) (c (r + 1) z)) (I : SixGoalCircleInv o (c r) e f z g h k)
    (hz : c (r + 1) z = c r z ∨ ∀ i, c r i 0 ≠ c r z 0 → |c (r + 1) z 0 - c r z 0| < |c r i 0 - c r z 0| / 3) (on : ∀ j, j ≠ e → j ≠ f → j ≠ z → OnCirc (c r e) (c r f) (c r j)) :
    SixGoalCircleInv o (c (r + 1)) e f z g h k ∧ ∀ j, j ≠ e → j ≠ f → j ≠ z → OnCirc (c (r + 1) e) (c (r + 1) f) (c (r + 1) j) := by
  have mv := W.moves hχ hr le_rfl (Nat.lt_succ_self r) I
  refine ⟨I.next (hr.inj r) (hr.inj (r + 1)) H ee ef out hz mv, fun j je jf jz => ?_⟩
  rw [ee, ef]
  rcases mv j ((I.all j je jf).resolve_left jz) with h | M
  · rw [h]; exact on j je jf jz
  · exact M.circ

/-- **From a round in which `z` moves and the three others are on the circle they stay on it** as long as the window lasts. -/
theorem sixGoalCircle_onStay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (W : SixGoalCircleWindow o c e f z u T)
    (sh : ∀ r, u ≤ r → r < T → c (r + 1) z ≠ c r z → (∀ j, j ≠ e → j ≠ f → j ≠ z → OnCirc (c r e) (c r f) (c r j)) →
      ∀ i, c r i 0 ≠ c r z 0 → |c (r + 1) z 0 - c r z 0| < |c r i 0 - c r z 0| / 3)
    (I : SixGoalCircleInv o (c u) e f z g h k) (on : ∀ j, j ≠ e → j ≠ f → j ≠ z → OnCirc (c u e) (c u f) (c u j)) :
    ∀ r, u ≤ r → r < T → SixGoalCircleInv o (c r) e f z g h k ∧ ∀ j, j ≠ e → j ≠ f → j ≠ z → OnCirc (c r e) (c r f) (c r j) := by
  intro r h1
  induction r, h1 using Nat.le_induction with
  | base => exact fun _ => ⟨I, on⟩
  | succ r h1 ih =>
    intro h2
    obtain ⟨I', on'⟩ := ih (by omega)
    refine sixGoalCircle_onNext hχ hr ⟨fun r' a1 a2 => W.pair r' (by omega) (by omega), fun r' a1 a2 => by rw [show r' = r by omega], fun r' a1 a2 => by rw [show r' = r by omega],
      fun r' a1 a2 => W.out r' (by omega) (by omega), fun r' a1 a2 => W.sees r' (by omega) (by omega)⟩ (W.pair _ (by omega) h2) ((W.se _ (by omega) h2).trans (W.se r h1 (by omega)).symm)
      ((W.sf _ (by omega) h2).trans (W.sf r h1 (by omega)).symm) (W.out _ (by omega) h2) I' ?_ on'
    by_cases hm : c (r + 1) z = c r z
    · exact Or.inl hm
    · exact Or.inr (sh r h1 (by omega) hm on')

/-- **The shape of the move of `z` if the three others are on the circle.** -/
theorem sixGoalCircle_onShape (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c r) a b)
    (out : ¬ InDisc (c r a) (c r b) (c r z)) (on : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c r a) (c r b) (c r j)) (hm : c (r + 1) z ≠ c r z) :
    (∃ g h k, SixGoalCircleBlind (-1) (c r) a b z g h k (c (r + 1) z)) ∨ ∃ g h k, SixGoalCircleBlind 1 (c r) b a z g h k (c (r + 1) z) := by
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at hm ⊢
  exact sixGoalCircle_blind hχ (hr.inj r) H four hs hz out (sixGoalCircle_freeOf (hr.inj r) (fun j hj => fiveQuiet_low H hj) on) hm

/-- **From a round in which `z` moves and the three others are on the circle these stay on it** in the window. -/
theorem sixGoalCircle_onHere (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (W : SixGoalCircleWindow (-1) c a b z u T) (uT : u < T)
    (hm : c (u + 1) z ≠ c u z) (on : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c u a) (c u b) (c u j)) :
    ∀ r, u ≤ r → r < T → ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c r a) (c r b) (c r j) := by
  have sh := fun r (h1 : u ≤ r) (h2 : r < T) on hm => sixGoalCircle_onShape hχ hr four hz (W.pair r h1 h2) (W.out r h1 h2) on hm
  intro r h1 h2 j hj jz
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  have short : ∀ r, u ≤ r → r < T → c (r + 1) z ≠ c r z → (∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c r a) (c r b) (c r j)) →
      ∀ i, c r i 0 ≠ c r z 0 → |c (r + 1) z 0 - c r z 0| < |c r i 0 - c r z 0| / 3 := fun r h1 h2 hm on => by
    rcases sh r h1 h2 on hm with ⟨g, h, k, B⟩ | ⟨g, h, k, B⟩
    · exact B.go.short
    · exact B.go.short
  have sw := fun r (h1 : u ≤ r) (h2 : r < T) y => fiveEndlessRun_circ_swap (Y := y) (W.pair r h1 h2).lev
  rcases sh u le_rfl uT on hm with ⟨g, h, k, B⟩ | ⟨g, h, k, B⟩
  · exact (sixGoalCircle_onStay hχ hr W (fun r h1 h2 hm on => short r h1 h2 hm fun j hj jz => on j (fiveQuiet_inner.1 hj).1 (fiveQuiet_inner.1 hj).2 jz) (B.inv (W.out u le_rfl uT))
      fun j ja jb jz => on j (fiveQuiet_inner.2 ⟨ja, jb⟩) jz) r h1 h2 |>.2 j ja jb jz
  · have W' := W.swap
    rw [neg_neg] at W'
    refine (sw r h1 h2 _).1 ((sixGoalCircle_onStay hχ hr W' (fun r h1 h2 hm on => short r h1 h2 hm fun j hj jz => (sw r h1 h2 _).1 (on j (fiveQuiet_inner.1 hj).2 (fiveQuiet_inner.1 hj).1 jz))
      (B.inv (W'.out u le_rfl uT)) fun j jb ja jz => (sw u le_rfl uT _).2 (on j (fiveQuiet_inner.2 ⟨ja, jb⟩) jz)) r h1 h2 |>.2 j jb ja jz)

/-- **At most four moves, from a round in which `z` moves and the three others are on the circle**, for every choice, in a window in which the ends rest and every other robot between the ends that moves
sees `z`. -/
theorem sixGoalCircle_fewOn (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (W : SixGoalCircleWindow (-1) c a b z u T) (uT : u < T)
    (hm : c (u + 1) z ≠ c u z) (on : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c u a) (c u b) (c u j)) : (sixGoalCircleSteps c z u T).card ≤ 4 := by
  exact sixGoalCircle_fewBlind hχ hr four hz W fun r h1 h2 _ =>
    sixGoalCircle_freeOf (hr.inj r) (fun j hj => fiveQuiet_low (W.pair r h1 h2) hj) (sixGoalCircle_onHere hχ hr four hz W uT hm on r h1 h2)

/-- The three others are still on the circle in the round after the window, if `z` moves in every round of it. -/
theorem sixGoalCircle_onLast (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (W : SixGoalCircleWindow (-1) c a b z u T) (uT : u ≤ T)
    (rT : r = T) (H : Pair (-1) (c r) a b) (ea : c r a = c u a) (eb : c r b = c u b) (out : ¬ InDisc (c r a) (c r b) (c r z)) (hm : ∀ r, u ≤ r → r < T → c (r + 1) z ≠ c r z)
    (on : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c u a) (c u b) (c u j)) : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c r a) (c r b) (c r j) := by
  subst rT
  rcases uT.eq_or_lt with h | h
  · rw [← h]; exact on
  obtain ⟨v, rfl⟩ : ∃ v, r = v + 1 := ⟨r - 1, by omega⟩
  have on' := sixGoalCircle_onHere hχ hr four hz W h (hm u le_rfl h) on
  have hv := on' v (by omega) (by omega)
  have ea' := ea.trans (W.se v (by omega) (by omega)).symm
  have eb' := eb.trans (W.sf v (by omega) (by omega)).symm
  have W1 : SixGoalCircleWindow (-1) c a b z v (v + 1) := ⟨fun r' a1 a2 => W.pair r' (by omega) (by omega), fun r' a1 a2 => by rw [show r' = v by omega], fun r' a1 a2 => by rw [show r' = v by omega],
      fun r' a1 a2 => W.out r' (by omega) (by omega), fun r' a1 a2 => W.sees r' (by omega) (by omega)⟩
  have Hv := W.pair v (by omega) (by omega)
  intro j hj jz
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  rcases sixGoalCircle_onShape hχ hr four hz Hv (W.out v (by omega) (by omega)) hv (hm v (by omega) (by omega)) with ⟨g, h, k, B⟩ | ⟨g, h, k, B⟩
  · exact (sixGoalCircle_onNext hχ hr W1 H ea' eb' out (B.inv (W.out v (by omega) (by omega))) (Or.inr B.go.short) fun j ja jb jz => hv j (fiveQuiet_inner.2 ⟨ja, jb⟩) jz).2 j ja jb jz
  · have W' := W1.swap
    have H' := Pair.swap H
    rw [neg_neg] at W' H'
    refine (fiveEndlessRun_circ_swap H.lev).1 ((sixGoalCircle_onNext hχ hr W' H' eb' ea' (fun h => out ((fiveQuiet_disc_swap H.lev).1 h)) (B.inv (W'.out v (by omega) (by omega)))
      (Or.inr B.go.short) fun j jb ja jz => (fiveEndlessRun_circ_swap Hv.lev).2 (hv j (fiveQuiet_inner.2 ⟨ja, jb⟩) jz)).2 j jb ja jz)

/-- **As long as the ends rest a `Pair` stays one**, for every number of robots and every choice. -/
theorem sixGoalCircle_pairRest (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (ea : c (r + 1) a = c r a) (eb : c (r + 1) b = c r b) : Pair (-1) (c (r + 1)) a b := by
  refine fiveSettledRun_pair (by rw [ea, eb]; exact fiveQuiet_lt H) (by rw [ea, eb]; exact H.lev) fun j hj => ?_
  rw [ea, eb]
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
  have jl := fiveQuiet_low H hj
  have wide : ∀ i, c r a 0 ≤ c r i 0 ∧ c r i 0 ≤ c r b 0 := fun i => by
    by_cases ia : i = a
    · rw [ia]; exact ⟨le_rfl, (fiveQuiet_lt H).le⟩
    by_cases ib : i = b
    · rw [ib]; exact ⟨(fiveQuiet_lt H).le, le_rfl⟩
    · have := fiveQuiet_strict H (fiveQuiet_inner.2 ⟨ia, ib⟩); exact ⟨this.1.le, this.2.le⟩
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es]
  rcases fiveDepartureBound_land (m := m) (col := col) (τ := σ r) (o := 1) hχ (hr.inj r) hs (Or.inl rfl) ⟨a, j0⟩ ⟨b, j1⟩ ⟨a, jl⟩ with h | ⟨a', b', L⟩
  · rw [h]; exact ⟨j0, j1, jl⟩
  · have := L.xl; have := L.xr
    exact ⟨by linarith [(wide b').1], by linarith [(wide a').2], L.low.trans_le (fiveQuiet_top H a')⟩

/-- Six robots: four between the ends. -/
theorem sixGoalCircle_card (hn : n ≤ 6) (hab : a ≠ b) : (fiveQuietInner a b).card ≤ 4 := by
  have h : fiveQuietInner a b ⊆ (Finset.univ.erase a).erase b := fun j hj => by
    obtain ⟨h1, h2⟩ := fiveQuiet_inner.1 hj
    simp [h1, h2]
  have h1 := Finset.card_le_card h
  rw [Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **Never five rounds in a row**, for every choice: at most four robots between the ends of a `Pair`, the ends rest for five rounds, `z` is outside their disc and the three others are on the circle at
the start.  Then `z` does not move in all five rounds.  Nothing is asked of the moves of the others. -/
theorem sixGoalCircle_fiveRounds (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r < u + 5 → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → r < u + 5 → ¬ InDisc (c r a) (c r b) (c r z))
    (on : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c u a) (c u b) (c u j)) : ∃ r, u ≤ r ∧ r < u + 5 ∧ c (r + 1) z = c r z := by
  by_contra hno
  push Not at hno
  have pr : ∀ r, u ≤ r → r < u + 5 → Pair (-1) (c r) a b := by
    intro r h1
    induction r, h1 using Nat.le_induction with
    | base => exact fun _ => H
    | succ r h1 ih =>
      intro h2
      obtain ⟨a1, b1⟩ := rest (r + 1) (by omega) h2
      obtain ⟨a2, b2⟩ := rest r h1 (by omega)
      exact sixGoalCircle_pairRest hχ hr (ih (by omega)) (a1.trans a2.symm) (b1.trans b2.symm)
  -- the window up to `v`, by induction
  have win : ∀ v, v ≤ 5 → SixGoalCircleWindow (-1) c a b z u (u + v) := by
    intro v
    induction v with
    | zero => exact fun _ => ⟨fun r h1 h2 => by omega, fun r h1 h2 => by omega, fun r h1 h2 => by omega, fun r h1 h2 => by omega, fun r h1 h2 => by omega⟩
    | succ v ih =>
      intro hv
      have W := ih (by omega)
      refine ⟨fun r h1 h2 => pr r h1 (by omega), fun r h1 h2 => (rest r h1 (by omega)).1, fun r h1 h2 => (rest r h1 (by omega)).2, fun r h1 h2 => out r h1 (by omega), fun r h1 h2 j ja jb jz hm => ?_⟩
      by_cases h3 : r < u + v
      · exact W.sees r h1 h3 j ja jb jz hm
      have on' : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c r a) (c r b) (c r j) := sixGoalCircle_onLast hχ hr four hz W (by omega) (by omega) (pr r h1 (by omega))
        ((rest r h1 (by omega)).1) ((rest r h1 (by omega)).2) (out r h1 (by omega)) (fun r h1 h2 => hno r h1 (by omega)) on
      have see : ∀ {o : ℝ} {e f g h k : Fin n} {x : P}, SixGoalCircleBlind o (c r) e f z g h k x → j ≠ e → j ≠ f → SeesOpaque (c r) j z := fun {o e f g h k x} B je jf => by
        rcases (B.all j je jf).resolve_left jz with rfl | rfl | rfl
        exacts [StageInside.sees_symm B.sg, StageInside.sees_symm B.sh, StageInside.sees_symm B.sk]
      rcases sixGoalCircle_onShape hχ hr four hz (pr r h1 (by omega)) (out r h1 (by omega)) on' (hno r h1 (by omega)) with ⟨g, h, k, B⟩ | ⟨g, h, k, B⟩
      · exact see B ja jb
      · exact see B jb ja
  have h1 := sixGoalCircle_fewOn hχ hr four hz (win 5 le_rfl) (by omega) (hno u le_rfl (by omega)) on
  have h2 : sixGoalCircleSteps c z u (u + 5) = Finset.Ico u (u + 5) := Finset.filter_true_of_mem fun r hr' => by
    obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 hr'; exact hno r a1 a2
  rw [h2, Nat.card_Ico] at h1
  omega

/-! ## Without a hypothesis on what the others see -/

/-- The rounds from `v` to before `T` in which some robot between the ends, not `z`, moves **and does not see `z`**. -/
def sixGoalCircleUnseen (c : ℕ → Config n) (a b z : Fin n) (v T : ℕ) : Finset ℕ :=
  (Finset.Ico v T).filter fun r => ∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ z ∧ c (r + 1) j ≠ c r j ∧ ¬ SeesOpaque (c r) j z

/-- The count behind `sixGoalCircle_unseenBill`, with the places `A`, `B` of the ends fixed. -/
theorem sixGoalCircle_unseenCount (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) {A B : P} (N : ℕ) :
    ∀ u, (sixGoalCircleUnseen c a b z u T).card ≤ N → (∀ r, u ≤ r → r < T → Pair (-1) (c r) a b) → (∀ r, u ≤ r → r < T → c r a = A ∧ c r b = B) →
      (∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z)) → (∀ r, u ≤ r → r < T → c (r + 1) z ≠ c r z → SixGoalCircleFree (c r) a b z) →
      (sixGoalCircleSteps c z u T).card ≤ 5 * N + 4 := by
  -- a part of the window in which every robot that moves sees `z`
  have few : ∀ u v, v ≤ T → (∀ r, u ≤ r → r < v → r ∉ sixGoalCircleUnseen c a b z u T) → (∀ r, u ≤ r → r < T → Pair (-1) (c r) a b) →
      (∀ r, u ≤ r → r < T → c r a = A ∧ c r b = B) → (∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z)) →
      (∀ r, u ≤ r → r < T → c (r + 1) z ≠ c r z → SixGoalCircleFree (c r) a b z) → (sixGoalCircleSteps c z u v).card ≤ 4 := by
    intro u v vT hno pr fix out free
    refine sixGoalCircle_fewBlind hχ hr four hz ⟨fun r h1 h2 => pr r h1 (by omega), fun r h1 h2 => (fix r h1 (by omega)).1.trans (fix u le_rfl (by omega)).1.symm,
      fun r h1 h2 => (fix r h1 (by omega)).2.trans (fix u le_rfl (by omega)).2.symm, fun r h1 h2 => out r h1 (by omega), fun r h1 h2 j ja jb jz hm => ?_⟩
      fun r h1 h2 => free r h1 (by omega)
    by_contra hs
    exact hno r h1 h2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, j, ja, jb, jz, hm, hs⟩)
  induction N with
  | zero =>
    intro u hN pr fix out free
    have h0 : sixGoalCircleUnseen c a b z u T = ∅ := Finset.card_eq_zero.1 (by omega)
    have := few u T le_rfl (fun r _ _ => by rw [h0]; exact Finset.notMem_empty r) pr fix out free
    omega
  | succ N ih =>
    intro u hN pr fix out free
    by_cases hne : ∃ t, t ∈ sixGoalCircleUnseen c a b z u T
    swap
    · have := few u T le_rfl (fun r _ _ h => hne ⟨r, h⟩) pr fix out free
      omega
    have ht := Nat.find_spec hne
    have hmin := fun r => Nat.find_min hne (m := r)
    generalize Nat.find hne = t at ht hmin
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 (Finset.mem_filter.1 ht).1
    have k1 := few u t h2.le (fun r _ h => hmin r h) pr fix out free
    have hsub : sixGoalCircleUnseen c a b z (t + 1) T ⊆ (sixGoalCircleUnseen c a b z u T).erase t := fun r hr' => by
      obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr'
      obtain ⟨r3, r4⟩ := Finset.mem_Ico.1 r1
      exact Finset.mem_erase.2 ⟨by omega, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, r4⟩, r2⟩⟩
    have k2 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ht] at k2
    have k3 := ih (t + 1) (by omega) (fun r a1 a2 => pr r (by omega) a2) (fun r a1 a2 => fix r (by omega) a2) (fun r a1 a2 => out r (by omega) a2) fun r a1 a2 => free r (by omega) a2
    have hcov : sixGoalCircleSteps c z u T ⊆ sixGoalCircleSteps c z u t ∪ insert t (sixGoalCircleSteps c z (t + 1) T) := fun r hr' => by
      obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr'
      obtain ⟨r3, r4⟩ := Finset.mem_Ico.1 r1
      rcases lt_trichotomy r t with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨r3, h⟩, r2⟩)
      · rw [h]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h, r4⟩, r2⟩))
    have k4 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have k5 := Finset.card_insert_le t (sixGoalCircleSteps c z (t + 1) T)
    omega

/-- **The moves of a robot outside the disc are paid by moves of robots that do not see it**, for every choice: at most four robots between the ends of a `Pair`, the ends rest and `z` is outside their
disc.  Then `z` moves in at most `5 N + 4` rounds, `N` the number of rounds in which another robot between the ends moves without seeing `z`.  Nothing is asked of what the others see; `N` is not
bounded here.  `free` as in `sixGoalCircle_fewBlind`. -/
theorem sixGoalCircle_unseenBill (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z))
    (free : ∀ r, u ≤ r → r < T → c (r + 1) z ≠ c r z → SixGoalCircleFree (c r) a b z) :
    (sixGoalCircleSteps c z u T).card ≤ 5 * (sixGoalCircleUnseen c a b z u T).card + 4 := by
  refine sixGoalCircle_unseenCount hχ hr four hz _ u le_rfl (fun r h1 => ?_) rest out free
  induction r, h1 using Nat.le_induction with
  | base => exact fun _ => H
  | succ r h1 ih =>
    intro h2
    obtain ⟨a1, b1⟩ := rest (r + 1) (by omega) h2
    obtain ⟨a2, b2⟩ := rest r h1 (by omega)
    exact sixGoalCircle_pairRest hχ hr (ih (by omega)) (a1.trans a2.symm) (b1.trans b2.symm)

/-- **Nobody that sees `z` and the end `e` comes between them**, for every number of robots and every choice: `e` and `z` rest in this round, `z` is outside the disc. -/
theorem sixGoalCircle_notBetween (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (je : j ≠ e) (jf : j ≠ f) (jz : j ≠ z) (ze : z ≠ e) (zf : z ≠ f)
    (out : ¬ InDisc (c r e) (c r f) (c r z)) (ee : c (r + 1) e = c r e) (zz : c (r + 1) z = c r z) (hm : c (r + 1) j ≠ c r j) (hB : StageInside.Between (c (r + 1)) z j e) :
    ¬ (SeesOpaque (c r) j z ∧ SeesOpaque (c r) j e) := by
  rintro ⟨sz, se⟩
  have ht := fiveQuiet_between_turn hB
  rw [ee, zz] at ht
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at hm ht
  obtain ⟨-, -, M⟩ := fiveQuiet_move hχ (hr.inj r) H hs je jf (Or.inl se) (fun _ => ⟨z, jz.symm, ze, zf, sz, fun h => out (le_of_eq h)⟩) hm
  refine M.off e z je.symm jz.symm ze.symm se sz ?_
  unfold turn at ht ⊢; linarith

/-- **How a robot `j` comes to hide the end `e` from `z`**, for every number of robots and every choice, while `e` and `z` rest: it has been there since the round `v`, or its last move ended there and was
made without seeing `z` or without seeing `e`. -/
theorem sixGoalCircle_hiderCame (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (je : j ≠ e) (jf : j ≠ f) (jz : j ≠ z) (ze : z ≠ e) (zf : z ≠ f) (vT : v ≤ T)
    (pr : ∀ r, v ≤ r → r < T → Pair o (c r) e f) (out : ∀ r, v ≤ r → r < T → ¬ InDisc (c r e) (c r f) (c r z)) (ee : ∀ r, v ≤ r → r < T → c (r + 1) e = c r e)
    (zz : ∀ r, v ≤ r → r < T → c (r + 1) z = c r z) (hB : StageInside.Between (c T) z j e) :
    (∀ r, v ≤ r → r ≤ T → c r j = c T j) ∨
      ∃ r, v ≤ r ∧ r < T ∧ c (r + 1) j ≠ c r j ∧ c (r + 1) j = c T j ∧ ¬ (SeesOpaque (c r) j z ∧ SeesOpaque (c r) j e) := by
  induction T, vT using Nat.le_induction with
  | base => exact Or.inl fun r h1 h2 => by rw [le_antisymm h2 h1]
  | succ T h1 ih =>
    by_cases hm : c (T + 1) j = c T j
    · have hB' : StageInside.Between (c T) z j e := by
        unfold StageInside.Between at hB ⊢
        rwa [hm, ee T h1 (by omega), zz T h1 (by omega)] at hB
      rcases ih (fun r a1 a2 => pr r a1 (by omega)) (fun r a1 a2 => out r a1 (by omega)) (fun r a1 a2 => ee r a1 (by omega)) (fun r a1 a2 => zz r a1 (by omega)) hB' with h | ⟨r, r1, r2, r3, r4, r5⟩
      · refine Or.inl fun r a1 a2 => ?_
        rcases a2.eq_or_lt with h' | h'
        · rw [h']
        · rw [hm]; exact h r a1 (by omega)
      · exact Or.inr ⟨r, r1, by omega, r3, r4.trans hm.symm, r5⟩
    · exact Or.inr ⟨T, h1, by omega, hm, rfl, sixGoalCircle_notBetween hχ hr (pr T h1 (by omega)) je jf jz ze zf (out T h1 (by omega)) (ee T h1 (by omega)) (zz T h1 (by omega)) hm hB⟩

end BlindCount

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
