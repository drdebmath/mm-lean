module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalFour

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): a departure with a robot hidden outside the disc

Hub task #7484 (continues #7478, `Opaque/SixGoalFour.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**`SixGoalFewRoundsLevels χ 6 5` is proved for every start (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`), so level ends follow within 180 epochs from every start of six robots (`sixGoalTwoTops_level`); `Goal3` for six robots stays OPEN.**  Proved here is **one of the two cases** of item (1) of the task.  `z` is a highest robot with a single robot `f` on one side and up to
four robots on the other, `e` is the end of that other side.  At the first departure let some robots of the side be outside the closed disc over `z` and `e`, hidden from `e`.
*Case 1:* every one of them has a robot of the closed disc closer to `z`.  Then there is **no further departure before level ends** (PROVED; #7478 had this only with nobody outside).
*Case 2* (`SixGoalHiddenFar`): a robot outside the disc is at least as close to `z` as all robots of the closed disc.  This case is **OPEN**.
So the run theorem `sixGoalHidden_one` has hypotheses on the **start only**, but its conclusion is an alternative: at most one departure, **or** the first departure is of case 2.  It is **not** the bound "at most one departure" for every such start.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of the side `o` (`1` or `-1`).
`Level p`: the ends are level.  `FiveLosses.DepartsAt o p q`: the end of the side `o` goes inwards in this round (a departure).  "On a side" means: strictly further out than `z`.
`SixGoalTurnsRound χ col τ s p q` (#7467) is "Round" in the table: `Chooser χ`, one round of `step5` from `p` to `q`, both with distinct positions, `Broad p`, `p` not `Level`.  `SixGoalFourBase o p z f e` (#7478) is "Base": `z` is a highest robot, `f` is the only
robot on the side `-o` and lower than `z`, all others are on the side `o`, `e` is its end, and only `e` may be on the level of `z`.  `SixGoalFourDead` (#7478) is "Dead".  `FiveGoalGo m o p e z h y`: what `e` sees when it goes inwards to `y`, with `h` on the heir place.
`SixGoalHiddenPlaces o p z f e g k l` is "Places": `e` and `z` are level, `g` and `k` are on the circle over them, `l` is outside the disc and on the line of `e` and `k`, the order from `z` is `g`, `l`, `k`, `e`, and `z, f, g, k, l, e` are all robots.
`SixGoalHiddenStill` is "Still": Base, `e` is on the level of `z`, everybody of the side sees `f` and is higher than `f`, and the closest robot has the margin of #7478 for four times the width.  `SixGoalHiddenDone` is "Done": Still or Dead.

| source | Lean name | status |
|---|---|---|
| p. 23, `Goal3` for six robots in `K` epochs | `FiveCircleFlag.FiveCircleFlagGoal χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| **the ends go inwards at at most five top levels before level ends**, every start | `sixGoalTwoTops_levels` (`SixGoalFewRoundsLevels χ 6 5`, in `SixGoalTwoTops`) | PROVED for `n = 6`, hypothesis: `Chooser χ` (in the definition: `Run`, no level ends) |
| the turn of a robot below two level ends of its view: outside the disc it rests; inside it rests or goes down; on the circle, with a robot outside the disc in sight, it rests or slides up along the circle | `sixGoalHidden_turn` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct positions, the robot is active and no end, its view has the level ends `a`, `b` |
| the single robot `f` rests or comes to the level of `z` | `sixGoalHidden_single` | PROVED for every `n`, hypotheses: Round, Base |
| a robot of the side, not `e`, that sees `f` below its level rests | `sixGoalHidden_rest` | PROVED for every `n`, hypotheses: Round, Base |
| with `e` on the level of `z`: a robot of the side that sees `f` and `e` rests | `sixGoalHidden_between` | PROVED for every `n`, hypotheses: Round, Base |
| an end that sees `f` does not go inwards | `sixGoalHidden_stays` | PROVED for every `n`, hypotheses: Round, Base |
| Still lasts until Dead holds | `SixGoalHiddenStill.next` | PROVED for every `n`, hypotheses: Round, Still, not `Level` after the round |
| a departure of case 1 with a robot outside the disc has Places | `sixGoalHidden_places` | PROVED for `n ≤ 6`, hypotheses: Base, distinct positions, `e` on the level of `z`, `FiveGoalGo`, `g` in the closed disc and closer to `z` than `l`, `l` outside |
| in this round `g` rests; `k` rests or slides outwards on the circle; `l` stays between the columns of `g` and `k` and lower than `k` | `SixGoalHiddenPlaces.closest`, `.second`, `.outside` | PROVED, hypotheses: Round, Base, Places, `FiveGoalGo` (`.second`: also `h` is not further out than `k`) |
| **after the departure: Done** | `SixGoalHiddenPlaces.leave` | PROVED, hypotheses: Round, Base, Places, `FiveGoalGo` |
| **case 1 of (1), with or without robots outside the disc: Done after the departure** | `sixGoalHidden_leave` | PROVED for `n ≤ 6`, hypotheses: Round, Base, the departure, not `Level` after the round, **not `SixGoalHiddenFar`** |
| Done has no departure; Done lasts | `SixGoalHiddenDone.last`, `SixGoalHiddenDone.next` | PROVED, the first for every `n`, the second for `n ≤ 6`, hypotheses: Round, Done; for `next` also not `Level` after the round |
| **from the start alone: at most one departure before level ends, or the first departure is of case 2** | `sixGoalHidden_one` | PROVED for `n ≤ 6`, hypotheses: `Chooser χ`, `Run`, Base in round `r`, no level ends in the rounds from `r` to `T - 1` |
| case 2: at most one departure | none | OPEN (search and a plan by hand only) |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

1. *The places.*  `e` sees only the circle, so nobody of the side is strictly inside the disc, and two robots of the closed disc see each other.  A robot `l` outside is hidden behind a robot `k` of the circle, further out than `l`.  With `g` closer than `l` these are six robots.
2. *The round.*  `g` sees `f` and `e` and rests.  `f` is hidden from `e` behind `g` or `k`, so `g`, `k`, `f` are not on one line.  If `k` does not see `f`, then `l` hides it, all of `e`, `k`, `l`, `f` are on one line, and `k` may slide outwards.
   `l` sees `z` or `f`, so it has no long move.  The new end of the side is always `k`.
3. *`k` lower than the new place of `z`.*  The closest of `g` and the old end is a marker (`sixGoalFour_start`), and Dead holds.  *`k` higher:* it is alone on top.
4. *`k` on the new level of `z`.*  This can only happen when `z` sinks and `k` slides, and there need not be a robot strictly inside the new disc.  But now `f` is deep below all others, `g` and the old end are above the line of `f` and the old place of `e`, `l` is on it and `k` below it; and a
   line through `f` that meets the circle in `g` and the old end would separate the two points of the first line (`sixGoalHidden_secant`).  So everybody sees `f`: Still.
5. *Still.*  Nobody but the end moves, and the end does not go inwards, because it sees `f`.  When it goes outwards, the disc is at least four times as wide, and the closest robot is a marker.

## The search before the proof, for the two cases separately

A scratch program in Python, the one of #7478 with planted departures, with `z` active and with `z` asleep (eight processes of 40 to 45 seconds; NOT exact: high precision numbers, two count as equal when they agree to many digits, the free places are samples), six robots.  This is evidence, not a proof.

| case | starts with a planted departure | largest number of further departures before level ends |
|---|---|---|
| 1: the closest robot is on the circle, others are hidden outside the disc | 30198 | 0 |
| 2: the closest robot is outside the disc | 105283 | 0 |

In the round after the departure the robots outside the disc rested in all runs, robots of the circle moved only by a small slide along it, and only if they did not see `f`.  Later the others moved at most once each, to the right and down.  In case 1 none of them moved later.

## A plan for case 2 (by hand, NOT proved)

* If after the round everybody of the side but the end sees `f` and is higher than `f`, all of them rest (`sixGoalHidden_rest`).  The end cannot go inwards, since the heir place is further out than half the width and the new disc is at least four times as wide as the old end was far.
* Else a robot is hidden from `f` behind the closest robot `g`.  Inside the disc it goes down and towards the middle (`sixGoalHidden_turn`), and leaves the line.  To show: after at most two such moves everybody sees `f` or somebody is strictly inside the disc, and no robot has more than doubled its distance from `z`.

## NOT FORMALISED here, in one list

* `SixGoalFewRoundsLevels χ 6 K` for `K < 5`, or `Goal3` for six robots.  Proved elsewhere: `SixGoalFewRoundsLevels χ 6 5` (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`) and level ends within 180 epochs from every start (`sixGoalTwoTops_level`).
* Item (1), case 2 (`SixGoalHiddenFar`): any bound.  So item (1) is not finished: the bound 1 without the alternative is not proved.
* A run in Lean with a departure of case 1 and a robot outside the disc (seen in the search only).
* Item (2), exactly two top robots between the ends; item (3), another robot in the column of `z`; item (4), a `K` from these.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalHidden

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
open MobilityMatters.Survey.Separation.Opaque.SixGoalFour
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (aim5_eq slide5_short inward_step)
open MobilityMatters.Survey.Separation.Opaque.FiveUnled (lower_on)

noncomputable section

open Classical

/-! ## The rule of a robot below two level ends of its view -/

section Rule

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a b i j k : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

/-- `y` is less than a third of the way from `j` to any other column. -/
def SixGoalHiddenNear (p : Config n) (j : Fin n) (y : P) : Prop := ∀ r, p r 0 ≠ p j 0 → |y 0 - p j 0| < |p r 0 - p j 0| / 3

/-- **What a robot `j` below the common level of the two ends `a`, `b` of its view does**, by its place: outside the disc over `a` and `b` it rests; strictly inside it rests or goes down and towards the middle, and then onto the circle,
or somebody is below it in its column or on its level; on the circle with somebody outside the disc in sight it rests or shifts a little up along the circle. -/
def SixGoalHiddenTurn (o : ℝ) (p : Config n) (j a b : Fin n) (y : P) : Prop :=
  ((o * p j 0 - o * p a 0) * (o * p b 0 - o * p j 0) < (p a 1 - p j 1) ^ 2 → y = p j) ∧
  ((p a 1 - p j 1) ^ 2 < (o * p j 0 - o * p a 0) * (o * p b 0 - o * p j 0) → y = p j ∨
    (y 1 < p j 1 ∧ (2 * (o * p j 0) < o * p a 0 + o * p b 0 → o * p j 0 < o * y 0) ∧
      (o * p a 0 + o * p b 0 < 2 * (o * p j 0) → o * y 0 < o * p j 0) ∧ SixGoalHiddenNear p j y ∧
      ((p a 1 - y 1) ^ 2 = (o * y 0 - o * p a 0) * (o * p b 0 - o * y 0) ∨ (∃ k, k ≠ j ∧ p k 0 = p j 0 ∧ p k 1 < p j 1) ∨
        ((∃ k, k ≠ j ∧ p k 1 = p j 1 ∧ o * p k 0 < o * p j 0) ∧ ∃ k, k ≠ j ∧ p k 1 = p j 1 ∧ o * p j 0 < o * p k 0)))) ∧
  ((p a 1 - p j 1) ^ 2 = (o * p j 0 - o * p a 0) * (o * p b 0 - o * p j 0) →
    (∃ k, k ≠ j ∧ SeesOpaque p j k ∧ p k 1 < p a 1 ∧ (o * p k 0 - o * p a 0) * (o * p b 0 - o * p k 0) < (p a 1 - p k 1) ^ 2) → y = p j ∨
    ((p a 1 - y 1) ^ 2 = (o * y 0 - o * p a 0) * (o * p b 0 - o * y 0) ∧ p j 1 < y 1 ∧ (2 * (o * p j 0) < o * p a 0 + o * p b 0 → o * y 0 < o * p j 0) ∧
      (o * p a 0 + o * p b 0 < 2 * (o * p j 0) → o * p j 0 < o * y 0) ∧ SixGoalHiddenNear p j y))

/-- The rule in the frame of the robot. -/
theorem sixGoalHidden_rule (hχ : Chooser χ) (hq : Function.Injective q) (K : FiveGoalHull 1 q j a b) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (hlt : q j 1 < q a 1)
    (hT : ¬ (LeftTerm (q j) ((globalView col q j).image Prod.fst) ∨ RightTerm (q j) ((globalView col q j).image Prod.fst))) :
    SixGoalHiddenTurn 1 q j a b (rule5By χ (q j) (globalView col q j)) := by
  obtain ⟨ea, eb⟩ := fiveGoal_ends (col := col) K
  have ma : q a ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨a, K.na, K.sa, rfl⟩
  have mb : q b ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨b, K.nb, K.sb, rfl⟩
  have hz := own_not (col := col) (i := j) hq
  have hc : ∃ y ∈ (globalView col q j).image Prod.fst, y 0 ≠ q j 0 := by
    by_cases h : q a 0 = q j 0
    · exact ⟨q b, mb, fun h' => by linarith⟩
    · exact ⟨q a, ma, h⟩
  have hh := horiz_pos hc
  have near : ∀ x : P, |x 0 - q j 0| < horiz (q j) ((globalView col q j).image Prod.fst) / 3 → SixGoalHiddenNear q j x := fun x hx r hr => near_all (col := col) hq hx r hr
  have hD : ∀ z : P, InDisc (q a) (q b) z ↔ (q a 1 - z 1) ^ 2 ≤ (1 * z 0 - 1 * q a 0) * (1 * q b 0 - 1 * z 0) := fun z => by
    rw [inDisc_iff hab]; constructor <;> intro h <;> linarith
  have hO : ∀ z : P, OnCirc (q a) (q b) z ↔ (q a 1 - z 1) ^ 2 = (1 * z 0 - 1 * q a 0) * (1 * q b 0 - 1 * z 0) := fun z => by
    rw [onCirc_iff hab]; constructor <;> intro h <;> linarith
  have rule : rule5By χ (q j) (globalView col q j) = q j ∨ rule5By χ (q j) (globalView col q j) =
      if OnCirc (q a) (q b) (q j) then circleRule5By χ (q a) (q b) (q j) (globalView col q j) ((globalView col q j).image Prod.fst)
      else looseRule5By χ (q a) (q b) (q j) (globalView col q j) ((globalView col q j).image Prod.fst) := by
    unfold rule5By
    rw [ite_eq_right hT, ea, eb]
    unfold midRule5By
    rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne]
    by_cases c4 : q a 1 < q j 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q j).image Prod.fst) y
    · exact Or.inl (ite_eq_left c4)
    · exact Or.inr (ite_eq_right c4)
  have hmid : midX (q a) (q b) = (q a 0 + q b 0) / 2 := rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h ⟨k, k1, k2, k3, k4⟩ => ?_⟩
  · rcases rule with e | e
    · exact e
    rw [e, ite_eq_right fun h' => h.ne ((hO _).1 h').symm]
    unfold looseRule5By
    exact ite_eq_left fun h' => not_le.2 h ((hD _).1 h')
  · have h1 := (hD _).2 h.le
    have h2 : ¬ OnCirc (q a) (q b) (q j) := fun h' => h.ne ((hO _).1 h')
    rcases rule with e | e
    · exact Or.inl e
    rw [e, ite_eq_right h2]
    unfold looseRule5By
    rw [ite_eq_right (not_not.2 h1)]
    split_ifs with d1 d2
    · exact Or.inl rfl
    · right
      obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim5_eq (S := (globalView col q j).image Prod.fst) (z := q j) hχ fun w =>
        !₂[q j 0 + w.1 * (inward (q a) (q b) (q j) * (horiz (q j) ((globalView col q j).image Prod.fst) / 3)),
          q j 1 - w.2 * (min (Program.near (q j) ((globalView col q j).image Prod.fst)) (horiz (q j) ((globalView col q j).image Prod.fst)) / 3)]
      have e' : sinkBy χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst) 0 = q j 0 + w.1 * (inward (q a) (q b) (q j) * (horiz (q j) ((globalView col q j).image Prod.fst) / 3)) := by
        unfold sinkBy; rw [e]; rfl
      obtain ⟨-, s1, s2, s3⟩ := inward_step (S := (globalView col q j).image Prod.fst) w0 w1 (by positivity) le_rfl e'
      refine ⟨(sink_low hχ hc hz).1, fun h' => by linarith [s2 (by rw [hmid]; linarith)], fun h' => by linarith [s3 (by rw [hmid]; linarith)], near _ s1, Or.inr ?_⟩
      rcases d2 with ⟨y, hy, y0, y1⟩ | ⟨⟨y', hy', y1', y0'⟩, y, hy, y1, y0⟩
      · obtain ⟨k, k1, -, rfl⟩ := mem_vis.1 hy; exact Or.inl ⟨k, k1, y0, y1⟩
      · obtain ⟨k, k1, -, rfl⟩ := mem_vis.1 hy; obtain ⟨k', k1', -, rfl⟩ := mem_vis.1 hy'; exact Or.inr ⟨⟨k', k1', y1', by linarith⟩, k, k1, y1, by linarith⟩
    · right
      obtain ⟨o1, o2⟩ := down_low hχ hc hab h1 h2 hlt
      obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim5_eq (S := (globalView col q j).image Prod.fst) (z := q j) hχ fun w =>
        lower (q a) (q b) (q j 0 + w.1 * (inward (q a) (q b) (q j) * min (horiz (q j) ((globalView col q j).image Prod.fst) / 3) (gap (q a) (q b) (q j))))
      have e' : downBy χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst) 0 = q j 0 + w.1 * (inward (q a) (q b) (q j) * min (horiz (q j) ((globalView col q j).image Prod.fst) / 3) (gap (q a) (q b) (q j))) := by
        unfold downBy; rw [e]; rfl
      obtain ⟨-, s1, s2, s3⟩ := inward_step (S := (globalView col q j).image Prod.fst) w0 w1 (lt_min (by positivity) (gap_pos hab h1 h2)) (min_le_left _ _) e'
      exact ⟨o2, fun h' => by linarith [s2 (by rw [hmid]; linarith)], fun h' => by linarith [s3 (by rw [hmid]; linarith)], near _ s1, Or.inl ((hO _).1 o1)⟩
  · have h2 := (hO _).2 h
    have mk : q k ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨k, k1, k2, rfl⟩
    have h3 : ¬ InDisc (q a) (q b) (q k) := fun h' => not_le.2 k4 ((hD _).1 h')
    have lk : Loose (q a) (q b) ((globalView col q j).image Prod.fst) (q k) :=
      ⟨mk, fun h' => by rw [h'] at k3; exact lt_irrefl _ k3, fun h' => by rw [h', hl] at k3; exact lt_irrefl _ k3, k3, fun h' => h3 ((hD _).2 ((hO _).1 h').le)⟩
    rcases rule with e | e
    · exact Or.inl e
    rw [e, ite_eq_left h2]
    unfold circleRule5By
    rw [ite_eq_right (by rintro (h' | h'); exacts [h' _ lk, h3 (h'.1.2 _ lk)])]
    have slide : (q a 1 - slide5By χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst) 1) ^ 2 =
          (1 * slide5By χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst) 0 - 1 * q a 0) * (1 * q b 0 - 1 * slide5By χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst) 0) ∧
        q j 1 < slide5By χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst) 1 ∧
        (2 * (1 * q j 0) < 1 * q a 0 + 1 * q b 0 → 1 * slide5By χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst) 0 < 1 * q j 0) ∧
        (1 * q a 0 + 1 * q b 0 < 2 * (1 * q j 0) → 1 * q j 0 < 1 * slide5By χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst) 0) ∧
        SixGoalHiddenNear q j (slide5By χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst)) := by
      obtain ⟨c1, c2⟩ := circ_between hab h2 hlt
      obtain ⟨-, s1, s2, -⟩ := slide5_short hχ hab ma mb hz h2 hlt
      have h4 := slideStep_pos hab ma hz c1 hlt
      obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim5_eq (S := (globalView col q j).image Prod.fst) (z := q j) hχ
        fun w => lower (q a) (q b) (q j 0 + away (q a) (q b) (q j) * w.1 * slideStep (q a) (q b) (q j) ((globalView col q j).image Prod.fst))
      have e' : slide5By χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst) =
          lower (q a) (q b) (q j 0 + away (q a) (q b) (q j) * w.1 * slideStep (q a) (q b) (q j) ((globalView col q j).image Prod.fst)) := by
        unfold slide5By; rw [e]
      have e0 : slide5By χ (q a) (q b) (q j) ((globalView col q j).image Prod.fst) 0 = q j 0 + away (q a) (q b) (q j) * w.1 * slideStep (q a) (q b) (q j) ((globalView col q j).image Prod.fst) := by
        rw [e']; rfl
      have hp := mul_pos w0 h4
      have n1 := near _ s1
      have na := n1 a c1.ne
      have nb := n1 b c2.ne'
      rw [abs_of_neg (show q a 0 - q j 0 < 0 by linarith)] at na
      rw [abs_of_pos (show 0 < q b 0 - q j 0 by linarith)] at nb
      have l1 := lower_on (A := q a) (B := q b) (x := q j 0 + away (q a) (q b) (q j) * w.1 * slideStep (q a) (q b) (q j) ((globalView col q j).image Prod.fst))
        (by rw [← e0]; linarith [(abs_lt.1 na).1]) (by rw [← e0]; linarith [(abs_lt.1 nb).2])
      refine ⟨(hO _).1 (by rw [e']; exact l1.1), s2, fun h' => ?_, fun h' => ?_, n1⟩
      · have : away (q a) (q b) (q j) = -1 := by unfold away; exact ite_eq_left (by rw [hmid]; linarith)
        rw [e0, this]; linarith
      · have : away (q a) (q b) (q j) = 1 := by unfold away; exact ite_eq_right (by rw [hmid]; linarith)
        rw [e0, this]; linarith
    split_ifs
    · exact Or.inr slide
    · exact Or.inl rfl
    · exact Or.inr slide
    · exact Or.inl rfl

theorem sixGoalHidden_swap (hl : p a 1 = p b 1) (h : SixGoalHiddenTurn o p j a b y) : SixGoalHiddenTurn (-o) p j b a y := by
  have e : ∀ x : ℝ, (-o * x - -o * p b 0) * (-o * p a 0 - -o * x) = (o * x - o * p a 0) * (o * p b 0 - o * x) := fun x => by ring
  obtain ⟨h1, h2, h3⟩ := h
  unfold SixGoalHiddenTurn
  simp only [e, ← hl]
  refine ⟨h1, fun h' => (h2 h').imp id fun ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, fun h => by linarith [a3 (by linarith)], fun h => by linarith [a2 (by linarith)], a4, a5.imp id (Or.imp id ?_)⟩,
    fun h' h'' => (h3 h' h'').imp id fun ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, a2, fun h => by linarith [a4 (by linarith)], fun h => by linarith [a3 (by linarith)], a5⟩⟩
  rintro ⟨⟨k, k1, k2, k3⟩, k', k1', k2', k3'⟩
  exact ⟨⟨k', k1', k2', by linarith⟩, k, k1, k2, by linarith⟩

theorem sixGoalHidden_flip {t : ℝ} (ht : t = 1 ∨ t = -1) (ho : o = 1 ∨ o = -1) (h : SixGoalHiddenTurn (o * t) (fl t p) j a b y) : SixGoalHiddenTurn o p j a b (Program.flip t y) := by
  have e2 : ∀ x : ℝ, o * t * (t * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul ht ho).2]
  have vs : ∀ k, SeesOpaque (fl t p) j k ↔ SeesOpaque p j k := fun k => sees_flip ht p j k
  have tt : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  have e3 : o * t * y 0 = o * (t * y 0) := by ring
  have nr : SixGoalHiddenNear (fl t p) j y → SixGoalHiddenNear p j (Program.flip t y) := fun h r hr => by
    have := h r (by simp only [flip_zero']; intro h'; apply hr; rcases ht with rfl | rfl <;> linarith)
    simp only [flip_zero'] at this ⊢
    rcases ht with rfl | rfl
    · simpa using this
    · rw [show y 0 - -1 * p j 0 = -(-1 * y 0 - p j 0) by ring, show -1 * p r 0 - -1 * p j 0 = -(p r 0 - p j 0) by ring, abs_neg, abs_neg] at this; exact this
  have inj : ∀ x x' : ℝ, t * x = t * x' → x = x' := fun x x' h => by rcases ht with rfl | rfl <;> linarith
  have ey : y = fl t p j → Program.flip t y = p j := fun h => by rw [h]; exact Program.flip_flip ht _
  obtain ⟨h1, h2, h3⟩ := h
  simp only [flip_zero', flip_one', e2, e3, vs] at h1 h2 h3
  unfold SixGoalHiddenTurn
  simp only [flip_zero', flip_one']
  refine ⟨fun h => ey (h1 h), fun h => (h2 h).imp ey fun ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, a2, a3, nr a4, a5.imp id (Or.imp (fun ⟨k, k1, k2, k3⟩ => ⟨k, k1, inj _ _ k2, k3⟩) id)⟩,
    fun h h' => (h3 h h').imp ey fun ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, a2, a3, a4, nr a5⟩⟩

/-- **The turn in global terms.** -/
theorem sixGoalHidden_turn (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (hσ : j ∈ τ) (ho : o = 1 ∨ o = -1)
    (K : FiveGoalHull o p j a b) (hl : p a 1 = p b 1) (hab : o * p a 0 < o * p b 0) (hlt : p j 1 < p a 1) : SixGoalHiddenTurn o p j a b (step5 χ n m col τ s p j) := by
  have vs : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have e2 : ∀ x : ℝ, o * s j * (s j * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs j) ho).2]
  have K' : FiveGoalHull (o * s j) (fl (s j) p) j a b := by
    refine ⟨K.na, K.nb, (vs a).2 K.sa, (vs b).2 K.sb, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
    · simp only [flip_zero', flip_one', e2]
      exact (K.left k h1 ((vs k).1 h2)).imp id fun h => ⟨by rw [h.1], h.2⟩
    · simp only [flip_zero', flip_one', e2]
      exact (K.right k h1 ((vs k).1 h2)).imp id fun h => ⟨by rw [h.1], h.2⟩
  have hT := fivePairRounds_mid (col := col) (hs j) hp n1 n2
  have hl' : fl (s j) p a 1 = fl (s j) p b 1 := by simp only [flip_one']; exact hl
  have hlt' : fl (s j) p j 1 < fl (s j) p a 1 := by simp only [flip_one']; exact hlt
  have hab' : o * s j * fl (s j) p a 0 < o * s j * fl (s j) p b 0 := by simp only [flip_zero', e2]; exact hab
  rw [fiveFirstPair_turn (χ := χ) (m := m) (col := col) hs hσ]
  refine sixGoalHidden_flip (hs j) ho ?_
  rcases (sg_mul (hs j) ho).1 with e | e
  · rw [e] at K' hab' ⊢
    exact sixGoalHidden_rule hχ (fl_inj (hs j) hp) K' hl' (by linarith) hlt' hT
  · rw [e] at K' hab' ⊢
    have K2 := fiveGoal_hull_swap K'
    rw [neg_neg] at K2
    have := sixGoalHidden_swap hl'.symm (sixGoalHidden_rule hχ (fl_inj (hs j) hp) K2 hl'.symm (by linarith) (by rw [← hl']; exact hlt') hT)
    exact this

end Rule

/-! ## Robots that see the single robot rest -/

section Still

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f g h i j k l w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

/-- **The single robot `f` rests or comes to the level of `z`.** -/
theorem sixGoalHidden_single (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : q f = p f ∨ q f 1 = p z 1 := by
  by_cases hσ : f ∈ τ
  swap
  · exact Or.inl (V.round.idle f hσ)
  right
  obtain ⟨-, -, h⟩ := V.round.climb (-o) f (fiveInside_neg ho) V.hb B.hf hσ ⟨z, B.lf⟩
  refine le_antisymm (by rw [V.eq]; exact sixGoalFewRounds_below V.ch V.hp V.hb V.hs V.hL B.top f) (h z B.lf (fun h' => ?_) fun k hk => ?_)
  · have := B.xf; rw [h'] at this; exact lt_irrefl _ this
  · by_cases kz : k = z
    · rw [kz]
    · linarith [B.one k kz fun h' => by rw [h'] at hk; exact lt_irrefl _ hk]

/-- **A robot of the side that sees `f` below its level rests**, for every number of robots. -/
theorem sixGoalHidden_rest (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hl : o * p z 0 < o * p l 0) (ne : l ≠ e)
    (sf : SeesOpaque p l f) (lf : p f 1 < p l 1) : q l = p l := by
  by_cases hσ : l ∈ τ
  swap
  · exact V.round.idle l hσ
  have lz := B.nz hl
  have lnf := B.nf hl
  obtain ⟨n1, n2⟩ := B.mid ho ne lnf
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ ho
  rw [← V.eq] at hK
  have af : a = f := by
    have K' := fiveGoal_hull_swap K
    exact fiveGoal_hull_outer K' B.hf lnf.symm sf
  rw [af] at hK
  rcases hK with ⟨-, h1, -⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩
  · exact absurd h1 lf.ne'
  · exfalso
    obtain ⟨k, kl, sk, t, t0, -, -, e1⟩ := Distinct.exists_sees V.hp lz.symm
    nlinarith [h1 k kl sk, mul_pos t0 (sub_pos.2 (B.low l lz ne))]
  · exact h1
  · exact absurd h1 (not_lt.2 lf.le)

/-- **The still state**: `e` is on the level of `z`, everybody of the side sees `f` and is higher than `f`; `g` is the closest robot, with the margin for four times the width. -/
structure SixGoalHiddenStill (o : ℝ) (p : Config n) (z f e g : Fin n) : Prop where
  base : SixGoalFourBase o p z f e
  lev : p e 1 = p z 1
  xg : o * p z 0 < o * p g 0
  ge : g ≠ e
  ord : ∀ l, o * p z 0 < o * p l 0 → l ≠ g → o * p g 0 < o * p l 0
  see : ∀ l, o * p z 0 < o * p l 0 → SeesOpaque p l f ∧ p f 1 < p l 1
  num : SixGoalFourNum (o * p g 0 - o * p z 0) (p z 1 - p g 1) (4 * (o * p e 0 - o * p z 0)) (p f 1 ≤ p g 1)

/-- An end on the level of `z` that sees `f` does not go inwards. -/
theorem sixGoalHidden_stays (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (sf : SeesOpaque p e f) : ¬ FiveLosses.DepartsAt o p q := fun hd => by
  obtain ⟨le, h, G⟩ := B.go V ho hd
  nlinarith [G.circ f (B.nf B.xe).symm sf, sq_nonneg (p e 1 - p f 1), mul_pos (sub_pos.2 B.xf) (show 0 < o * p e 0 - o * p f 0 by linarith [B.xf, B.xe])]

/-- **The still state lasts until the end goes outwards; then `g` is a marker**, for every number of robots. -/
theorem SixGoalHiddenStill.next (S : SixGoalHiddenStill o p z f e g) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) :
    SixGoalHiddenStill o q z f e g ∨ SixGoalFourDead o q z f := by
  have B := S.base
  have xe := B.xe
  have xf := B.xf
  have hd := sixGoalHidden_stays B V ho (S.see e xe).1
  rcases B.next V hL' ho hd with ⟨hz, B'⟩ | H
  swap
  · exact Or.inr (Or.inr H)
  have hf : q f = p f := (sixGoalHidden_single B V ho).resolve_right fun h => by
    have := B'.lf
    rw [h, hz] at this; exact lt_irrefl _ this
  have hside : ∀ l, o * p z 0 < o * p l 0 → l ≠ e → q l = p l := fun l hl ne => sixGoalHidden_rest B V ho hl ne (S.see l hl).1 (S.see l hl).2
  by_cases he : q e = p e
  · left
    have : q = p := by
      funext l
      by_cases h1 : l = z
      · rw [h1, hz]
      by_cases h2 : l = f
      · rw [h2, hf]
      by_cases h3 : l = e
      · rw [h3, he]
      exact hside l (B.one l h1 h2) h3
    rw [this]; exact S
  right
  have hg := hside g S.xg S.ge
  have ez := B.nz xe
  have ef := B.nf xe
  have zf : z ≠ f := fun h => by rw [h] at xf; exact lt_irrefl _ xf
  have lq : q e 1 = q z 1 := by
    rw [hz, ← S.lev]
    rcases V.round.top o e ho V.hb B.he (fun ⟨j, h⟩ => not_le.2 h (by rw [S.lev]; exact B.top j)) with h' | ⟨-, h'⟩ | ⟨h', -⟩
    · rw [h']
    · exact h'
    · exact absurd ⟨e, B.he, h'⟩ hd
  have sz : SeesOpaque p e z := by
    by_contra hno
    obtain ⟨k, k1, k2, x1, x2, -, t, t0, t1, -, e1⟩ := sixGoalSteep_hider (o := -o) V.hp (by linarith) hno
    have hk := B.low k k2 k1
    rw [S.lev] at e1
    nlinarith
  have wide : 4 * (o * p e 0 - o * p z 0) ≤ o * q e 0 - o * q z 0 := by
    have K := fiveFourWhole_turn (χ := χ) (m := m) (col := col) V.hp V.hb ho B.he ez.symm (τ := τ) V.hs
    rw [← V.eq] at K
    rcases K with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h he
    · exact absurd ⟨e, B.he, h⟩ hd
    have h1 := h z f ez.symm ef.symm zf sz (S.see e xe).1
    have h2 : o * p e 0 - o * p z 0 ≤ |p e 0 - p z 0| := by
      rcases ho with rfl | rfl
      · linarith [le_abs_self (p e 0 - p z 0)]
      · linarith [neg_abs_le (p e 0 - p z 0)]
    rw [hz]
    linarith [abs_nonneg (p e 1 - p z 1)]
  refine Or.inl ⟨e, g, B', ⟨by rw [hz, hg]; exact S.xg, S.ge, fun l hl lg => ?_, _, Or.inr ⟨lq, rfl⟩, ?_⟩⟩
  · have hl' := (V.stay B.top hz).back (sixGoalFour_col B.one B.xf) ho hl
    rw [hg]
    by_cases h : l = e
    · rw [h]; exact (S.ord e xe S.ge.symm).trans_le (sixGoal_outer V.round V.hb ho B.he hd).2
    · rw [hside l hl' h]; exact S.ord l hl' lg
  · rw [hz, hg, hf]
    rw [hz] at wide
    exact S.num.mono (sub_pos.2 S.xg) wide id

end Still

/-! ## The circle as seen from its end -/

section Circle

variable {W x y a d F D X Y b t t' u v P P' : ℝ}

/-- `x`, `y` are the distance from `z` and the depth of a point of the circle, `(a, d)` is another one: the one closer to `z` is above the line through the end `(W, 0)` and the other one. -/
theorem sixGoalHidden_above (x0 : 0 < x) (xa : x < a) (aW : a < W) (d0 : 0 < d) (h : y ^ 2 = x * (W - x)) (h' : d ^ 2 = a * (W - a)) : y * (W - a) < d * (W - x) := by
  refine lt_of_pow_lt_pow_left₀ 2 (by nlinarith) ?_
  rw [mul_pow, mul_pow, h, h']
  have h1 : 0 < (W - x) * (W - a) * (W * (a - x)) := mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  nlinarith

/-- **Two points of the circle on the same side of a line through its end and a point `(-F, D)` outside are not on one line with this point.**  `t`, `t'` are the slopes from the end, `P`, `P'` the distances from the end. -/
theorem sixGoalHidden_secant (W0 : 0 < W) (F0 : 0 < F) (t0 : 0 < t) (t0' : 0 < t') (ne : t ≠ t') (h : P * (1 + t ^ 2) = W) (h' : P' * (1 + t' ^ 2) = W) (tu : t < u) (tu' : t' < u)
    (hc : (W + F - P) * (t' * P' - t * P) = (P' - P) * (u * (W + F) - t * P)) : False := by
  have A : 0 < 1 + t ^ 2 := by positivity
  have B : 0 < 1 + t' ^ 2 := by positivity
  obtain rfl : P = W / (1 + t ^ 2) := by rw [eq_div_iff A.ne']; exact h
  obtain rfl : P' = W / (1 + t' ^ 2) := by rw [eq_div_iff B.ne']; exact h'
  have key : (1 + t ^ 2) * (t - t') * ((W + F) * (1 - t * t' + (t + t') * u) - W) = 0 := by
    field_simp at hc
    linear_combination -hc
  have h1 : (W + F) * (1 - t * t' + (t + t') * u) = W := by
    have := (mul_eq_zero.1 key).resolve_left (mul_ne_zero A.ne' (sub_ne_zero.2 ne))
    linarith
  have h2 : 0 < (t + t') * u - t * t' := by nlinarith [mul_pos t0 (sub_pos.2 tu'), mul_pos t0' (t0.trans tu)]
  nlinarith [mul_pos (show 0 < W + F by linarith) h2]

end Circle

section Sight

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f g h i j k l w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

/-- In the round of a departure nobody of the side is strictly inside the disc. -/
theorem sixGoalHidden_none (hp : Function.Injective p) (le : p e 1 = p z 1) {y : P} (G : FiveGoalGo m o p e z h y) (l : Fin n) :
    (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0) ≤ (p z 1 - p l 1) ^ 2 := by
  by_contra hno
  have hlt := not_le.1 hno
  have hne : l ≠ e := fun h => by rw [h, le] at hlt; simp at hlt
  obtain ⟨k, ke, hk, h1⟩ := sixGoalDrops_seen (o := o) (M := p z 1) (a := o * p z 0) (c := o * p e 0) (j := e) hp hne (by rw [le]; simp) hlt
  have := G.circ k ke hk
  rw [le] at this
  exact h1.ne this

/-- With nobody strictly inside the disc two robots of the closed disc see each other. -/
theorem sixGoalHidden_chord (hp : Function.Injective p) (N : ∀ l, (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0) ≤ (p z 1 - p l 1) ^ 2) (ho : o = 1 ∨ o = -1)
    (hj : (p z 1 - p j 1) ^ 2 ≤ (o * p j 0 - o * p z 0) * (o * p e 0 - o * p j 0)) (hl : (p z 1 - p l 1) ^ 2 ≤ (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0)) (jl : j ≠ l) : SeesOpaque p j l := by
  by_contra hno
  obtain ⟨k, -, -, ⟨t, t0, t1, e0, e1⟩, -⟩ := StageInside.nearest hp hno
  have key := sixGoalFour_convex (W := o * p e 0 - o * p z 0) (x := o * p j 0 - o * p z 0) (x' := o * p l 0 - o * p z 0) (y := p z 1 - p j 1) (y' := p z 1 - p l 1) t0 t1 (by linarith) (by linarith) (by
    by_contra h
    push Not at h
    exact jl (hp (P_ext (by rcases ho with rfl | rfl <;> linarith [h.1]) (by linarith [h.2]))))
  have a0 : (o * p j 0 - o * p z 0) + t * ((o * p l 0 - o * p z 0) - (o * p j 0 - o * p z 0)) = o * p k 0 - o * p z 0 := by rw [e0]; ring
  have a1 : (p z 1 - p j 1) + t * ((p z 1 - p l 1) - (p z 1 - p j 1)) = p z 1 - p k 1 := by rw [e1]; ring
  rw [a0, a1] at key
  linarith [N k]

/-- Three robots on one line: the middle one hides. -/
theorem sixGoalHidden_block (ho : o = 1 ∨ o = -1) (h1 : o * p i 0 < o * p l 0) (h2 : o * p l 0 < o * p j 0)
    (hc : (o * p l 0 - o * p i 0) * (p j 1 - p i 1) = (p l 1 - p i 1) * (o * p j 0 - o * p i 0)) : ¬ SeesOpaque p i j := fun H => by
  have h3 : 0 < o * p j 0 - o * p i 0 := by linarith
  have li : l ≠ i := fun h => by rw [h] at h1; exact lt_irrefl _ h1
  have lj : l ≠ j := fun h => by rw [h] at h2; exact lt_irrefl _ h2
  refine fiveGoal_block H li lj
    (fiveGoal_between ho (t := (o * p l 0 - o * p i 0) / (o * p j 0 - o * p i 0)) (div_pos (by linarith) h3) ((div_lt_one h3).2 (by linarith)) ?_ ?_)
  · rw [div_mul_cancel₀ _ h3.ne']; ring
  · rw [div_mul_eq_mul_div, hc, mul_div_cancel_right₀ _ h3.ne']; ring

/-- What hides `l` from a robot `j` further out on the side `o`: the hider, its place in `o`-coordinates, and the line. -/
theorem sixGoalHidden_hider (hp : Function.Injective p) (lj : o * p l 0 < o * p j 0) (h : ¬ SeesOpaque p j l) :
    ∃ k, k ≠ j ∧ k ≠ l ∧ o * p l 0 < o * p k 0 ∧ o * p k 0 < o * p j 0 ∧ SeesOpaque p j k ∧ (o * p j 0 - o * p k 0) * (p j 1 - p l 1) = (p j 1 - p k 1) * (o * p j 0 - o * p l 0) ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p j 1 - p k 1 = t * (p j 1 - p l 1) := by
  obtain ⟨k, k1, k2, x1, x2, sk, t, t0, t1, e0, e1⟩ := sixGoalSteep_hider (o := -o) hp (by linarith) h
  exact ⟨k, k1, k2, by linarith, by linarith, sk, by rw [e0, e1]; ring, t, t0, t1, by rw [e1]; ring⟩

/-- With `e` on the level of `z` a robot that sees both ends rests. -/
theorem sixGoalHidden_between (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (le : p e 1 = p z 1) (hl : o * p z 0 < o * p l 0) (ne : l ≠ e)
    (sf : SeesOpaque p l f) (se : SeesOpaque p l e) : q l = p l := by
  by_cases hσ : l ∈ τ
  swap
  · exact V.round.idle l hσ
  have ll := B.low l (B.nz hl) ne
  have lnf := B.nf hl
  obtain ⟨n1, n2⟩ := B.mid ho ne lnf
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ ho
  rw [← V.eq] at hK
  have af : a = f := fiveGoal_hull_outer (fiveGoal_hull_swap K) B.hf lnf.symm sf
  have ce : c = e := fiveGoal_hull_outer K B.he ne.symm se
  rw [af, ce, le] at hK
  rcases hK with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd h1 ll.ne
  · have := h1 e ne.symm se
    rw [le] at this; exact absurd ll (not_lt.2 this)
  · exact h1
  · exact absurd h1 B.lf.ne

/-- The heir is on the circle. -/
theorem sixGoalHidden_heir (le : p e 1 = p z 1) (H : FivePairRoundsHeir m o p e z h) : (p z 1 - p h 1) ^ 2 = (o * p h 0 - o * p z 0) * (o * p e 0 - o * p h 0) := by
  obtain ⟨g1, g2⟩ := H
  rw [g1, g2, le]
  have := Real.sin_sq_add_cos_sq (brk m)
  unfold fiveFarWidth
  linear_combination (o * p e 0 - o * p z 0) ^ 2 / 4 * this

end Sight

/-! ## A departure with the closest robot on the circle and a hidden robot outside the disc -/

section First

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f g h i j k l w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

/-- **The places before the round**: `e` and `z` are on top, `g` and `k` are on the circle over them, `l` is outside the disc and hidden from `e` by `k`, and `g` is closer to `z` than `l`; these are all robots. -/
structure SixGoalHiddenPlaces (o : ℝ) (p : Config n) (z f e g k l : Fin n) : Prop where
  le : p e 1 = p z 1
  hg : o * p z 0 < o * p g 0
  cg : (p z 1 - p g 1) ^ 2 = (o * p g 0 - o * p z 0) * (o * p e 0 - o * p g 0)
  hk : o * p z 0 < o * p k 0
  ck : (p z 1 - p k 1) ^ 2 = (o * p k 0 - o * p z 0) * (o * p e 0 - o * p k 0)
  hl : o * p z 0 < o * p l 0
  ol : (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0) < (p z 1 - p l 1) ^ 2
  gl : o * p g 0 < o * p l 0
  lk : o * p l 0 < o * p k 0
  ke : o * p k 0 < o * p e 0
  line : (o * p e 0 - o * p k 0) * (p z 1 - p l 1) = (p z 1 - p k 1) * (o * p e 0 - o * p l 0)
  all : ∀ i, i = z ∨ i = f ∨ i = g ∨ i = k ∨ i = l ∨ i = e

theorem sixGoalHidden_places (n6 : n ≤ 6) (B : SixGoalFourBase o p z f e) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (le : p e 1 = p z 1) {y : P} (G : FiveGoalGo m o p e z h y)
    (hg : o * p z 0 < o * p g 0) (dg : (p z 1 - p g 1) ^ 2 ≤ (o * p g 0 - o * p z 0) * (o * p e 0 - o * p g 0)) (hl : o * p z 0 < o * p l 0)
    (ol : (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0) < (p z 1 - p l 1) ^ 2) (gl : o * p g 0 < o * p l 0) : ∃ k, SixGoalHiddenPlaces o p z f e g k l := by
  have str : ∀ i, i ≠ e → o * p i 0 < o * p e 0 := fun i ie => fiveGoal_strict B.he (fun j => by rw [le]; exact B.top j) ie
  have lne : l ≠ e := fun h => by rw [h, le] at ol; simp at ol
  have nos : ¬ SeesOpaque p e l := fun h => by
    have := G.circ l lne h
    rw [le] at this
    exact ol.ne' this
  obtain ⟨k, k1, k2, x1, x2, sk, hk, -⟩ := sixGoalHidden_hider hp (str l lne) nos
  have ck := G.circ k k1 sk
  rw [le] at ck hk
  have ne : ∀ {x y : Fin n}, o * p x 0 < o * p y 0 → x ≠ y := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  refine ⟨k, le, hg, le_antisymm dg (sixGoalHidden_none hp le G g), by linarith, ck, hl, ol, gl, x1, x2, hk, fun i => ?_⟩
  have hcard : ({f, z, g, l, k, e} : Finset (Fin n)).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using ne x2
    · simpa using ⟨ne x1, lne⟩
    · simpa using ⟨ne gl, ne (gl.trans x1), ne (gl.trans (x1.trans x2))⟩
    · simpa using ⟨ne hg, ne hl, ne (hl.trans x1), ne B.xe⟩
    · have := B.xf
      simpa using ⟨ne this, ne (this.trans hg), ne (this.trans hl), ne (this.trans (hl.trans x1)), ne (this.trans B.xe)⟩
  have hu : ({f, z, g, l, k, e} : Finset (Fin n)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    rw [Fintype.card_fin, hcard]; exact n6
  have := Finset.mem_univ i
  rw [← hu] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  tauto

variable (H : SixGoalHiddenPlaces o p z f e g k l)
include H

/-- `g`, `k` and `e` are not on one line. -/
theorem SixGoalHiddenPlaces.bend (ho : o = 1 ∨ o = -1) (hp : Function.Injective p) {y : P} (G : FiveGoalGo m o p e z h y) :
    (o * p k 0 - o * p g 0) * (p z 1 - p g 1) ≠ (p k 1 - p g 1) * (o * p e 0 - o * p g 0) := fun hc => by
  have eg : g ≠ e := fun h => by have := H.gl.trans (H.lk.trans H.ke); rw [h] at this; exact lt_irrefl _ this
  exact sixGoalHidden_block ho (H.gl.trans H.lk) H.ke (by rw [H.le]; exact hc)
    (sixGoalHidden_chord (e := e) (z := z) hp (sixGoalHidden_none hp H.le G) ho H.cg.le (by rw [H.le]; simp) eg)

/-- `g`, `k` and `f` are not on one line. -/
theorem SixGoalHiddenPlaces.off (B : SixGoalFourBase o p z f e) (ho : o = 1 ∨ o = -1) (hp : Function.Injective p) {y : P} (G : FiveGoalGo m o p e z h y) :
    (o * p g 0 - o * p f 0) * (p k 1 - p f 1) ≠ (p g 1 - p f 1) * (o * p k 0 - o * p f 0) := fun hc => by
  have xf := B.xf
  have xe := B.xe
  have hg := H.hg
  have hk := H.hk
  have no : ¬ SeesOpaque p e f := fun sk => by
    nlinarith [G.circ f (B.nf xe).symm sk, sq_nonneg (p e 1 - p f 1), mul_pos (sub_pos.2 xf) (show 0 < o * p e 0 - o * p f 0 by linarith)]
  obtain ⟨i, i1, i2, x1, x2, si, hi, -⟩ := sixGoalHidden_hider (o := o) hp (by linarith) no
  have ci := G.circ i i1 si
  rw [H.le] at ci hi
  refine H.bend ho hp G ?_
  rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    rw [sub_self, zero_mul] at hi
    exact (mul_pos (sub_pos.2 xe) (sub_pos.2 B.lf)).ne' hi
  · exact absurd rfl i2
  · refine mul_right_cancel₀ (show o * p i 0 - o * p f 0 ≠ 0 by linarith) ?_
    linear_combination -(o * p k 0 - o * p i 0) * hi - (o * p e 0 - o * p i 0) * hc
  · refine mul_right_cancel₀ (show o * p i 0 - o * p f 0 ≠ 0 by linarith) ?_
    linear_combination -(o * p i 0 - o * p g 0) * hi - (o * p e 0 - o * p i 0) * hc
  · exact absurd ci H.ol.ne'
  · exact absurd rfl i1

/-- **`g` rests.** -/
theorem SixGoalHiddenPlaces.closest (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) {y : P} (G : FiveGoalGo m o p e z h y) :
    SeesOpaque p g f ∧ q g = p g := by
  have hp := V.hp
  have xf := B.xf
  have a1 := H.hg
  have a2 := H.gl
  have a3 := H.lk
  have a4 := H.ke
  have eg : g ≠ e := fun h => by have := a2.trans (a3.trans a4); rw [h] at this; exact lt_irrefl _ this
  have lg := B.low g (B.nz a1) eg
  have sf : SeesOpaque p g f := by
    by_contra hno
    obtain ⟨i, i1, i2, x1, x2, -, -, t, t0, t1, e1⟩ := sixGoalHidden_hider (o := o) hp (by linarith) hno
    rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
    · nlinarith [mul_pos t0 (sub_pos.2 B.lf), mul_pos (sub_pos.2 t1) (sub_pos.2 lg)]
    · exact absurd rfl i2
    · exact absurd rfl i1
    all_goals linarith
  exact ⟨sf, sixGoalHidden_between B V ho H.le a1 eg sf (sixGoalHidden_chord (e := e) (z := z) hp (sixGoalHidden_none hp H.le G) ho H.cg.le (by rw [H.le]; simp) eg)⟩

/-- **`k` rests, or it is on the line of `e`, `l` and `f` and slides outwards along the circle.** -/
theorem SixGoalHiddenPlaces.second (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) {y : P} (G : FiveGoalGo m o p e z h y)
    (hh : o * p h 0 ≤ o * p k 0) : q k = p k ∨ ((o * p k 0 - o * p l 0) * (p k 1 - p f 1) = (p k 1 - p l 1) * (o * p k 0 - o * p f 0) ∧
      (p z 1 - q k 1) ^ 2 = (o * q k 0 - o * p z 0) * (o * p e 0 - o * q k 0) ∧ p k 1 < q k 1 ∧ o * p k 0 < o * q k 0 ∧ o * q k 0 < o * p e 0) := by
  have hp := V.hp
  have xf := B.xf
  have xe := B.xe
  have a1 := H.hg
  have a2 := H.gl
  have a3 := H.lk
  have a4 := H.ke
  have hk := H.hk
  have x1 := G.x1
  have x2 := G.x2
  have ke : k ≠ e := fun h => by rw [h] at a4; exact lt_irrefl _ a4
  have lk := B.low k (B.nz hk) ke
  have N := sixGoalHidden_none hp H.le G
  have se : SeesOpaque p k e := sixGoalHidden_chord (e := e) (z := z) hp N ho H.ck.le (by rw [H.le]; simp) ke
  have sz : SeesOpaque p k z := sixGoalHidden_chord (e := e) (z := z) hp N ho H.ck.le (by simp) (B.nz hk)
  by_cases sf : SeesOpaque p k f
  · exact Or.inl (sixGoalHidden_between B V ho H.le hk ke sf se)
  by_cases hσ : k ∈ τ
  swap
  · exact Or.inl (V.round.idle k hσ)
  -- who hides `f`
  have hw : (o * p k 0 - o * p l 0) * (p k 1 - p f 1) = (p k 1 - p l 1) * (o * p k 0 - o * p f 0) := by
    obtain ⟨i, i1, i2, y1, y2, -, hi, t, t0, t1, e1⟩ := sixGoalHidden_hider (o := o) hp (by linarith) sf
    rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
    · nlinarith [mul_pos t0 (sub_pos.2 B.lf), mul_pos (sub_pos.2 t1) (sub_pos.2 lk)]
    · exact absurd rfl i2
    · exact absurd (by linear_combination -hi) (H.off B ho hp G)
    · exact absurd rfl i1
    · exact hi
    · linarith
  have sl : SeesOpaque p k l := by
    by_contra hno
    obtain ⟨i, i1, i2, y1, y2, -⟩ := sixGoalHidden_hider hp a3 hno
    rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · exact absurd rfl i1
    · exact absurd rfl i2
    · linarith
  have ll : p l 1 < p z 1 := B.low l (B.nz H.hl) fun h => by rw [h] at a3; linarith
  obtain ⟨n1, n2⟩ := B.mid ho ke (B.nf hk)
  obtain ⟨a, c, K, -⟩ := fiveGoal_turn (col := col) V.ch hp V.hb V.hs n1 n2 hσ ho
  have ce : c = e := fiveGoal_hull_outer K B.he ke.symm se
  have az : a = z := by
    by_contra hne
    by_cases af : a = f
    · exact sf (af ▸ K.sa)
    · have h1 := B.one a hne af
      rcases K.left z (B.nz hk).symm sz with h2 | ⟨h2, -⟩
      · linarith
      · rw [h2] at h1; exact lt_irrefl _ h1
  rw [ce, az] at K
  obtain ⟨-, -, T⟩ := sixGoalHidden_turn (col := col) V.ch hp V.hs n1 n2 hσ ho K H.le.symm xe lk
  rw [← V.eq] at T
  rcases T H.ck ⟨l, fun h => by rw [h] at a3; exact lt_irrefl _ a3, sl, ll, H.ol⟩ with T | ⟨t1, t2, -, t4, t5⟩
  · exact Or.inl T
  · refine Or.inr ⟨hw, t1, t2, t4 (by linarith), ?_⟩
    have := (fiveGoal_abs ho (t5 e fun h => by rw [h] at a4; exact lt_irrefl _ a4) a4).1
    linarith

/-- **`l` moves less than a third of the way to `g` and to `k`, and stays lower than `k`.** -/
theorem SixGoalHiddenPlaces.outside (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) {y : P} (G : FiveGoalGo m o p e z h y) :
    p l 1 < p k 1 ∧ o * p g 0 < o * q l 0 ∧ o * q l 0 < o * p k 0 ∧ q l 1 < p k 1 := by
  have hp := V.hp
  have xf := B.xf
  have xe := B.xe
  have a1 := H.hg
  have a2 := H.gl
  have a3 := H.lk
  have a4 := H.ke
  have hk := H.hk
  have hl := H.hl
  have ne : ∀ {x y : Fin n}, o * p x 0 < o * p y 0 → x ≠ y := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have lk := B.low k (B.nz hk) (ne a4)
  have lle : l ≠ e := ne (a3.trans a4)
  have ll := B.low l (B.nz hl) lle
  have low : p l 1 < p k 1 := by
    have h1 := H.line
    by_contra hno
    nlinarith [mul_pos (sub_pos.2 a3) (sub_pos.2 lk), mul_nonneg (sub_nonneg.2 (not_lt.1 hno)) (sub_pos.2 a4).le]
  -- `l` sees `k`, and not `e`
  have sk : SeesOpaque p l k := by
    refine StageInside.sees_symm ?_
    by_contra hno
    obtain ⟨i, i1, i2, y1, y2, -⟩ := sixGoalHidden_hider hp a3 hno
    rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · exact absurd rfl i1
    · exact absurd rfl i2
    · linarith
  have se : ¬ SeesOpaque p l e := fun h => by
    have := G.circ l lle (StageInside.sees_symm h)
    rw [H.le] at this
    exact H.ol.ne' this
  have K := kind_step (col := col) (τ := τ) V.ch hp V.hs l
  rw [← V.eq] at K
  have short : ∀ r, p r 0 ≠ p l 0 → |q l 0 - p l 0| < |p r 0 - p l 0| / 3 := by
    rcases sixGoalFour_kind ho K with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨A, C, Q, -⟩
    · exact h
    · linarith [h e]
    · linarith [h z]
    exfalso
    -- `l` sees `z` or `f`
    obtain ⟨v, vl, sv, xv, hv⟩ : ∃ v, v ≠ l ∧ SeesOpaque p l v ∧ o * p v 0 ≤ o * p z 0 ∧ (v = z ∨ v = f) := by
      by_cases s1 : SeesOpaque p l z
      · exact ⟨z, ne hl, s1, le_rfl, Or.inl rfl⟩
      by_cases s2 : SeesOpaque p l f
      · exact ⟨f, ne (xf.trans hl), s2, xf.le, Or.inr rfl⟩
      exfalso
      obtain ⟨i, i1, i2, y1, y2, -, hi, -⟩ := sixGoalHidden_hider hp hl s1
      obtain ⟨i', i1', i2', y1', y2', -, hi', t, t0, t1, e1⟩ := sixGoalHidden_hider hp (xf.trans hl) s2
      have ig : i = g := by
        rcases H.all i with h | h | h | h | h | h
        · exact absurd h i2
        · rw [h] at y1; linarith
        · exact h
        · rw [h] at y2; linarith
        · exact absurd h i1
        · rw [h] at y2; linarith
      have ig' : i' = g := by
        rcases H.all i' with h | h | h | h | h | h
        · rw [h] at e1; nlinarith [mul_pos t0 (sub_pos.2 B.lf), mul_pos (sub_pos.2 t1) (sub_pos.2 ll)]
        · exact absurd h i2'
        · exact h
        · rw [h] at y2'; linarith
        · exact absurd h i1'
        · rw [h] at y2'; linarith
      rw [ig] at hi
      rw [ig'] at hi'
      have h1 : (p l 1 - p g 1) * (o * p z 0 - o * p f 0) = (o * p l 0 - o * p g 0) * (p z 1 - p f 1) := by linear_combination hi - hi'
      have h2 : 0 < (o * p l 0 - o * p g 0) * (p z 1 - p f 1) := mul_pos (sub_pos.2 a2) (sub_pos.2 B.lf)
      have h3 : 0 < p l 1 - p g 1 := by
        rw [← h1] at h2; exact (pos_iff_pos_of_mul_pos h2).2 (sub_pos.2 xf)
      nlinarith [mul_pos (sub_pos.2 a2) (sub_pos.2 ll), mul_pos h3 (sub_pos.2 hl)]
    have r1 := (Q.range (Or.inr ⟨vl, sv⟩)).1
    have r2 := (Q.range (Or.inl rfl)).2
    rcases lt_or_eq_of_le (r1.trans xv) with h1 | h1
    · exact sixGoalPassing_above hp Q (ne hl) h1 (hl.trans_le r2) (B.top A)
    have Az : A = z := by
      by_contra hne
      exact sixGoalFour_col B.one B.xf A hne (by rcases ho with rfl | rfl <;> linarith)
    have on := Q.on l (Or.inl rfl)
    have lev := Q.lev
    have ab := Q.ab
    rw [Az] at on lev ab
    have Ce : C = e := by
      by_contra hne
      exact (B.low C (B.nz ab) hne).ne lev.symm
    rw [Ce] at on
    exact H.ol.ne' on
  have t1 := (fiveGoal_abs (fiveInside_neg ho) (short g fun h => by rw [h] at a2; exact lt_irrefl _ a2) (by linarith)).1
  have t2 := (fiveGoal_abs ho (short k fun h => by rw [h] at a3; exact lt_irrefl _ a3) a3).1
  refine ⟨low, by linarith, by linarith, ?_⟩
  by_cases hσ : l ∈ τ
  swap
  · rw [V.round.idle l hσ]; exact low
  obtain ⟨n1, n2⟩ := B.mid ho lle (B.nf hl)
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) V.ch hp V.hb V.hs n1 n2 hσ ho
  rw [← V.eq] at hK
  have ck : c = k := by
    rcases K.right k (ne a3).symm sk with h1 | ⟨h1, -⟩
    · exfalso
      rcases H.all c with h | h | h | h | h | h
      · rw [h] at h1; linarith
      · rw [h] at h1; linarith
      · rw [h] at h1; linarith
      · rw [h] at h1; exact lt_irrefl _ h1
      · rw [h] at h1; linarith
      · exact se (h ▸ K.sb)
    · rcases H.all c with h | h | h | h | h | h
      · rw [h] at h1; rw [h1] at hk; exact absurd hk (lt_irrefl _)
      · rw [h] at h1; rw [h1] at hk; exact absurd hk (not_lt.2 xf.le)
      · rw [h] at h1; have := a2.trans a3; rw [h1] at this; exact absurd this (lt_irrefl _)
      · exact h
      · rw [h] at h1; rw [h1] at a3; exact absurd a3 (lt_irrefl _)
      · rw [h] at h1; rw [h1] at a4; exact absurd a4 (lt_irrefl _)
  rw [ck] at hK
  rcases hK with ⟨S, -⟩ | ⟨S, -⟩ | ⟨h, -⟩ | ⟨h1, -, h2, -⟩
  · exact S.1.trans low
  · exact S.1.trans low
  · rw [h]; exact low
  · rw [← h1]; exact h2

end First

/-! ## After such a departure -/

section After

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f g h i j k l w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

theorem sixGoalHidden_half {x y W : ℝ} (W0 : 0 < W) (h : y ^ 2 = x * (W - x)) : y ≤ W / 2 := by
  by_contra hno
  nlinarith [sq_nonneg (2 * x - W), not_le.1 hno]

/-- The same for the coordinates: `(x, y)`, `(x', y')` on the circle, both above the line through the end and `(-F, D)`. -/
theorem sixGoalHidden_two {x y x' y' F D W : ℝ} (W0 : 0 < W) (F0 : 0 < F) (y0 : 0 < y) (y0' : 0 < y') (xW : x < W) (xW' : x' < W) (h : y ^ 2 = x * (W - x)) (h' : y' ^ 2 = x' * (W - x')) (hne : x ≠ x')
    (u1 : 0 < D * (W - x) - y * (W + F)) (u2 : 0 < D * (W - x') - y' * (W + F)) : (x' + F) * (D - y) ≠ (D - y') * (x + F) := fun hc => by
  have P0 : 0 < W - x := by linarith
  have P0' : 0 < W - x' := by linarith
  have WF : 0 < W + F := by linarith
  have e1 : ∀ {x y : ℝ}, 0 < W - x → y ^ 2 = x * (W - x) → (W - x) * (1 + (y / (W - x)) ^ 2) = W := fun {x y} h0 h => by
    rw [div_pow, h]; field_simp; ring
  refine sixGoalHidden_secant (u := D / (W + F)) W0 F0 (div_pos y0 P0) (div_pos y0' P0') (fun h1 => ?_) (e1 P0 h) (e1 P0' h') ((div_lt_div_iff₀ P0 WF).2 (by linarith)) ((div_lt_div_iff₀ P0' WF).2 (by linarith)) ?_
  · have h2 := e1 P0 h
    rw [h1] at h2
    have h3 := mul_right_cancel₀ (show (1 + (y' / (W - x')) ^ 2) ≠ 0 by positivity) (h2.trans (e1 P0' h').symm)
    exact hne (by linarith)
  · rw [div_mul_cancel₀ _ P0.ne', div_mul_cancel₀ _ P0'.ne', div_mul_cancel₀ _ WF.ne']
    linear_combination hc

/-- Above (`> 0`) or below (`< 0`) the line through the old place of `e` and `f`. -/
def sixGoalHiddenLine (o : ℝ) (p : Config n) (z f e : Fin n) (y : P) : ℝ := (p z 1 - p f 1) * (o * p e 0 - o * y 0) - (p z 1 - y 1) * (o * p e 0 - o * p f 0)

/-- **The slide of `k`: `f` is lower than everybody of the side, and `l` rests.** -/
theorem SixGoalHiddenPlaces.depth (H : SixGoalHiddenPlaces o p z f e g k l) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1)
    (G : FiveGoalGo m o p e z h (q e)) (hh : o * p h 0 ≤ o * p k 0) (rg : q g = p g) (hf : q f = p f) (cl : (p z 1 - q e 1) ^ 2 = (o * q e 0 - o * p z 0) * (o * p e 0 - o * q e 0))
    (c1 : (p z 1 - q k 1) ^ 2 = (o * q k 0 - o * p z 0) * (o * p e 0 - o * q k 0)) (kz : q k 1 < p z 1) (up : p k 1 < q k 1) (right : o * p k 0 < o * q k 0) (c4 : o * q k 0 < o * p e 0)
    (line : (o * p k 0 - o * p l 0) * (p k 1 - p f 1) = (p k 1 - p l 1) * (o * p k 0 - o * p f 0)) (xfq : o * q f 0 < o * q z 0) (side : ∀ i, i ≠ z → i ≠ f → o * q z 0 < o * q i 0)
    (back : ∀ i, o * q z 0 < o * q i 0 → i = g ∨ i = k ∨ i = l ∨ i = e) (top' : ∀ i, q i 1 ≤ q z 1) : (q l = p l ∧ p f 1 < p l 1) ∧ p f 1 < p g 1 ∧ p f 1 < q e 1 ∧ p f 1 < q k 1 ∧
    (o * p e 0 - o * p k 0) * (p z 1 - p f 1) = (p z 1 - p k 1) * (o * p e 0 - o * p f 0) := by
  have hp := V.hp
  have xf := B.xf
  have xe := B.xe
  have a1 := H.hg
  have a2 := H.gl
  have a3 := H.lk
  have a4 := H.ke
  have hk := H.hk
  have hl := H.hl
  have x1 := G.x1
  have x2 := G.x2
  have ne : ∀ {x y : Fin n}, o * p x 0 < o * p y 0 → x ≠ y := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have dep := G.dep
  rw [H.le] at dep
  obtain ⟨l1, -, -, -⟩ := H.outside B V ho G
  have eg : g ≠ e := ne (a2.trans (a3.trans a4))
  have lg := B.low g (B.nz a1) eg
  have lk := B.low k (B.nz hk) (ne a4)
  have line' := H.line
  -- the depth of `f`
  have fl' : p f 1 < p l 1 := by
    have h1 := mul_pos (sub_pos.2 l1) (show 0 < o * p k 0 - o * p f 0 by linarith)
    by_contra hno
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hno)) (sub_pos.2 a3).le, mul_pos (sub_pos.2 l1) (sub_pos.2 (xf.trans hl))]
  have ekf : (o * p e 0 - o * p k 0) * (p z 1 - p f 1) = (p z 1 - p k 1) * (o * p e 0 - o * p f 0) := by
    refine mul_right_cancel₀ (sub_pos.2 a3).ne' ?_
    linear_combination (o * p k 0 - o * p f 0) * line' + (o * p e 0 - o * p k 0) * line
  have deep : 2 * (o * p k 0 - o * p z 0) ≤ p z 1 - p f 1 := by
    have h1 : 0 < o * p e 0 - o * p f 0 := by linarith
    refine sixGoalTops_hidden (b := o * p e 0 - o * p k 0) (c := o * p z 0 - o * p f 0) (t := (o * p e 0 - o * p k 0) / (o * p e 0 - o * p f 0)) (by linarith) (by linarith) (by linarith) (sub_pos.2 B.lf) ?_ ?_
    · rw [show o * p k 0 - o * p z 0 + (o * p e 0 - o * p k 0) + (o * p z 0 - o * p f 0) = o * p e 0 - o * p f 0 by ring, div_mul_cancel₀ _ h1.ne']
    · rw [← H.ck]; congr 1
      rw [div_mul_eq_mul_div, ekf, mul_div_cancel_right₀ _ h1.ne']
  have fg : p f 1 < p g 1 := by linarith [sixGoalHidden_half (W := o * p e 0 - o * p z 0) (by linarith) (x := o * p g 0 - o * p z 0) (y := p z 1 - p g 1) (by rw [H.cg]; ring)]
  have fe : p f 1 < q e 1 := by linarith [sixGoalHidden_half (W := o * p e 0 - o * p z 0) (by linarith) (x := o * q e 0 - o * p z 0) (y := p z 1 - q e 1) (by rw [cl]; ring)]
  have ff : p f 1 < q k 1 := by linarith
  -- `l` rests
  have sl : SeesOpaque p l f := by
    by_contra hno
    obtain ⟨i, i1, i2, y1, y2, -, hi, t, t0, t1, e1⟩ := sixGoalHidden_hider (o := o) hp (by linarith) hno
    rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
    · nlinarith [mul_pos t0 (sub_pos.2 B.lf), mul_pos (sub_pos.2 t1) (show 0 < p i 1 - p l 1 by linarith)]
    · exact absurd rfl i2
    · refine H.off B ho hp G (mul_right_cancel₀ (show o * p l 0 - o * p f 0 ≠ 0 by linarith) ?_)
      linear_combination -(o * p k 0 - o * p f 0) * hi - (o * p i 0 - o * p f 0) * line
    · linarith
    · exact absurd rfl i1
    · linarith
  have rl : q l = p l := sixGoalHidden_rest B V ho hl (ne (a3.trans a4)) sl fl'
  exact ⟨⟨rl, fl'⟩, fg, fe, ff, ekf⟩

/-- **The slide of `k`: the side about the line through the old place of `e` and `f`.** -/
theorem SixGoalHiddenPlaces.signs (H : SixGoalHiddenPlaces o p z f e g k l) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1)
    (G : FiveGoalGo m o p e z h (q e)) (hh : o * p h 0 ≤ o * p k 0) (rg : q g = p g) (hf : q f = p f) (cl : (p z 1 - q e 1) ^ 2 = (o * q e 0 - o * p z 0) * (o * p e 0 - o * q e 0))
    (c1 : (p z 1 - q k 1) ^ 2 = (o * q k 0 - o * p z 0) * (o * p e 0 - o * q k 0)) (kz : q k 1 < p z 1) (up : p k 1 < q k 1) (right : o * p k 0 < o * q k 0) (c4 : o * q k 0 < o * p e 0)
    (line : (o * p k 0 - o * p l 0) * (p k 1 - p f 1) = (p k 1 - p l 1) * (o * p k 0 - o * p f 0)) (xfq : o * q f 0 < o * q z 0) (side : ∀ i, i ≠ z → i ≠ f → o * q z 0 < o * q i 0)
    (back : ∀ i, o * q z 0 < o * q i 0 → i = g ∨ i = k ∨ i = l ∨ i = e) (top' : ∀ i, q i 1 ≤ q z 1) : 0 < sixGoalHiddenLine o p z f e (q g) ∧ 0 < sixGoalHiddenLine o p z f e (q e) ∧ sixGoalHiddenLine o p z f e (q l) = 0 ∧ sixGoalHiddenLine o p z f e (q k) < 0 := by
  obtain ⟨⟨rl, -⟩, -, -, -, ekf⟩ := H.depth B V ho G hh rg hf cl c1 kz up right c4 line xfq side back top'
  have a1 := H.hg
  have a2 := H.gl
  have a3 := H.lk
  have a4 := H.ke
  have hk := H.hk
  have xf := B.xf
  have x1 := G.x1
  have x2 := G.x2
  have line' := H.line
  have ne : k ≠ e := fun h => by rw [h] at a4; exact lt_irrefl _ a4
  have lk := B.low k (B.nz hk) ne
  have D0 := sub_pos.2 B.lf
  have kW : 0 < o * p e 0 - o * p k 0 := by linarith
  have WF : 0 < o * p e 0 - o * p f 0 := by linarith
  have above : ∀ y : P, o * p z 0 < o * y 0 → o * y 0 < o * p k 0 → (p z 1 - y 1) ^ 2 = (o * y 0 - o * p z 0) * (o * p e 0 - o * y 0) → 0 < sixGoalHiddenLine o p z f e y := fun y x0 xk h => by
    have h1 := sixGoalHidden_above (W := o * p e 0 - o * p z 0) (x := o * y 0 - o * p z 0) (a := o * p k 0 - o * p z 0) (y := p z 1 - y 1) (by linarith) (by linarith) (by linarith) (sub_pos.2 lk) (by rw [h]; ring) (by rw [H.ck]; ring)
    have h2 : sixGoalHiddenLine o p z f e y * (o * p e 0 - o * p k 0) = (o * p e 0 - o * p f 0) * ((p z 1 - p k 1) * (o * p e 0 - o * y 0) - (p z 1 - y 1) * (o * p e 0 - o * p k 0)) := by
      unfold sixGoalHiddenLine; linear_combination (o * p e 0 - o * y 0) * ekf
    have h3 : 0 < (o * p e 0 - o * p f 0) * ((p z 1 - p k 1) * (o * p e 0 - o * y 0) - (p z 1 - y 1) * (o * p e 0 - o * p k 0)) := mul_pos WF (by linarith)
    rw [← h2] at h3
    exact (pos_iff_pos_of_mul_pos h3).2 kW
  refine ⟨by rw [rg]; exact above _ a1 (by linarith) H.cg, above _ (by linarith) (by linarith) cl, ?_, ?_⟩
  · rw [rl]
    refine mul_right_cancel₀ kW.ne' ?_
    unfold sixGoalHiddenLine
    linear_combination (o * p e 0 - o * p l 0) * ekf - (o * p e 0 - o * p f 0) * line'
  · have h1 := sixGoalHidden_above (W := o * p e 0 - o * p z 0) (x := o * p k 0 - o * p z 0) (a := o * q k 0 - o * p z 0) (y := p z 1 - p k 1) (d := p z 1 - q k 1) (by linarith) (by linarith) (by linarith) (sub_pos.2 kz)
      (by rw [H.ck]; ring) (by rw [c1]; ring)
    have h2 : sixGoalHiddenLine o p z f e (q k) * (o * p e 0 - o * p k 0) = -((o * p e 0 - o * p f 0) * ((p z 1 - q k 1) * (o * p e 0 - o * p k 0) - (p z 1 - p k 1) * (o * p e 0 - o * q k 0))) := by
      unfold sixGoalHiddenLine; linear_combination (o * p e 0 - o * q k 0) * ekf
    have h3 : 0 < (o * p e 0 - o * p f 0) * ((p z 1 - q k 1) * (o * p e 0 - o * p k 0) - (p z 1 - p k 1) * (o * p e 0 - o * q k 0)) := mul_pos WF (by linarith)
    refine neg_of_neg_pos ?_
    have h4 : 0 < -sixGoalHiddenLine o p z f e (q k) * (o * p e 0 - o * p k 0) := by rw [neg_mul, h2, neg_neg]; exact h3
    exact (pos_iff_pos_of_mul_pos h4).2 kW

/-- `g` and `e` do not hide `f` from each other. -/
theorem SixGoalHiddenPlaces.apart (H : SixGoalHiddenPlaces o p z f e g k l) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1)
    (G : FiveGoalGo m o p e z h (q e)) (hh : o * p h 0 ≤ o * p k 0) (rg : q g = p g) (hf : q f = p f) (cl : (p z 1 - q e 1) ^ 2 = (o * q e 0 - o * p z 0) * (o * p e 0 - o * q e 0))
    (c1 : (p z 1 - q k 1) ^ 2 = (o * q k 0 - o * p z 0) * (o * p e 0 - o * q k 0)) (kz : q k 1 < p z 1) (up : p k 1 < q k 1) (right : o * p k 0 < o * q k 0) (c4 : o * q k 0 < o * p e 0)
    (line : (o * p k 0 - o * p l 0) * (p k 1 - p f 1) = (p k 1 - p l 1) * (o * p k 0 - o * p f 0)) (xfq : o * q f 0 < o * q z 0) (side : ∀ i, i ≠ z → i ≠ f → o * q z 0 < o * q i 0)
    (back : ∀ i, o * q z 0 < o * q i 0 → i = g ∨ i = k ∨ i = l ∨ i = e) (top' : ∀ i, q i 1 ≤ q z 1) {a b : Fin n} (hab : (a = g ∧ b = e) ∨ (a = e ∧ b = g)) (hne : o * q a 0 ≠ o * q b 0) :
    (o * q a 0 - o * q b 0) * (q a 1 - p f 1) ≠ (q a 1 - q b 1) * (o * q a 0 - o * p f 0) := fun hc => by
  obtain ⟨Lg, Le, -, -⟩ := H.signs B V ho G hh rg hf cl c1 kz up right c4 line xfq side back top'
  have a1 := H.hg
  have a2 := H.gl
  have a3 := H.lk
  have a4 := H.ke
  have xf := B.xf
  have xe := B.xe
  have x1 := G.x1
  have x2 := G.x2
  have dep := G.dep
  rw [H.le] at dep
  have lg := B.low g (B.nz a1) fun h => by have := a2.trans (a3.trans a4); rw [h] at this; exact lt_irrefl _ this
  have cq : ∀ i, i = g ∨ i = e → 0 < p z 1 - q i 1 ∧ o * q i 0 < o * p e 0 ∧ (p z 1 - q i 1) ^ 2 = (o * q i 0 - o * p z 0) * (o * p e 0 - o * q i 0) ∧ 0 < sixGoalHiddenLine o p z f e (q i) := by
    rintro i (h | h)
    · rw [h]; exact ⟨by rw [rg]; linarith, by rw [rg]; linarith, by rw [rg]; exact H.cg, Lg⟩
    · rw [h]; exact ⟨by linarith, by linarith, cl, Le⟩
  obtain ⟨b2, b3, b4, b5⟩ := cq a (hab.imp And.left And.left)
  obtain ⟨d2, d3, d4, d5⟩ := cq b (hab.symm.imp And.right And.right)
  unfold sixGoalHiddenLine at b5 d5
  refine sixGoalHidden_two (x := o * q a 0 - o * p z 0) (y := p z 1 - q a 1) (x' := o * q b 0 - o * p z 0) (y' := p z 1 - q b 1) (F := o * p z 0 - o * p f 0) (D := p z 1 - p f 1) (W := o * p e 0 - o * p z 0) (by linarith) (by linarith) b2 d2 (by linarith) (by linarith)
    (by rw [b4]; ring) (by rw [d4]; ring) (fun h => hne (by linarith)) (by linarith) (by linarith) ?_
  linear_combination -hc

/-- **After the slide of `k` everybody of the side sees `f` and is higher than `f`.** -/
theorem SixGoalHiddenPlaces.sight (H : SixGoalHiddenPlaces o p z f e g k l) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1)
    (G : FiveGoalGo m o p e z h (q e)) (hh : o * p h 0 ≤ o * p k 0) (rg : q g = p g) (hf : q f = p f) (cl : (p z 1 - q e 1) ^ 2 = (o * q e 0 - o * p z 0) * (o * p e 0 - o * q e 0))
    (c1 : (p z 1 - q k 1) ^ 2 = (o * q k 0 - o * p z 0) * (o * p e 0 - o * q k 0)) (kz : q k 1 < p z 1) (up : p k 1 < q k 1) (right : o * p k 0 < o * q k 0) (c4 : o * q k 0 < o * p e 0)
    (line : (o * p k 0 - o * p l 0) * (p k 1 - p f 1) = (p k 1 - p l 1) * (o * p k 0 - o * p f 0)) (xfq : o * q f 0 < o * q z 0) (side : ∀ i, i ≠ z → i ≠ f → o * q z 0 < o * q i 0)
    (back : ∀ i, o * q z 0 < o * q i 0 → i = g ∨ i = k ∨ i = l ∨ i = e) (top' : ∀ i, q i 1 ≤ q z 1) : ∀ i, o * q z 0 < o * q i 0 → SeesOpaque q i f ∧ q f 1 < q i 1 := by
  obtain ⟨⟨rl, fl'⟩, fg, fe, ff, -⟩ := H.depth B V ho G hh rg hf cl c1 kz up right c4 line xfq side back top'
  obtain ⟨Lg, Le, Ll, Lk⟩ := H.signs B V ho G hh rg hf cl c1 kz up right c4 line xfq side back top'
  have ap := fun a b => H.apart (a := a) (b := b) B V ho G hh rg hf cl c1 kz up right c4 line xfq side back top'
  intro i hi
  have hfi : q f 1 < q i 1 := by
    rw [hf]
    rcases back i hi with h | h | h | h <;> rw [h]
    · rw [rg]; exact fg
    · exact ff
    · rw [rl]; exact fl'
    · exact fe
  refine ⟨?_, hfi⟩
  by_contra hno
  obtain ⟨j, j1, j2, y1, y2, -, hj, t, t0, t1, e1⟩ := sixGoalHidden_hider (o := o) V.hq (xfq.trans hi) hno
  have jz : j ≠ z := fun h => by
    rw [h] at e1
    have := top' i
    nlinarith [mul_pos t0 (sub_pos.2 hfi)]
  have e0 : o * q i 0 - o * q j 0 = t * (o * q i 0 - o * q f 0) := by
    refine mul_right_cancel₀ (sub_pos.2 hfi).ne' ?_
    rw [hj, e1]; ring
  rw [hf] at e0 e1 hj
  have hLL : sixGoalHiddenLine o p z f e (q j) = (1 - t) * sixGoalHiddenLine o p z f e (q i) := by
    unfold sixGoalHiddenLine
    linear_combination (p z 1 - p f 1) * e0 - (o * p e 0 - o * p f 0) * e1
  have t1' : 0 < 1 - t := by linarith
  rcases back i hi with h | h | h | h <;> rcases back j (side j jz j2) with h' | h' | h' | h'
  · exact j1 (h'.trans h.symm)
  · rw [h, h'] at hLL; linarith [mul_pos t1' Lg]
  · rw [h, h'] at hLL; linarith [mul_pos t1' Lg]
  · exact ap i j (Or.inl ⟨h, h'⟩) y2.ne' hj
  · rw [h, h'] at hLL; linarith [mul_neg_of_pos_of_neg t1' Lk]
  · exact j1 (h'.trans h.symm)
  · rw [h, h'] at hLL; linarith [mul_neg_of_pos_of_neg t1' Lk]
  · rw [h, h'] at hLL; linarith [mul_neg_of_pos_of_neg t1' Lk]
  · rw [h, h', Ll, mul_zero] at hLL; linarith
  · rw [h, h', Ll, mul_zero] at hLL; linarith
  · exact j1 (h'.trans h.symm)
  · rw [h, h', Ll, mul_zero] at hLL; linarith
  · exact ap i j (Or.inr ⟨h, h'⟩) y2.ne' hj
  · rw [h, h'] at hLL; linarith [mul_pos t1' Le]
  · rw [h, h'] at hLL; linarith [mul_pos t1' Le]
  · exact j1 (h'.trans h.symm)

set_option maxHeartbeats 1000000 in
/-- **After a departure with `g` on the circle and closer than the hidden robot `l`**: the setting with a marker, or the still state, or `f` is on the level of `z`, or an end is alone on top. -/
theorem SixGoalHiddenPlaces.leave (H : SixGoalHiddenPlaces o p z f e g k l) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1)
    (G : FiveGoalGo m o p e z h (q e)) : (∃ e' g', SixGoalHiddenStill o q z f e' g') ∨ SixGoalFourDead o q z f := by
  have hp := V.hp
  have xf := B.xf
  have xe := B.xe
  have a1 := H.hg
  have a2 := H.gl
  have a3 := H.lk
  have a4 := H.ke
  have hk := H.hk
  have hl := H.hl
  have x1 := G.x1
  have x2 := G.x2
  have ho' := fiveInside_neg ho
  have ne : ∀ {x y : Fin n}, o * p x 0 < o * p y 0 → x ≠ y := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have N := sixGoalHidden_none hp H.le G
  have ch := sixGoalHidden_heir H.le G.heir
  have hhk : o * p h 0 ≤ o * p k 0 ∧ o * p g 0 ≤ o * p h 0 := by
    rcases H.all h with h' | h' | h' | h' | h' | h' <;> rw [h'] at ch x2 ⊢
    · linarith
    · linarith
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact absurd ch H.ol.ne'
    · exact absurd h' G.he
  have xh : o * p h 0 - o * p z 0 < 3 / 4 * (o * p e 0 - o * p z 0) := by
    obtain ⟨-, c1, -⟩ := fiveFourWhole_cos G.hm
    obtain ⟨g1, -⟩ := G.heir
    unfold fiveFarWidth at g1
    nlinarith [mul_lt_mul_of_pos_left c1 (show 0 < o * p e 0 - o * p z 0 by linarith)]
  have cl := B.land V ho H.le G
  obtain ⟨sg, rg⟩ := H.closest B V ho G
  obtain ⟨l1, l2, l3, l4⟩ := H.outside B V ho G
  have K := H.second B V ho G hhk.1
  have eg : g ≠ e := ne (a2.trans (a3.trans a4))
  have lg := B.low g (B.nz a1) eg
  have lk := B.low k (B.nz hk) (ne a4)
  -- `k` after the round
  have ck : (p z 1 - q k 1) ^ 2 = (o * q k 0 - o * p z 0) * (o * p e 0 - o * q k 0) ∧ p k 1 ≤ q k 1 ∧ o * p k 0 ≤ o * q k 0 ∧ o * q k 0 < o * p e 0 := by
    rcases K with h | ⟨-, h1, h2, h3, h4⟩
    · rw [h]; exact ⟨H.ck, le_rfl, le_rfl, a4⟩
    · exact ⟨h1, h2.le, h3.le, h4⟩
  obtain ⟨c1, c2, c3, c4⟩ := ck
  have kz : q k 1 < p z 1 := by
    refine lt_of_le_of_ne (by rw [V.eq]; exact sixGoalFewRounds_below V.ch hp V.hb V.hs V.hL B.top k) fun h => ?_
    rw [h] at c1
    have := mul_pos (show 0 < o * q k 0 - o * p z 0 by linarith) (sub_pos.2 c4)
    rw [← c1] at this; simp at this
  -- how far `z` moves
  have Z : q z = p z ∨ (FiveFirstPairSunk p z (q z) ∧ q z ≠ p z) := or_iff_not_imp_left.2 fun hz => ⟨(sixGoalFour_moves V B.top (B.zmid ho).1 (B.zmid ho).2 hz).1, hz⟩
  have near : ∀ i, o * p z 0 < o * p i 0 → 3 * (o * q z 0 - o * p z 0) < o * p i 0 - o * p z 0 ∧ 3 * (p z 1 - q z 1) < o * p i 0 - o * p z 0 := fun i hi => by
    rcases Z with hz | ⟨T, -⟩
    · rw [hz]; constructor <;> linarith
    · obtain ⟨t1, -, t3⟩ := sixGoalSteep_sunk ho T hi
      exact ⟨t1, t3⟩
  have η0 : q z 1 ≤ p z 1 := by
    rcases Z with hz | ⟨T, -⟩
    · rw [hz]
    · exact T.1.le
  obtain ⟨n1, n2⟩ := near g a1
  have dep := G.dep
  rw [H.le] at dep
  have hs := sixGoal_outer V.round V.hb ho' B.hf (sixGoalFour_single V ho B.top B.one xf)
  obtain ⟨of, xf'⟩ := hs
  have xfq : o * q f 0 < o * q z 0 := by
    rcases Z with hz | ⟨T, -⟩
    · rw [hz]; linarith
    · linarith [(sixGoalSteep_sunk ho' T (show -o * p z 0 < -o * p f 0 by linarith)).1]
  have side : ∀ i, i ≠ z → i ≠ f → o * q z 0 < o * q i 0 := fun i h1 h2 => by
    rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
    · rw [rg]; linarith
    · linarith
    · linarith
    · linarith
  have back : ∀ i, o * q z 0 < o * q i 0 → i = g ∨ i = k ∨ i = l ∨ i = e := fun i hi => by
    rcases H.all i with rfl | rfl | h
    · exact absurd hi (lt_irrefl _)
    · exact absurd hi (not_lt.2 xfq.le)
    · exact h
  have oe : Outer o q k := fun i ik => by
    left
    rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · rw [rg]; linarith
    · exact absurd rfl ik
    · linarith
    · linarith
  have kz' : k ≠ z := B.nz hk
  have kf := B.nf hk
  have fz : f ≠ z := ne xf
  -- `g` and `e` are lower than `z`
  have gz : q g 1 < q z 1 := by
    rw [rg]
    have h1 : (o * p g 0 - o * p z 0) ^ 2 < (2 * (p z 1 - p g 1)) ^ 2 := by
      rw [mul_pow, H.cg]
      nlinarith [mul_pos (sub_pos.2 a1) (show 0 < 4 * (o * p e 0 - o * p g 0) - (o * p g 0 - o * p z 0) by linarith)]
    have := lt_of_pow_lt_pow_left₀ 2 (by linarith) h1
    linarith
  have ez : q e 1 < q z 1 := by linarith
  have lkq : q l 1 < q k 1 := by linarith
  -- `f`
  rcases sixGoalHidden_single B V ho with hf | hf
  swap
  · right; right
    rcases Z with hz | ⟨T, hz⟩
    · left
      refine ⟨⟨e, by linarith⟩, side, xfq, by rw [hz, hf], fun i h1 h2 => ?_⟩
      rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact gz
      · rw [hz]; exact kz
      · rw [hz]; linarith
      · exact ez
    · right
      refine ⟨f, ⟨-o, ho', of⟩, fun i h2 => ?_⟩
      rw [hf]
      rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact T.1
      · exact absurd rfl h2
      · linarith
      · exact kz
      · linarith
      · linarith
  have fq : q f 1 < q z 1 := by
    rw [hf]
    rcases Z with hz | ⟨T, -⟩
    · rw [hz]; exact B.lf
    · exact B.hidden hp ho H.le G T
  rcases lt_trichotomy (q z 1) (q k 1) with kt | kt | kt
  · right; right; right
    refine ⟨k, ⟨o, ho, oe⟩, fun i h2 => ?_⟩
    rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kt
    · linarith
    · linarith
    · exact absurd rfl h2
    · exact lkq
    · linarith
  all_goals
    have low : ∀ i, i ≠ z → i ≠ k → q i 1 < q z 1 := fun i h1 h2 => by
      rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · exact fq
      · exact gz
      · exact absurd rfl h2
      · linarith
      · exact ez
    have B' : SixGoalFourBase o q z f k := ⟨oe, by linarith, fun i => by
      by_cases h1 : i = z
      · rw [h1]
      by_cases h2 : i = k
      · rw [h2]; linarith
      exact (low i h1 h2).le, side, xfq, fq, low⟩
    -- the closest robot and its margin
    obtain ⟨g', xg', gk, ord, num⟩ : ∃ g', o * q z 0 < o * q g' 0 ∧ g' ≠ k ∧ (∀ i, o * q z 0 < o * q i 0 → i ≠ g' → o * q g' 0 < o * q i 0) ∧
        SixGoalFourNum (o * q g' 0 - o * q z 0) (q z 1 - q g' 1) (4 * (o * q k 0 - o * q z 0) + 3 * (q z 1 - q k 1)) (q f 1 ≤ q g' 1) := by
      rcases lt_trichotomy (o * q g 0) (o * q e 0) with hh | hh | hh
      · refine ⟨g, side g (B.nz a1) (B.nf a1), ne (a2.trans a3), fun i hi ig => ?_, ?_⟩
        · rcases back i hi with rfl | rfl | rfl | rfl
          · exact absurd rfl ig
          · rw [rg]; linarith
          · rw [rg]; exact l2
          · exact hh
        rw [rg] at hh gz ⊢
        have key := sixGoalFour_start (s := o * p g 0 - o * p z 0) (X := o * q k 0 - o * p z 0) (W := o * p e 0 - o * p z 0) (d := p z 1 - p g 1) (H := p z 1 - q k 1) (η := p z 1 - q z 1)
          (v := o * p g 0 - o * q z 0) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [H.cg]; ring) (by linarith) (by rw [c1]; ring) (by linarith) (by linarith)
          (Or.inl ⟨by linarith, by linarith⟩)
        refine sixGoalFour_num (by linarith) (by linarith) (by linarith) ?_
        convert key using 2 <;> ring
      · exfalso
        rw [rg] at hh
        have h3 := H.cg
        rw [hh, ← cl] at h3
        have := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 h3
        exact eg (V.hq (P_ext (by rw [rg]; rcases ho with rfl | rfl <;> linarith) (by rw [rg]; linarith)))
      · refine ⟨e, side e (B.nz xe) (B.nf xe), (ne a4).symm, fun i hi ie => ?_, ?_⟩
        · rw [rg] at hh
          rcases back i hi with rfl | rfl | rfl | rfl
          · rw [rg]; exact hh
          · linarith
          · linarith
          · exact absurd rfl ie
        have hN := near h (by linarith)
        have key := sixGoalFour_start (s := o * q e 0 - o * p z 0) (X := o * q k 0 - o * p z 0) (W := o * p e 0 - o * p z 0) (d := p z 1 - q e 1) (H := p z 1 - q k 1) (η := p z 1 - q z 1)
          (v := o * q e 0 - o * q z 0) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [cl]; ring) (by linarith) (by rw [c1]; ring) (by linarith) (by linarith)
          (Or.inr ⟨by linarith, by linarith [hN.1], by linarith [hN.2]⟩)
        refine sixGoalFour_num (by linarith) (by linarith) (by linarith) ?_
        convert key using 2 <;> ring
  swap
  · exact Or.inr (Or.inl ⟨k, g', B', xg', gk, ord, _, Or.inl ⟨kt, rfl⟩, num⟩)
  -- `k` has come to the new level of `z`
  left
  have hz : q z ≠ p z := fun h => by rw [h] at kt; exact kz.ne kt.symm
  have hkq : q k ≠ p k := fun h => by
    have sz : SeesOpaque p z k := sixGoalHidden_chord (e := e) (z := z) hp N ho (by simp) H.ck.le kz'.symm
    rcases sixGoalTops_level V B.top (B.zmid ho).1 (B.zmid ho).2 kz' sz with h' | h'
    · exact hz h'
    · rw [h] at kt; exact h' kt
  obtain ⟨line, -, up, right, -⟩ := K.resolve_left hkq
  have qsees := H.sight B V ho G hhk.1 rg hf cl c1 kz up right c4 line xfq side back B'.top
  refine ⟨k, g', B', kt.symm, xg', gk, ord, qsees, ?_⟩
  rw [← kt, sub_self, mul_zero, add_zero] at num
  exact num

end After

/-! ## The round of the first departure, and runs -/

section Rounds

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f g h i j k l w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

/-- **The other case**: some robot `l` of the side is outside the closed disc over `z` and `e`, and no robot of the side in the closed disc is closer to `z` than `l`. -/
def SixGoalHiddenFar (o : ℝ) (p : Config n) (z e : Fin n) : Prop := ∃ l, o * p z 0 < o * p l 0 ∧ (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0) < (p z 1 - p l 1) ^ 2 ∧
  ∀ g, o * p z 0 < o * p g 0 → (p z 1 - p g 1) ^ 2 ≤ (o * p g 0 - o * p z 0) * (o * p e 0 - o * p g 0) → o * p l 0 ≤ o * p g 0

/-- The state from which on no end goes inwards before level ends: the still state, or `SixGoalFourDead`. -/
def SixGoalHiddenDone (o : ℝ) (p : Config n) (z f : Fin n) : Prop := (∃ e g, SixGoalHiddenStill o p z f e g) ∨ SixGoalFourDead o p z f

/-- **After a departure with a robot of the closed disc closer to `z` than all robots outside the disc**, hidden robots or not: the state without departures. -/
theorem sixGoalHidden_leave (n6 : n ≤ 6) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q)
    (near : ¬ SixGoalHiddenFar o p z e) : SixGoalHiddenDone o q z f := by
  by_cases D : SixGoalFourDisc o p z e
  · exact Or.inr (B.leave D V hL' ho hd)
  unfold SixGoalFourDisc at D
  push Not at D
  obtain ⟨l, hl, ol⟩ := D
  unfold SixGoalHiddenFar at near
  push Not at near
  obtain ⟨g, hg, dg, gl⟩ := near l hl ol
  obtain ⟨le, h, G⟩ := B.go V ho hd
  obtain ⟨k, H⟩ := sixGoalHidden_places n6 B V.hp ho le G hg dg hl ol gl
  exact H.leave B V ho G

/-- **In this state no end goes inwards**, for every number of robots. -/
theorem SixGoalHiddenDone.last (H : SixGoalHiddenDone o p z f) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : ¬ Departure p q := by
  rcases H with ⟨e, g, S⟩ | H
  · intro h
    obtain ⟨o', ho', h⟩ := sixGoalTops_departure.1 h
    have split : o' = o ∨ o' = -o := by rcases ho' with rfl | rfl <;> rcases ho with rfl | rfl <;> simp
    rcases split with rfl | rfl
    · exact sixGoalHidden_stays S.base V ho (S.see e S.base.xe).1 h
    · exact sixGoalFour_single V ho S.base.top S.base.one S.base.xf h
  · exact H.last V ho

/-- **The state lasts**, for at most six robots. -/
theorem SixGoalHiddenDone.next (n6 : n ≤ 6) (H : SixGoalHiddenDone o p z f) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) : SixGoalHiddenDone o q z f := by
  rcases H with ⟨e, g, S⟩ | H
  · exact (S.next V hL' ho).imp (fun h => ⟨e, g, h⟩) id
  · exact Or.inr (H.next n6 V hL' ho)

end Rounds

section Runs

variable {n m r T : ℕ} {col : Fin n → Fin m} {e f z : Fin n} {o : ℝ} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}

/-- **From the start alone, with one robot on one side of `z` and up to four on the other**: before level ends there is at most one departure, or the first departure is of the other case, `SixGoalHiddenFar`: a robot outside the disc is at least as close to
`z` as every robot of the side in the closed disc.  All hypotheses are on round `r` and on the program. -/
theorem sixGoalHidden_one (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (B : SixGoalFourBase o (c r) z f e) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    (departures c r T).card ≤ 1 ∨ ∃ k e', r ≤ k ∧ k < T ∧ (∀ i, r ≤ i → i < k → ¬ Departure (c i) (c (i + 1))) ∧ SixGoalFourBase o (c k) z f e' ∧ FiveLosses.DepartsAt o (c k) (c (k + 1)) ∧
      SixGoalHiddenFar o (c k) z e' := by
  by_contra hno
  obtain ⟨many, hno⟩ := not_or.1 hno
  apply many
  have hb := B.broad
  have split : ∀ o' : ℝ, (o' = 1 ∨ o' = -1) → o' = o ∨ o' = -o := fun o' h => by rcases h with rfl | rfl <;> rcases ho with rfl | rfl <;> simp
  have zero : ∀ k, (∀ i, r ≤ i → i < k → ¬ Departure (c i) (c (i + 1))) → (departures c r k).card = 0 := fun k no => by
    rw [Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff.2 fun i hi => no i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2
  have key : ∀ k, r ≤ k → k < T → ((∃ e, SixGoalFourBase o (c k) z f e) ∧ ∀ i, r ≤ i → i < k → ¬ Departure (c i) (c (i + 1))) ∨ (SixGoalHiddenDone o (c k) z f ∧ (departures c r k).card ≤ 1) := by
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
      have h0 := zero k no
      have h3 := (sixGoalTops_more (c := c) h1).1
      by_cases hd : FiveLosses.DepartsAt o (c k) (c (k + 1))
      · exact Or.inr ⟨sixGoalHidden_leave n6 B V hL' ho hd fun far => hno ⟨k, e, h1, by omega, no, B, hd, far⟩, by omega⟩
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
      · exact Or.inr ⟨Or.inr (Or.inr H), by omega⟩
  rcases Nat.lt_or_ge r T with rT | rT
  swap
  · unfold departures
    rw [Finset.Ico_eq_empty_of_le rT]; simp
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  have h1 := sixGoalTops_more (c := c) (show r ≤ k by omega)
  rcases key k (by omega) (by omega) with ⟨-, no⟩ | ⟨H, h0⟩
  · have h0 := zero k no
    omega
  · obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL (k := k) (by omega) (by omega)
    rw [h1.2 (H.last V ho)]; exact h0

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalHidden
