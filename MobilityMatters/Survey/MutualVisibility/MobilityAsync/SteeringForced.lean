module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsyncModel
public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayerGeometry

@[expose] public section

/-!
# Is steering to a half-turn about a dead robot unavoidable?  No: let the centre hop first

Hub task 7008, a design.  Source of the row: [Pramanick2026Mutual], publisher PDF, pp. 470-486;
Theorem 1, p. 486; mobility faults at arbitrary times, pp. 472, 474; the mirrored-frames argument
for a dead middle robot, p. 471.  **The program is our own, not the printed algorithm of
[Pramanick2026Mutual]**, and nothing here speaks for or against Theorem 1.  No survey row is booked.

**The question.**  Rule T of `RepairedHop.lean` fails twice.  In the 11-robot run of #6988
(`HopSteerFree.lean`, in Lean) four robots stop on their hops so that the team becomes symmetric about
the dead robot 0.  In the 15-robot run of #6989 (exact simulation) the centre hops, dies, and the
others stop symmetrically about its new place.  Can the adversary do this to *every* program (A), or
does a rule escape (B)?

**Decision: (B); case H is settled for bounded hops, two obligations remain open.**  The rule "centre first"
is given below in words; `LevelStep`
is a *definition* of what it should give for the positions.  Proved is: **if** a run obeys `LevelStep` in
every level (`Levels`), and no robot that is hidden from a balanced, stuck centre *moves*, then the
team is never steered (`noSteering_of_seen`).  Robots may be hidden from each other, and may be hidden
from the centre as long as they stand still; the start of #6988 with real hops of the robots 1 to 4 is
such a run (`witness_levels`, `witness_seen`).  Case H (`HiddenSafe`) is refuted for `LevelStep` alone
(`HiddenPair.not_hiddenSafe`, `levelStep_not_enough`) and proved for bounded hops
(`HiddenPair.hiddenSafe_of_bounded`), which gives `noSteering_of_bounded` from `Levels` and
`BoundedLevels` without `HiddenSafe`.  Open are: that programs realise the rule (`RealisesStmt`, in the
bounded form with `BoundedLevels`), and whether such a program reaches mutual visibility (`SpreadStmt`).
So this file does not show that the variant is solvable.  It proposes no change of the model and no new
exclusion.

## Why a rule can escape

* **The only possible centre is known before anybody moves.**  Hops that create no new blocking make the
  team symmetric about `c` only if `c` was *balanced* before (`balanced_of_halfTurn`): the other robots
  can be paired so that `c` is strictly between the two of each pair.  At most one robot is balanced
  (`balanced_unique`).
* **It is known locally.**  A balanced robot is *facing*: opposite to every robot it sees it sees a robot
  (`facing_iff_seen`).  If the team is not on one line, at most one robot is facing (`facing_unique`).
* **Perpendicular hops never make a pair opposite** (`perp_pair`): the distance to `c`, measured along the
  line through `c`, does not change.  This is exact and needs no margin, no mantissa and no bound on
  old Looks.

## The rule for one level

1. *Announce.*  Nobody moves.  Each robot shows whether it is facing.  Two robots of a team that is not on
   one line see each other or a common robot, so two rounds of waiting tell everybody that all have
   announced, and whether somebody is facing.
2. *Centre.*  The facing robot `c`, if there is one, hops first and alone, away from all lines it sees.
   At its next Look it shows `gone` if it is not facing any more, otherwise `stuck`.
3. *Others.*  They wait for this.  If `c` is `gone`, or nobody was facing, they hop in a clearest
   direction.  If `c` is `stuck`, a robot that sees `c` hops perpendicular to its line to `c`.
4. *Case H.*  A robot `b` that sees the stuck `c` and, after its own hop, is still strictly between `c`
   and a seen robot shows `block`; it is dead.  A robot `z` that does not see `c` waits until the robots
   it sees have finished step 3.  Then it hops perpendicular to its line to the `block` robot that
   dominates all others it sees (`Dominates`).  It stays if there is none, if it sees that another hidden
   robot has already moved in this level, or if a robot that is itself between two others stands exactly
   in the hop direction.
5. Everybody waits, again for two rounds, until all have finished; then the next level begins.

On a start on one line the balanced robot is the middle one; the robots can find it by signals from the
two ends (argued), and all others hop perpendicular to the line.  All hops are short: at most `1/128` of
every distance and altitude of the view, times the quotient of its least and greatest distance; in case H
also times the sine of the least angle to a robot of step 4.

`LevelStep` and `Levels` say what this is meant to give for the positions, at any moment of a level,
whatever the adversary does with frames, stops, faults and old Looks.  **No theorem derives them from
steps 1 to 5**; that is part of `RealisesStmt` (STATED ONLY).

## Why the two runs fail against it

* **#6988**: robot 0 is balanced (`runStart_balanced`), so it is the only facing robot, and it is stuck; the
  robots 1 to 4 see it (`runStart_sees`) and hop perpendicular.  The start is not symmetric about it and
  never becomes so while the hidden robots 7 and 8 stand still (`witness_never`); in the old run
  only the robots 1 to 4 move.
* **#6989**: `b` is the only facing robot (exact computation, not in Lean), so it hops before all others
  look, while in the run it hops after them.  Once it has moved, the team is never symmetric about
  it (`NoSteering.moved_centre`, for runs with `NoSteering`).

## Starts that are symmetric about a dead robot

`MobilityAdmitted` does admit some of them (read off the definition, not proved in Lean): E0 excludes a
start symmetric about a robot `b` that never moves only if two *non-faulty* robots are opposite.  So `b`
may be dead if every opposite pair has a faulty robot, or if `b` moved before it died.
* In the first case the mirrored-frames argument (p. 471) does no harm: it hides only opposite robots from
  each other, and the goal asks only that non-faulty robots see each other.
* It would refute the goal if `b` came back to its start and died there, or if other pairs, of two
  non-faulty robots, became opposite later in the run.  The first version of `NoSteering` allowed both, so the
  hypothesis of `SpreadStmt` was too weak.  **Corrected**: `NoSteering` now also says that the centre has
  not moved at any earlier time, and that the pairs opposite now were opposite at the start.
  `Levels` has the clause that a centre does not leave and return within a level.
* With this, in an admitted run a dead robot is never the centre of a symmetric team and the midpoint
  of two non-faulty robots (`NoSteering.no_mirrored_pair`).  So the argument no longer applies to
  `SpreadStmt`.  This does not prove `SpreadStmt`.

## Case H, settled for bounded hops

`HiddenSafe` is the branch that `level_safe` leaves open, restated as a condition on two
configurations; it is not an independent geometric fact.  `HiddenPair.lean` (hub task 7028) settles it:
`not_hiddenSafe` (and `levelStep_not_enough`) **refutes** `LevelStep s s' → HiddenSafe s s'` with nine
robots, even with all length clauses of the bounded rule; `hiddenSafe_of_bounded` **proves** `HiddenSafe`
under `LevelStep` at every time of the level up to `t` and `BoundedHops` (the dominator dominates every
seen block robot, seen robots have finished or have not moved, and the hop is short).  Hence
`noSteering_of_bounded` proves `NoSteering` from `Levels` and `BoundedLevels` without `HiddenSafe`.

`z` sees several `block` robots and cannot tell which of them hides `c`.  Proved: two robots do not
dominate each other (`dominates_asymm`); behind a `block` robot farthest from `c` the dominator is the
right one (`farthest_dominates`); a wrong dominator still leads off the line to `c` at once
(`hidden_oblique`), so a single hidden hop does not steer (`hidden_single`).  The bounded proof follows
the hand argument: take the pair farthest out of place, by `D`; either both have corresponding
dominators and their paths are nearly parallel, or one of them sees a thin triple of order `D` and its
hop is too short.  What remains open is that programs realise `Levels` and `BoundedLevels`
(`RealisesStmt`).

## What was tested, and what was not

Exact fractions, `ownscratch/lane3/7008`; evidence, not a proof.
* At most one facing robot: all 4,452 subsets of the 3 x 3 and 4 x 3 grids that are not on one line.
* The starts of the two runs, three values of the displacement for #6988 (one of them is in Lean,
  `runStart`): robot 0 is the only facing robot;
  the pairs (1,2) and (3,4) cannot be made opposite; after a hop of `b` (four
  directions, three stopping points each) nobody is facing and no team symmetric about a robot is within
  reach of the next hops.
* Case H, one level: 56,861 symmetric starts on a 9 x 9 grid with 7 to 17 robots, hidden robots displaced
  by about `2^-30`, all robots that see `c` dead.  No displaced pair can be made opposite, though 2,179
  hops follow a wrong dominator.  Without the factors in the length of the hop, 4 pairs can (one run of
  25,000 draws).  In each start some hidden robot hops; without the words "itself between two others" in
  step 4 there are starts in which nobody ever hops.
* **Not done**: no simulation of whole ASYNC runs of the rule, no search over several levels.

**Not designed**: how many levels are needed and when the robots stop.  The number of colours (the row
allows 35) and the number of epochs are not claimed.

## Status

| source | Lean name | status |
|---|---|---|
| own, facing and balanced robots | `Facing`, `Balanced` | DEFINED |
| own, at most one facing robot | `facing_unique` | PROVED (hypothesis: not all robots on one line) |
| own, at most one balanced robot | `balanced_unique` | PROVED |
| own, facing is decided by the own view | `facing_iff_seen` | PROVED (hypothesis: distinct points) |
| own, small displacements create no new blocking | `noNewBlock_of_small` | PROVED (hypotheses: distinct points, not on one line, `Small`) |
| own, only a balanced robot becomes a centre | `balanced_of_halfTurn` | PROVED (hypotheses: distinct points after the hops, `NoNewBlock`) |
| own, the condition on one level | `LevelStep`, `PerpHop`, `HiddenHop`, `Dominates` | DEFINED (a hidden hop is a real move); steps 1 to 5 as a colour table: NOT STATED; that they give `LevelStep`: part of `RealisesStmt` |
| own, perpendicular hops | `perp_pair` | PROVED |
| own, one level | `level_safe` | PROVED (hypotheses: `LevelStep`, two robots; the conclusion leaves open the pairs of which a robot hidden from the centre really moved) |
| own, facts on hidden robots | `dominates_asymm`, `farthest_dominates`, `hidden_oblique`, `hidden_single` | PROVED |
| own, no steering, if no robot hidden from a balanced centre moves | `noSteering_of_seen` | PROVED (hypotheses: `Levels`; no `HiddenHop` with respect to a robot that is balanced at the beginning of the level) |
| own, the hypotheses of the last line can hold: start of #6988, robots 1 to 4 hop | `witness_levels`, `witness_seen`, `witness_facts`, `witness_never` | PROVED (a sequence of positions, not a run of a program) |
| own, no steering | `noSteering_of_levels` | PROVED (CONDITIONAL: `HiddenSafe` in every level; hypothesis `Levels`) |
| own, no mirrored pair about a dead robot | `NoSteering.no_mirrored_pair` | PROVED (hypotheses: `MobilityAdmitted`, `NoSteering`) |
| own, case H, the remaining branch of `level_safe` | `HiddenSafe` | DISPROVED for `LevelStep` alone (`HiddenPair.not_hiddenSafe`, `levelStep_not_enough`, 9 robots); PROVED under `BoundedHops` (`HiddenPair.hiddenSafe_of_bounded`, hypotheses `LevelStep` throughout the level and `BoundedHops`) |
| own, bounded hop conditions of step 4 | `BoundedHops`, `BoundedLevels` | DEFINED (in `HiddenPair.lean`) |
| own, centre first with bounded hops is never steered | `HiddenPair.noSteering_of_bounded` | PROVED (hypotheses: two robots, `Levels`, `BoundedLevels`; no `HiddenSafe`) |
| own, programs realise the rule (`Levels`, `HiddenSafe`; bounded form uses `BoundedLevels`) | `RealisesStmt` | STATED ONLY (idle programs satisfy it; the content is that the same programs satisfy the next line) |
| own, runs without steering reach the goal | `SpreadStmt` | STATED ONLY (corrected, see above) |
| own, both for one family of programs | `CentreFirstStmt` | STATED ONLY |
| own, the assembly | `solves_of_centreFirst` | PROVED (CONDITIONAL: `CentreFirstStmt`, that is `RealisesStmt` and `SpreadStmt`) |
| p. 486 Theorem 1, the survey row | none | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer

noncomputable section

open Classical

variable {k : ℕ}

/-! ## Strict betweenness in vectors -/

/-- `b` is strictly between `a` and `c`: `c` is on the other side of `b`, at some positive ratio. -/
theorem sbtw_iff_opp {a b c : P} :
    Sbtw ℝ a b c ↔ a ≠ b ∧ ∃ t : ℝ, 0 < t ∧ c - b = -(t • (a - b)) := by
  constructor
  · rintro ⟨⟨r, ⟨r0, r1⟩, e⟩, hba, hbc⟩
    have e' : b - a = r • (c - a) := by
      rw [← e, AffineMap.lineMap_apply]; simp
    have r0' : 0 < r := by
      rcases r0.eq_or_lt with h | h
      · rw [← h, zero_smul] at e'; exact absurd (sub_eq_zero.1 e') hba
      · exact h
    have r1' : r < 1 := by
      rcases r1.eq_or_lt with h | h
      · rw [h, one_smul] at e'; exact absurd (sub_left_injective e') hbc
      · exact h
    refine ⟨hba.symm, (1 - r) / r, div_pos (by linarith) r0', ?_⟩
    have h1 : a - b = -(r • (c - a)) := by rw [← e']; abel
    have h2 : c - b = (1 - r) • (c - a) := by
      have : c - b = (c - a) - (b - a) := by abel
      rw [this, e']; module
    rw [h1, h2, smul_neg, neg_neg, smul_smul, div_mul_cancel₀ _ r0'.ne']
  · rintro ⟨hab, t, ht, e⟩
    have ht1 : (1 + t) ≠ 0 := by positivity
    refine ⟨⟨1 / (1 + t), ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩, ?_⟩,
      hab.symm, ?_⟩
    · have : c - a = (1 + t) • (b - a) := by
        have : c - a = (c - b) + (b - a) := by abel
        rw [this, e]; module
      rw [AffineMap.lineMap_apply, vsub_eq_sub, this, smul_smul, one_div,
        inv_mul_cancel₀ ht1, one_smul]; simp
    · intro h
      rw [← h, sub_self] at e
      have := neg_eq_zero.1 e.symm
      exact (smul_ne_zero ht.ne' (sub_ne_zero.2 hab)) this

/-! ## The only possible centre -/

/-- Robot `c` is **facing**: opposite to every other robot, as seen from `c`, there is a robot.  Only
directions count, not distances. -/
def Facing (s : Config k) (c : Fin k) : Prop := ∀ i, i ≠ c → ∃ j, Sbtw ℝ (s i) (s c) (s j)

/-- Robot `c` is **balanced**: the other robots can be paired so that `c` is strictly between the two
robots of every pair.  Distances do not matter. -/
def Balanced (s : Config k) (c : Fin k) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), ∀ i, i ≠ c → Sbtw ℝ (s i) (s c) (s (σ i))

theorem Balanced.facing {s : Config k} {c : Fin k} (h : Balanced s c) : Facing s c := by
  obtain ⟨σ, h⟩ := h
  exact fun i hi => ⟨_, h i hi⟩

/-- **At most one robot is facing**, unless all robots are on one line.  From a robot above the line
`c d` go through `c` and then through `d`: this gives a robot above the line of larger slope
quotient, for ever. -/
theorem facing_unique {s : Config k} (hs : NonLinear s) {c d : Fin k} (hc : Facing s c)
    (hd : Facing s d) : s c = s d := by
  by_contra hcd
  obtain ⟨p, hp⟩ := exists_off_line hs hcd
  set u := s d - s c with hu
  have hU : 0 < dotc u u := by
    have : dotc u u = ‖u‖ ^ 2 := by rw [norm_sq_coord]; simp only [dotc]; ring
    rw [this]; exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hcd))) 2
  have opp : ∀ {i j m : Fin k}, Sbtw ℝ (s i) (s m) (s j) → ∃ t : ℝ, 0 < t ∧
      ∀ w : P, wedge w (s j - s m) = -(t * wedge w (s i - s m)) ∧
        dotc w (s j - s m) = -(t * dotc w (s i - s m)) := by
    intro i j m h
    obtain ⟨-, t, ht, e⟩ := sbtw_iff_opp.1 h
    refine ⟨t, ht, fun w => ?_⟩
    rw [e]; constructor <;> simp [wedge, dotc] <;> ring
  have wd : ∀ i, wedge u (s i - s d) = wedge u (s i - s c) := fun i => by
    simp [hu, wedge]; ring
  have dd : ∀ i, dotc u (s i - s d) = dotc u (s i - s c) - dotc u u := fun i => by
    simp [hu, dotc]; ring
  let U : Finset (Fin k) := Finset.univ.filter fun i => 0 < wedge u (s i - s c)
  have ne_of : ∀ {i m}, wedge u (s i - s m) ≠ 0 → i ≠ m := by
    rintro i m h rfl; exact h (by simp [wedge])
  have hU0 : U.Nonempty := by
    rcases lt_or_gt_of_ne hp with h | h
    · obtain ⟨j, hj⟩ := hc p (ne_of (m := c) (by exact h.ne))
      obtain ⟨t, ht, e⟩ := opp hj
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rw [(e u).1]
      have : t * wedge u (s p - s c) < 0 := mul_neg_of_pos_of_neg ht h
      linarith
    · exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨i, hi, hmax⟩ :=
    U.exists_max_image (fun i => dotc u (s i - s c) / wedge u (s i - s c)) hU0
  have gi : 0 < wedge u (s i - s c) := (Finset.mem_filter.1 hi).2
  obtain ⟨j, hj⟩ := hc i (ne_of gi.ne')
  obtain ⟨t, ht, e⟩ := opp hj
  have gj : wedge u (s j - s d) ≠ 0 := by
    rw [wd, (e u).1]; exact neg_ne_zero.2 (mul_pos ht gi).ne'
  obtain ⟨l, hl⟩ := hd j (ne_of gj)
  obtain ⟨r, hr, e'⟩ := opp hl
  have gl : wedge u (s l - s c) = r * t * wedge u (s i - s c) := by
    rw [← wd, (e' u).1, wd, (e u).1]; ring
  have hl' : dotc u (s l - s c) = r * t * dotc u (s i - s c) + (1 + r) * dotc u u := by
    have h1 := dd l
    rw [(e' u).2, dd, (e u).2] at h1
    linarith
  have gl0 : 0 < wedge u (s l - s c) := by rw [gl]; positivity
  have := hmax l (Finset.mem_filter.2 ⟨Finset.mem_univ _, gl0⟩)
  rw [div_le_div_iff₀ gl0 gi, gl, hl'] at this
  have h3 : 0 < (1 + r) * dotc u u * wedge u (s i - s c) := by positivity
  nlinarith

/-- **At most one robot is balanced**, on a line or not: every line through a balanced robot has
equally many robots on both sides. -/
theorem balanced_unique {s : Config k} {c d : Fin k} (hc : Balanced s c) (hd : Balanced s d) :
    s c = s d := by
  by_contra hcd
  set u := s d - s c with hu
  have hU : 0 < dotc u u := by
    have : dotc u u = ‖u‖ ^ 2 := by rw [norm_sq_coord]; simp only [dotc]; ring
    rw [this]; exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hcd))) 2
  let L (m : Fin k) : Finset (Fin k) := Finset.univ.filter fun i => dotc u (s i) < dotc u (s m)
  let G (m : Fin k) : Finset (Fin k) := Finset.univ.filter fun i => dotc u (s m) < dotc u (s i)
  have key : ∀ {m}, Balanced s m → (L m).card = (G m).card := by
    rintro m ⟨σ, h⟩
    have opp : ∀ i, i ≠ m → ∃ t : ℝ, 0 < t ∧
        dotc u (s (σ i)) - dotc u (s m) = -(t * (dotc u (s i) - dotc u (s m))) := by
      intro i hi
      obtain ⟨-, t, ht, e⟩ := sbtw_iff_opp.1 (h i hi)
      refine ⟨t, ht, ?_⟩
      rw [← dotc_sub, e, ← dotc_sub]; simp [dotc]; ring
    have ne_of : ∀ {i}, dotc u (s i) ≠ dotc u (s m) → i ≠ m := by rintro i h rfl; exact h rfl
    apply le_antisymm
    · refine Finset.card_le_card_of_injOn σ (fun i hi => ?_) σ.injective.injOn
      have hi' := (Finset.mem_filter.1 hi).2
      obtain ⟨t, ht, e⟩ := opp i (ne_of hi'.ne)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have := mul_neg_of_pos_of_neg ht (sub_neg.2 hi')
      linarith
    · refine Finset.card_le_card_of_injOn σ (fun i hi => ?_) σ.injective.injOn
      have hi' := (Finset.mem_filter.1 hi).2
      obtain ⟨t, ht, e⟩ := opp i (ne_of hi'.ne')
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have := mul_pos ht (sub_pos.2 hi')
      linarith
  have hlt : dotc u (s c) < dotc u (s d) := by
    have := dotc_sub u (s d) (s c)
    rw [← hu] at this; linarith
  have h1 : (L c).card < (L d).card := Finset.card_lt_card <| by
    refine Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨c, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ((Finset.mem_filter.1 hi).2).trans hlt⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
    · exact fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
  have h2 : (G d).card < (G c).card := Finset.card_lt_card <| by
    refine Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨d, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt.trans (Finset.mem_filter.1 hi).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
    · exact fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
  have h3 := key hc
  have h4 := key hd
  omega

/-- **A robot decides from its own view whether it is facing**: it is enough that opposite to every
robot it *sees* it *sees* a robot. -/
theorem facing_iff_seen {s : Config k} (hinj : Function.Injective s) {c : Fin k} :
    Facing s c ↔ ∀ i, i ≠ c → SeesOpaque s c i →
      ∃ j, SeesOpaque s c j ∧ Sbtw ℝ (s i) (s c) (s j) := by
  constructor
  · intro h i hi _
    obtain ⟨j, hj⟩ := h i hi
    obtain ⟨-, t, ht, e⟩ := sbtw_iff_opp.1 hj
    obtain ⟨l, -, sl, r, r0, -, e'⟩ := exists_seen s hj.2.2
    exact ⟨l, sl, sbtw_iff_opp.2 ⟨hinj.ne hi, r * t, mul_pos r0 ht, by rw [e', e]; module⟩⟩
  · intro h i hi
    obtain ⟨l, hl, sl, r, r0, -, e⟩ := exists_seen s (hinj.ne hi.symm)
    obtain ⟨j, -, hj⟩ := h l (fun e => hl (by rw [e])) sl
    obtain ⟨-, t, ht, e'⟩ := sbtw_iff_opp.1 hj
    exact ⟨j, sbtw_iff_opp.2 ⟨hinj.ne hi, t * r, mul_pos ht r0, by rw [e', e]; module⟩⟩

/-! ## Hops that create no new blocking -/

/-- From `s` to `s'` **no new blocking** arises: a robot strictly between two others in `s'` was
strictly between them in `s`. -/
def NoNewBlock (s s' : Config k) : Prop :=
  ∀ i j l, Sbtw ℝ (s' i) (s' j) (s' l) → Sbtw ℝ (s i) (s j) (s l)

/-- Small displacements of a team that is not on one line create no new blocking. -/
theorem noNewBlock_of_small {s s' : Config k} (hinj : Function.Injective s) (hs : NonLinear s)
    (h : ∀ j, Small s j (s' j)) : NoNewBlock s s' := by
  intro i j l hb
  obtain ⟨hij', t, -, e⟩ := sbtw_iff_opp.1 hb
  have hij : i ≠ j := fun e => hij' (by rw [e])
  have hjl : j ≠ l := fun e => hb.2.2 (by rw [e])
  have hil : i ≠ l := fun e => hb.left_ne_right (by rw [e])
  have h0 : cr (s i) (s j) (s l) = 0 := by
    by_contra hne
    refine small_cr_ne h hne ?_
    have h1 : s' l - s' i = (1 + t) • (s' j - s' i) := by
      have : s' l - s' i = (s' l - s' j) + (s' j - s' i) := by abel
      rw [this, e]; module
    rw [cr, h1]; simp [wedge]; ring
  have D : ∀ a b, a ≠ b → 10 * ‖s' a - s a‖ ≤ dist (s a) (s b) := fun a b hab =>
    (h a).le_dist hs (hinj.ne hab)
  have hop : s' j ∈ openSegment ℝ (s' i) (s' l) := by
    rw [openSegment_eq_image_lineMap]; exact hb.mem_image_Ioo
  have mk : ∀ {a b c : Fin k}, s b ∈ openSegment ℝ (s a) (s c) → a ≠ b → b ≠ c →
      Sbtw ℝ (s a) (s b) (s c) := fun hm h1 h2 =>
    ⟨mem_segment_iff_wbtw.1 (openSegment_subset_segment _ _ _ hm), hinj.ne h1.symm, hinj.ne h2⟩
  rcases between_cases h0 (hinj.ne hij) (hinj.ne hil) (hinj.ne hjl) with h1 | h1 | h1
  · exact mk h1 hij hjl
  · exact absurd hop (order_kept h1 (hinj.ne hjl) (D i j hij) (D i l hil)
      ((D j i hij.symm).trans_eq (dist_comm _ _)) ((D l i hil.symm).trans_eq (dist_comm _ _)))
  · rw [openSegment_symm] at h1 hop
    exact absurd hop (order_kept h1 (hinj.ne hij.symm) (D l j hjl.symm) (D l i hil.symm)
      ((D j l hjl).trans_eq (dist_comm _ _)) ((D i l hil).trans_eq (dist_comm _ _)))

/-- **Only a balanced robot can become a centre.**  If hops without new blocking make the team
symmetric under the half-turn about `c`, then `c` was balanced before them. -/
theorem balanced_of_halfTurn {s s' : Config k} (hinj : Function.Injective s')
    (hb : NoNewBlock s s') {c : Fin k} (h : HalfTurnAbout s' c) :
    ∃ σ : Equiv.Perm (Fin k), (∀ i, s' (σ i) = Equiv.pointReflection (s' c) (s' i)) ∧
      ∀ i, i ≠ c → Sbtw ℝ (s i) (s c) (s (σ i)) := by
  choose f hf using h
  have inv : Function.Involutive f := fun i => hinj (by
    rw [hf, hf, pointReflection_eq, pointReflection_eq]; abel)
  refine ⟨inv.toPerm f, hf, fun i hi => hb _ _ _ (sbtw_iff_opp.2 ⟨hinj.ne hi, 1, one_pos, ?_⟩)⟩
  show s' (f i) - s' c = _
  rw [hf, pointReflection_eq]; module

/-! ## One level of the rule "centre first" -/

/-- Between `s` and `s'` robot `i` moved **perpendicular** to its line to `c` (or not at all). -/
def PerpHop (s s' : Config k) (c i : Fin k) : Prop := inner ℝ (s' i - s i) (s i - s c) = 0

/-- Seen from `z`, robot `b` **dominates** `b₁`: `b₁` lies strictly beyond the perpendicular through
`b` to the line from `z` to `b`. -/
def Dominates (s : Config k) (z b b₁ : Fin k) : Prop := 0 < inner ℝ (s b₁ - s b) (s b - s z)

/-- Between `s` and `s'` robot `z`, which does not see the stuck centre `c`, **really moved**, and
**perpendicular to its dominator** `b`.  (A robot that did not move satisfies `PerpHop`.)
  Both `b` and every seen robot `b₁` that hides `c` from `z` kept their places;
`b` is that robot or dominates it. -/
def HiddenHop (s s' : Config k) (c z : Fin k) : Prop :=
  ¬ SeesOpaque s z c ∧ s' z ≠ s z ∧ ∃ b, b ≠ z ∧ s' b = s b ∧ (∃ x, Sbtw ℝ (s x) (s b) (s c)) ∧
    inner ℝ (s' z - s z) (s b - s z) = 0 ∧
    ∀ b₁, SeesOpaque s z b₁ → Sbtw ℝ (s z) (s b₁) (s c) → s' b₁ = s b₁ ∧ (b₁ = b ∨ Dominates s z b b₁)

/-- **What the rule "centre first" should give in one level** (a definition; that a program obeys it
is part of `RealisesStmt`), as a condition on the positions `s` at its beginning
and `s'` at any later moment of it, whatever the adversary did in between: robots are at distinct
points, no new blocking arises, and if a robot `c` is balanced in `s`, then
* either `c`, which is to hop first and alone, left its place and is strictly between no two robots,
* or `c` is still at its place, and every robot moved perpendicular to its line to `c`, or, if it
  does not see `c`, perpendicular to its dominator. -/
structure LevelStep (s s' : Config k) : Prop where
  inj : Function.Injective s'
  block : NoNewBlock s s'
  centre : ∀ c, Balanced s c → (∀ i j, ¬ Sbtw ℝ (s' i) (s' c) (s' j)) ∨
    (s' c = s c ∧ ∀ i, PerpHop s s' c i ∨ HiddenHop s s' c i)

/-- A level in which nobody has moved yet obeys the rule. -/
theorem levelStep_refl {s : Config k} (h : Function.Injective s) : LevelStep s s :=
  ⟨h, fun _ _ _ h => h, fun _ _ => .inr ⟨rfl, fun _ => .inl (by simp [PerpHop])⟩⟩

/-- **Perpendicular hops never make a pair opposite.**  If `c` is strictly between `i` and `j`, both
move perpendicular to their line to `c`, and they end opposite with respect to `c`, then they were
opposite before. -/
theorem perp_pair {s s' : Config k} {c i j : Fin k} (hc : s' c = s c)
    (hb : Sbtw ℝ (s i) (s c) (s j)) (hi : PerpHop s s' c i) (hj : PerpHop s s' c j)
    (h : s' j = Equiv.pointReflection (s' c) (s' i)) :
    s j = Equiv.pointReflection (s c) (s i) := by
  obtain ⟨hne, t, ht, e⟩ := sbtw_iff_opp.1 hb
  rw [pointReflection_eq, hc] at h
  have he : 0 < inner ℝ (s i - s c) (s i - s c) := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2
  have hj' : inner ℝ (s' j - s j) (s i - s c) = 0 := by
    have h1 := hj
    rw [PerpHop, e, inner_neg_right, inner_smul_right, neg_eq_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left ht.ne'
  have h2 : s' j - s j = -(s' i - s i) + (t - 1) • (s i - s c) := by
    have h3 : s j = s c - t • (s i - s c) := by rw [sub_eq_iff_eq_add'.1 e]; module
    rw [h, h3]; module
  rw [h2, inner_add_left, inner_neg_left, inner_smul_left, hi, neg_zero, zero_add] at hj'
  have ht1 : t = 1 := by
    have := (mul_eq_zero.1 hj').resolve_right he.ne'
    simpa [sub_eq_zero] using this
  rw [pointReflection_eq, sub_eq_iff_eq_add'.1 e, ht1]; module

/-- Every pair that is **opposite** with respect to `c` in `s'` was opposite in `s`. -/
def PairsFrom (s s' : Config k) (c : Fin k) : Prop :=
  ∀ i j, s' j = Equiv.pointReflection (s' c) (s' i) → s j = Equiv.pointReflection (s c) (s i)

/-- If all opposite pairs were opposite before, a symmetric team was symmetric before. -/
theorem PairsFrom.halfTurn {s s' : Config k} {c : Fin k} (h : PairsFrom s s' c)
    (hs : HalfTurnAbout s' c) : HalfTurnAbout s c :=
  fun i => (hs i).imp fun j hj => h i j hj

/-- **One level is safe, up to hidden robots that move.**  If at some moment of a level the team is
symmetric under the half-turn about `c`, then `c` is at its place, and either all pairs opposite now were
opposite at the beginning of the level, or two opposite robots `i`, `j` were not opposite then and one
of them does not see `c` and really moved (`HiddenHop`). -/
theorem level_safe {s s' : Config k} (hk : 2 ≤ k) (H : LevelStep s s') {c : Fin k}
    (h : HalfTurnAbout s' c) : s' c = s c ∧ (PairsFrom s s' c ∨
      ∃ i j, Sbtw ℝ (s i) (s c) (s j) ∧ s' j = Equiv.pointReflection (s' c) (s' i) ∧
        s j ≠ Equiv.pointReflection (s c) (s i) ∧ (HiddenHop s s' c i ∨ HiddenHop s s' c j)) := by
  obtain ⟨σ, hσ, hb⟩ := balanced_of_halfTurn H.inj H.block h
  rcases H.centre c ⟨σ, hb⟩ with h1 | ⟨h1, h2⟩
  · have : ∃ i : Fin k, i ≠ c := by
      have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
      exact exists_ne c
    obtain ⟨i, hi⟩ := this
    refine absurd (sbtw_iff_opp.2 ⟨H.inj.ne hi, 1, one_pos, ?_⟩) (h1 i (σ i))
    rw [hσ, pointReflection_eq]; module
  · refine ⟨h1, or_iff_not_imp_right.2 fun hn i j hij => ?_⟩
    push Not at hn
    obtain rfl : j = σ i := H.inj (hij.trans (hσ i).symm)
    by_cases hi : i = c
    · subst hi
      have : σ i = i := H.inj (by rw [hσ]; simp)
      rw [this]; simp
    by_contra hne
    have := hn i (σ i) (hb i hi) (hσ i) hne
    exact hne (perp_pair h1 (hb i hi) ((h2 i).resolve_right this.1)
      ((h2 (σ i)).resolve_right this.2) (hσ i))

/-! ## Robots that do not see the stuck centre -/

/-- At most one of two robots dominates the other. -/
theorem dominates_asymm {s : Config k} {z b b₁ : Fin k} (h : Dominates s z b b₁) :
    ¬ Dominates s z b₁ b := by
  intro h'
  have e : inner ℝ (s b₁ - s b) (s b - s z) + inner ℝ (s b - s b₁) (s b₁ - s z) =
      -inner ℝ (s b₁ - s b) (s b₁ - s b) := by
    rw [← neg_sub (s b₁) (s b), inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right,
      sub_sub_sub_cancel_right, ← neg_sub (s b₁) (s b), inner_neg_right]
  have := real_inner_self_nonneg (x := s b₁ - s b)
  unfold Dominates at h h'
  linarith

/-- **The robot behind a farthest blocking robot is right.**  If `b` is strictly between `z` and the
centre `c`, then `b` dominates every other robot that is not farther from `c` than `b`. -/
theorem farthest_dominates {s : Config k} {c z b b₁ : Fin k} (hb : Sbtw ℝ (s z) (s b) (s c))
    (hne : s b₁ ≠ s b) (hd : dist (s b₁) (s c) ≤ dist (s b) (s c)) : Dominates s z b b₁ := by
  obtain ⟨-, t, ht, e⟩ := sbtw_iff_opp.1 hb
  have h1 : ‖s b₁ - s b‖ ^ 2 - 2 * inner ℝ (s b₁ - s b) (s c - s b) + ‖s c - s b‖ ^ 2 ≤
      ‖s c - s b‖ ^ 2 := by
    rw [← norm_sub_sq_real, sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm,
      dist_comm (s c)]
    exact pow_le_pow_left₀ dist_nonneg hd 2
  have h2 : 0 < ‖s b₁ - s b‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2
  have h3 : inner ℝ (s b₁ - s b) (s c - s b) = t * inner ℝ (s b₁ - s b) (s b - s z) := by
    rw [e, ← smul_neg, neg_sub, inner_smul_right]
  rw [h3] at h1
  exact pos_of_mul_pos_right (by linarith : 0 < t * inner ℝ (s b₁ - s b) (s b - s z)) ht.le

/-- **A hidden hop leaves the line to the centre at once**, even when the dominator is wrong: if the
robot `b₁` that `z` sees on its line to `c` is `b` or dominated by `b`, then no hop perpendicular to
`b` goes along that line. -/
theorem hidden_oblique {s : Config k} {c z b b₁ : Fin k} {v : P} (hv : v ≠ 0) (hbz : s b ≠ s z)
    (hb₁ : Sbtw ℝ (s z) (s b₁) (s c)) (hp : inner ℝ v (s b - s z) = 0)
    (hd : b₁ = b ∨ Dominates s z b b₁) (r : ℝ) : v ≠ r • (s z - s c) := by
  intro hr
  obtain ⟨-, t, ht, e⟩ := sbtw_iff_opp.1 hb₁
  have h1 : s z - s c = -((1 + t) • (s b₁ - s z)) := by
    have : s z - s c = -((s c - s b₁) + (s b₁ - s z)) := by abel
    rw [this, e]; module
  have h2 : 0 < inner ℝ (s b₁ - s z) (s b - s z) := by
    have h0 : 0 < inner ℝ (s b - s z) (s b - s z) := by
      rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hbz)) 2
    rcases hd with rfl | hd
    · exact h0
    · have : s b₁ - s z = (s b₁ - s b) + (s b - s z) := by abel
      rw [this, inner_add_left]; unfold Dominates at hd; linarith
  have hr0 : r ≠ 0 := by rintro rfl; exact hv (by rw [hr, zero_smul])
  rw [hr, h1, inner_smul_left, inner_neg_left, inner_smul_left] at hp
  have h3 : (1 + t) ≠ 0 := by positivity
  simp [hr0, h3, h2.ne'] at hp

/-- **One hidden hop is not enough to steer.**  If `z` made a hidden hop, and the
robot `j` on the other side of `c` did not move, the two are not opposite. -/
theorem hidden_single {s s' : Config k} (hinj : Function.Injective s) {c z j : Fin k}
    (hc : s' c = s c) (hb : Sbtw ℝ (s z) (s c) (s j)) (hz : HiddenHop s s' c z)
    (hj : s' j = s j) : s' j ≠ Equiv.pointReflection (s' c) (s' z) := by
  intro h
  obtain ⟨hn, hm, b, hbz, -, -, hp, hd⟩ := hz
  obtain ⟨hzc, t, -, e⟩ := sbtw_iff_opp.1 hb
  obtain ⟨b₁, h1, sb, r, r0, r1, e₁⟩ := exists_seen s hzc
  have hbc : b₁ ≠ c := by rintro rfl; exact hn sb
  have hb₁ : Sbtw ℝ (s z) (s b₁) (s c) := by
    refine ⟨⟨r, ⟨r0.le, r1⟩, ?_⟩, h1, hinj.ne hbc⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, ← e₁]; simp
  refine hidden_oblique (sub_ne_zero.2 hm) (hinj.ne hbz) hb₁ hp (hd b₁ sb hb₁).2 (t - 1) ?_
  rw [pointReflection_eq, hc, hj] at h
  have h3 : s j = s c - t • (s z - s c) := by rw [sub_eq_iff_eq_add'.1 e]; module
  have h4 : s' z = s c + s c - s j := by rw [h]; abel
  rw [h4, h3]; module

/-! ## A whole run -/

/-- The positions `pos` follow the rule **centre first**: the run is cut into levels, level `h` from
time `T h` to time `T (h + 1)`; in every level the positions obey `LevelStep`, and a robot that is
balanced at the beginning of the level does not leave its place and come back within the level (it
hops at most once, on a segment). -/
def Levels (pos : ℕ → Config k) (T : ℕ → ℕ) : Prop :=
  T 0 = 0 ∧ (∀ t, ∃ h, T h ≤ t ∧ t ≤ T (h + 1)) ∧ (∀ h, T h ≤ T (h + 1)) ∧
    (∀ h t, T h ≤ t → t ≤ T (h + 1) → LevelStep (pos (T h)) (pos t)) ∧
    ∀ h u t c, T h ≤ u → u ≤ t → t ≤ T (h + 1) → Balanced (pos (T h)) c →
      pos t c = pos (T h) c → pos u c = pos (T h) c

/-- **The open case H, for one level**: the branch that `level_safe` leaves.  If the team becomes
symmetric about `c`, which kept its place, then a pair of which one robot is hidden from `c` and really
moved was opposite before. -/
def HiddenSafe (s s' : Config k) : Prop :=
  ∀ c i j, HalfTurnAbout s' c → s' c = s c → Sbtw ℝ (s i) (s c) (s j) →
    s' j = Equiv.pointReflection (s' c) (s' i) → (HiddenHop s s' c i ∨ HiddenHop s s' c j) →
    s j = Equiv.pointReflection (s c) (s i)

/-- **No steering at all**: whenever the team is symmetric under the half-turn about a robot, dead or
not, this robot has not moved so far, the start was symmetric about it, and the pairs that are opposite
now were opposite at the start.  This is stronger than `SteerFreeIn` of `RepairedHop.lean`, which
speaks only of robots that never move. -/
def NoSteering (pos : ℕ → Config k) : Prop :=
  ∀ t c, HalfTurnAbout (pos t) c →
    (∀ u ≤ t, pos u c = pos 0 c) ∧ HalfTurnAbout (pos 0) c ∧ PairsFrom (pos 0) (pos t) c

/-- **Centre first is never steered**, given the open case H. -/
theorem noSteering_of_levels {pos : ℕ → Config k} {T : ℕ → ℕ} (hk : 2 ≤ k) (H : Levels pos T)
    (hH : ∀ h t, T h ≤ t → t ≤ T (h + 1) → HiddenSafe (pos (T h)) (pos t)) :
    NoSteering pos := by
  obtain ⟨h0, hcov, hT, hL, hR⟩ := H
  have step : ∀ h t c, T h ≤ t → t ≤ T (h + 1) → HalfTurnAbout (pos t) c →
      (∀ u, T h ≤ u → u ≤ t → pos u c = pos (T h) c) ∧ PairsFrom (pos (T h)) (pos t) c := by
    intro h t c h1 h2 h3
    have L := hL h t h1 h2
    obtain ⟨σ, -, hb⟩ := balanced_of_halfTurn L.inj L.block h3
    obtain ⟨h4, h5⟩ := level_safe hk L h3
    refine ⟨fun u hu hut => hR h u t c hu hut h2 ⟨σ, hb⟩ h4, ?_⟩
    rcases h5 with h5 | ⟨i, j, b, e, ne, hh⟩
    · exact h5
    · exact absurd (hH h t h1 h2 c i j h3 h4 b e hh) ne
  have base : ∀ h c, HalfTurnAbout (pos (T h)) c →
      (∀ u ≤ T h, pos u c = pos 0 c) ∧ PairsFrom (pos 0) (pos (T h)) c := by
    intro h
    induction h with
    | zero =>
      intro c _
      rw [h0]
      exact ⟨fun u hu => by rw [Nat.le_zero.1 hu], fun _ _ e => e⟩
    | succ h ih =>
      intro c hc
      obtain ⟨h1, h2⟩ := step h _ c (hT h) le_rfl hc
      obtain ⟨h3, h4⟩ := ih c (h2.halfTurn hc)
      refine ⟨fun u hu => ?_, fun i j e => h4 i j (h2 i j e)⟩
      rcases le_total u (T h) with h5 | h5
      · exact h3 u h5
      · exact (h1 u h5 hu).trans (h3 _ le_rfl)
  intro t c hc
  obtain ⟨h, h1, h2⟩ := hcov t
  obtain ⟨h3, h4⟩ := step h t c h1 h2 hc
  obtain ⟨h5, h6⟩ := base h c (h4.halfTurn hc)
  have h7 : PairsFrom (pos 0) (pos t) c := fun i j e => h6 i j (h4 i j e)
  refine ⟨fun u hu => ?_, h7.halfTurn hc, h7⟩
  rcases le_total u (T h) with h8 | h8
  · exact h5 u h8
  · exact (h3 u h8 hu).trans (h5 _ le_rfl)

/-- **Centre first is never steered when no robot hidden from a balanced centre moves.**  The
hypothesis `hn` speaks only of a robot `c` that is balanced at the beginning of the level: robots may be
hidden from each other, and a robot hidden from `c` may stand still.  `witness_seen` gives positions
that satisfy it with real hops. -/
theorem noSteering_of_seen {pos : ℕ → Config k} {T : ℕ → ℕ} (hk : 2 ≤ k) (H : Levels pos T)
    (hn : ∀ h t c z, T h ≤ t → t ≤ T (h + 1) → Balanced (pos (T h)) c →
      ¬ HiddenHop (pos (T h)) (pos t) c z) :
    NoSteering pos :=
  noSteering_of_levels hk H fun h t h1 h2 c i j hs _ _ _ hh => by
    have L := H.2.2.2.1 h t h1 h2
    obtain ⟨σ, -, hb⟩ := balanced_of_halfTurn L.inj L.block hs
    exact (hh.elim (hn h t c i h1 h2 ⟨σ, hb⟩) (hn h t c j h1 h2 ⟨σ, hb⟩)).elim

/-- The pattern of the run of #6988 does not occur: a start that is not symmetric about `c` never
becomes symmetric about `c`. -/
theorem NoSteering.dead_centre {pos : ℕ → Config k} (h : NoSteering pos) {c : Fin k}
    (hs : ¬ HalfTurnAbout (pos 0) c) (t : ℕ) : ¬ HalfTurnAbout (pos t) c :=
  fun hc => hs (h t c hc).2.1

/-- The pattern of the run of #6989 does not occur: once a robot has moved, the team is never
symmetric about it. -/
theorem NoSteering.moved_centre {pos : ℕ → Config k} (h : NoSteering pos) {c : Fin k} {u t : ℕ}
    (hut : u ≤ t) (hm : pos u c ≠ pos 0 c) : ¬ HalfTurnAbout (pos t) c :=
  fun hc => hm ((h t c hc).1 u hut)

/-- **No mirrored pair about a dead robot.**  In an admitted run without steering, at a time when the team
is symmetric about a robot `b` that is already immobile, no two non-faulty robots are opposite with respect
to `b`.  So the mirrored-frames argument (p. 471) does not apply to such a run. -/
theorem NoSteering.no_mirrored_pair {X : Compose.Parts} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    {c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)}
    {r : PlaneMobilityRun axes alg} (hr : MobilityAdmitted X axes c₀ r) (h : NoSteering r.posAt)
    {t : ℕ} {b : Fin k} (hb : r.data.Immobile t b) (hs : HalfTurnAbout (r.posAt t) b) {a c : Fin k}
    (hab : a ≠ b) (ha : a ∉ r.data.faulty) (hc : c ∉ r.data.faulty) :
    r.posAt t c ≠ Equiv.pointReflection (r.posAt t b) (r.posAt t a) := by
  intro e
  obtain ⟨h1, h2, h3⟩ := h t b hs
  exact hr.2.2.2.1 ⟨b, (neverMoves_iff r b).2 ⟨hb.1, fun u hu => h1 u (hu.trans hb.2)⟩,
    .inr (.inr (.inl ⟨h2, a, c, hab, ha, hc, h3 a c e⟩))⟩

/-! ## The hypotheses can hold: the start of #6988 with real hops -/

/-- An integer point as a point of the plane. -/
def ip (a : ℤ × ℤ) : P := !₂[(a.1 : ℝ), (a.2 : ℝ)]

/-- The start of the run of #6988 in integers, times `10^7 (10^7 + 2)`: `0`, `z = (28,98)`,
`-(1 + 10^-7) z`, `t = (28,-98)`, `-(1 - 1/(10^7+2)) t`, `±(28,0)`, `±(133,0)`, `±(0,128)`.  (The same
numbers as `pos` of `HopSteerFree.lean`, which is not imported because of its import closure.) -/
def runInt : Fin 11 → ℤ × ℤ := ![
    (0, 0),
    (2800000560000000, 9800001960000000),
    (-2800000840000056, -9800002940000196),
    (2800000560000000, -9800001960000000),
    (-2800000280000000, 9800000980000000),
    (2800000560000000, 0),
    (-2800000560000000, 0),
    (13300002660000000, 0),
    (-13300002660000000, 0),
    (0, 12800002560000000),
    (0, -12800002560000000)]

/-- The start of the run of #6988. -/
def runStart : Config 11 := fun i => ip (runInt i)

/-- The robots 1 to 4 have hopped perpendicular to their lines to robot 0, by `10^-40` of their
distance to it; all others are at their places. -/
def runHop : Config 11 := fun i =>
  if 1 ≤ i ∧ i ≤ 4 then
    runStart i + (1 / 10 ^ 40 : ℝ) • (!₂[-((runInt i).2 : ℝ), ((runInt i).1 : ℝ)] : P)
  else runStart i

/-- The positions of the witness: the start, and from time 1 on the positions after the hops. -/
def runPos (t : ℕ) : Config 11 := if t = 0 then runStart else runHop

/-- The robot on the other side of robot 0. -/
def runOpp : Fin 11 → Fin 11 := ![0, 2, 1, 4, 3, 6, 5, 8, 7, 10, 9]

theorem ip_injective : Function.Injective ip := fun a b h => by
  have h0 := congrArg (fun x : P => x 0) h
  have h1 := congrArg (fun x : P => x 1) h
  simp only [ip, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_inj] at h0 h1
  exact Prod.ext h0 h1

/-- Strict betweenness of integer points, from integer products. -/
theorem sbtw_ip {a p b : ℤ × ℤ} (h0 : (a.1 - p.1) * (b.2 - p.2) = (a.2 - p.2) * (b.1 - p.1))
    (h1 : (a.1 - p.1) * (b.1 - p.1) + (a.2 - p.2) * (b.2 - p.2) < 0) :
    Sbtw ℝ (ip a) (ip p) (ip b) := by
  have hne : a ≠ p := by rintro rfl; simp at h1
  have g0 : ((a.1 : ℝ) - p.1) * (b.2 - p.2) = (a.2 - p.2) * (b.1 - p.1) := by exact_mod_cast h0
  have g1 : ((a.1 : ℝ) - p.1) * (b.1 - p.1) + (a.2 - p.2) * (b.2 - p.2) < 0 := by exact_mod_cast h1
  have hN : 0 < ((a.1 : ℝ) - p.1) ^ 2 + ((a.2 : ℝ) - p.2) ^ 2 := by
    by_contra h
    have e1 : (a.1 : ℝ) - p.1 = 0 := by
      nlinarith [sq_nonneg ((a.1 : ℝ) - p.1), sq_nonneg ((a.2 : ℝ) - p.2)]
    have e2 : (a.2 : ℝ) - p.2 = 0 := by
      nlinarith [sq_nonneg ((a.1 : ℝ) - p.1), sq_nonneg ((a.2 : ℝ) - p.2)]
    rw [e1, e2] at g1; simp at g1
  refine sbtw_iff_opp.2 ⟨ip_injective.ne hne,
    -(((a.1 : ℝ) - p.1) * (b.1 - p.1) + (a.2 - p.2) * (b.2 - p.2)) /
      (((a.1 : ℝ) - p.1) ^ 2 + ((a.2 : ℝ) - p.2) ^ 2), div_pos (by linarith) hN, ?_⟩
  ext m
  fin_cases m
  · simp only [ip, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
      Matrix.cons_val_zero]
    rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff hN.ne']
    linear_combination (-((a.2 : ℝ) - p.2)) * g0
  · simp only [ip, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff hN.ne']
    linear_combination ((a.1 : ℝ) - p.1) * g0

/-- A point strictly inside a segment between integer points, in integer products. -/
theorem int_of_mem {a p b : ℤ × ℤ} (hb : b ≠ p) (h : ip p ∈ openSegment ℝ (ip a) (ip b)) :
    (a.1 - p.1) * (b.2 - p.2) = (a.2 - p.2) * (b.1 - p.1) ∧
      (a.1 - p.1) * (b.1 - p.1) + (a.2 - p.2) * (b.2 - p.2) < 0 := by
  obtain ⟨x, y, hx, hy, hxy, e⟩ := h
  have e0 := congrArg (fun q : P => q 0) e
  have e1 := congrArg (fun q : P => q 1) e
  simp only [ip, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e0 e1
  have f0 : x * ((a.1 : ℝ) - p.1) = -(y * (b.1 - p.1)) := by
    linear_combination e0 - (p.1 : ℝ) * hxy
  have f1 : x * ((a.2 : ℝ) - p.2) = -(y * (b.2 - p.2)) := by
    linear_combination e1 - (p.2 : ℝ) * hxy
  have hN : 0 < ((b.1 : ℝ) - p.1) ^ 2 + ((b.2 : ℝ) - p.2) ^ 2 := by
    have : 0 < (b.1 - p.1) ^ 2 + (b.2 - p.2) ^ 2 := by
      by_contra h
      have e1 : b.1 - p.1 = 0 := by nlinarith [sq_nonneg (b.1 - p.1), sq_nonneg (b.2 - p.2)]
      have e2 : b.2 - p.2 = 0 := by nlinarith [sq_nonneg (b.1 - p.1), sq_nonneg (b.2 - p.2)]
      exact hb (Prod.ext (by omega) (by omega))
    exact_mod_cast this
  constructor
  · have : ((a.1 : ℝ) - p.1) * (b.2 - p.2) = (a.2 - p.2) * (b.1 - p.1) := by
      refine mul_left_cancel₀ hx.ne' ?_
      linear_combination ((b.2 : ℝ) - p.2) * f0 - ((b.1 : ℝ) - p.1) * f1
    exact_mod_cast this
  · have : ((a.1 : ℝ) - p.1) * (b.1 - p.1) + (a.2 - p.2) * (b.2 - p.2) < 0 := by
      have h1 : x * (((a.1 : ℝ) - p.1) * (b.1 - p.1) + (a.2 - p.2) * (b.2 - p.2)) =
          -(y * (((b.1 : ℝ) - p.1) ^ 2 + ((b.2 : ℝ) - p.2) ^ 2)) := by
        linear_combination ((b.1 : ℝ) - p.1) * f0 + ((b.2 : ℝ) - p.2) * f1
      have h2 : x * (((a.1 : ℝ) - p.1) * (b.1 - p.1) + (a.2 - p.2) * (b.2 - p.2)) < 0 := by
        rw [h1]; exact neg_neg_of_pos (mul_pos hy hN)
      exact (pos_iff_neg_of_mul_neg h2).1 hx
    exact_mod_cast this

theorem runInt_injective : Function.Injective runInt := by
  have : ∀ i j, runInt i = runInt j → i = j := by decide +kernel
  exact fun i j => this i j

theorem runStart_injective : Function.Injective runStart := ip_injective.comp runInt_injective

theorem runStart_zero : runStart 0 = 0 := by
  ext m; fin_cases m <;> simp [runStart, ip, runInt]

/-- **Robot 0 is balanced in the start of #6988**, so by `facing_unique` it is the only facing robot. -/
theorem runStart_balanced : Balanced runStart 0 := by
  have inv : Function.Involutive runOpp := by
    have : ∀ i, runOpp (runOpp i) = i := by decide +kernel
    exact this
  have h : ∀ i, i ≠ 0 →
      ((runInt i).1 - (runInt 0).1) * ((runInt (runOpp i)).2 - (runInt 0).2) =
        ((runInt i).2 - (runInt 0).2) * ((runInt (runOpp i)).1 - (runInt 0).1) ∧
      ((runInt i).1 - (runInt 0).1) * ((runInt (runOpp i)).1 - (runInt 0).1) +
        ((runInt i).2 - (runInt 0).2) * ((runInt (runOpp i)).2 - (runInt 0).2) < 0 := by
    decide +kernel
  exact ⟨inv.toPerm runOpp, fun i hi => sbtw_ip (h i hi).1 (h i hi).2⟩

/-- The robots 1 to 4 see robot 0 in the start of #6988. -/
theorem runStart_sees (i : Fin 11) (h1 : 1 ≤ i) (h4 : i ≤ 4) : SeesOpaque runStart i 0 := by
  have h : ∀ i : Fin 11, 1 ≤ i → i ≤ 4 → ∀ l, l ≠ i → l ≠ 0 →
      ¬ (((runInt i).1 - (runInt l).1) * ((runInt 0).2 - (runInt l).2) =
          ((runInt i).2 - (runInt l).2) * ((runInt 0).1 - (runInt l).1) ∧
        ((runInt i).1 - (runInt l).1) * ((runInt 0).1 - (runInt l).1) +
          ((runInt i).2 - (runInt l).2) * ((runInt 0).2 - (runInt l).2) < 0) := by
    decide +kernel
  exact fun l hl h0 hm => h i h1 h4 l hl h0 (int_of_mem (runInt_injective.ne h0.symm) hm)

/-- A robot strictly between two others hides them from each other. -/
theorem not_sees_of_sbtw {s : Config k} {i j l : Fin k} (h : Sbtw ℝ (s i) (s l) (s j)) :
    ¬ SeesOpaque s i j := by
  intro hs
  refine hs l (fun e => h.2.1 (by rw [e])) (fun e => h.2.2 (by rw [e])) ?_
  rw [openSegment_eq_image_lineMap]; exact h.mem_image_Ioo

theorem norm_le_coord (x y : ℝ) : ‖(!₂[x, y] : P)‖ ≤ |x| + |y| := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_sq_coord]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem runInt_bound (i : Fin 11) :
    |((runInt i).1 : ℝ)| ≤ 10 ^ 17 ∧ |((runInt i).2 : ℝ)| ≤ 10 ^ 17 := by
  have h : ∀ i, |(runInt i).1| ≤ 10 ^ 17 ∧ |(runInt i).2| ≤ 10 ^ 17 := by decide +kernel
  exact ⟨by exact_mod_cast (h i).1, by exact_mod_cast (h i).2⟩

theorem runStart_nonLinear : NonLinear runStart := by
  refine ⟨0, 5, 9, ?_⟩
  simp [cr, wedge, runStart, ip, runInt]

/-- The hops of the witness are small. -/
theorem runHop_small (i : Fin 11) : Small runStart i (runHop i) := by
  intro j l hne
  have h1 : (1 : ℝ) ≤ |cr (runStart i) (runStart j) (runStart l)| := by
    have e : cr (runStart i) (runStart j) (runStart l) =
        ((((runInt j).1 - (runInt i).1) * ((runInt l).2 - (runInt i).2) -
          ((runInt j).2 - (runInt i).2) * ((runInt l).1 - (runInt i).1) : ℤ) : ℝ) := by
      simp [cr, wedge, runStart, ip]
    rw [e] at hne ⊢
    exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
  have h2 : ‖runHop i - runStart i‖ ≤ 1 / 10 ^ 40 * (2 * 10 ^ 17) := by
    unfold runHop
    split_ifs
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_le_coord _ _).trans ?_) (by positivity)
      rw [abs_neg]
      linarith [(runInt_bound i).1, (runInt_bound i).2]
    · rw [sub_self, norm_zero]; positivity
  have hn : ∀ m, ‖runStart m‖ ≤ 2 * 10 ^ 17 := fun m =>
    (norm_le_coord _ _).trans (by linarith [(runInt_bound m).1, (runInt_bound m).2])
  have h3 : dist (runStart i) (runStart j) ≤ 4 * 10 ^ 17 := by
    rw [dist_eq_norm]; linarith [norm_sub_le (runStart i) (runStart j), hn i, hn j]
  have h4 := mul_le_mul h2 h3 dist_nonneg (by positivity)
  refine le_trans ?_ h1
  calc _ ≤ 10 * (1 / 10 ^ 40 * (2 * 10 ^ 17) * (4 * 10 ^ 17) : ℝ) := by linarith
    _ ≤ 1 := by norm_num

theorem runHop_zero : runHop 0 = runStart 0 := ite_eq_right (by decide)

theorem runHop_injective : Function.Injective runHop := fun i j h => by
  by_contra hne
  exact small_ne runStart_nonLinear runHop_small (runStart_injective.ne hne) h

/-- The robots 1 to 4 really move. -/
theorem runHop_ne (i : Fin 11) (h1 : 1 ≤ i) (h4 : i ≤ 4) : runHop i ≠ runStart i := by
  intro h
  rw [runHop, ite_eq_left ⟨h1, h4⟩, add_eq_left, smul_eq_zero] at h
  have h := congrArg (fun q : P => q 1) (h.resolve_left (by positivity))
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply, Int.cast_eq_zero] at h
  have : ∀ i : Fin 11, 1 ≤ i → i ≤ 4 → (runInt i).1 ≠ 0 := by decide +kernel
  exact this i h1 h4 h

theorem runHop_perp (i : Fin 11) : PerpHop runStart runHop 0 i := by
  unfold PerpHop runHop
  split_ifs
  · rw [add_sub_cancel_left, runStart_zero, sub_zero, inner_smul_left]
    simp [runStart, ip, PiLp.inner_apply, Fin.sum_univ_two]
    ring_nf
  · simp

/-- Only robot 0 is balanced in the start of #6988. -/
theorem runStart_centre {c : Fin 11} (h : Balanced runStart c) : c = 0 :=
  runStart_injective (balanced_unique h runStart_balanced)

theorem runHop_level : LevelStep runStart runHop where
  inj := runHop_injective
  block := noNewBlock_of_small runStart_injective runStart_nonLinear runHop_small
  centre c hc := by
    rw [runStart_centre hc]
    exact .inr ⟨runHop_zero, fun i => .inl (runHop_perp i)⟩

theorem runPos_inj (t : ℕ) : Function.Injective (runPos t) := by
  unfold runPos; split_ifs
  exacts [runStart_injective, runHop_injective]

/-- Robot 0 never moves in the witness. -/
theorem runPos_zero (t : ℕ) : runPos t 0 = runPos 0 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rfl
  · rw [show runPos t = runHop from ite_eq_right ht.ne']; exact runHop_zero

/-- **The witness follows the rule**, level `h` from time `h` to time `h + 1`. -/
theorem witness_levels : Levels runPos id := by
  refine ⟨rfl, fun t => ⟨t, le_rfl, Nat.le_succ t⟩, fun h => Nat.le_succ h, fun h t h1 h2 => ?_,
    fun h u t c h1 h2 h3 hb _ => ?_⟩
  · simp only [id] at h1 h2 ⊢
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · obtain rfl := Nat.le_zero.1 h1
      exact levelStep_refl (runPos_inj 0)
    · have e : runPos t = runHop := ite_eq_right ht.ne'
      rcases Nat.eq_zero_or_pos h with rfl | hh
      · rw [e]; exact runHop_level
      · rw [e, show runPos h = runHop from ite_eq_right hh.ne']
        exact levelStep_refl runHop_injective
  · simp only [id] at h1 h2 h3 hb ⊢
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · rw [runStart_centre hb]
      exact runPos_zero u
    · rw [runPos, runPos, ite_eq_right hh.ne', ite_eq_right (hh.trans_le h1).ne']

/-- **The witness satisfies the hypothesis `hn` of `noSteering_of_seen`**: the robots that move see the
balanced robot 0. -/
theorem witness_seen (h t : ℕ) (c z : Fin 11) (h1 : id h ≤ t) (_ : t ≤ id (h + 1))
    (hb : Balanced (runPos (id h)) c) : ¬ HiddenHop (runPos (id h)) (runPos t) c z := by
  simp only [id] at h1 hb ⊢
  rintro ⟨hs, hm, -⟩
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · obtain rfl := runStart_centre hb
    by_cases hz : 1 ≤ z ∧ z ≤ 4
    · exact hs (runStart_sees z hz.1 hz.2)
    · refine hm ?_
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · rfl
      · rw [show runPos t = runHop from ite_eq_right ht.ne']; exact ite_eq_right hz
  · exact hm (by rw [runPos, runPos, ite_eq_right hh.ne', ite_eq_right (hh.trans_le h1).ne'])

/-- **What the witness contains**: robot 0 is balanced and never moves; the start is not on one line
and not symmetric about robot 0; robot 1 does not see robot 2, robot 7 does not see robot 0; the
robots 1 to 4 really hop. -/
theorem witness_facts : Balanced (runPos 0) 0 ∧ (∀ t, runPos t 0 = runPos 0 0) ∧
    NonLinear (runPos 0) ∧ ¬ HalfTurnAbout (runPos 0) 0 ∧ ¬ SeesOpaque (runPos 0) 1 2 ∧
    ¬ SeesOpaque (runPos 0) 7 0 ∧ ∀ i : Fin 11, 1 ≤ i → i ≤ 4 → runPos 1 i ≠ runPos 0 i := by
  refine ⟨runStart_balanced, fun t => ?_, runStart_nonLinear, fun h => ?_,
    not_sees_of_sbtw (l := 0) (sbtw_ip (by decide +kernel) (by decide +kernel)),
    not_sees_of_sbtw (l := 5) (sbtw_ip (by decide +kernel) (by decide +kernel)), runHop_ne⟩
  · exact runPos_zero t
  · obtain ⟨j, hj⟩ := h 1
    change runStart j = Equiv.pointReflection (runStart 0) (runStart 1) at hj
    rw [pointReflection_eq, runStart_zero, add_zero, zero_sub] at hj
    have e : -runStart 1 = ip (-(runInt 1).1, -(runInt 1).2) := by
      ext m; fin_cases m <;> simp [runStart, ip]
    have : ∀ j, runInt j ≠ (-(runInt 1).1, -(runInt 1).2) := by decide +kernel
    exact this j (ip_injective (hj.trans e))

/-- **The start of #6988 is not steered by these hops**: `noSteering_of_seen` applies to the witness, and
the team is never symmetric about robot 0. -/
theorem witness_never (t : ℕ) : ¬ HalfTurnAbout (runPos t) 0 :=
  (noSteering_of_seen (by decide) witness_levels witness_seen).dead_centre witness_facts.2.2.2.1 t

/-! ## The obligations of a program, and the assembly -/

/-- A family of programs, one for every team size. -/
abbrev Family : Type := ∀ k : ℕ, PlaneAlgo axes_mobility_async k

/-- `Q` holds in every admitted run of the family, for two or more robots at distinct points. -/
def InRuns (A : Family) (Q : ∀ {k : ℕ}, PlaneMobilityRun axes_mobility_async (A k) → Prop) : Prop :=
  ∀ k, 2 ≤ k → ∀ w : PlaneInstance k, Function.Injective w.start →
    ∀ r : PlaneMobilityRun axes_mobility_async (A k),
      MobilityAdmitted parts_mobility_async axes_mobility_async
        (PlaneInstance.initialConf axes_mobility_async (A k) rfl w) r → Q r

/-- **Obligation 1** (OPEN): the programs realise the rule, that is, their
runs obey `Levels`, and their hidden hops are safe
(case H). -/
def RealisesStmt (A : Family) : Prop :=
  InRuns A fun r => ∃ T, Levels r.posAt T ∧
    ∀ h t, T h ≤ t → t ≤ T (h + 1) → HiddenSafe (r.posAt (T h)) (r.posAt t)

/-- **Obligation 2** (OPEN): a run without steering reaches the goal.  By
`NoSteering.no_mirrored_pair` the mirrored-frames argument does not apply to such a run. -/
def SpreadStmt (A : Family) : Prop :=
  InRuns A fun r => NoSteering r.posAt → ∃ T, MobilityGoalFrom r T

/-- **The design** (OPEN): some family of programs with one number of colours for all teams meets
both obligations.  No number of epochs and no bound on the colours is claimed. -/
def CentreFirstStmt : Prop :=
  ∃ (A : Family) (q : ℕ), (∀ k, (A k).c = q) ∧ RealisesStmt A ∧ SpreadStmt A

/-- **Assembly**: the two obligations give a family of programs with boundedly many colours that is
never steered and reaches the goal in every admitted run. -/
theorem solves_of_centreFirst (h : CentreFirstStmt) :
    ∃ (A : Family) (q : ℕ), (∀ k, (A k).c = q) ∧
      InRuns A fun r => NoSteering r.posAt ∧ ∃ T, MobilityGoalFrom r T := by
  obtain ⟨A, q, hq, h1, h2⟩ := h
  refine ⟨A, q, hq, fun k hk w hw r hr => ?_⟩
  obtain ⟨T, hT, hH⟩ := h1 k hk w hw r hr
  have := noSteering_of_levels hk hT hH
  exact ⟨this, h2 k hk w hw r hr this⟩

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced
