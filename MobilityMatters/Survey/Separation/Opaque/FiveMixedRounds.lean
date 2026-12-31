module

public import MobilityMatters.Survey.Separation.Opaque.FiveLonely

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: two robots that move at once, and the number of pairs in sight

Hub task #7241 (continues #7227, `Opaque/FiveLonely.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046),
never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings belong to Lemma 3, pp. 18-19).
**Item (1) of the task is proved, with a sharp bound.  Item (2) is answered only for moves of the kind `FiveLonelyClear`, not for runs of the program.
Item (3) is NOT reached: the bound on the moves down still has terms that nothing bounds here.**  No survey row is booked.

"Clear" below is `FiveLonelyClear`: the new place is on no line through two robots that the robot saw.  Pairs in sight are ordered pairs (`fiveLonelyPairs`).

| source | Lean name | status |
|---|---|---|
| two robots move at once, by any moves: the exact change of the number of pairs in sight, by lines through the two | `fiveMixedRounds_exact` | PROVED, hypotheses: distinct places before and after, all others rest; nothing on the program or on the moves |
| **two clear moves in one round: the number falls by at most two; it falls only if the two saw each other, one of them saw nobody else on their line, and afterwards a robot at rest is on their line; each of the two that stood between two robots at rest, both in its sight, gives two more** | `fiveMixedRounds_two` | PROVED, hypotheses: the same, and both moves clear |
| the fall is at most two | `fiveMixedRounds_le` | PROVED, the same hypotheses |
| three cases in which it does not fall | `fiveMixedRounds_keep` | PROVED, the same hypotheses and one of the three cases |
| the bound two is attained | `fiveMixedRounds_again` | PROVED, an exact example with three robots, from 6 to 4 |
| one round of the program with two movers below the ends: the fall is at most two | `fiveMixedRounds_program` | PROVED, hypotheses: `Chooser χ` (every one), `Run`, `Pair` in this round, two robots other than the ends move and all others rest, neither move is a `FiveLonelyArc` |
| **what a solo round gains, the next round with two movers takes back, for ever** | `fiveMixedRounds_again`, `fiveMixedRounds_falls` | PROVED for clear moves straight down in a bounded part of the plane; **not a run of the program** |
| no bounded natural number that depends on the places of three robots alone never falls in rounds with one or two clear moves and grows in every solo round with a gain | `fiveMixedRounds_no_potential` | PROVED, for all clear moves, not only those of the program |
| rounds that are neither of one nor of two clear moves | `FiveMixedRoundsWild` | DEFINED |
| what a wild round is | `fiveMixedRounds_wild` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in this round: three robots move, or an end moves, or a robot makes a `FiveLonelyArc` |
| the rounds with a gain | `fiveMixedRounds_gains` | PROVED, for every run of distinct places, `t ≤ T`: `2 gains ≤ n (n - 1) (wild + 1) + 2 losses` |
| the rounds with a move down from a level with robots on both sides | `fiveMixedRounds_sinks` | PROVED, hypotheses: `Run`, `t ≤ T`: `2 sinks ≤ n (n - 1) (wild + 1) + 2 wild + 2 losses + 2 sides`; `losses` and `sides` count only rounds that are not wild |
| a bound on `wild`, `losses` or `sides`; so a bound on the moves down without such a term | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as a statement for every choice and every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The count

Count for each of the two robots `j`, `k` the lines through it with a robot at rest, and add one if no robot at rest is on the line through `j` and `k`.
The number of ordered pairs in sight is twice this sum, plus a number that depends on the robots at rest only (`fiveMixedRounds_exact`).
After a clear move the robots at rest that `j` saw are on different lines through its new place.  So `j` can lose only the line on which it saw `k` alone, with
a robot at rest hidden behind `k`.  Then `k` sees that robot or another one there, and `k` loses nothing.  If nobody else was on the line, only the added one can be lost.
So at most one of the three losses happens.

## What this says on the bound of #7227, and what not

* In `fiveLonely_sinks` each round with two movers costs `n (n - 1)`.  Here a round with two clear moves costs at most two for a loss (`FiveMixedRoundsLoss`) and two if two robots
  on one level that see each other move (`FiveMixedRoundsSide`).  In a side round a robot that goes down need not bring a gain, since its neighbour on the level moves too.
* This is no bound on the moves down: the numbers of wild rounds, losses and sides are not bounded here.
* The example shows that `FiveLonelyClear` and moves down alone cannot bound the losses.  A proof must use more of the program: a robot goes down by `sinkBy` only
  from a level with robots on both sides or over a robot in its column, or from the level of the ends, and else down onto the circle.  In the example robot `1` has no such reason to move.
  Whether a run of the program has many losses is open.
* `Free5`, the first part of `Good5`, is not checked for the moves of the example.  They do avoid the levels of the others (`fiveMixedRounds_falls`).

## The search before the proof

`ownscratch/lane2/t7241/duo.py`: 400000 random pairs of moves of two robots, 3 to 7 robots on integer grids of width 3 to 5, exact integers, 15 seconds.  The exact formula held in all
of them, and `fiveMixedRounds_two` in all with two clear moves; equality occurred for each number of gains (0, 1, 2), with and without a loss.  Control: with moves that are not clear the number fell by up to 12.

## What is left, as a flat list

1. A bound on the losses, or a run of the program with many of them.
2. A bound on the side rounds.
3. Rounds in which three or more robots move, and those with a `FiveLonelyArc` or a move of an end.
4. The landings on a circle that #7227 does not count (`fiveLonely_rest`).
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveMixedRounds

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveLonely

noncomputable section

open Classical

/-! ## Lines through a place -/

section Lines

/-- The line through `u` and `x`. -/
def fiveMixedRoundsLine (u x : P) : Set P := {y | turn u y x = 0}

theorem fiveMixedRounds_swap {u v x : P} (h : turn u v x = 0) : turn v u x = 0 := by
  unfold turn at h ⊢; linarith

theorem fiveMixedRounds_rot {u v x : P} (h : turn u v x = 0) : turn x u v = 0 := by
  unfold turn at h ⊢; linarith

theorem fiveMixedRounds_trans {u v y x : P} (hu : u ≠ x) (h1 : turn u v x = 0) (h2 : turn u y x = 0) : turn v y x = 0 := by
  have e0 : (u 0 - x 0) * turn v y x = 0 := by
    have : (u 0 - x 0) * turn v y x = (v 0 - x 0) * turn u y x - (y 0 - x 0) * turn u v x := by unfold turn; ring
    rw [this, h1, h2]; ring
  have e1 : (u 1 - x 1) * turn v y x = 0 := by
    have : (u 1 - x 1) * turn v y x = (v 1 - x 1) * turn u y x - (y 1 - x 1) * turn u v x := by unfold turn; ring
    rw [this, h1, h2]; ring
  by_contra hne
  exact hu (P_ext (by linarith [(mul_eq_zero.1 e0).resolve_right hne]) (by linarith [(mul_eq_zero.1 e1).resolve_right hne]))

theorem fiveMixedRounds_line_iff {u v x : P} (hu : u ≠ x) (hv : v ≠ x) :
    fiveMixedRoundsLine u x = fiveMixedRoundsLine v x ↔ turn u v x = 0 := by
  constructor
  · intro h
    have : v ∈ fiveMixedRoundsLine v x := by change turn v v x = 0; unfold turn; ring
    rw [← h] at this; exact this
  · intro h
    ext y
    exact ⟨fun h2 => fiveMixedRounds_trans hu h h2, fun h2 => fiveMixedRounds_trans hv (fiveMixedRounds_swap h) h2⟩

theorem fiveMixedRounds_mid_turn {x y z : P} (h : FiveLonelyMid x y z) : turn x y z = 0 := by
  obtain ⟨b, -, -, h0, h1⟩ := h
  unfold turn; rw [h0, h1]; ring

variable {n : ℕ} {p q r : Config n} {j k : Fin n}

/-- The number of lines through `x` with a robot of `S`. -/
def fiveMixedRoundsLines (S : Finset (Fin n)) (p : Config n) (x : P) : ℕ := (S.image fun w => fiveMixedRoundsLine (p w) x).card

/-- A part with one robot on each of these lines. -/
theorem fiveMixedRounds_pick (S : Finset (Fin n)) (p : Config n) (x : P) : ∃ O ⊆ S, O.card = fiveMixedRoundsLines S p x ∧
    Set.InjOn (fun w => fiveMixedRoundsLine (p w) x) O ∧ ∀ w ∈ S, ∃ o ∈ O, fiveMixedRoundsLine (p o) x = fiveMixedRoundsLine (p w) x := by
  obtain ⟨O, h1, h2, h3⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := fun w => fiveMixedRoundsLine (p w) x) S
    (S.image fun w => fiveMixedRoundsLine (p w) x) (fun y hy => by simpa using hy)
  refine ⟨O, by exact_mod_cast h1, ?_, h2, fun w hw => ?_⟩
  · unfold fiveMixedRoundsLines; rw [← h3, Finset.card_image_of_injOn h2]
  · have : fiveMixedRoundsLine (p w) x ∈ O.image fun w => fiveMixedRoundsLine (p w) x := by
      rw [h3]; exact Finset.mem_image_of_mem _ hw
    exact Finset.mem_image.1 this

/-- Two robots in sight on one line through `j`: `j` is between them, and nobody else is. -/
theorem fiveMixedRounds_opposite (hp : Function.Injective p) {i k : Fin n} (hi : i ∈ fiveLonelyView p j) (hk : k ∈ fiveLonelyView p j)
    (hik : i ≠ k) (h : turn (p i) (p k) (p j) = 0) : (i, k) ∈ fiveLonelyCut p j := by
  rw [fiveLonely_mem_view, fiveLonely_sees] at hi hk
  obtain ⟨ij, hi⟩ := hi
  obtain ⟨kj, hk⟩ := hk
  obtain ⟨s, s0, s1⟩ : ∃ s : ℝ, p k 0 - p j 0 = s * (p i 0 - p j 0) ∧ p k 1 - p j 1 = s * (p i 1 - p j 1) := by
    unfold turn at h
    by_cases h0 : p i 0 - p j 0 = 0
    · have h1 : p i 1 - p j 1 ≠ 0 := fun h1 => ij (hp (P_ext (by linarith) (by linarith)))
      refine ⟨(p k 1 - p j 1) / (p i 1 - p j 1), ?_, by field_simp⟩
      rw [h0, mul_zero]
      have : (p i 1 - p j 1) * (p k 0 - p j 0) = 0 := by linear_combination (p k 1 - p j 1) * h0 - h
      exact (mul_eq_zero.1 this).resolve_left h1
    · refine ⟨(p k 0 - p j 0) / (p i 0 - p j 0), by field_simp, ?_⟩
      field_simp
      linear_combination h
  have sn : s < 0 := by
    by_contra hs
    rcases lt_trichotomy s 1 with h1 | h1 | h1
    · rcases (not_lt.1 hs).eq_or_lt with h2 | h2
      · rw [← h2, zero_mul] at s0 s1; exact kj (hp (P_ext (by linarith) (by linarith)))
      · exact hi k kj hik.symm ⟨s, h2, h1, by linarith, by linarith⟩
    · rw [h1, one_mul] at s0 s1; exact hik (hp (P_ext (by linarith) (by linarith)))
    · have : 0 < s := by linarith
      refine hk i ij hik ⟨1 / s, by positivity, (div_lt_one this).2 h1, ?_, ?_⟩
      · rw [s0]; field_simp; ring
      · rw [s1]; field_simp; ring
  have D : 0 < 1 - s := by linarith
  have M : FiveLonelyMid (p i) (p k) (p j) := by
    refine ⟨1 / (1 - s), by positivity, (div_lt_one D).2 (by linarith), ?_, ?_⟩
    · have : p k 0 = p j 0 + s * (p i 0 - p j 0) := by linarith
      rw [this]; field_simp; ring
    · have : p k 1 = p j 1 + s * (p i 1 - p j 1) := by linarith
      rw [this]; field_simp; ring
  rw [fiveLonely_mem_cut, fiveLonely_mem_free]
  refine ⟨⟨ij, kj, hik, ?_⟩, M⟩
  dsimp only
  rintro l lj li lk ⟨b, b0, b1, g0, g1⟩
  obtain ⟨a, a0, a1, m0, m1⟩ := M
  rcases lt_trichotomy b a with h | h | h
  · refine hi l lj li ⟨1 - b / a, by rw [sub_pos, div_lt_one a0]; exact h, by linarith [div_pos b0 a0], ?_, ?_⟩
    · rw [g0, m0]; field_simp; ring
    · rw [g1, m1]; field_simp; ring
  · subst h; exact lj (hp (P_ext (by rw [g0, m0]) (by rw [g1, m1])))
  · have a2 : 0 < 1 - a := by linarith
    refine hk l lj lk ⟨(b - a) / (1 - a), div_pos (by linarith) a2, (div_lt_one a2).2 (by linarith), ?_, ?_⟩
    · rw [g0, m0]; field_simp; ring
    · rw [g1, m1]; field_simp; ring

/-- **Whom `j` sees, by lines**: one robot for each line through `j`, and a second one for each pair that it hides. -/
theorem fiveMixedRounds_view (hp : Function.Injective p) (j : Fin n) :
    2 * (fiveLonelyView p j).card = (fiveLonelyCut p j).card + 2 * fiveMixedRoundsLines (Finset.univ.erase j) p (p j) := by
  apply le_antisymm
  · obtain ⟨O, h1, h2, h3, h4⟩ := fiveMixedRounds_pick (fiveLonelyView p j) p (p j)
    have h5 : fiveMixedRoundsLines (fiveLonelyView p j) p (p j) ≤ fiveMixedRoundsLines (Finset.univ.erase j) p (p j) :=
      Finset.card_le_card (Finset.image_subset_image fun w hw => Finset.mem_erase.2 ⟨(fiveLonely_mem_view.1 hw).1, Finset.mem_univ _⟩)
    choose! g g1 g2 using h4
    have hE := Finset.card_sdiff_add_card_eq_card h1
    have C : ∀ i ∈ fiveLonelyView p j \ O, (i, g i) ∈ fiveLonelyCut p j := fun i hi => by
      obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
      have gi := h1 (g1 i i1)
      refine fiveMixedRounds_opposite hp i1 gi (fun e => i2 (by rw [e]; exact g1 i i1)) ?_
      exact (fiveMixedRounds_line_iff (hp.ne (fiveLonely_mem_view.1 i1).1) (hp.ne (fiveLonely_mem_view.1 gi).1)).1 (g2 i i1).symm
    have s1 : ((fiveLonelyView p j \ O).image fun i => (i, g i)) ∪ ((fiveLonelyView p j \ O).image fun i => (g i, i)) ⊆ fiveLonelyCut p j := by
      intro u hu
      rcases Finset.mem_union.1 hu with hu | hu <;> obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      · exact C i hi
      · exact fiveLonely_cut_swap (C i hi)
    have s2 : Disjoint ((fiveLonelyView p j \ O).image fun i => (i, g i)) ((fiveLonelyView p j \ O).image fun i => (g i, i)) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨i', hi', e⟩ := Finset.mem_image.1 hu'
      have e := (Prod.mk.inj e).1
      exact (Finset.mem_sdiff.1 hi).2 (e ▸ g1 i' (Finset.mem_sdiff.1 hi').1)
    have c := Finset.card_le_card s1
    rw [Finset.card_union_of_disjoint s2, Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).1,
      Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2] at c
    omega
  · obtain ⟨O, h1, h2, h3, -⟩ := fiveMixedRounds_pick (Finset.univ.erase j) p (p j)
    have ne : ∀ w ∈ O, w ≠ j := fun w hw => (Finset.mem_erase.1 (h1 hw)).1
    have V := fiveLonely_view hp (O := O) (fun h => ne j h rfl) fun k hk l hl kl h =>
      kl (h3 hk hl ((fiveMixedRounds_line_iff (hp.ne (ne k hk)) (hp.ne (ne l hl))).2 h))
    omega

/-- One robot moves: the pairs in sight change by the lines through it. -/
theorem fiveMixedRounds_one (hp : Function.Injective p) (hq : Function.Injective q) (h : ∀ i, i ≠ j → q i = p i) :
    (fiveLonelyPairs q).card + 2 * fiveMixedRoundsLines (Finset.univ.erase j) p (p j) =
      (fiveLonelyPairs p).card + 2 * fiveMixedRoundsLines (Finset.univ.erase j) q (q j) := by
  have F : fiveLonelyFree q j = fiveLonelyFree p j := by
    ext u
    rw [fiveLonely_mem_free, fiveLonely_mem_free]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, fun l l1 l2 l3 => by have := h4 l l1 l2 l3; rwa [h _ h1, h _ h2, h _ l1] at this⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, fun l l1 l2 l3 => by rw [h _ h1, h _ h2, h _ l1]; exact h4 l l1 l2 l3⟩
  have c1 := fiveLonely_count p j
  have c2 := fiveLonely_count q j
  have v1 := fiveMixedRounds_view hp j
  have v2 := fiveMixedRounds_view hq j
  rw [F] at c2
  omega

/-- All robots but `j` and `k`. -/
def fiveMixedRoundsRest (j k : Fin n) : Finset (Fin n) := (Finset.univ.erase j).erase k

theorem fiveMixedRounds_mem_rest {w : Fin n} : w ∈ fiveMixedRoundsRest j k ↔ w ≠ j ∧ w ≠ k := by
  simp only [fiveMixedRoundsRest, Finset.mem_erase, Finset.mem_univ, and_true]; exact and_comm

theorem fiveMixedRounds_rest_comm : fiveMixedRoundsRest j k = fiveMixedRoundsRest k j := by
  ext w; rw [fiveMixedRounds_mem_rest, fiveMixedRounds_mem_rest]; exact and_comm

/-- Some third robot is on the line through `j` and `k`. -/
def FiveMixedRoundsThird (p : Config n) (j k : Fin n) : Prop := ∃ w, w ≠ j ∧ w ≠ k ∧ turn (p j) (p k) (p w) = 0

theorem fiveMixedRounds_third_comm : FiveMixedRoundsThird p j k ↔ FiveMixedRoundsThird p k j := by
  constructor <;> rintro ⟨w, h1, h2, h3⟩ <;> exact ⟨w, h2, h1, fiveMixedRounds_swap h3⟩

/-- `1` if nobody else is on the line through `j` and `k`. -/
def fiveMixedRoundsAlone (p : Config n) (j k : Fin n) : ℕ := if FiveMixedRoundsThird p j k then 0 else 1

theorem fiveMixedRounds_alone_comm : fiveMixedRoundsAlone p j k = fiveMixedRoundsAlone p k j := by
  unfold fiveMixedRoundsAlone; simp only [fiveMixedRounds_third_comm (j := j) (k := k)]

theorem fiveMixedRounds_split (hp : Function.Injective p) (hjk : j ≠ k) :
    fiveMixedRoundsLines (Finset.univ.erase j) p (p j) =
      fiveMixedRoundsLines (fiveMixedRoundsRest j k) p (p j) + fiveMixedRoundsAlone p j k := by
  have e : Finset.univ.erase j = insert k (fiveMixedRoundsRest j k) :=
    (Finset.insert_erase (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ _⟩)).symm
  have K : fiveMixedRoundsLine (p k) (p j) ∈ ((fiveMixedRoundsRest j k).image fun w => fiveMixedRoundsLine (p w) (p j)) ↔
      FiveMixedRoundsThird p j k := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨w1, w2⟩ := fiveMixedRounds_mem_rest.1 hw
      have := (fiveMixedRounds_line_iff (hp.ne w1) (hp.ne hjk.symm)).1 h
      exact ⟨w, w1, w2, fiveMixedRounds_rot (fiveMixedRounds_swap this)⟩
    · rintro ⟨w, w1, w2, h⟩
      refine ⟨w, fiveMixedRounds_mem_rest.2 ⟨w1, w2⟩, (fiveMixedRounds_line_iff (hp.ne w1) (hp.ne hjk.symm)).2 ?_⟩
      exact fiveMixedRounds_swap (fiveMixedRounds_rot (fiveMixedRounds_rot h))
  unfold fiveMixedRoundsLines fiveMixedRoundsAlone
  rw [e, Finset.image_insert]
  by_cases h : FiveMixedRoundsThird p j k
  · rw [ite_eq_left h, Finset.insert_eq_of_mem (K.2 h)]; rfl
  · rw [ite_eq_right h, Finset.card_insert_of_notMem fun h' => h (K.1 h')]

theorem fiveMixedRounds_lines_congr {S : Finset (Fin n)} (h : ∀ i ∈ S, q i = p i) (x : P) :
    fiveMixedRoundsLines S q x = fiveMixedRoundsLines S p x := by
  unfold fiveMixedRoundsLines
  rw [Finset.image_congr fun i hi => by rw [h i hi]]

theorem fiveMixedRounds_far (F : Set P) (hF : F.Finite) : ∃ z, z ∉ F := by
  have : Infinite P := Infinite.of_injective (fun x : ℝ => (!₂[x, 0] : P)) fun x y h => by
    simpa using congrArg (fun q : P => q 0) h
  exact hF.exists_notMem

/-- **Two robots move at once: the exact change of the number of pairs in sight**, for all moves.  Count for each of the two the lines
through it with a robot at rest, and one more if no robot at rest is on the line through the two. -/
theorem fiveMixedRounds_exact (hp : Function.Injective p) (hq : Function.Injective q) (hjk : j ≠ k) (h : ∀ i, i ≠ j → i ≠ k → q i = p i) :
    (fiveLonelyPairs q).card + 2 * (fiveMixedRoundsLines (fiveMixedRoundsRest j k) p (p j) +
        fiveMixedRoundsLines (fiveMixedRoundsRest j k) p (p k) + fiveMixedRoundsAlone p j k) =
      (fiveLonelyPairs p).card + 2 * (fiveMixedRoundsLines (fiveMixedRoundsRest j k) p (q j) +
        fiveMixedRoundsLines (fiveMixedRoundsRest j k) p (q k) + fiveMixedRoundsAlone q j k) := by
  -- robot `k` goes first to a free place `z`, then `j` moves, then `k` goes on
  obtain ⟨z, hz⟩ := fiveMixedRounds_far (Set.range p ∪ Set.range q) ((Set.finite_range p).union (Set.finite_range q))
  have zp : ∀ i, p i ≠ z := fun i e => hz (Or.inl ⟨i, e⟩)
  have zq : ∀ i, q i ≠ z := fun i e => hz (Or.inr ⟨i, e⟩)
  have inj : ∀ {c : Config n}, Function.Injective c → (∀ i, c i ≠ z) → Function.Injective (Function.update c k z) := by
    intro c hc hcz a b hab
    by_cases ha : a = k <;> by_cases hb : b = k
    · rw [ha, hb]
    · subst ha; rw [Function.update_self, Function.update_of_ne hb] at hab; exact absurd hab.symm (hcz b)
    · subst hb; rw [Function.update_self, Function.update_of_ne ha] at hab; exact absurd hab (hcz a)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab; exact hc hab
  have ip := inj hp zp
  have iq := inj hq zq
  have A := fiveMixedRounds_one (j := k) hp ip fun i hi => Function.update_of_ne hi _ _
  have B := fiveMixedRounds_one (j := j) ip iq fun i hi => by
    by_cases hk : i = k
    · rw [hk, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk, h i hi hk]
  have C := fiveMixedRounds_one (j := k) hq iq fun i hi => Function.update_of_ne hi _ _
  rw [fiveMixedRounds_split hp hjk.symm, fiveMixedRounds_split ip hjk.symm] at A
  rw [fiveMixedRounds_split ip hjk, fiveMixedRounds_split iq hjk] at B
  rw [fiveMixedRounds_split hq hjk.symm, fiveMixedRounds_split iq hjk.symm] at C
  rw [fiveMixedRounds_rest_comm (j := k) (k := j)] at A C
  rw [fiveMixedRounds_alone_comm (j := k) (k := j)] at A C
  rw [fiveMixedRounds_alone_comm (p := Function.update p k z) (j := k) (k := j)] at A
  rw [fiveMixedRounds_alone_comm (p := Function.update q k z) (j := k) (k := j)] at C
  have r1 : ∀ i ∈ fiveMixedRoundsRest j k, Function.update p k z i = p i := fun i hi =>
    Function.update_of_ne (fiveMixedRounds_mem_rest.1 hi).2 _ _
  have r2 : ∀ i ∈ fiveMixedRoundsRest j k, q i = p i := fun i hi =>
    h i (fiveMixedRounds_mem_rest.1 hi).1 (fiveMixedRounds_mem_rest.1 hi).2
  have r3 : ∀ i ∈ fiveMixedRoundsRest j k, Function.update q k z i = p i := fun i hi => by
    rw [Function.update_of_ne (fiveMixedRounds_mem_rest.1 hi).2, r2 i hi]
  simp only [fiveMixedRounds_lines_congr r1, fiveMixedRounds_lines_congr r2, fiveMixedRounds_lines_congr r3, Function.update_self,
    Function.update_of_ne hjk] at A B C
  omega

end Lines

/-! ## Two clear moves in one round -/

section Two

variable {n : ℕ} {p q : Config n} {j k : Fin n}

/-- Robot `j` stands between two robots other than `k`, and sees both. -/
def FiveMixedRoundsAmid (p : Config n) (j k : Fin n) : Prop :=
  ∃ u v, u ≠ j ∧ v ≠ j ∧ u ≠ k ∧ v ≠ k ∧ SeesOpaque p j u ∧ SeesOpaque p j v ∧ FiveLonelyMid (p u) (p v) (p j)

/-- Robot `j` sees nobody but perhaps `k` on the line through both. -/
def FiveMixedRoundsBlind (p : Config n) (j k : Fin n) : Prop := ∀ w, w ≠ j → w ≠ k → SeesOpaque p j w → turn (p j) (p k) (p w) ≠ 0

/-- `j` and `k` see each other, and one of them sees nobody else on their line. -/
def FiveMixedRoundsEnd (p : Config n) (j k : Fin n) : Prop :=
  SeesOpaque p j k ∧ (FiveMixedRoundsBlind p j k ∨ FiveMixedRoundsBlind p k j)

/-- The line that `j` may lose: `j` sees only `k` on it, and a third robot is on it. -/
def fiveMixedRoundsLost (p : Config n) (j k : Fin n) : ℕ := if FiveMixedRoundsThird p j k ∧ FiveMixedRoundsBlind p j k then 1 else 0

/-- **The lines through one of two robots that move clear.** -/
theorem fiveMixedRounds_clear (hp : Function.Injective p) (hjk : j ≠ k) {x : P} (hx : ∀ w, w ≠ j → w ≠ k → p w ≠ x)
    (hc : FiveLonelyClear p j x) :
    fiveMixedRoundsLines (fiveMixedRoundsRest j k) p (p j) + (if FiveMixedRoundsAmid p j k then 1 else 0) ≤
      fiveMixedRoundsLines (fiveMixedRoundsRest j k) p x + fiveMixedRoundsLost p j k := by
  obtain ⟨O, hO⟩ : ∃ O, O = (fiveLonelyView p j).erase k := ⟨_, rfl⟩
  have mO : ∀ {w}, w ∈ O ↔ w ≠ k ∧ w ≠ j ∧ SeesOpaque p j w := fun {w} => by rw [hO, Finset.mem_erase, fiveLonely_mem_view]
  have h1 : O.card ≤ fiveMixedRoundsLines (fiveMixedRoundsRest j k) p x := by
    have i1 : Set.InjOn (fun w => fiveMixedRoundsLine (p w) x) O := fun a ha b hb hab => by
      obtain ⟨a1, a2, a3⟩ := mO.1 ha
      obtain ⟨b1, b2, b3⟩ := mO.1 hb
      by_contra hne
      exact hc a (fiveLonely_mem_view.2 ⟨a2, a3⟩) b (fiveLonely_mem_view.2 ⟨b2, b3⟩) hne
        ((fiveMixedRounds_line_iff (hx a a2 a1) (hx b b2 b1)).1 hab)
    rw [← Finset.card_image_of_injOn i1]
    exact Finset.card_le_card (Finset.image_subset_image fun w hw => fiveMixedRounds_mem_rest.2 ⟨(mO.1 hw).2.1, (mO.1 hw).1⟩)
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Set P, f = fun w => fiveMixedRoundsLine (p w) (p j) := ⟨_, rfl⟩
  have h2 : ∀ w ∈ fiveMixedRoundsRest j k, f w ∈ O.image f ∨ (FiveMixedRoundsThird p j k ∧ FiveMixedRoundsBlind p j k) ∧ f w = f k := by
    intro w hw
    obtain ⟨wj, wk⟩ := fiveMixedRounds_mem_rest.1 hw
    obtain ⟨v, v1, v2, t, t0, -, a0, a1⟩ := Distinct.exists_sees hp wj
    have T : turn (p v) (p w) (p j) = 0 := fiveLonely_turn (s := 1) (t := t) one_ne_zero (by linarith) (by linarith)
    have E : f v = f w := by rw [hf]; exact (fiveMixedRounds_line_iff (hp.ne v1) (hp.ne wj)).2 T
    by_cases vk : v = k
    · subst vk
      by_cases hB : FiveMixedRoundsBlind p j v
      · exact Or.inr ⟨⟨⟨w, wj, wk, fiveMixedRounds_rot T⟩, hB⟩, E.symm⟩
      · unfold FiveMixedRoundsBlind at hB
        push Not at hB
        obtain ⟨u, u1, u2, u3, u4⟩ := hB
        refine Or.inl (Finset.mem_image.2 ⟨u, mO.2 ⟨u2, u1, u3⟩, ?_⟩)
        rw [← E, hf]
        exact (fiveMixedRounds_line_iff (hp.ne u1) (hp.ne v1)).2 (fiveMixedRounds_swap (fiveMixedRounds_rot (fiveMixedRounds_rot u4)))
    · exact Or.inl (Finset.mem_image.2 ⟨v, mO.2 ⟨vk, v1, v2⟩, E⟩)
  have h3 : fiveMixedRoundsLines (fiveMixedRoundsRest j k) p (p j) ≤ (O.image f).card + fiveMixedRoundsLost p j k := by
    have e : fiveMixedRoundsLines (fiveMixedRoundsRest j k) p (p j) = ((fiveMixedRoundsRest j k).image f).card := by rw [hf]; rfl
    rw [e]
    unfold fiveMixedRoundsLost
    split_ifs with hD
    · refine (Finset.card_le_card (t := insert (f k) (O.image f)) fun y hy => ?_).trans (Finset.card_insert_le _ _)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      rcases h2 w hw with h | ⟨-, h⟩
      · exact Finset.mem_insert_of_mem h
      · rw [h]; exact Finset.mem_insert_self _ _
    · refine Finset.card_le_card fun y hy => ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      exact (h2 w hw).resolve_right fun h => hD h.1
  have h4 : (O.image f).card + (if FiveMixedRoundsAmid p j k then 1 else 0) ≤ O.card := by
    split_ifs with hA
    · obtain ⟨u, v, uj, vj, uk, vk, su, sv, hM⟩ := hA
      have uv : u ≠ v := fun e => by
        subst e
        obtain ⟨b, -, -, g0, g1⟩ := hM
        exact uj (hp (P_ext (by linarith) (by linarith)))
      have mu : u ∈ O := mO.2 ⟨uk, uj, su⟩
      have E : f u = f v := by rw [hf]; exact (fiveMixedRounds_line_iff (hp.ne uj) (hp.ne vj)).2 (fiveMixedRounds_mid_turn hM)
      have s : O.image f ⊆ (O.erase u).image f := fun y hy => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
        by_cases wu : w = u
        · rw [wu, E]; exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨uv.symm, mO.2 ⟨vk, vj, sv⟩⟩)
        · exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨wu, hw⟩)
      have := (Finset.card_le_card s).trans Finset.card_image_le
      have := Finset.card_erase_add_one mu
      omega
    · exact Finset.card_image_le
  omega

/-- If `j` may lose the line, then `k` is the first robot on it, and somebody is behind `k`. -/
theorem fiveMixedRounds_behind (hp : Function.Injective p) (h : FiveMixedRoundsThird p j k) (hB : FiveMixedRoundsBlind p j k) (hjk : j ≠ k) :
    SeesOpaque p j k ∧ ∃ w, w ≠ j ∧ w ≠ k ∧ FiveLonelyMid (p j) (p w) (p k) := by
  obtain ⟨w, wj, wk, hw⟩ := h
  obtain ⟨v, v1, v2, t, t0, t1, a0, a1⟩ := Distinct.exists_sees hp wj
  have T : turn (p v) (p w) (p j) = 0 := fiveLonely_turn (s := 1) (t := t) one_ne_zero (by linarith) (by linarith)
  have T' : turn (p w) (p k) (p j) = 0 := fiveMixedRounds_swap (fiveMixedRounds_rot (fiveMixedRounds_rot hw))
  have vk : v = k := by
    by_contra vk
    refine hB v v1 vk v2 ?_
    exact fiveMixedRounds_rot (fiveMixedRounds_trans (hp.ne wj) T' (fiveMixedRounds_swap T))
  subst vk
  refine ⟨v2, w, wj, wk, t, t0, lt_of_le_of_ne t1 fun e => wk (hp (P_ext ?_ ?_)), by linarith, by linarith⟩
  · rw [e] at a0; linarith
  · rw [e] at a1; linarith

/-- The three possible losses exclude each other. -/
theorem fiveMixedRounds_once (hp : Function.Injective p) (hjk : j ≠ k) :
    fiveMixedRoundsAlone p j k + fiveMixedRoundsLost p j k + fiveMixedRoundsLost p k j ≤ if FiveMixedRoundsEnd p j k then 1 else 0 := by
  unfold fiveMixedRoundsAlone fiveMixedRoundsLost
  rw [← fiveMixedRounds_third_comm (j := j) (k := k)]
  by_cases h : FiveMixedRoundsThird p j k
  · simp only [h, true_and, ite_true]
    by_cases h1 : FiveMixedRoundsBlind p j k
    · obtain ⟨s, w, wj, wk, b, b0, b1, g0, g1⟩ := fiveMixedRounds_behind hp h h1 hjk
      have h2 : ¬ FiveMixedRoundsBlind p k j := fun h2 => by
        obtain ⟨-, w', -, -, -⟩ := fiveMixedRounds_behind hp (fiveMixedRounds_third_comm.1 h) h2 hjk.symm
        obtain ⟨v, v1, v2, t, t0, -, a0, a1⟩ := Distinct.exists_sees hp wk
        have T : turn (p k) (p j) (p v) = 0 := by
          have e0 : p v 0 = p k 0 + t * (p w 0 - p k 0) := by linarith
          have e1 : p v 1 = p k 1 + t * (p w 1 - p k 1) := by linarith
          unfold turn; rw [e0, e1, g0, g1]; ring
        by_cases vj : v = j
        · subst vj
          rw [g0] at a0
          rw [g1] at a1
          have pos : 0 < b + t * (1 - b) := add_pos b0 (mul_pos t0 (by linarith))
          refine wj (hp (P_ext ?_ ?_))
          · have : (b + t * (1 - b)) * (p w 0 - p v 0) = 0 := by linear_combination -a0
            linarith [(mul_eq_zero.1 this).resolve_left pos.ne']
          · have : (b + t * (1 - b)) * (p w 1 - p v 1) = 0 := by linear_combination -a1
            linarith [(mul_eq_zero.1 this).resolve_left pos.ne']
        · exact h2 v v1 vj v2 T
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left ⟨s, Or.inl h1⟩]
    · rw [ite_eq_right h1]
      by_cases h2 : FiveMixedRoundsBlind p k j
      · have := (fiveMixedRounds_behind hp (fiveMixedRounds_third_comm.1 h) h2 hjk.symm).1
        rw [ite_eq_left h2, ite_eq_left ⟨fiveLonely_sees_symm this, Or.inr h2⟩]
      · rw [ite_eq_right h2]; exact Nat.zero_le _
  · have s : FiveMixedRoundsEnd p j k := by
      refine ⟨fiveLonely_sees.2 fun l l1 l2 l3 => h ⟨l, l1, l2, fiveMixedRounds_mid_turn l3⟩, Or.inl fun w w1 w2 _ w3 => h ⟨w, w1, w2, w3⟩⟩
    simp only [h, false_and, ite_false, ite_eq_left s]; exact le_rfl

/-- **Two robots move at once, each to a place on no line through two robots that it saw.**  The number of pairs in sight (ordered) falls by at
most two.  It falls only if the two saw each other, one of them saw nobody else on their line, and afterwards a robot at rest is on their line.
Each of the two that stood between two robots at rest, both in sight, gives two more. -/
theorem fiveMixedRounds_two (hp : Function.Injective p) (hq : Function.Injective q) (hjk : j ≠ k) (h : ∀ i, i ≠ j → i ≠ k → q i = p i)
    (hj : FiveLonelyClear p j (q j)) (hk : FiveLonelyClear p k (q k)) :
    (fiveLonelyPairs p).card + 2 * (if FiveMixedRoundsAmid p j k then 1 else 0) + 2 * (if FiveMixedRoundsAmid p k j then 1 else 0) ≤
      (fiveLonelyPairs q).card + 2 * (if FiveMixedRoundsEnd p j k ∧ FiveMixedRoundsThird q j k then 1 else 0) := by
  have E := fiveMixedRounds_exact hp hq hjk h
  have A := fiveMixedRounds_clear hp hjk (fun w w1 w2 => by rw [← h w w1 w2]; exact hq.ne w1) hj
  have B := fiveMixedRounds_clear hp hjk.symm (fun w w1 w2 => by rw [← h w w2 w1]; exact hq.ne w1) hk
  rw [fiveMixedRounds_rest_comm (j := k) (k := j)] at B
  have C := fiveMixedRounds_once hp hjk
  have D : (if FiveMixedRoundsEnd p j k then 1 else 0) ≤
      (if FiveMixedRoundsEnd p j k ∧ FiveMixedRoundsThird q j k then 1 else 0) + fiveMixedRoundsAlone q j k := by
    unfold fiveMixedRoundsAlone
    by_cases h1 : FiveMixedRoundsEnd p j k <;> by_cases h2 : FiveMixedRoundsThird q j k <;> simp [h1, h2]
  omega

/-- The plain form: the fall is at most two. -/
theorem fiveMixedRounds_le (hp : Function.Injective p) (hq : Function.Injective q) (hjk : j ≠ k) (h : ∀ i, i ≠ j → i ≠ k → q i = p i)
    (hj : FiveLonelyClear p j (q j)) (hk : FiveLonelyClear p k (q k)) : (fiveLonelyPairs p).card ≤ (fiveLonelyPairs q).card + 2 := by
  have := fiveMixedRounds_two hp hq hjk h hj hk
  split_ifs at this <;> omega

/-- **When it does not fall**: the two did not see each other, or each of them saw a third robot on their line, or afterwards nobody else is on
their line. -/
theorem fiveMixedRounds_keep (hp : Function.Injective p) (hq : Function.Injective q) (hjk : j ≠ k) (h : ∀ i, i ≠ j → i ≠ k → q i = p i)
    (hj : FiveLonelyClear p j (q j)) (hk : FiveLonelyClear p k (q k))
    (hn : ¬ SeesOpaque p j k ∨ (¬ FiveMixedRoundsBlind p j k ∧ ¬ FiveMixedRoundsBlind p k j) ∨ ¬ FiveMixedRoundsThird q j k) :
    (fiveLonelyPairs p).card ≤ (fiveLonelyPairs q).card := by
  have := fiveMixedRounds_two hp hq hjk h hj hk
  rw [ite_eq_right (c := FiveMixedRoundsEnd p j k ∧ _) (by
    rintro ⟨⟨h1, h2⟩, h3⟩
    rcases hn with hn | hn | hn
    · exact hn h1
    · exact h2.elim hn.1 hn.2
    · exact hn h3)] at this
  omega

end Two

/-! ## The count over the rounds -/

section Rounds

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t T r : ℕ}

/-- In round `r` exactly two robots move, each to a place on no line through two robots that it saw. -/
def FiveMixedRoundsDuo (c : ℕ → Config n) (r : ℕ) : Prop :=
  ∃ j k, j ≠ k ∧ (∀ i, i ≠ j → i ≠ k → c (r + 1) i = c r i) ∧ c (r + 1) j ≠ c r j ∧ c (r + 1) k ≠ c r k ∧
    FiveLonelyClear (c r) j (c (r + 1) j) ∧ FiveLonelyClear (c r) k (c (r + 1) k)

/-- A robot moves that stood between two robots in its sight, both at rest in this round. -/
def FiveMixedRoundsGain (c : ℕ → Config n) (r : ℕ) : Prop :=
  ∃ j u v, c (r + 1) j ≠ c r j ∧ c (r + 1) u = c r u ∧ c (r + 1) v = c r v ∧ SeesOpaque (c r) j u ∧ SeesOpaque (c r) j v ∧
    FiveLonelyMid (c r u) (c r v) (c r j)

/-- Two robots move that saw each other, one of them saw nobody else on their line, and afterwards a third robot is on their line. -/
def FiveMixedRoundsLoss (c : ℕ → Config n) (r : ℕ) : Prop :=
  ∃ j k, j ≠ k ∧ c (r + 1) j ≠ c r j ∧ c (r + 1) k ≠ c r k ∧ FiveMixedRoundsEnd (c r) j k ∧ FiveMixedRoundsThird (c (r + 1)) j k

/-- Two robots on one level that see each other move. -/
def FiveMixedRoundsSide (c : ℕ → Config n) (r : ℕ) : Prop :=
  ∃ j k, j ≠ k ∧ c (r + 1) j ≠ c r j ∧ c (r + 1) k ≠ c r k ∧ SeesOpaque (c r) j k ∧ c r j 1 = c r k 1

/-- The rounds that are neither of one nor of two moves of this kind. -/
def FiveMixedRoundsWild (c : ℕ → Config n) (r : ℕ) : Prop := ¬ FiveLonelySolo c r ∧ ¬ FiveMixedRoundsDuo c r

/-- The number of rounds from `t` to `T - 1` with `A`. -/
def fiveMixedRoundsCount (A : ℕ → Prop) (t T : ℕ) : ℕ := ((Finset.Ico t T).filter A).card

theorem fiveMixedRounds_count_or {A B C : ℕ → Prop} (h : ∀ r, A r → B r ∨ C r) :
    fiveMixedRoundsCount A t T ≤ fiveMixedRoundsCount B t T + fiveMixedRoundsCount C t T := by
  unfold fiveMixedRoundsCount
  refine (Finset.card_le_card fun r hr => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr
  exact (h r h2).elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h⟩)) fun h =>
    Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h⟩)

/-- **One round with at most two moves.** -/
theorem fiveMixedRounds_round (hc : ∀ r, Function.Injective (c r)) (h : ¬ FiveMixedRoundsWild c r) :
    (fiveLonelyPairs (c r)).card + (if FiveMixedRoundsGain c r then 2 else 0) ≤
      (fiveLonelyPairs (c (r + 1))).card + (if FiveMixedRoundsLoss c r then 2 else 0) := by
  by_cases hS : FiveLonelySolo c r
  · have := fiveLonely_round hc hS
    have G : FiveMixedRoundsGain c r → FiveLonelyGain c r := by
      rintro ⟨j, u, v, h1, h2, h3, -, -, h4⟩
      exact ⟨j, h1, Or.inl ⟨u, v, fun e => h1 (e ▸ h2), fun e => h1 (e ▸ h3), h4⟩⟩
    by_cases hG : FiveMixedRoundsGain c r
    · rw [ite_eq_left (G hG)] at this; rw [ite_eq_left hG]; omega
    · rw [ite_eq_right hG]; omega
  · have hD : FiveMixedRoundsDuo c r := by by_contra hD; exact h ⟨hS, hD⟩
    obtain ⟨j, k, hjk, h1, h2, h3, h4, h5⟩ := hD
    have M := fiveMixedRounds_two (hc r) (hc (r + 1)) hjk h1 h4 h5
    have L : FiveMixedRoundsEnd (c r) j k ∧ FiveMixedRoundsThird (c (r + 1)) j k → FiveMixedRoundsLoss c r :=
      fun h => ⟨j, k, hjk, h2, h3, h⟩
    have G : FiveMixedRoundsGain c r → FiveMixedRoundsAmid (c r) j k ∨ FiveMixedRoundsAmid (c r) k j := by
      rintro ⟨i, u, v, i1, i2, i3, i4, i5, i6⟩
      have ne : ∀ {a b}, c (r + 1) a = c r a → c (r + 1) b ≠ c r b → a ≠ b := fun ha hb e => hb (e ▸ ha)
      by_cases ij : i = j
      · subst ij; exact Or.inl ⟨u, v, ne i2 h2, ne i3 h2, ne i2 h3, ne i3 h3, i4, i5, i6⟩
      by_cases ik : i = k
      · subst ik; exact Or.inr ⟨u, v, ne i2 h3, ne i3 h3, ne i2 h2, ne i3 h2, i4, i5, i6⟩
      exact absurd (h1 i ij ik) i1
    have L' : (if FiveMixedRoundsEnd (c r) j k ∧ FiveMixedRoundsThird (c (r + 1)) j k then 1 else 0) ≤
        if FiveMixedRoundsLoss c r then 1 else 0 := by
      by_cases hL : FiveMixedRoundsEnd (c r) j k ∧ FiveMixedRoundsThird (c (r + 1)) j k
      · rw [ite_eq_left hL, ite_eq_left (L hL)]
      · rw [ite_eq_right hL]; exact Nat.zero_le _
    by_cases hG : FiveMixedRoundsGain c r
    · rw [ite_eq_left hG]
      rcases G hG with h | h <;> rw [ite_eq_left h] at M <;> split_ifs at M L' ⊢ <;> omega
    · rw [ite_eq_right hG]; split_ifs at M L' ⊢ <;> omega

/-- **The rounds with a gain**, for every run of distinct places. -/
theorem fiveMixedRounds_gains (hc : ∀ r, Function.Injective (c r)) (htT : t ≤ T) :
    2 * fiveMixedRoundsCount (fun r => ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsGain c r) t T ≤
      n * (n - 1) * (fiveMixedRoundsCount (FiveMixedRoundsWild c) t T + 1) +
        2 * fiveMixedRoundsCount (fun r => ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsLoss c r) t T := by
  have key : (fiveLonelyPairs (c t)).card + 2 * fiveMixedRoundsCount (fun r => ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsGain c r) t T ≤
      (fiveLonelyPairs (c T)).card + n * (n - 1) * fiveMixedRoundsCount (FiveMixedRoundsWild c) t T +
        2 * fiveMixedRoundsCount (fun r => ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsLoss c r) t T := by
    induction T, htT using Nat.le_induction with
    | base => simp [fiveMixedRoundsCount]
    | succ T htT ih =>
      unfold fiveMixedRoundsCount at ih ⊢
      simp only [Finset.card_filter, Finset.sum_Ico_succ_top htT] at ih ⊢
      by_cases hW : FiveMixedRoundsWild c T
      · have := fiveLonely_pairs_le (c T)
        simp only [hW, not_true_eq_false, false_and, ite_false, ite_true, Nat.add_zero, Nat.mul_add, Nat.mul_one] at ih ⊢
        omega
      · have := fiveMixedRounds_round hc hW
        by_cases hG : FiveMixedRoundsGain c T <;> by_cases hL : FiveMixedRoundsLoss c T <;>
          simp only [hW, hG, hL, not_false_eq_true, true_and, ite_false, ite_true, Nat.add_zero, Nat.mul_add, Nat.mul_one] at this ih ⊢ <;> omega
  have := fiveLonely_pairs_le (c T)
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- A robot that goes down from a level with robots on both sides: the next ones on this level rest, or one of them moves too. -/
theorem fiveMixedRounds_sink (hc : ∀ r, Function.Injective (c r)) (h : FiveLonelySink c e f r) :
    FiveMixedRoundsGain c r ∨ FiveMixedRoundsSide c r := by
  obtain ⟨j, -, -, h1, k, l, k1, l1, k0, l0⟩ := h
  have hj : c (r + 1) j ≠ c r j := fun e => by rw [e] at h1; exact lt_irrefl _ h1
  obtain ⟨u, u1, u2, s, s0, -, a0, a1⟩ := Distinct.exists_sees (hc r) (i := j) (j := k) fun e => by rw [e] at k0; exact lt_irrefl _ k0
  obtain ⟨v, v1, v2, s', s0', -, b0, b1⟩ := Distinct.exists_sees (hc r) (i := j) (j := l) fun e => by rw [e] at l0; exact lt_irrefl _ l0
  have eu : c r u 1 = c r j 1 := by rw [k1] at a1; linarith
  have ev : c r v 1 = c r j 1 := by rw [l1] at b1; linarith
  by_cases hu : c (r + 1) u = c r u
  swap
  · exact Or.inr ⟨j, u, u1.symm, hj, hu, u2, eu.symm⟩
  by_cases hv : c (r + 1) v = c r v
  swap
  · exact Or.inr ⟨j, v, v1.symm, hj, hv, v2, ev.symm⟩
  have lu : c r u 0 < c r j 0 := by have := mul_pos s0 (sub_pos.2 k0); linarith
  have lv : c r j 0 < c r v 0 := by have := mul_pos s0' (sub_pos.2 l0); linarith
  have D : 0 < c r v 0 - c r u 0 := by linarith
  refine Or.inl ⟨j, u, v, hj, hu, hv, u2, v2, (c r j 0 - c r u 0) / (c r v 0 - c r u 0), div_pos (by linarith) D,
    (div_lt_one D).2 (by linarith), ?_, ?_⟩
  · field_simp; ring
  · rw [eu, ev]; ring

/-- **The rounds with a move down from a level with robots on both sides.**  A round with two clear moves costs a constant, not `n (n - 1)`. -/
theorem fiveMixedRounds_sinks (hr : Run (step5 χ) col σ c) (htT : t ≤ T) :
    2 * fiveMixedRoundsCount (FiveLonelySink c e f) t T ≤
      n * (n - 1) * (fiveMixedRoundsCount (FiveMixedRoundsWild c) t T + 1) + 2 * fiveMixedRoundsCount (FiveMixedRoundsWild c) t T +
        2 * fiveMixedRoundsCount (fun r => ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsLoss c r) t T +
        2 * fiveMixedRoundsCount (fun r => ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsSide c r) t T := by
  have h1 := fiveMixedRounds_gains hr.inj htT
  have h2 := fiveMixedRounds_count_or (A := FiveLonelySink c e f) (B := fun r => ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsGain c r)
    (C := fun r => FiveMixedRoundsWild c r ∨ (¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsSide c r)) (t := t) (T := T) fun r h => by
      by_cases hW : FiveMixedRoundsWild c r
      · exact Or.inr (Or.inl hW)
      · exact (fiveMixedRounds_sink hr.inj h).imp (fun h => ⟨hW, h⟩) fun h => Or.inr ⟨hW, h⟩
  have h3 := fiveMixedRounds_count_or (A := fun r => FiveMixedRoundsWild c r ∨ (¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsSide c r))
    (B := FiveMixedRoundsWild c) (C := fun r => ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsSide c r) (t := t) (T := T) fun r h => h
  omega

/-- **One round of the program with two movers below the ends**, for every choice, none of the two moves a `FiveLonelyArc`. -/
theorem fiveMixedRounds_program (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) {j k : Fin n} (hjk : j ≠ k)
    (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e) (kf : k ≠ f) (h : ∀ i, i ≠ j → i ≠ k → c (r + 1) i = c r i)
    (hj : c (r + 1) j ≠ c r j) (hk : c (r + 1) k ≠ c r k)
    (aj : ¬ FiveLonelyArc (c r) j (c (r + 1) j)) (ak : ¬ FiveLonelyArc (c r) k (c (r + 1) k)) :
    FiveMixedRoundsDuo c r ∧ (fiveLonelyPairs (c r)).card ≤ (fiveLonelyPairs (c (r + 1))).card + 2 := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have K : ∀ i, i ≠ e → i ≠ f → c (r + 1) i ≠ c r i → ¬ FiveLonelyArc (c r) i (c (r + 1) i) → FiveLonelyClear (c r) i (c (r + 1) i) := by
    intro i ie jf hi ai
    obtain ⟨hL, hR⟩ := fiveLonely_between H ie jf
    have D := fiveLonely_dest (col := col) (τ := σ r) (j := i) hχ (hr.inj r) hs hL hR
    rw [← es] at D
    exact (D.resolve_left hi).resolve_right ai
  have cj := K j je jf hj aj
  have ck := K k ke kf hk ak
  exact ⟨⟨j, k, hjk, h, hj, hk, cj, ck⟩, fiveMixedRounds_le (hr.inj r) (hr.inj (r + 1)) hjk h cj ck⟩

/-- **What a wild round is**, with level ends and all others lower: three robots move, or an end moves, or a robot below makes a move that is a
`FiveLonelyArc`. -/
theorem fiveMixedRounds_wild (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (h : FiveMixedRoundsWild c r) :
    (∃ i k l, i ≠ k ∧ l ≠ i ∧ l ≠ k ∧ c (r + 1) i ≠ c r i ∧ c (r + 1) k ≠ c r k ∧ c (r + 1) l ≠ c r l) ∨
      c (r + 1) e ≠ c r e ∨ c (r + 1) f ≠ c r f ∨ ∃ j, j ≠ e ∧ j ≠ f ∧ c (r + 1) j ≠ c r j ∧ FiveLonelyArc (c r) j (c (r + 1) j) := by
  by_contra hc
  obtain ⟨c1, hc⟩ := not_or.1 hc
  obtain ⟨c2, hc⟩ := not_or.1 hc
  obtain ⟨c3, c4⟩ := not_or.1 hc
  have ne : ∀ i, c (r + 1) i ≠ c r i → i ≠ e ∧ i ≠ f := fun i hi => ⟨fun h => c2 (h ▸ hi), fun h => c3 (h ▸ hi)⟩
  have na : ∀ i, c (r + 1) i ≠ c r i → ¬ FiveLonelyArc (c r) i (c (r + 1) i) := fun i hi ha => c4 ⟨i, (ne i hi).1, (ne i hi).2, hi, ha⟩
  by_cases h2 : ∃ i k, i ≠ k ∧ c (r + 1) i ≠ c r i ∧ c (r + 1) k ≠ c r k
  · obtain ⟨i, k, ik, hi, hk⟩ := h2
    refine h.2 (fiveMixedRounds_program hχ hr H ik (ne i hi).1 (ne i hi).2 (ne k hk).1 (ne k hk).2 (fun l li lk => ?_) hi hk (na i hi) (na k hk)).1
    by_contra hl
    exact c1 ⟨i, k, l, ik, li, lk, hi, hk, hl⟩
  · by_cases h1 : ∃ j, c (r + 1) j ≠ c r j
    · obtain ⟨j, hj⟩ := h1
      obtain ⟨s, hs, es⟩ := hr.step r
      obtain ⟨hL, hR⟩ := fiveLonely_between H (ne j hj).1 (ne j hj).2
      have D := fiveLonely_dest (col := col) (τ := σ r) (j := j) hχ (hr.inj r) hs hL hR
      rw [← es] at D
      exact h.1 ⟨j, fun i hi => by by_contra hi'; exact h2 ⟨i, j, hi, hi', hj⟩, Or.inr ((D.resolve_left hj).resolve_right (na j hj))⟩
    · exact h.1 ⟨e, fun i _ => by by_contra hi; exact h1 ⟨i, hi⟩, Or.inl (not_not.1 c2)⟩

end Rounds

/-! ## Three robots: what a solo round gains, the next round with two moves takes back, for ever -/

section Again

/-- Robot `0` at the origin, robot `1` at `(1, a)`, robot `2` at `(2, b)`. -/
def fiveMixedRoundsSpot (a b : ℝ) : Config 3 := ![!₂[0, 0], !₂[1, a], !₂[2, b]]

variable {a b : ℝ}

theorem fiveMixedRounds_s00 : fiveMixedRoundsSpot a b 0 0 = 0 := rfl
theorem fiveMixedRounds_s01 : fiveMixedRoundsSpot a b 0 1 = 0 := rfl
theorem fiveMixedRounds_s10 : fiveMixedRoundsSpot a b 1 0 = 1 := rfl
theorem fiveMixedRounds_s11 : fiveMixedRoundsSpot a b 1 1 = a := rfl
theorem fiveMixedRounds_s20 : fiveMixedRoundsSpot a b 2 0 = 2 := rfl
theorem fiveMixedRounds_s21 : fiveMixedRoundsSpot a b 2 1 = b := rfl

theorem fiveMixedRounds_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

theorem fiveMixedRounds_spot_inj (a b : ℝ) : Function.Injective (fiveMixedRoundsSpot a b) := by
  intro i k h
  have h := congrArg (fun q : P => q 0) h
  dsimp only at h
  rcases fiveMixedRounds_three i with rfl | rfl | rfl <;> rcases fiveMixedRounds_three k with rfl | rfl | rfl <;>
    simp only [fiveMixedRounds_s00, fiveMixedRounds_s10, fiveMixedRounds_s20] at h <;> first | rfl | (exfalso; linarith)

/-- Not on one line: all six pairs see each other. -/
theorem fiveMixedRounds_six (h : b ≠ 2 * a) : (fiveLonelyPairs (fiveMixedRoundsSpot a b)).card = 6 := by
  apply le_antisymm (fiveLonely_pairs_le _)
  have s : (Finset.univ : Finset (Fin 3)).offDiag ⊆ fiveLonelyPairs (fiveMixedRoundsSpot a b) := by
    rintro ⟨i, k⟩ hu
    have ik := (Finset.mem_offDiag.1 hu).2.2
    dsimp only at ik
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ik, fiveLonely_sees.2 fun l li lk hM => h ?_⟩
    have hM := fiveMixedRounds_mid_turn hM
    dsimp only at hM li lk
    unfold turn at hM
    rcases fiveMixedRounds_three i with rfl | rfl | rfl <;> rcases fiveMixedRounds_three k with rfl | rfl | rfl <;>
      rcases fiveMixedRounds_three l with rfl | rfl | rfl <;>
      first
      | exact absurd rfl ik
      | exact absurd rfl li
      | exact absurd rfl lk
      | (simp only [fiveMixedRounds_s00, fiveMixedRounds_s10, fiveMixedRounds_s20, fiveMixedRounds_s01, fiveMixedRounds_s11,
          fiveMixedRounds_s21] at hM; linarith)
  have := Finset.card_le_card s
  rwa [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at this

/-- On one line: at most four. -/
theorem fiveMixedRounds_four (h : b = 2 * a) : (fiveLonelyPairs (fiveMixedRoundsSpot a b)).card ≤ 4 := by
  have M : FiveLonelyMid (fiveMixedRoundsSpot a b 0) (fiveMixedRoundsSpot a b 2) (fiveMixedRoundsSpot a b 1) := by
    refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · rw [fiveMixedRounds_s00, fiveMixedRounds_s10, fiveMixedRounds_s20]; norm_num
    · rw [fiveMixedRounds_s01, fiveMixedRounds_s11, fiveMixedRounds_s21, h]; ring
  have s : fiveLonelyPairs (fiveMixedRoundsSpot a b) ⊆ ((Finset.univ : Finset (Fin 3)).offDiag.erase (0, 2)).erase (2, 0) := by
    intro u hu
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hu).2
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, h1⟩⟩⟩
    · rintro rfl; exact fiveLonely_sees.1 h2 1 (by decide) (by decide) (fiveLonely_mid_symm M)
    · rintro rfl; exact fiveLonely_sees.1 h2 1 (by decide) (by decide) M
  exact (Finset.card_le_card s).trans (by decide)

/-- The run: `(t, 3 t)`, then `(3 t / 4, 3 t / 2)`, then `(t / 2, 3 t / 2)`, and so on with half of `t`. -/
def fiveMixedRoundsRun (r : ℕ) : Config 3 :=
  if r % 2 = 0 then fiveMixedRoundsSpot ((1 / 2) ^ (r / 2)) (3 * (1 / 2) ^ (r / 2))
  else fiveMixedRoundsSpot (3 / 4 * (1 / 2) ^ (r / 2)) (3 / 2 * (1 / 2) ^ (r / 2))

theorem fiveMixedRounds_even (i : ℕ) : fiveMixedRoundsRun (2 * i) = fiveMixedRoundsSpot ((1 / 2) ^ i) (3 * (1 / 2) ^ i) := by
  unfold fiveMixedRoundsRun
  rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]

theorem fiveMixedRounds_odd (i : ℕ) : fiveMixedRoundsRun (2 * i + 1) = fiveMixedRoundsSpot (3 / 4 * (1 / 2) ^ i) (3 / 2 * (1 / 2) ^ i) := by
  unfold fiveMixedRoundsRun
  rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]

theorem fiveMixedRounds_next (i : ℕ) : fiveMixedRoundsRun (2 * i + 1 + 1) = fiveMixedRoundsSpot (1 / 2 * (1 / 2) ^ i) (3 / 2 * (1 / 2) ^ i) := by
  rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, fiveMixedRounds_even, pow_succ]
  congr 1 <;> ring

/-- A move of robot `1` to height `x` off the line of the two others. -/
theorem fiveMixedRounds_clear1 {x y : ℝ} (h : b ≠ 2 * x) : FiveLonelyClear (fiveMixedRoundsSpot a b) 1 (fiveMixedRoundsSpot x y 1) := by
  intro k hk l hl kl hT
  have k1 := (fiveLonely_mem_view.1 hk).1
  have l1 := (fiveLonely_mem_view.1 hl).1
  refine h ?_
  unfold turn at hT
  rcases fiveMixedRounds_three k with rfl | rfl | rfl <;> rcases fiveMixedRounds_three l with rfl | rfl | rfl <;>
    first
    | exact absurd rfl kl
    | exact absurd rfl k1
    | exact absurd rfl l1
    | (simp only [fiveMixedRounds_s00, fiveMixedRounds_s10, fiveMixedRounds_s20, fiveMixedRounds_s01, fiveMixedRounds_s11,
        fiveMixedRounds_s21] at hT; linarith)

/-- A move of robot `2` to height `y` off the line of the two others. -/
theorem fiveMixedRounds_clear2 {x y : ℝ} (h : y ≠ 2 * a) : FiveLonelyClear (fiveMixedRoundsSpot a b) 2 (fiveMixedRoundsSpot x y 2) := by
  intro k hk l hl kl hT
  have k1 := (fiveLonely_mem_view.1 hk).1
  have l1 := (fiveLonely_mem_view.1 hl).1
  refine h ?_
  unfold turn at hT
  rcases fiveMixedRounds_three k with rfl | rfl | rfl <;> rcases fiveMixedRounds_three l with rfl | rfl | rfl <;>
    first
    | exact absurd rfl kl
    | exact absurd rfl k1
    | exact absurd rfl l1
    | (simp only [fiveMixedRounds_s00, fiveMixedRounds_s10, fiveMixedRounds_s20, fiveMixedRounds_s01, fiveMixedRounds_s11,
        fiveMixedRounds_s21] at hT; linarith)

theorem fiveMixedRounds_spot_ne {x y : P} (h : x 1 ≠ y 1) : x ≠ y := fun e => h (by rw [e])

/-- **The number of pairs in sight goes up and down for ever**: three robots, places in a bounded part of the plane, every move straight down,
to a place on no line through two robots in sight and on the level of nobody.  In the even rounds two robots move and the number falls
from 6 to 4; in the odd rounds one robot moves, from between the two others, and it is 6 again.  So the bound two of `fiveMixedRounds_le` is
attained, and moves of this kind alone allow no bound on the rounds with two movers.  This is **not** a run of the program. -/
theorem fiveMixedRounds_again (i : ℕ) :
    (FiveMixedRoundsDuo fiveMixedRoundsRun (2 * i) ∧ FiveMixedRoundsLoss fiveMixedRoundsRun (2 * i) ∧
      (fiveLonelyPairs (fiveMixedRoundsRun (2 * i))).card = 6) ∧
    (FiveLonelySolo fiveMixedRoundsRun (2 * i + 1) ∧ FiveMixedRoundsGain fiveMixedRoundsRun (2 * i + 1) ∧
      (fiveLonelyPairs (fiveMixedRoundsRun (2 * i + 1))).card = 4) := by
  have h0 := fiveMixedRounds_even i
  have h1 := fiveMixedRounds_odd i
  have h2 := fiveMixedRounds_next i
  have t0 : (0 : ℝ) < (1 / 2) ^ i := by positivity
  generalize ((1 : ℝ) / 2) ^ i = t at h0 h1 h2 t0
  have m1 : fiveMixedRoundsRun (2 * i + 1) 1 ≠ fiveMixedRoundsRun (2 * i) 1 := fiveMixedRounds_spot_ne (by
    rw [h0, h1, fiveMixedRounds_s11, fiveMixedRounds_s11]; exact fun h => by linarith)
  have m2 : fiveMixedRoundsRun (2 * i + 1) 2 ≠ fiveMixedRoundsRun (2 * i) 2 := fiveMixedRounds_spot_ne (by
    rw [h0, h1, fiveMixedRounds_s21, fiveMixedRounds_s21]; exact fun h => by linarith)
  have m3 : fiveMixedRoundsRun (2 * i + 1 + 1) 1 ≠ fiveMixedRoundsRun (2 * i + 1) 1 := fiveMixedRounds_spot_ne (by
    rw [h2, h1, fiveMixedRounds_s11, fiveMixedRounds_s11]; exact fun h => by linarith)
  have D : FiveMixedRoundsDuo fiveMixedRoundsRun (2 * i) := by
    refine ⟨1, 2, by decide, fun l l1 l2 => ?_, m1, m2, ?_, ?_⟩
    · obtain rfl := (fiveMixedRounds_three l).resolve_right fun h => h.elim l1 l2
      rw [h0, h1]; rfl
    · rw [h0, h1]; exact fiveMixedRounds_clear1 fun h => by linarith
    · rw [h0, h1]; exact fiveMixedRounds_clear2 fun h => by linarith
  have g0 : (fiveLonelyPairs (fiveMixedRoundsRun (2 * i))).card = 6 := by rw [h0]; exact fiveMixedRounds_six fun h => by linarith
  have inj : ∀ r, Function.Injective (fiveMixedRoundsRun r) := fun r => by
    unfold fiveMixedRoundsRun; split_ifs <;> exact fiveMixedRounds_spot_inj _ _
  have g1 : (fiveLonelyPairs (fiveMixedRoundsRun (2 * i + 1))).card ≤ 4 := by rw [h1]; exact fiveMixedRounds_four (by ring)
  have R := fiveMixedRounds_round inj (r := 2 * i) fun h => h.2 D
  have L : FiveMixedRoundsLoss fiveMixedRoundsRun (2 * i) := by
    by_contra hL; rw [ite_eq_right hL] at R; omega
  have S0 : ∀ l : Fin 3, l ≠ 1 → fiveMixedRoundsRun (2 * i + 1 + 1) l = fiveMixedRoundsRun (2 * i + 1) l := fun l l1 => by
    rw [h2, h1]
    rcases fiveMixedRounds_three l with rfl | rfl | rfl
    · rfl
    · exact absurd rfl l1
    · rfl
  refine ⟨⟨D, L, g0⟩, ⟨1, S0, Or.inr ?_⟩, ⟨1, 0, 2, m3, S0 0 (by decide), S0 2 (by decide), ?_, ?_, ?_⟩, ?_⟩
  · rw [h1, h2]; exact fiveMixedRounds_clear1 fun h => by linarith
  · rw [h1, fiveLonely_sees]
    rintro l l1 l2 ⟨b, b0, b1, e0, -⟩
    obtain rfl := ((fiveMixedRounds_three l).resolve_left l2).resolve_left l1
    rw [fiveMixedRounds_s20, fiveMixedRounds_s10, fiveMixedRounds_s00] at e0; linarith
  · rw [h1, fiveLonely_sees]
    rintro l l1 l2 ⟨b, b0, b1, e0, -⟩
    obtain rfl := (fiveMixedRounds_three l).resolve_right fun h => h.elim l1 l2
    rw [fiveMixedRounds_s20, fiveMixedRounds_s10, fiveMixedRounds_s00] at e0; linarith
  · rw [h1]
    refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · rw [fiveMixedRounds_s00, fiveMixedRounds_s10, fiveMixedRounds_s20]; norm_num
    · rw [fiveMixedRounds_s01, fiveMixedRounds_s11, fiveMixedRounds_s21]; ring
  · rw [ite_eq_left L] at R; split_ifs at R <;> omega

theorem fiveMixedRounds_run_inj (r : ℕ) : Function.Injective (fiveMixedRoundsRun r) := by
  unfold fiveMixedRoundsRun; split_ifs <;> exact fiveMixedRounds_spot_inj _ _

/-- Every robot keeps its column; whoever moves goes down, and to the level of nobody. -/
theorem fiveMixedRounds_falls (r : ℕ) (j : Fin 3) : fiveMixedRoundsRun (r + 1) j 0 = fiveMixedRoundsRun r j 0 ∧
    0 ≤ fiveMixedRoundsRun r j 1 ∧ fiveMixedRoundsRun r j 1 ≤ 3 ∧
    (fiveMixedRoundsRun (r + 1) j ≠ fiveMixedRoundsRun r j → fiveMixedRoundsRun (r + 1) j 1 < fiveMixedRoundsRun r j 1 ∧
      ∀ k, k ≠ j → fiveMixedRoundsRun r k 1 ≠ fiveMixedRoundsRun (r + 1) j 1) := by
  obtain ⟨i, hi⟩ : ∃ i, r = 2 * i ∨ r = 2 * i + 1 := ⟨r / 2, by omega⟩
  have h0 := fiveMixedRounds_even i
  have h1 := fiveMixedRounds_odd i
  have h2 := fiveMixedRounds_next i
  have t0 : (0 : ℝ) < (1 / 2) ^ i := by positivity
  have t1 : ((1 : ℝ) / 2) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  generalize ((1 : ℝ) / 2) ^ i = t at h0 h1 h2 t0 t1
  rcases hi with rfl | rfl
  · rw [h0, h1]
    rcases fiveMixedRounds_three j with rfl | rfl | rfl
    · exact ⟨rfl, le_rfl, by rw [fiveMixedRounds_s01]; norm_num, fun h => absurd rfl h⟩
    · refine ⟨rfl, ?_, ?_, fun _ => ⟨?_, fun k hk => ?_⟩⟩ <;> try simp only [fiveMixedRounds_s11]
      any_goals linarith
      rcases fiveMixedRounds_three k with rfl | rfl | rfl
      · rw [fiveMixedRounds_s01]; exact fun h => by linarith
      · exact absurd rfl hk
      · rw [fiveMixedRounds_s21]; exact fun h => by linarith
    · refine ⟨rfl, ?_, ?_, fun _ => ⟨?_, fun k hk => ?_⟩⟩ <;> try simp only [fiveMixedRounds_s21]
      any_goals linarith
      rcases fiveMixedRounds_three k with rfl | rfl | rfl
      · rw [fiveMixedRounds_s01]; exact fun h => by linarith
      · rw [fiveMixedRounds_s11]; exact fun h => by linarith
      · exact absurd rfl hk
  · rw [h1, h2]
    rcases fiveMixedRounds_three j with rfl | rfl | rfl
    · exact ⟨rfl, le_rfl, by rw [fiveMixedRounds_s01]; norm_num, fun h => absurd rfl h⟩
    · refine ⟨rfl, ?_, ?_, fun _ => ⟨?_, fun k hk => ?_⟩⟩ <;> try simp only [fiveMixedRounds_s11]
      any_goals linarith
      rcases fiveMixedRounds_three k with rfl | rfl | rfl
      · rw [fiveMixedRounds_s01]; exact fun h => by linarith
      · exact absurd rfl hk
      · rw [fiveMixedRounds_s21]; exact fun h => by linarith
    · exact ⟨rfl, by rw [fiveMixedRounds_s21]; linarith, by rw [fiveMixedRounds_s21]; linarith, fun h => absurd rfl h⟩

/-- **No bounded number that depends on the places alone survives all clear rounds**: if it never falls in a round with one or two clear moves, it
does not grow in every solo round with a gain. -/
theorem fiveMixedRounds_no_potential (Φ : Config 3 → ℕ) (B : ℕ) (hB : ∀ p, Φ p ≤ B)
    (h1 : ∀ (c : ℕ → Config 3) (r : ℕ), (∀ r, Function.Injective (c r)) → ¬ FiveMixedRoundsWild c r → Φ (c r) ≤ Φ (c (r + 1)))
    (h2 : ∀ (c : ℕ → Config 3) (r : ℕ), (∀ r, Function.Injective (c r)) → FiveLonelySolo c r → FiveMixedRoundsGain c r →
      Φ (c r) < Φ (c (r + 1))) : False := by
  have key : ∀ i, i ≤ Φ (fiveMixedRoundsRun (2 * i)) := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      obtain ⟨⟨a1, -, -⟩, b1, b2, -⟩ := fiveMixedRounds_again i
      have x := h1 _ (2 * i) fiveMixedRounds_run_inj fun h => h.2 a1
      have y := h2 _ (2 * i + 1) fiveMixedRounds_run_inj b1 b2
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
      omega
  have := (key (B + 1)).trans (hB _)
  omega

end Again

end

end MobilityMatters.Survey.Separation.Opaque.FiveMixedRounds
