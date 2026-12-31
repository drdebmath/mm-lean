module

public import MobilityMatters.Survey.Separation.Opaque.FiveBills

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: the number of pairs in sight, and landings outside of robots alone in their column

Hub task #7227 (continues #7214), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as
printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings belong to Lemma 3, pp. 18-19).
**PARTIAL: a bound of the order `n ^ 2`, not `n`, for one of the two kinds (moves down from a level with robots on both sides), and only
between two rounds of the exceptional kind below, whose number is not bounded here.**  For the other kind (down onto a circle over a level pair) only a part of the
landings is counted.  Neither a bound for all landings outside nor a family against a linear one is given.  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| the ordered pairs of robots that see each other | `fiveLonelyPairs` | DEFINED |
| **one robot moves to a place on no line through two robots that it saw: the number of these pairs does not fall; it grows by two or more if the robot stood between two others, or now sees somebody on whose line through the new place there is nobody that it saw before** | `fiveLonely_move` | PROVED, hypotheses: distinct places before and after, all others rest, `FiveLonelyClear`; nothing on the program |
| where a robot below the ends goes | `fiveLonely_dest` | PROVED, hypotheses: `Chooser χ` (every one), distinct places, signs `1` or `-1`, a robot on each side; it stays, or `FiveLonelyClear`, or `FiveLonelyArc` |
| a move down from a level with robots on both sides is never a `FiveLonelyArc` | `fiveLonely_down` | PROVED, hypothesis: distinct places |
| a round in which at most one robot moves, and its move is `FiveLonelyClear` | `FiveLonelySolo` | DEFINED; the other rounds are counted by `fiveLonelyMixed` |
| what the other rounds are | `fiveLonely_mixed` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in this round: two robots move, or an end moves, or a robot makes a `FiveLonelyArc` |
| the rounds with a gain, over all series | `fiveLonely_gains` | PROVED, for every run of distinct places, rounds `t ≤ T`: `2 * gains ≤ n (n - 1) (mixed + 1)` |
| **the rounds with a move down from a level with robots on both sides, over all series** | `fiveLonely_sinks` | PROVED, hypothesis: `Run`, rounds `t ≤ T`: `2 * sinks ≤ n (n - 1) (mixed + 1) + 2 mixed` |
| such a round is `FiveLonelySolo` if no second robot moves | `fiveLonely_sink_solo` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in this round |
| the landings that are not counted: the new place is on a line through each robot newly in sight and a robot seen before | `fiveLonely_rest` | PROVED, for a move in a round without a gain |
| a bound on `fiveLonelyMixed`; a linear bound; a bound on the landings of `fiveLonely_rest` | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as a statement for every choice and every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The count

A robot `j` at `z` sees one robot on each ray from `z`.  `Good5` puts its new place `x` on no line through two of these.  So they are on different lines through `x`, and `x` has at
least as many lines with robots as `z` had rays.  At `x` robot `j` may hide two others from each other, but then it stands between them, and their line has two rays
with somebody in sight.  So what `j` sees more on such lines pays for the pairs that it now hides, and the pairs that it hid at `z` come back.

## What this says on the two kinds, and what not

* **Down from a level with robots on both sides.**  Each such move raises the number of pairs in sight if its round is `FiveLonelySolo`.  This number is at most `n (n - 1)`.  It can fall
  only in a round counted by `fiveLonelyMixed`.  The theorem counts all rounds with such a move (two in one round count once), also those that land inside the disc or start in a shared column.
* **Down onto a circle over a level pair.**  The move is counted if the robot then sees somebody new in a direction in which it saw nobody
  before on either side.  Else its new place is on a line through two robots, one of them hidden before the move (`fiveLonely_rest`), or it sees nobody new.  These landings are not bounded.
* Simultaneous moves are not covered: two robots that move in one round do not know each other's new places, and may come onto a line with a third one.

## The hand idea of #7214 (BY HAND, not proved here)

`m` lines through `e` and `m` lines through `f` do give up to `m ^ 2` places hidden from both ends.  This alone gives no family.  Each place must
also be on the circle over the level pair that the robot sees from the place before, and all wider pairs must be hidden there.
The next try was that `m` robots go one after another over the same `K` places.  An exact program (`ownscratch/lane1/t7227/fam.py`, rational numbers,
all conditions of `downBy` and `Good5` decided exactly) confirms the run of one robot with `K` landings outside for `K = 2` (16 robots) and `K = 4` (34 robots).
For `K = 6` its start fails, since a planned place is not `Good5`.  With more robots on the same places it stops (`K = 4` with two and with three, `K = 2` with three): a step is
less than a third of the way to every other column, and robots that wait and robots that are done are both too near.  By a rough count by hand, this rule lets only a number of
robots of the order of `K` share `K` places, while hiding the wider pairs in the plain way takes about `K ^ 2` robots.  So this way seems to give no more than linearly
many landings; this is no evidence for a linear bound.  It is one construction, not a search, and no proof that no family exists.  No search was run, so also not the control that the task names.

## What is left, as a flat list

1. A bound on the rounds of `fiveLonelyMixed`, first those with two robots that move at once.
2. The landings of `fiveLonely_rest`, and those after which the robot sees nobody new.
3. A linear bound in place of `n ^ 2`, or a family against it.
4. As before: ends that go inside, and robots on the level of the ends.  (`Widenings5` itself is FALSE for every `k`, `SixGoalEndsThree.sixGoalEndsThree_widenings`, hub task #7859; there is no way from rounds to its epochs to find.)
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveLonely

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

noncomputable section

open Classical

/-! ## Places between two places -/

section Between

/-- `z` is strictly between `x` and `y`. -/
def FiveLonelyMid (x y z : P) : Prop := ∃ b : ℝ, 0 < b ∧ b < 1 ∧ z 0 = x 0 + b * (y 0 - x 0) ∧ z 1 = x 1 + b * (y 1 - x 1)

theorem fiveLonely_mid_iff {x y z : P} : z ∈ openSegment ℝ x y ↔ FiveLonelyMid x y z := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, he⟩
    have h0 := congrArg (fun q : P => q 0) he
    have h1 := congrArg (fun q : P => q 1) he
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    have ea : a = 1 - b := by linarith
    subst ea
    exact ⟨b, hb, by linarith, by linarith, by linarith⟩
  · rintro ⟨b, b0, b1, h0, h1⟩
    refine ⟨1 - b, b, by linarith, b0, by ring, P_ext ?_ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith

theorem fiveLonely_mid_symm {x y z : P} (h : FiveLonelyMid x y z) : FiveLonelyMid y x z := by
  obtain ⟨b, b0, b1, h0, h1⟩ := h
  exact ⟨1 - b, by linarith, by linarith, by linarith, by linarith⟩

variable {n : ℕ} {p q : Config n} {i j k : Fin n}

theorem fiveLonely_sees : SeesOpaque p i j ↔ ∀ l, l ≠ i → l ≠ j → ¬ FiveLonelyMid (p i) (p j) (p l) := by
  unfold SeesOpaque
  simp only [fiveLonely_mid_iff]

theorem fiveLonely_sees_symm (h : SeesOpaque p i j) : SeesOpaque p j i := by
  rw [fiveLonely_sees] at h ⊢
  exact fun l h1 h2 h3 => h l h2 h1 (fiveLonely_mid_symm h3)

/-- Two places on one line through `x` have `turn` zero with it. -/
theorem fiveLonely_turn {u v x : P} {s t : ℝ} (hs : s ≠ 0) (h0 : s * (u 0 - x 0) = t * (v 0 - x 0))
    (h1 : s * (u 1 - x 1) = t * (v 1 - x 1)) : turn u v x = 0 := by
  have : s * turn u v x = 0 := by
    unfold turn
    linear_combination (v 1 - x 1) * h0 - (v 0 - x 0) * h1
  exact (mul_eq_zero.1 this).resolve_left hs

end Between

/-! ## The number of pairs in sight -/

section Pairs

variable {n : ℕ} {p q : Config n} {j : Fin n}

/-- The ordered pairs of robots that see each other. -/
def fiveLonelyPairs (p : Config n) : Finset (Fin n × Fin n) := Finset.univ.filter fun u => u.1 ≠ u.2 ∧ SeesOpaque p u.1 u.2

/-- Whom robot `j` sees. -/
def fiveLonelyView (p : Config n) (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun k => k ≠ j ∧ SeesOpaque p j k

/-- The pairs of other robots between which nobody but perhaps `j` stands. -/
def fiveLonelyFree (p : Config n) (j : Fin n) : Finset (Fin n × Fin n) := Finset.univ.filter fun u =>
  u.1 ≠ j ∧ u.2 ≠ j ∧ u.1 ≠ u.2 ∧ ∀ l, l ≠ j → l ≠ u.1 → l ≠ u.2 → ¬ FiveLonelyMid (p u.1) (p u.2) (p l)

/-- Those of them between which `j` stands. -/
def fiveLonelyCut (p : Config n) (j : Fin n) : Finset (Fin n × Fin n) :=
  (fiveLonelyFree p j).filter fun u => FiveLonelyMid (p u.1) (p u.2) (p j)

theorem fiveLonely_mem_view {k : Fin n} : k ∈ fiveLonelyView p j ↔ k ≠ j ∧ SeesOpaque p j k := by
  unfold fiveLonelyView; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem fiveLonely_mem_free {u : Fin n × Fin n} : u ∈ fiveLonelyFree p j ↔ u.1 ≠ j ∧ u.2 ≠ j ∧ u.1 ≠ u.2 ∧
    ∀ l, l ≠ j → l ≠ u.1 → l ≠ u.2 → ¬ FiveLonelyMid (p u.1) (p u.2) (p l) := by
  unfold fiveLonelyFree; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem fiveLonely_mem_cut {u : Fin n × Fin n} :
    u ∈ fiveLonelyCut p j ↔ u ∈ fiveLonelyFree p j ∧ FiveLonelyMid (p u.1) (p u.2) (p j) := Finset.mem_filter

theorem fiveLonely_cut_swap {i k : Fin n} (h : (i, k) ∈ fiveLonelyCut p j) : (k, i) ∈ fiveLonelyCut p j := by
  rw [fiveLonely_mem_cut, fiveLonely_mem_free] at h ⊢
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  exact ⟨⟨h2, h1, h3.symm, fun l l1 l2 l3 l4 => h4 l l1 l3 l2 (fiveLonely_mid_symm l4)⟩, fiveLonely_mid_symm h5⟩

/-- **The pairs in sight, counted around `j`.** -/
theorem fiveLonely_count (p : Config n) (j : Fin n) :
    (fiveLonelyPairs p).card + (fiveLonelyCut p j).card = (fiveLonelyFree p j).card + 2 * (fiveLonelyView p j).card := by
  have e1 := Finset.card_filter_add_card_filter_not (s := fiveLonelyFree p j) fun u => FiveLonelyMid (p u.1) (p u.2) (p j)
  have e2 := Finset.card_filter_add_card_filter_not (s := fiveLonelyPairs p) fun u => u.1 = j
  have e3 := Finset.card_filter_add_card_filter_not (s := (fiveLonelyPairs p).filter fun u => ¬ u.1 = j) fun u => u.2 = j
  have a1 : ((fiveLonelyPairs p).filter fun u => u.1 = j) = (fiveLonelyView p j).image fun k => (j, k) := by
    ext ⟨a, b⟩
    simp only [fiveLonelyPairs, fiveLonelyView, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨b, ⟨fun h => h1 h.symm, h2⟩, rfl, rfl⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨⟨fun h => h1 h.symm, h2⟩, rfl⟩
  have a2 : (((fiveLonelyPairs p).filter fun u => ¬ u.1 = j).filter fun u => u.2 = j) = (fiveLonelyView p j).image fun k => (k, j) := by
    ext ⟨a, b⟩
    simp only [fiveLonelyPairs, fiveLonelyView, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨a, ⟨h3, fiveLonely_sees_symm h2⟩, rfl, rfl⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨⟨⟨h1, fiveLonely_sees_symm h2⟩, h1⟩, rfl⟩
  have a3 : (((fiveLonelyPairs p).filter fun u => ¬ u.1 = j).filter fun u => ¬ u.2 = j) =
      (fiveLonelyFree p j).filter fun u => ¬ FiveLonelyMid (p u.1) (p u.2) (p j) := by
    ext ⟨a, b⟩
    simp only [fiveLonelyPairs, fiveLonelyFree, Finset.mem_filter, Finset.mem_univ, true_and, fiveLonely_sees]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h3, h4, h1, fun l _ l2 l3 => h2 l l2 l3⟩, h2 j (Ne.symm h3) (Ne.symm h4)⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      refine ⟨⟨⟨h3, fun l l1 l2 => ?_⟩, h1⟩, h2⟩
      by_cases h : l = j
      · rw [h]; exact h5
      · exact h4 l h l1 l2
  have c1 : ((fiveLonelyView p j).image fun k => (j, k)).card = (fiveLonelyView p j).card :=
    Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
  have c2 : ((fiveLonelyView p j).image fun k => (k, j)).card = (fiveLonelyView p j).card :=
    Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).1
  rw [a1, c1] at e2
  rw [a2, c2, a3] at e3
  unfold fiveLonelyCut
  omega

theorem fiveLonely_cut_view (hq : Function.Injective q) {i k : Fin n} (h : (i, k) ∈ fiveLonelyCut q j) : i ∈ fiveLonelyView q j := by
  rw [fiveLonely_mem_cut, fiveLonely_mem_free] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, c, c0, c1, e0, e1⟩ := h
  dsimp only at h1 h2 h3 h4 e0 e1
  rw [fiveLonely_mem_view, fiveLonely_sees]
  refine ⟨h1, ?_⟩
  rintro l lj li ⟨b, b0, b1, f0, f1⟩
  have s0 : 0 < c * (1 - b) := mul_pos c0 (by linarith)
  have s1 : c * (1 - b) < 1 := by nlinarith
  have g0 : q l 0 = q i 0 + c * (1 - b) * (q k 0 - q i 0) := by rw [f0, e0]; ring
  have g1 : q l 1 = q i 1 + c * (1 - b) * (q k 1 - q i 1) := by rw [f1, e1]; ring
  by_cases lk : l = k
  · subst lk
    refine h3 (hq (P_ext ?_ ?_))
    · have : (1 - c * (1 - b)) * (q l 0 - q i 0) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]
    · have : (1 - c * (1 - b)) * (q l 1 - q i 1) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]
  · exact h4 l lj li lk ⟨_, s0, s1, g0, g1⟩

theorem fiveLonely_cut_unique (hq : Function.Injective q) {i k k' : Fin n} (h : (i, k) ∈ fiveLonelyCut q j)
    (h' : (i, k') ∈ fiveLonelyCut q j) : k = k' := by
  rw [fiveLonely_mem_cut, fiveLonely_mem_free] at h h'
  obtain ⟨⟨h1, h2, h3, h4⟩, c, c0, c1, e0, e1⟩ := h
  obtain ⟨⟨-, h2', h3', h4'⟩, c', c0', c1', e0', e1'⟩ := h'
  dsimp only at h1 h2 h3 h4 e0 e1 h2' h3' h4' e0' e1'
  by_contra hne
  have key : ∀ {a b : Fin n} {s t : ℝ}, 0 < s → s < t → q j 0 = q i 0 + s * (q a 0 - q i 0) → q j 1 = q i 1 + s * (q a 1 - q i 1) →
      q j 0 = q i 0 + t * (q b 0 - q i 0) → q j 1 = q i 1 + t * (q b 1 - q i 1) → FiveLonelyMid (q i) (q a) (q b) := by
    intro a b s t s0 st a0 a1 b0 b1
    have t0 := s0.trans st
    refine ⟨s / t, div_pos s0 t0, (div_lt_one t0).2 st, ?_, ?_⟩
    · field_simp; linarith
    · field_simp; linarith
  rcases lt_trichotomy c c' with h | h | h
  · exact h4 k' h2' h3'.symm (Ne.symm hne) (key c0 h e0 e1 e0' e1')
  · subst h
    refine hne (hq (P_ext ?_ ?_))
    · have := mul_left_cancel₀ c0.ne' (show c * (q k 0 - q i 0) = c * (q k' 0 - q i 0) by linarith)
      linarith
    · have := mul_left_cancel₀ c0.ne' (show c * (q k 1 - q i 1) = c * (q k' 1 - q i 1) by linarith)
      linarith
  · exact h4' k h2 h3.symm hne (key c0' h e0' e1' e0 e1)

/-- Each cut pair has a member in `E`; then `E` has at least half as many members as there are cut pairs. -/
theorem fiveLonely_half (hq : Function.Injective q) {E : Finset (Fin n)} (h : ∀ u ∈ fiveLonelyCut q j, u.1 ∈ E ∨ u.2 ∈ E) :
    (fiveLonelyCut q j).card ≤ 2 * E.card := by
  have h1 : ((fiveLonelyCut q j).filter fun u => u.1 ∈ E).card ≤ E.card :=
    Finset.card_le_card_of_injOn Prod.fst (fun u hu => (Finset.mem_filter.1 hu).2) fun u hu v hv e => by
      obtain ⟨a, b⟩ := u
      obtain ⟨a', b'⟩ := v
      dsimp only at e
      subst e
      rw [fiveLonely_cut_unique hq (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hv).1]
  have h2 : ((fiveLonelyCut q j).filter fun u => u.2 ∈ E).card ≤ E.card :=
    Finset.card_le_card_of_injOn Prod.snd (fun u hu => (Finset.mem_filter.1 hu).2) fun u hu v hv e => by
      obtain ⟨a, b⟩ := u
      obtain ⟨a', b'⟩ := v
      dsimp only at e
      subst e
      rw [fiveLonely_cut_unique hq (fiveLonely_cut_swap (Finset.mem_filter.1 hu).1) (fiveLonely_cut_swap (Finset.mem_filter.1 hv).1)]
  have h3 : fiveLonelyCut q j ⊆ ((fiveLonelyCut q j).filter fun u => u.1 ∈ E) ∪ (fiveLonelyCut q j).filter fun u => u.2 ∈ E :=
    fun u hu => by
      rcases h u hu with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
  have := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  omega

/-- Robot `j` sees somebody on whose line through `j` there is nobody of `O`. -/
def FiveLonelyFresh (q : Config n) (j : Fin n) (O : Finset (Fin n)) : Prop :=
  ∃ k ∈ fiveLonelyView q j, ∀ w ∈ O, turn (q w) (q k) (q j) ≠ 0

/-- **What a robot sees from a place that is on no line through two robots of `O`.** -/
theorem fiveLonely_view (hq : Function.Injective q) {O : Finset (Fin n)} (hj : j ∉ O)
    (hO : ∀ k ∈ O, ∀ l ∈ O, k ≠ l → turn (q k) (q l) (q j) ≠ 0) :
    2 * O.card + (fiveLonelyCut q j).card + (if FiveLonelyFresh q j O then 2 else 0) ≤ 2 * (fiveLonelyView q j).card := by
  have ne : ∀ w ∈ O, w ≠ j := fun w hw e => hj (e ▸ hw)
  have K : ∀ w, w ≠ j → ∃ k, k ≠ j ∧ SeesOpaque q j k ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      q k 0 - q j 0 = t * (q w 0 - q j 0) ∧ q k 1 - q j 1 = t * (q w 1 - q j 1) := fun w hw => Distinct.exists_sees hq hw
  choose! κ κ1 κ2 κ3 using K
  have inj : Set.InjOn κ O := fun w hw w' hw' e => by
    by_contra hne
    obtain ⟨t, t0, -, a0, a1⟩ := κ3 w (ne w hw)
    obtain ⟨t', -, -, b0, b1⟩ := κ3 w' (ne w' hw')
    rw [← e] at b0 b1
    exact hO w hw w' hw' hne (fiveLonely_turn t0.ne' (a0.symm.trans b0) (a1.symm.trans b1))
  have sub : O.image κ ⊆ fiveLonelyView q j := fun k hk => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hk
    exact fiveLonely_mem_view.2 ⟨κ1 w (ne w hw), κ2 w (ne w hw)⟩
  have cE := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_image_of_injOn inj] at cE
  -- the line of a cut pair
  have line : ∀ i k, (i, k) ∈ fiveLonelyCut q j → ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s * (q i 0 - q j 0) = -t * (q k 0 - q j 0) ∧
      s * (q i 1 - q j 1) = -t * (q k 1 - q j 1) := fun i k h => by
    obtain ⟨-, c, c0, c1, e0, e1⟩ := fiveLonely_mem_cut.1 h
    dsimp only at e0 e1
    exact ⟨1 - c, c, by linarith, c0, by linarith, by linarith⟩
  have one : ∀ i k, (i, k) ∈ fiveLonelyCut q j → i ∈ fiveLonelyView q j \ O.image κ ∨ k ∈ fiveLonelyView q j \ O.image κ := by
    intro i k h
    have vi := fiveLonely_cut_view hq h
    have vk := fiveLonely_cut_view hq (fiveLonely_cut_swap h)
    by_contra hc
    obtain ⟨c1, c2⟩ := not_or.1 hc
    rw [Finset.mem_sdiff, not_and, not_not] at c1 c2
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (c1 vi)
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 (c2 vk)
    obtain ⟨t, t0, -, a0, a1⟩ := κ3 w (ne w hw)
    obtain ⟨t', t0', -, b0, b1⟩ := κ3 w' (ne w' hw')
    obtain ⟨s, r, s0, r0, d0, d1⟩ := line _ _ h
    rw [a0, b0] at d0
    rw [a1, b1] at d1
    by_cases e : w = w'
    · subst e
      have := (mul_pos s0 t0).trans_le (le_add_of_nonneg_right (mul_pos r0 t0').le)
      refine ne w hw (hq (P_ext ?_ ?_))
      · have h : (s * t + r * t') * (q w 0 - q j 0) = 0 := by linarith
        linarith [(mul_eq_zero.1 h).resolve_left this.ne']
      · have h : (s * t + r * t') * (q w 1 - q j 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 h).resolve_left this.ne']
    · exact hO w hw w' hw' e (fiveLonely_turn (s := s * t) (t := -r * t') (mul_pos s0 t0).ne' (by linarith) (by linarith))
  by_cases hF : FiveLonelyFresh q j O
  swap
  · rw [ite_eq_right hF]
    have := fiveLonely_half hq (E := fiveLonelyView q j \ O.image κ) fun u hu => one u.1 u.2 hu
    omega
  rw [ite_eq_left hF]
  obtain ⟨T, hT, hTO⟩ := hF
  have nT : ∀ w ∈ O, κ w ≠ T := fun w hw e => by
    obtain ⟨t, -, -, a0, a1⟩ := κ3 w (ne w hw)
    rw [e] at a0 a1
    refine hTO w hw ?_
    have : turn (q T) (q w) (q j) = 0 := fiveLonely_turn (s := 1) (t := t) one_ne_zero (by linarith) (by linarith)
    unfold turn at this ⊢; linarith
  have eT : T ∈ fiveLonelyView q j \ O.image κ := Finset.mem_sdiff.2 ⟨hT, fun h => by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h; exact nT w hw e⟩
  have pT : ∀ k, (T, k) ∈ fiveLonelyCut q j → k ∈ (fiveLonelyView q j \ O.image κ).erase T := fun k h => by
    have hk := (fiveLonely_mem_free.1 (fiveLonely_mem_cut.1 h).1).2.2.1
    refine Finset.mem_erase.2 ⟨fun e => hk e.symm, Finset.mem_sdiff.2 ⟨fiveLonely_cut_view hq (fiveLonely_cut_swap h), fun h' => ?_⟩⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h'
    obtain ⟨t, t0, -, a0, a1⟩ := κ3 w (ne w hw)
    obtain ⟨s, r, s0, r0, d0, d1⟩ := line _ _ h
    rw [a0] at d0
    rw [a1] at d1
    refine hTO w hw ?_
    have : turn (q T) (q w) (q j) = 0 := fiveLonely_turn (s := s) (t := -r * t) s0.ne' (by linarith) (by linarith)
    unfold turn at this ⊢; linarith
  have := fiveLonely_half hq (E := (fiveLonelyView q j \ O.image κ).erase T) fun u hu => by
    obtain ⟨a, b⟩ := u
    by_cases ha : a = T
    · subst ha; exact Or.inr (pT b hu)
    by_cases hb : b = T
    · subst hb; exact Or.inl (pT a (fiveLonely_cut_swap hu))
    · exact (one a b hu).imp (fun h => Finset.mem_erase.2 ⟨ha, h⟩) fun h => Finset.mem_erase.2 ⟨hb, h⟩
  have c := Finset.card_erase_add_one eT
  omega

/-- `x` is on no line through two robots that `j` sees. -/
def FiveLonelyClear (p : Config n) (j : Fin n) (x : P) : Prop :=
  ∀ k ∈ fiveLonelyView p j, ∀ l ∈ fiveLonelyView p j, k ≠ l → turn (p k) (p l) x ≠ 0

/-- Robot `j` stands between two others. -/
def FiveLonelyAmid (p : Config n) (j : Fin n) : Prop := ∃ k l, k ≠ j ∧ l ≠ j ∧ FiveLonelyMid (p k) (p l) (p j)

theorem fiveLonely_amid (hp : Function.Injective p) (h : FiveLonelyAmid p j) : 2 ≤ (fiveLonelyCut p j).card := by
  obtain ⟨k, l, kj, lj, c, c0, c1, e0, e1⟩ := h
  obtain ⟨k', k1, k2, t, t0, -, a0, a1⟩ := Distinct.exists_sees hp kj
  obtain ⟨l', l1, l2, s, s0, -, b0, b1⟩ := Distinct.exists_sees hp lj
  rw [fiveLonely_sees] at k2 l2
  -- `j` is between `k'` and `l'`
  have d1 : 0 < (1 - c) * s := mul_pos (by linarith) s0
  have d2 : 0 < c * t := mul_pos c0 t0
  have D : 0 < (1 - c) * s + c * t := add_pos d1 d2
  have f0 : (1 - c) * (p k 0 - p j 0) + c * (p l 0 - p j 0) = 0 := by linarith
  have f1 : (1 - c) * (p k 1 - p j 1) + c * (p l 1 - p j 1) = 0 := by linarith
  have M : FiveLonelyMid (p k') (p l') (p j) := by
    refine ⟨c * t / ((1 - c) * s + c * t), div_pos d2 D, (div_lt_one D).2 (by linarith), ?_, ?_⟩
    · have a0' : p k' 0 = p j 0 + t * (p k 0 - p j 0) := by linarith
      have b0' : p l' 0 = p j 0 + s * (p l 0 - p j 0) := by linarith
      rw [a0', b0']; field_simp; linear_combination (-(s * t)) * f0
    · have a1' : p k' 1 = p j 1 + t * (p k 1 - p j 1) := by linarith
      have b1' : p l' 1 = p j 1 + s * (p l 1 - p j 1) := by linarith
      rw [a1', b1']; field_simp; linear_combination (-(s * t)) * f1
  have hne : k' ≠ l' := fun e => by
    subst e
    obtain ⟨b, -, -, g0, g1⟩ := M
    exact k1 (hp (P_ext (by linarith) (by linarith)))
  have mem : (k', l') ∈ fiveLonelyCut p j := by
    rw [fiveLonely_mem_cut, fiveLonely_mem_free]
    refine ⟨⟨k1, l1, hne, ?_⟩, M⟩
    dsimp only
    rintro r rj rk rl ⟨b, b0, b1, g0, g1⟩
    obtain ⟨a, a0, a1, m0, m1⟩ := M
    rcases lt_trichotomy b a with h | h | h
    · refine k2 r rj rk ⟨1 - b / a, by rw [sub_pos, div_lt_one a0]; exact h, by linarith [div_pos b0 a0], ?_, ?_⟩
      · rw [g0, m0]; field_simp; ring
      · rw [g1, m1]; field_simp; ring
    · subst h; exact rj (hp (P_ext (by rw [g0, m0]) (by rw [g1, m1])))
    · have a2 : 0 < 1 - a := by linarith
      refine l2 r rj rl ⟨(b - a) / (1 - a), div_pos (by linarith) a2, (div_lt_one a2).2 (by linarith), ?_, ?_⟩
      · rw [g0, m0]; field_simp; ring
      · rw [g1, m1]; field_simp; ring
  have : ({(k', l'), (l', k')} : Finset (Fin n × Fin n)) ⊆ fiveLonelyCut p j := fun u hu => by
    rcases Finset.mem_insert.1 hu with h | h
    · rw [h]; exact mem
    · rw [Finset.mem_singleton.1 h]; exact fiveLonely_cut_swap mem
  have c2 := Finset.card_le_card this
  rwa [Finset.card_pair fun e => hne (Prod.mk.inj e).1] at c2

/-- **One robot moves to a place on no line through two robots that it saw: the number of pairs in sight does not fall.**  It grows
by two or more if the robot stood between two others, and also if from its new place it sees somebody on whose line through
this place there is nobody that it saw before. -/
theorem fiveLonely_move (hp : Function.Injective p) (hq : Function.Injective q) (h : ∀ i, i ≠ j → q i = p i)
    (hc : FiveLonelyClear p j (q j)) : (fiveLonelyPairs p).card ≤ (fiveLonelyPairs q).card ∧
      (FiveLonelyAmid p j ∨ FiveLonelyFresh q j (fiveLonelyView p j) → (fiveLonelyPairs p).card + 2 ≤ (fiveLonelyPairs q).card) := by
  have nv : ∀ k ∈ fiveLonelyView p j, k ≠ j := fun k hk => (fiveLonely_mem_view.1 hk).1
  have V := fiveLonely_view hq (O := fiveLonelyView p j) (fun hj => nv j hj rfl) fun k hk l hl kl => by
    rw [h k (nv k hk), h l (nv l hl)]; exact hc k hk l hl kl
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
  rw [F] at c2
  constructor
  · split_ifs at V <;> omega
  · rintro (h1 | h1)
    · have := fiveLonely_amid hp h1
      split_ifs at V <;> omega
    · rw [ite_eq_left h1] at V; omega

theorem fiveLonely_pairs_le (p : Config n) : (fiveLonelyPairs p).card ≤ n * (n - 1) := by
  have : fiveLonelyPairs p ⊆ (Finset.univ : Finset (Fin n)).offDiag := fun u hu => by
    have := (Finset.mem_filter.1 hu).2.1
    exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, this⟩
  have h := Finset.card_le_card this
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h
  rwa [Nat.mul_sub_one]

end Pairs

/-! ## The moves of the rule -/

section Rule

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {i j : Fin n} {o : ℝ} {e f : Fin n} {χ : Choice}

/-- **The exception**: `j` is on the circle over two level robots `a`, `b` that it sees, below them, and it goes up, or everybody
that it sees is `a`, `b` or on this circle. -/
def FiveLonelyArc (p : Config n) (j : Fin n) (x : P) : Prop :=
  ∃ a b, p a 1 = p b 1 ∧ p a 0 < p b 0 ∧ p j 1 < p a 1 ∧ SeesOpaque p j a ∧ SeesOpaque p j b ∧
    (p j 1 - p a 1) ^ 2 = (p j 0 - p a 0) * (p b 0 - p j 0) ∧
    (p j 1 < x 1 ∨ ∀ k, k ≠ j → SeesOpaque p j k → k = a ∨ k = b ∨ (p k 1 - p a 1) ^ 2 = (p k 0 - p a 0) * (p b 0 - p k 0))

theorem fiveLonely_frame (hq : Function.Injective q) (hm : 0 < m) (hχ : Chooser χ) (hL : ∃ r, q r 0 < q i 0) (hR : ∃ r, q i 0 < q r 0) :
    rule5By χ (q i) (globalView col q i) = q i ∨ FiveLonelyClear q i (rule5By χ (q i) (globalView col q i)) ∨
      FiveLonelyArc q i (rule5By χ (q i) (globalView col q i)) := by
  have hown := own_not (col := col) (i := i) hq
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 < q i 0 := by
    obtain ⟨r, hr⟩ := hL
    obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_neg_of_pos_of_neg t0 (sub_neg.2 hr); linarith⟩
  obtain ⟨y', hy', hy0'⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, q i 0 < y 0 := by
    obtain ⟨r, hr⟩ := hR
    obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_pos t0 (sub_pos.2 hr); linarith⟩
  have hTm : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h y hy with h | ⟨h, -⟩ <;> linarith
    · rcases h y' hy' with h | ⟨h, -⟩ <;> linarith
  obtain ⟨haS, ha⟩ := left_mem ⟨y, hy⟩
  obtain ⟨hbS, hb⟩ := right_mem ⟨y, hy⟩
  have xa := (ha y hy).trans_lt hy0
  have xb := hy0'.trans_le (hb y' hy')
  obtain ⟨a, a1, a2, ea⟩ := mem_vis.1 haS
  obtain ⟨b, b1, b2, eb⟩ := mem_vis.1 hbS
  unfold rule5By
  rw [ite_eq_right hTm]
  rw [← ea] at haS xa ⊢
  rw [← eb] at hbS xb ⊢
  have hab := xa.trans xb
  have hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := ⟨_, haS, xa.ne⟩
  have good : ∀ x, Good5 ((globalView col q i).image Prod.fst) (q i) x → FiveLonelyClear q i x := fun x h k hk l hl kl => by
    obtain ⟨k1, k2⟩ := fiveLonely_mem_view.1 hk
    obtain ⟨l1, l2⟩ := fiveLonely_mem_view.1 hl
    exact h.2.2 _ (mem_vis.2 ⟨k, k1, k2, rfl⟩) _ (mem_vis.2 ⟨l, l1, l2, rfl⟩) fun e => kl (hq e)
  have sink := good _ (sink_good5 (a := q a) (b := q b) hχ hc hown)
  unfold midRule5By
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · rw [ite_eq_left c1]
    split_ifs
    · exact Or.inr (Or.inl sink)
    · exact Or.inl rfl
  rw [ite_eq_right c1]
  obtain ⟨hl, -⟩ := not_not.1 c1
  by_cases c3 : q i 1 = q a 1
  · rw [ite_eq_left c3]; exact Or.inr (Or.inl sink)
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c4]; exact Or.inl rfl
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have c6 := not_exists.1 c6
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  by_cases c5 : OnCirc (q a) (q b) (q i)
  swap
  · rw [ite_eq_right c5]
    unfold looseRule5By
    split_ifs with d1 d2 d3
    · exact Or.inl rfl
    · exact Or.inr (Or.inl sink)
    · exact Or.inr (Or.inl (good _ (down_good5 hχ hc hab d1 c5)))
    · exact Or.inl rfl
  rw [ite_eq_left c5]
  have hS := good _ (slide5_good5 hχ hab haS hbS hown c5 hlt)
  have arc : ∀ x : P, (q i 1 < x 1 ∨ ∀ k, k ≠ i → SeesOpaque q i k → k = a ∨ k = b ∨
      (q k 1 - q a 1) ^ 2 = (q k 0 - q a 0) * (q b 0 - q k 0)) → FiveLonelyArc q i x := fun x h =>
    ⟨a, b, hl, hab, hlt, a2, b2, (onCirc_iff hab).1 c5, h⟩
  unfold circleRule5By
  split_ifs with d1 d2 d3 d4
  · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
        (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
    | stay => exact Or.inl rfl
    | project => exact Or.inr (Or.inl (good _ (good5_of_good (slide_good hab haS hbS hown c5 hlt))))
    | jump r =>
      obtain ⟨hL, hU, hr⟩ := act3_jump h
      obtain ⟨r0, r1, -⟩ := dive_strip hm hab (globalView col q i) hL hU
      rw [← hr] at r0 r1
      exact Or.inr (Or.inr (arc _ (Or.inl (dive_up hm hab haS hbS c5 hlt r0 r1))))
    | go u =>
      refine Or.inr (Or.inr (arc _ (Or.inr fun k k1 k2 => ?_)))
      rcases long_circ (globalView col q i) hab c6 d1 h (q k) (mem_vis.2 ⟨k, k1, k2, rfl⟩) with e | e | e
      · exact Or.inl (hq e)
      · exact Or.inr (Or.inl (hq e))
      · exact Or.inr (Or.inr ((onCirc_iff hab).1 e.1))
  · exact Or.inr (Or.inl hS)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hS)
  · exact Or.inl rfl

/-- **Where a robot below the ends goes**: it stays, or goes to a place on no line through two robots that it sees, or it is an
`FiveLonelyArc`. -/
theorem fiveLonely_dest (hχ : Chooser χ) (hp : Function.Injective p) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ∃ r, p r 0 < p j 0) (hR : ∃ r, p j 0 < p r 0) :
    step5 χ n m col τ s p j = p j ∨ FiveLonelyClear p j (step5 χ n m col τ s p j) ∨ FiveLonelyArc p j (step5 χ n m col τ s p j) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hq := fl_inj (hs j) hp
  have vs : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have k0 : ∀ k, fl (s j) p k 0 = s j * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl (s j) p k 1 = p k 1 := fun k => flip_one' _ _
  have kk : Program.flip (s j) (fl (s j) p j) = p j := Program.flip_flip (hs j) _
  obtain ⟨q, hqd⟩ : ∃ q, q = fl (s j) p := ⟨_, rfl⟩
  rw [← hqd] at hq vs e1 k0 k1 kk
  clear hqd
  have K := fiveLonely_frame (col := col) (i := j) (χ := χ) hq (Fin.pos (col j)) hχ
    (by rcases hs j with h | h
        · obtain ⟨r, hr⟩ := hL; exact ⟨r, by rw [k0, k0, h]; linarith⟩
        · obtain ⟨r, hr⟩ := hR; exact ⟨r, by rw [k0, k0, h]; linarith⟩)
    (by rcases hs j with h | h
        · obtain ⟨r, hr⟩ := hR; exact ⟨r, by rw [k0, k0, h]; linarith⟩
        · obtain ⟨r, hr⟩ := hL; exact ⟨r, by rw [k0, k0, h]; linarith⟩)
  generalize rule5By χ (q j) (globalView col q j) = y at K e1
  have x0 : step5 χ n m col τ s p j 0 = s j * y 0 := by rw [e1, flip_zero']
  have x1 : step5 χ n m col τ s p j 1 = y 1 := by rw [e1, flip_one']
  rcases K with K | K | ⟨a, b, hl, hab, hlt, a2, b2, hC, K⟩
  · left; rw [e1, K]; exact kk
  · refine Or.inr (Or.inl fun k hk l hl kl h => ?_)
    obtain ⟨k2, k3⟩ := fiveLonely_mem_view.1 hk
    obtain ⟨l2, l3⟩ := fiveLonely_mem_view.1 hl
    refine K k (fiveLonely_mem_view.2 ⟨k2, (vs k).2 k3⟩) l (fiveLonely_mem_view.2 ⟨l2, (vs l).2 l3⟩) kl ?_
    unfold turn at h ⊢
    rw [x0, x1] at h
    rw [k0, k0, k1, k1]
    rcases hs j with h' | h' <;> rw [h'] at h ⊢ <;> linarith
  · right; right
    generalize step5 χ n m col τ s p j = x at x0 x1 ⊢
    rw [k0, k0] at hab
    rw [k1, k1] at hl hlt
    rw [k0, k0, k0, k1, k1] at hC
    rcases hs j with h | h
    · rw [h] at hab hC
      refine ⟨a, b, hl, by linarith, hlt, (vs a).1 a2, (vs b).1 b2, by linarith, K.imp (fun h => by rwa [k1, ← x1] at h) fun K k h1 h2 => ?_⟩
      refine (K k h1 ((vs k).2 h2)).imp id (Or.imp id fun h3 => ?_)
      rw [k0, k0, k0, k1, k1, h] at h3; linarith
    · rw [h] at hab hC
      refine ⟨b, a, hl.symm, by linarith, by rwa [← hl], (vs b).1 b2, (vs a).1 a2, by rw [← hl]; linarith,
        K.imp (fun h => by rwa [k1, ← x1] at h) fun K k h1 h2 => ?_⟩
      rcases K k h1 ((vs k).2 h2) with h3 | h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inl h3
      · refine Or.inr (Or.inr ?_)
        rw [k0, k0, k0, k1, k1, h] at h3; rw [← hl]; linarith

theorem fiveLonely_between (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) : (∃ r, p r 0 < p j 0) ∧ ∃ r, p j 0 < p r 0 := by
  obtain ⟨s1, s2⟩ := H.strict je jf
  rcases H.ho with ho | ho <;> rw [ho] at s1 s2
  · exact ⟨⟨f, by linarith⟩, ⟨e, by linarith⟩⟩
  · exact ⟨⟨e, by linarith⟩, ⟨f, by linarith⟩⟩

/-- Robots on both sides of `j` on its own level, in sight or not. -/
def FiveLonelyLevel (p : Config n) (j : Fin n) : Prop := ∃ k l, p k 1 = p j 1 ∧ p l 1 = p j 1 ∧ p k 0 < p j 0 ∧ p j 0 < p l 0

theorem fiveLonely_level_amid (h : FiveLonelyLevel p j) : FiveLonelyAmid p j := by
  obtain ⟨k, l, h1, h2, h3, h4⟩ := h
  have D : 0 < p l 0 - p k 0 := by linarith
  refine ⟨k, l, fun e => by rw [e] at h3; exact lt_irrefl _ h3, fun e => by rw [e] at h4; exact lt_irrefl _ h4,
    (p j 0 - p k 0) / (p l 0 - p k 0), div_pos (by linarith) D, (div_lt_one D).2 (by linarith), ?_, ?_⟩
  · field_simp; ring
  · rw [h1, h2]; ring

/-- **A move down from a level with robots on both sides ends on no line through two robots in sight**, for every choice. -/
theorem fiveLonely_down (hp : Function.Injective p) (h : FiveLonelyLevel p j) {x : P} (hx : x 1 < p j 1) : ¬ FiveLonelyArc p j x := by
  rintro ⟨a, b, hl, hab, hlt, -, -, hC, K⟩
  have K := K.resolve_left (by linarith)
  obtain ⟨k, l, h1, h2, h3, h4⟩ := h
  have side : ∀ r, r ≠ j → p r 1 = p j 1 → ∃ t : ℝ, 0 < t ∧ (p r 0 - p j 0 = 0 ∨
      t * (p r 0 - p j 0) = p a 0 + p b 0 - 2 * p j 0) := by
    intro r rj r1
    obtain ⟨u, u1, u2, t, t0, -, e0, e1⟩ := Distinct.exists_sees hp rj
    have hu : p u 1 = p j 1 := by rw [r1] at e1; linarith
    have C := ((K u u1 u2).resolve_left fun e => by rw [e] at hu; linarith).resolve_left fun e => by rw [e] at hu; linarith
    rw [hu, hC] at C
    refine ⟨t, t0, ?_⟩
    have : (p u 0 - p j 0) * (p a 0 + p b 0 - p u 0 - p j 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · left; rw [h] at e0; exact (mul_eq_zero.1 e0.symm).resolve_left t0.ne'
    · right; linarith
  obtain ⟨t, t0, h5⟩ := side k (fun e => by rw [e] at h3; exact lt_irrefl _ h3) h1
  obtain ⟨t', t0', h6⟩ := side l (fun e => by rw [e] at h4; exact lt_irrefl _ h4) h2
  have h5 := h5.resolve_left (by linarith)
  have h6 := h6.resolve_left (by linarith)
  have a1 := mul_pos t0 (sub_pos.2 h3)
  have a2 := mul_pos t0' (sub_pos.2 h4)
  linarith

end Rule

/-! ## The count over the rounds -/

section Rounds

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t T r : ℕ}

/-- In round `r` at most one robot moves, and it goes to a place on no line through two robots that it saw. -/
def FiveLonelySolo (c : ℕ → Config n) (r : ℕ) : Prop :=
  ∃ j, (∀ i, i ≠ j → c (r + 1) i = c r i) ∧ (c (r + 1) j = c r j ∨ FiveLonelyClear (c r) j (c (r + 1) j))

/-- In round `r` a robot moves that stood between two others, or that sees afterwards somebody on whose line through its new
place there is nobody that it saw before. -/
def FiveLonelyGain (c : ℕ → Config n) (r : ℕ) : Prop :=
  ∃ j, c (r + 1) j ≠ c r j ∧ (FiveLonelyAmid (c r) j ∨ FiveLonelyFresh (c (r + 1)) j (fiveLonelyView (c r) j))

/-- The number of rounds from `t` to `T - 1` that are not `FiveLonelySolo`. -/
def fiveLonelyMixed (c : ℕ → Config n) (t T : ℕ) : ℕ := ((Finset.Ico t T).filter fun r => ¬ FiveLonelySolo c r).card

/-- A robot other than `e`, `f` goes down in round `r` from a level with robots on both sides of it. -/
def FiveLonelySink (c : ℕ → Config n) (e f : Fin n) (r : ℕ) : Prop :=
  ∃ j, j ≠ e ∧ j ≠ f ∧ c (r + 1) j 1 < c r j 1 ∧ FiveLonelyLevel (c r) j

/-- **One round.** -/
theorem fiveLonely_round (hc : ∀ r, Function.Injective (c r)) (h : FiveLonelySolo c r) :
    (fiveLonelyPairs (c r)).card + (if FiveLonelyGain c r then 2 else 0) ≤ (fiveLonelyPairs (c (r + 1))).card := by
  obtain ⟨j, h1, h2⟩ := h
  by_cases h3 : c (r + 1) j = c r j
  · have e : c (r + 1) = c r := funext fun i => by
      by_cases hi : i = j
      · rw [hi, h3]
      · exact h1 i hi
    have : ¬ FiveLonelyGain c r := by rintro ⟨i, hi, -⟩; exact hi (by rw [e])
    rw [ite_eq_right this, e]; omega
  · have M := fiveLonely_move (hc r) (hc (r + 1)) h1 (h2.resolve_left h3)
    split_ifs with hG
    · obtain ⟨i, hi, hG⟩ := hG
      have : i = j := by by_contra hne; exact hi (h1 i hne)
      subst this
      exact M.2 hG
    · exact M.1

/-- **The rounds with a gain**, for every run of distinct places: at most `n (n - 1) / 2` for each stretch between two rounds that are not
`FiveLonelySolo`. -/
theorem fiveLonely_gains (hc : ∀ r, Function.Injective (c r)) (htT : t ≤ T) :
    2 * ((Finset.Ico t T).filter fun r => FiveLonelySolo c r ∧ FiveLonelyGain c r).card ≤ n * (n - 1) * (fiveLonelyMixed c t T + 1) := by
  have key : (fiveLonelyPairs (c t)).card + 2 * ((Finset.Ico t T).filter fun r => FiveLonelySolo c r ∧ FiveLonelyGain c r).card ≤
      (fiveLonelyPairs (c T)).card + n * (n - 1) * fiveLonelyMixed c t T := by
    induction T, htT using Nat.le_induction with
    | base => simp
    | succ T htT ih =>
      unfold fiveLonelyMixed at ih ⊢
      simp only [Finset.card_filter, Finset.sum_Ico_succ_top htT] at ih ⊢
      by_cases hS : FiveLonelySolo c T
      · have := fiveLonely_round hc hS
        by_cases hG : FiveLonelyGain c T
        · rw [ite_eq_left hG] at this
          rw [ite_eq_left ⟨hS, hG⟩, ite_eq_right (not_not.2 hS)]
          simp only [Nat.add_zero, Nat.mul_add, Nat.mul_one]; omega
        · rw [ite_eq_right hG] at this
          rw [ite_eq_right fun h => hG h.2, ite_eq_right (not_not.2 hS)]
          simp only [Nat.add_zero]; omega
      · have := fiveLonely_pairs_le (c T)
        rw [ite_eq_right fun h => hS h.1, ite_eq_left hS]
        simp only [Nat.add_zero, Nat.mul_add, Nat.mul_one]; omega
  have := fiveLonely_pairs_le (c T)
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- **What a round is that is not `FiveLonelySolo`**, with level ends and all others lower: two robots move, or an end moves, or one robot
below makes a move that is a `FiveLonelyArc`. -/
theorem fiveLonely_mixed (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (h : ¬ FiveLonelySolo c r) :
    (∃ i k, i ≠ k ∧ c (r + 1) i ≠ c r i ∧ c (r + 1) k ≠ c r k) ∨ c (r + 1) e ≠ c r e ∨ c (r + 1) f ≠ c r f ∨
      ∃ j, j ≠ e ∧ j ≠ f ∧ FiveLonelyArc (c r) j (c (r + 1) j) := by
  by_contra hc
  obtain ⟨c1, hc⟩ := not_or.1 hc
  obtain ⟨c2, hc⟩ := not_or.1 hc
  obtain ⟨c3, c4⟩ := not_or.1 hc
  by_cases hm : ∃ j, c (r + 1) j ≠ c r j
  swap
  · exact h ⟨e, fun i _ => by by_contra hi; exact hm ⟨i, hi⟩, Or.inl (not_not.1 c2)⟩
  obtain ⟨j, hj⟩ := hm
  have je : j ≠ e := fun h => hj (by rw [h]; exact not_not.1 c2)
  have jf : j ≠ f := fun h => hj (by rw [h]; exact not_not.1 c3)
  refine h ⟨j, fun i hi => by by_contra hi'; exact c1 ⟨i, j, hi, hi', hj⟩, Or.inr ?_⟩
  obtain ⟨s, hs, es⟩ := hr.step r
  obtain ⟨hL, hR⟩ := fiveLonely_between H je jf
  have D := fiveLonely_dest (col := col) (τ := σ r) (j := j) hχ (hr.inj r) hs hL hR
  rw [← es] at D
  exact (D.resolve_left hj).resolve_right fun h => c4 ⟨j, je, jf, h⟩

/-- **The moves down from a level with robots on both sides**, over all rounds from `t` to `T`, for every choice: at most about `n ^ 2 / 2`
rounds for each stretch between two rounds that are not `FiveLonelySolo`. -/
theorem fiveLonely_sinks (hr : Run (step5 χ) col σ c) (htT : t ≤ T) :
    2 * ((Finset.Ico t T).filter fun r => FiveLonelySink c e f r).card ≤
      n * (n - 1) * (fiveLonelyMixed c t T + 1) + 2 * fiveLonelyMixed c t T := by
  have h1 := fiveLonely_gains hr.inj htT
  have sub : ((Finset.Ico t T).filter fun r => FiveLonelySink c e f r) ⊆
      ((Finset.Ico t T).filter fun r => FiveLonelySolo c r ∧ FiveLonelyGain c r) ∪ (Finset.Ico t T).filter fun r => ¬ FiveLonelySolo c r := by
    intro r hr
    obtain ⟨h2, j, -, -, h3, h4⟩ := Finset.mem_filter.1 hr
    by_cases hS : FiveLonelySolo c r
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h2, hS, j, fun e => by rw [e] at h3; exact lt_irrefl _ h3, Or.inl ?_⟩)
      exact fiveLonely_level_amid h4
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h2, hS⟩)
  have h2 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  unfold fiveLonelyMixed at h1 ⊢
  omega

/-- **A round with such a move is `FiveLonelySolo` unless a second robot moves**, for every choice. -/
theorem fiveLonely_sink_solo (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (h : FiveLonelySink c e f r)
    (h1 : ∀ i k, c (r + 1) i ≠ c r i → c (r + 1) k ≠ c r k → i = k) : FiveLonelySolo c r := by
  obtain ⟨j, je, jf, h2, h3⟩ := h
  have hj : c (r + 1) j ≠ c r j := fun e => by rw [e] at h2; exact lt_irrefl _ h2
  refine ⟨j, fun i hi => by by_contra hi'; exact hi (h1 i j hi' hj), Or.inr ?_⟩
  obtain ⟨s, hs, es⟩ := hr.step r
  obtain ⟨hL, hR⟩ := fiveLonely_between H je jf
  have D := fiveLonely_dest (col := col) (τ := σ r) (j := j) hχ (hr.inj r) hs hL hR
  rw [← es] at D
  exact (D.resolve_left hj).resolve_right (fiveLonely_down (hr.inj r) h3 h2)

/-- **The landings that are not counted**: if a robot moves in a round without a gain, then its new place is on a line through every
robot that it sees now and did not see before, and some other robot that it saw before. -/
theorem fiveLonely_rest (h : ¬ FiveLonelyGain c r) {j k : Fin n} (hj : c (r + 1) j ≠ c r j) (hk : k ≠ j)
    (h1 : SeesOpaque (c (r + 1)) j k) (h2 : ¬ SeesOpaque (c r) j k) :
    ∃ w, w ≠ j ∧ w ≠ k ∧ SeesOpaque (c r) j w ∧ turn (c (r + 1) w) (c (r + 1) k) (c (r + 1) j) = 0 := by
  by_contra hc
  refine h ⟨j, hj, Or.inr ⟨k, fiveLonely_mem_view.2 ⟨hk, h1⟩, fun w hw h3 => hc ?_⟩⟩
  obtain ⟨w1, w2⟩ := fiveLonely_mem_view.1 hw
  exact ⟨w, w1, fun e => h2 (e ▸ w2), w2, h3⟩

end Rounds

end

end MobilityMatters.Survey.Separation.Opaque.FiveLonely
