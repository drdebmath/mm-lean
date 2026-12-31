module

public import MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
public import MobilityMatters.Survey.Separation.Opaque.FiveEndRounds
public import MobilityMatters.Survey.Separation.Opaque.FiveFirstPair

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: five robots, `Lifts5` is proved

Hub task #7370 (continues #7353), on our revised program (fifth revision,
`Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for [Pyati2026Separation],
Theorem 1 (arXiv version 2510.22434, pp. 17-23; Lemma 1 / Lemma 3, pp. 18-19).

`FiveCircleFlag.lean` (#7353) reduces Goal3 within a fixed number of epochs to four open statements:
`Lifts5 c`, `Leaves5 k`, `Wides5 w`, `Quiet5 d`. Here the first is proved for five robots, for every
start, chooser, colouring and schedule, with the constant 4. The other three stay open.

| source | Lean name | status |
|---|---|---|
| our program: an active robot between the ends sinks, keeps its level or goes to the circle (every `n`) | `fiveGoal_turn`, `fiveGoal_arc`, `fiveGoal_go` | PROVED, hypotheses: `Chooser χ`, distinct robots, `Broad`, signs |
| our program: how far an end goes (every `n`) | `fiveGoal_far` | PROVED, the hypotheses in its statement |
| no robot between the ends passes a top robot (`n = 5`) | `fiveGoal_behind` | PROVED, hypotheses: `Round`, `Sharp`, not `Level` |
| the state after an end went inside | `FiveGoalWait`, `FiveGoalUp` | DEFINED |
| an end goes inside: this state holds | `fiveGoal_start`, `fiveGoal_inside` | PROVED, hypotheses: `FiveGoalStep`, the state before |
| from this state the ends are level within 7 epochs (`n = 5`) | `fiveGoal_reach` | PROVED, hypotheses: `Chooser χ`, `Run` |
| Lemma 1 / 3, pp. 18-19, first half: level ends within 20 epochs from every start, all epochs counted (`n = 5`) | `fiveGoal_epochs` | PROVED, hypotheses: `Chooser χ`, `Run` |
| **`Lifts5` with the constant 4 at `n = 5`** | `fiveGoal_lifts` | PROVED, hypotheses: `Chooser χ`, `Run`, those of `Lifts5` |
| every start leads to level ends in 21 epochs | `fiveGoal_level_leads` | PROVED, hypothesis: `Chooser χ` |
| Goal3 within `21 + (k + w + d + 3) * 5` epochs, `n = 5` | `fiveGoal_goal` | PROVED (CONDITIONAL: `Leaves5 k`, `Wides5 w`, `Quiet5 d`), hypothesis: `Chooser χ` |
| few epochs in which an end goes inside | `Leaves5 k` | OPEN |
| few epochs in which the ends widen | `Wides5 w` | OPEN |
| few quiet epochs | `Quiet5 d` | OPEN |
| Theorem 1, pp. 17-23 | `Theorem1` | OPEN |

A row marked CONDITIONAL is an implication; its hypotheses are proved nowhere, so Goal3 within a
fixed number of epochs is NOT proved here for five robots. `FiveGoalStep` is no assumption about the
program: `fiveGoal_step` proves it for every round of a run with ends that are not level.

## The argument

1. Before the first round in which an end goes inside there are at most `2 * n + 1 = 11` epochs
   (`FiveFourAfter.lean` and the files before it).
2. In that round the end `e` sees only robots of the circle, its partner is on the top level and a
   robot is on the heir place. Everything hidden from `e` is on one ray behind the circle. So the
   last top robot between the ends, `u`, is seen by the other end `b`: the state `FiveGoalWait`.
3. Nobody between the ends passes a top robot. In the waiting state either `b` climbs to the level
   of `u` (`FiveGoalUp`), or `u` sinks and an end is alone on top. If an end goes inside once more,
   the waiting state holds again.
4. In `FiveGoalUp` the end `b` cannot go inside, because the robot between is flat and the heir
   place is deep. So the top robots sink, and `b` is alone on top. From there three epochs are
   enough (`FiveEndRounds.lean`). Steps 3 and 4 cost at most 7 epochs.

## The search before the proof

Exact arithmetic, five robots, random fair schedules, outside Lean: evidence, no proof.

* Before level ends: 9216 starts planted next to a round in which an end goes inside. Never a second
  such round, and level ends at most 2 epochs later.
* After level ends (for the three open statements): 3739 runs, 1165 of them from starts of the kind
  that puts robots on or near an heir place. All but 2 reached the full semicircle; those 2 were cut off by the search
  after 60 idle rounds. In a second batch of 1169 of these runs the cut was made only if no robot
  can move, and all reached it. Per run at most 1 epoch with an end that goes inside, 1 with a
  widening and 2 quiet ones.
* Limits: colours are not modelled, and neither is a robot with a complete view on the circle.

No counterexample to any of the four was found. Which of the three open ones is the weakest is NOT
decided. The search gives no exact run against any of them; `Leaves5` is the one whose event random
starts almost never show, so the search says least about it.

## What is left, as a flat list

* `Leaves5 k` and `Wides5 w` for five robots: OPEN. `Quiet5 d` is no longer needed for five robots:
  `FiveQuiet.fiveQuiet_goal` (`Opaque/FiveQuiet.lean`, hub task #7372) has only the other two as open hypotheses.
* `FiveCircleFlagGoal` for five robots without these hypotheses: OPEN.
* `Lifts5` for six or more robots: OPEN. `fiveGoal_behind` and all that follows use `n = 5`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveGoal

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
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveFar (FiveFarBrief fiveFarWidth)
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun (fiveEndlessRun_circ_swap)
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveEndRounds
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveShallow (lemma1_two)

noncomputable section

open Classical

/-! ## What a robot between the ends does -/

section Turn

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {i j a b c e u w : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

/-- `a` and `b` are the two ends of the view of `j`: `b` on the side `o`, `a` on the other side; in one column the lowest robot counts. -/
structure FiveGoalHull (o : ℝ) (p : Config n) (j a b : Fin n) : Prop where
  na : a ≠ j
  nb : b ≠ j
  sa : SeesOpaque p j a
  sb : SeesOpaque p j b
  left : ∀ k, k ≠ j → SeesOpaque p j k → o * p a 0 < o * p k 0 ∨ (p k 0 = p a 0 ∧ p a 1 ≤ p k 1)
  right : ∀ k, k ≠ j → SeesOpaque p j k → o * p k 0 < o * p b 0 ∨ (p k 0 = p b 0 ∧ p b 1 ≤ p k 1)

/-- **The turn of an active robot between the ends**, by the two ends `a`, `b` of its view: it sinks from their common level; it sinks from the level of one of them,
if it sees nobody higher; it stays; or it is below the common level of `a` and `b`, sees nobody else so high, and stays below this level. -/
def FiveGoalTurn (o : ℝ) (p : Config n) (j : Fin n) (x : P) : Prop :=
  ∃ a b, FiveGoalHull o p j a b ∧
    ((FiveFirstPairSunk p j x ∧ p j 1 = p a 1 ∧ p j 1 = p b 1) ∨
     (FiveFirstPairSunk p j x ∧ (p j 1 = p a 1 ∨ p j 1 = p b 1) ∧ ∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≤ p j 1) ∨
     (x = p j ∧ ¬ ((p j 1 = p a 1 ∨ p j 1 = p b 1) ∧ ∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≤ p j 1)) ∨
     (p a 1 = p b 1 ∧ p j 1 < p a 1 ∧ x 1 < p a 1 ∧ ∀ k, k ≠ j → SeesOpaque p j k → k = a ∨ k = b ∨ p k 1 < p a 1))

theorem fiveGoal_frame (hq : Function.Injective q) (hm : 0 < m) (hχ : Chooser χ) (hb : Broad q)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst))) :
    FiveGoalTurn 1 q i (rule5By χ (q i) (globalView col q i)) := by
  have hown := own_not (col := col) (i := i) hq
  have hc := fiveFirstPair_other (col := col) hq hb i
  unfold rule5By
  rw [ite_eq_right hT]
  obtain ⟨hL, hR⟩ := not_or.1 hT
  unfold LeftTerm at hL
  unfold RightTerm at hR
  push Not at hL hR
  obtain ⟨y, hy, y0, y1⟩ := hL
  obtain ⟨y', hy', y0', y1'⟩ := hR
  obtain ⟨haS, haL⟩ := left_mem ⟨y, hy⟩
  obtain ⟨hbS, hbL⟩ := right_mem ⟨y, hy⟩
  have hal := fun y hy => left_low (S := (globalView col q i).image Prod.fst) (y := y) hy
  have hbl := fun y hy => right_low (S := (globalView col q i).image Prod.fst) (y := y) hy
  obtain ⟨a, na, sa, ha⟩ := mem_vis.1 haS
  obtain ⟨b, nb, sb, hb'⟩ := mem_vis.1 hbS
  rw [← ha] at haS haL hal ⊢
  rw [← hb'] at hbS hbL hbl ⊢
  have ha0 : q a 0 ≤ q i 0 := (haL y hy).trans y0
  have hb0 : q i 0 ≤ q b 0 := y0'.trans (hbL y' hy')
  have vis : ∀ k, k ≠ i → SeesOpaque q i k → q k ∈ (globalView col q i).image Prod.fst := fun k k1 k2 => mem_vis.2 ⟨k, k1, k2, rfl⟩
  have H : FiveGoalHull 1 q i a b := by
    refine ⟨na, nb, sa, sb, fun k k1 k2 => ?_, fun k k1 k2 => ?_⟩
    · rcases (haL _ (vis k k1 k2)).lt_or_eq with h | h
      · left; linarith
      · exact Or.inr ⟨h.symm, hal _ (vis k k1 k2) h.symm⟩
    · rcases (hbL _ (vis k k1 k2)).lt_or_eq with h | h
      · left; linarith
      · exact Or.inr ⟨h, hbl _ (vis k k1 k2) h⟩
  have sunk := fiveFirstPair_sink (col := col) (i := i) hχ hq (q a) (q b) hc
  refine ⟨a, b, H, ?_⟩
  unfold midRule5By
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · rw [ite_eq_left c1]
    by_cases h : (q i 1 = q a 1 ∨ q i 1 = q b 1) ∧ ∀ y ∈ (globalView col q i).image Prod.fst, y 1 ≤ q i 1
    · rw [ite_eq_left h]
      exact Or.inr (Or.inl ⟨sunk, h.1, fun k k1 k2 => h.2 _ (vis k k1 k2)⟩)
    · rw [ite_eq_right h]
      refine Or.inr (Or.inr (Or.inl ⟨rfl, fun h' => h ⟨h'.1, fun y hy => ?_⟩⟩))
      obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
      exact h'.2 k k1 k2
  rw [ite_eq_right c1]
  obtain ⟨hl, hab⟩ := not_not.1 c1
  by_cases c3 : q i 1 = q a 1
  · rw [ite_eq_left c3]; exact Or.inl ⟨sunk, c3, c3.trans hl⟩
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c4]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, fun h => h.1.elim c3 fun h' => c3 (h'.trans hl.symm)⟩))
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have c6 := not_exists.1 c6
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  right; right; right
  refine ⟨hl, hlt, ?_, fun k k1 k2 => ?_⟩
  swap
  · by_cases ka : k = a
    · exact Or.inl ka
    by_cases kb : k = b
    · exact Or.inr (Or.inl kb)
    exact Or.inr (Or.inr (not_le.1 fun h => c6 (q k) ⟨vis k k1 k2, fun h => ka (hq h), fun h => kb (hq h), h⟩))
  by_cases c5 : OnCirc (q a) (q b) (q i)
  swap
  · rw [ite_eq_right c5]
    unfold looseRule5By
    split_ifs with d1 d2 d3
    · exact hlt
    · exact sunk.1.trans hlt
    · exact ((down_low hχ hc hab d1 c5 hlt).2).trans hlt
    · exact hlt
  rw [ite_eq_left c5]
  have hS : slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) 1 < q a 1 :=
    lt_of_le_of_ne (lower_le _ _ _) ((slide5_good5 hχ hab haS hbS hown c5 hlt).2.1 _ haS).symm
  unfold circleRule5By
  split_ifs with d1 d2 d3 d4
  · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
        (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
    | stay => exact hlt
    | project => exact lt_of_le_of_ne (lower_le _ _ _) ((slide_good hab haS hbS hown c5 hlt).2.1 _ haS).symm
    | jump r => exact lt_of_le_of_ne (lower_le _ _ _) ((dive_short hm hab (globalView col q i) haS hbS c6 c5 hlt h).1.2.1 _ haS).symm
    | go u =>
      rcases fiveInside_go hq hm hl hab na.symm nb.symm hlt c5 (long_circ (globalView col q i) hab c6 d1 h) h with h' | h'
      · exact (congrArg (fun z : P => z 1) h').trans_lt hlt
      · exact h'
  · exact hS
  · exact hlt
  · exact hS
  · exact hlt

theorem fiveGoal_swap (h : FiveGoalTurn o p j x) : FiveGoalTurn (-o) p j x := by
  obtain ⟨a, b, H, h⟩ := h
  refine ⟨b, a, ⟨H.nb, H.na, H.sb, H.sa, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩, ?_⟩
  · exact (H.right k h1 h2).imp (fun h => by linarith) id
  · exact (H.left k h1 h2).imp (fun h => by linarith) id
  · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h3, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2.symm, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, fun h => h2 ⟨h.1.symm, h.2⟩⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨h1.symm, by rwa [← h1], by rwa [← h1], fun k a b => ?_⟩))
      rcases h4 k a b with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (by rwa [← h1]))

/-- **The turn in global terms**, for every choice, every sign of the frame and every number of robots. -/
theorem fiveGoal_turn (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j)
    (hσ : j ∈ τ) (ho : o = 1 ∨ o = -1) : FiveGoalTurn o p j (step5 χ n m col τ s p j) := by
  have key : FiveGoalTurn (s j) p j (step5 χ n m col τ s p j) := by
    rw [fiveFirstPair_turn (χ := χ) (m := m) (col := col) hs hσ]
    obtain ⟨a, b, H, h⟩ := fiveGoal_frame (col := col) (fl_inj (hs j) hp) (Fin.pos (col j)) hχ (fiveFirstPair_broad (hs j) hb)
      (fivePairRounds_mid (col := col) (hs j) hp n1 n2)
    have vs : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
    have s0 : s j ≠ 0 := by rcases hs j with h | h <;> rw [h] <;> norm_num
    refine ⟨a, b, ⟨H.na, H.nb, (vs a).1 H.sa, (vs b).1 H.sb, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩, ?_⟩
    · refine (H.left k h1 ((vs k).2 h2)).imp (fun h => ?_) fun h => ?_
      · simpa only [flip_zero', one_mul] using h
      · simp only [flip_zero', flip_one'] at h; exact ⟨mul_left_cancel₀ s0 h.1, h.2⟩
    · refine (H.right k h1 ((vs k).2 h2)).imp (fun h => ?_) fun h => ?_
      · simpa only [flip_zero', one_mul] using h
      · simp only [flip_zero', flip_one'] at h; exact ⟨mul_left_cancel₀ s0 h.1, h.2⟩
    · generalize rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) = y at h ⊢
      simp only [flip_one', vs] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inl ⟨fiveFirstPair_sunkBack (hs j) h1, h2⟩
      · exact Or.inr (Or.inl ⟨fiveFirstPair_sunkBack (hs j) h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [h1]; exact Program.flip_flip (hs j) _, h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, by rw [flip_one']; exact h3, h4⟩))
  rcases ho with rfl | rfl <;> rcases hs j with h | h <;> rw [h] at key
  · exact key
  · simpa using fiveGoal_swap key
  · exact fiveGoal_swap key
  · exact key

/-- A lower robot between the ends stays below the top level. -/
theorem fiveGoal_low (H : FiveGoalTurn o p j x) (top : ∀ i, p i 1 ≤ p c 1) (h : p j 1 < p c 1) : x 1 < p c 1 := by
  obtain ⟨a, b, -, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h1, -⟩⟩ := H
  · exact h1.1.trans h
  · exact h1.1.trans h
  · rw [h1]; exact h
  · exact h1.trans_le (top a)

/-- A top robot between the ends stays, or it sinks. -/
theorem fiveGoal_high (H : FiveGoalTurn o p j x) (top : ∀ i, p i 1 ≤ p j 1) :
    ∃ a b, FiveGoalHull o p j a b ∧ ((x = p j ∧ p a 1 < p j 1 ∧ p b 1 < p j 1) ∨ (FiveFirstPairSunk p j x ∧ (p j 1 = p a 1 ∨ p j 1 = p b 1))) := by
  obtain ⟨a, b, H, ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩ | ⟨-, h1, -⟩⟩ := H
  · exact ⟨a, b, H, Or.inr ⟨h1, Or.inl h2⟩⟩
  · exact ⟨a, b, H, Or.inr ⟨h1, h2⟩⟩
  · exact ⟨a, b, H, Or.inl ⟨h1, lt_of_le_of_ne (top a) fun h => h2 ⟨Or.inl h.symm, fun k _ _ => top k⟩,
      lt_of_le_of_ne (top b) fun h => h2 ⟨Or.inr h.symm, fun k _ _ => top k⟩⟩⟩
  · exact absurd (top a) (not_le.2 h1)

theorem fiveGoal_abs (ho : o = 1 ∨ o = -1) {x y z t : ℝ} (h : |x - y| < |z - y| / t) (hz : o * y < o * z) :
    o * x - o * y < (o * z - o * y) / t ∧ o * y - o * x < (o * z - o * y) / t := by
  have h1 : |z - y| = o * z - o * y := by
    rcases ho with rfl | rfl
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  rw [h1] at h
  obtain ⟨h2, h3⟩ := abs_lt.1 h
  rcases ho with rfl | rfl <;> constructor <;> linarith

theorem fiveGoal_count (hn : n = 5) {l : List (Fin n)} (h : l.Nodup) (h6 : l.length = 6) : False := by
  have := h.length_le_card
  rw [Fintype.card_fin] at this
  omega

/-- **Nobody between the ends passes a top robot** (five robots), as long as the ends are not on one level. -/
theorem fiveGoal_behind (hn : n = 5) (hp : Function.Injective p) (R : Round τ p q) (S : Sharp p q) (hL : ¬ Level p) (top : ∀ i, p i 1 ≤ p c 1)
    (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (ho : o = 1 ∨ o = -1) (h : o * p j 0 < o * p c 0) : o * q j 0 < o * p c 0 := by
  have ne : p c 0 ≠ p j 0 := fun h' => by rw [h'] at h; exact lt_irrefl _ h
  by_contra hno
  have hno := not_lt.1 hno
  have far : |p c 0 - p j 0| / 3 ≤ |q j 0 - p j 0| := by
    by_contra h'
    have := (fiveGoal_abs ho (not_le.1 h') h).1
    linarith
  have hj : j ∈ longs p q := Finset.mem_filter.2 ⟨Finset.mem_univ _, n1, n2, c, ne, far⟩
  rcases R.mid j n1 n2 with h1 | ⟨h1, -, -⟩ | ⟨a, b, hl, ha, hb, xa, xb, -, hA⟩
  · rw [h1] at hno; linarith
  · exact absurd (h1 c ne) (not_lt.2 far)
  have cj : c ≠ j := fun h' => ne (by rw [h'])
  have ca : p a 0 < p c 0 := by rcases ho with rfl | rfl <;> linarith
  have cb : p c 0 < p b 0 := by rcases ho with rfl | rfl <;> linarith
  have aj : a ≠ j := fun h' => by rw [h'] at ha; exact lt_irrefl _ ha
  have bj : b ≠ j := fun h' => by rw [h'] at hb; exact lt_irrefl _ hb
  have ac : a ≠ c := fun h' => by rw [h'] at ca; exact lt_irrefl _ ca
  have bc : b ≠ c := fun h' => by rw [h'] at cb; exact lt_irrefl _ cb
  have ab : a ≠ b := fun h' => by rw [h'] at ha; linarith
  by_cases la : p a 1 = p c 1
  · have hj1 : p j 1 < p c 1 := by
      refine lt_of_le_of_ne (top j) fun h' => ?_
      have h1 := (onCirc_iff (ha.trans hb)).1 hA.1
      rw [h', la, sub_self] at h1
      have := mul_pos (sub_pos.2 ha) (sub_pos.2 hb)
      linarith [zero_pow (M₀ := ℝ) two_ne_zero]
    have hns : ¬ SeesOpaque p j c := fun h' => by
      have h1 := (onCirc_iff (ha.trans hb)).1 (hA.2 c cj h')
      rw [la, sub_self] at h1
      have := mul_pos (sub_pos.2 ca) (sub_pos.2 cb)
      linarith [zero_pow (M₀ := ℝ) two_ne_zero]
    obtain ⟨k, kj, kc, ⟨t, t0, t1, k0, k1⟩, -⟩ := StageInside.nearest hp hns
    have k2 : p k 1 < p c 1 := by nlinarith
    have ka : k ≠ a := fun h' => by rw [h'] at k2; exact k2.ne la
    have kb : k ≠ b := fun h' => by rw [h'] at k2; exact k2.ne (hl.symm.trans la)
    have k3 : p a 0 < p k 0 ∧ p k 0 < p b 0 := by
      rcases le_total (p j 0) (p c 0) with h' | h'
      · constructor <;> nlinarith
      · constructor <;> nlinarith
    refine hL ⟨a, b, ⟨ha.trans hb, fun i ia ib => ?_⟩, hl⟩
    by_cases ij : i = j
    · rw [ij]; exact ⟨ha, hb⟩
    by_cases ic : i = c
    · rw [ic]; exact ⟨ca, cb⟩
    by_cases ik : i = k
    · rw [ik]; exact k3
    exact (fiveGoal_count hn (l := [i, j, c, k, a, b]) (by
      simp [ij, ic, ik, ia, ib, cj.symm, kj.symm, aj.symm, bj.symm, kc.symm, ac.symm, bc.symm, ka, kb, ab]) rfl).elim
  · obtain ⟨u, v, e1, e2, e3, e4, e5⟩ := S j hj (-o) (fiveInside_neg ho)
    rcases (top u).lt_or_eq with h1 | h1
    · have := e5 c h1 (by linarith)
      linarith
    · have uc : u ≠ c := fun h' => by rw [h'] at e3; linarith
      have vc : v ≠ c := fun h' => by rw [h'] at e4; linarith
      have uv : u ≠ v := fun h' => by rw [h'] at e3; linarith
      have uj : u ≠ j := fun h' => by rw [h'] at e2; exact lt_irrefl _ e2
      have vj : v ≠ j := fun h' => by rw [e1, h'] at e2; exact lt_irrefl _ e2
      have ua : u ≠ a := fun h' => la (by rw [← h']; exact h1)
      have va : v ≠ a := fun h' => la (by rw [← h', ← e1]; exact h1)
      have ub : u ≠ b := fun h' => la (by rw [hl, ← h']; exact h1)
      have vb : v ≠ b := fun h' => la (by rw [hl, ← h', ← e1]; exact h1)
      exact fiveGoal_count hn (l := [u, v, c, j, a, b]) (by
        simp [uc, vc, uv, uj, vj, ua, va, ub, vb, cj, ac.symm, bc.symm, aj.symm, bj.symm, ab]) rfl

end Turn

/-! ## One top robot between the ends -/

section Side

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {i j a b c e u w : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

/-- `u` is a top robot, `b` is the end of the side `o`; at most one other robot is not behind `u`, seen from `b`, and it is lower; every other top robot `c` that is no end has
all others behind it. -/
structure FiveGoalSide (o : ℝ) (p : Config n) (u b : Fin n) : Prop where
  hb : Outer o p b
  ub : u ≠ b
  top : ∀ j, p j 1 ≤ p u 1
  low : ∀ i, i ≠ u → i ≠ b → o * p u 0 ≤ o * p i 0 → p i 1 < p u 1
  one : ∀ i j, i ≠ u → i ≠ b → j ≠ u → j ≠ b → o * p u 0 ≤ o * p i 0 → o * p u 0 ≤ o * p j 0 → i = j
  row : ∀ c, c ≠ u → c ≠ b → p c 1 = p u 1 → ¬ Outer (-o) p c → ∀ i, i ≠ u → i ≠ b → i ≠ c → o * p i 0 < o * p c 0

/-- **The state before `b` climbs**: `b` is lower than `u`. -/
structure FiveGoalWait (o : ℝ) (p : Config n) (u b : Fin n) : Prop extends FiveGoalSide o p u b where
  lt : p b 1 < p u 1

/-- `u` is the only top robot, the end of the side `-o` apart. -/
def FiveGoalAlone (o : ℝ) (p : Config n) (u b : Fin n) : Prop := ∀ c, c ≠ u → c ≠ b → p c 1 = p u 1 → Outer (-o) p c

/-- **The state after `b` has climbed**: `b` is on the level of `u`, and the robot between them is not deep. -/
structure FiveGoalUp (o : ℝ) (p : Config n) (u b : Fin n) : Prop extends FiveGoalSide o p u b where
  lev : p b 1 = p u 1
  flat : ∀ i, i ≠ u → i ≠ b → o * p u 0 ≤ o * p i 0 → p u 1 - p i 1 < o * p b 0 - o * p i 0

theorem fiveGoal_hull_outer (H : FiveGoalHull o p j a c) (hb : Outer o p b) (bj : b ≠ j) (h : SeesOpaque p j b) : c = b := by
  by_contra hne
  rcases H.right b bj h with h1 | ⟨h1, h2⟩ <;> rcases hb c hne with h3 | ⟨h3, h4⟩
  · linarith
  · rw [h3] at h1; exact lt_irrefl _ h1
  · rw [h1] at h3; exact lt_irrefl _ h3
  · linarith

/-- The robot between `u` and `b` sees both. -/
theorem fiveGoal_between_sees (_ho : o = 1 ∨ o = -1) (H : FiveGoalSide o p u b) (wu : w ≠ u) (wb : w ≠ b) (hw : o * p u 0 ≤ o * p w 0) :
    SeesOpaque p w u ∧ SeesOpaque p w b := by
  have lw := H.low w wu wb hw
  have hwb := H.hb.le w
  constructor <;> refine Distinct.sees_of fun l l1 l2 t t0 t1 e0 e1 => ?_
  · have e2 : o * p l 0 = o * p w 0 + t * (o * p u 0 - o * p w 0) := by rw [← e0]; ring
    by_cases lb : l = b
    · rw [lb] at e2 e1
      rcases H.hb w wb with h | ⟨h, h'⟩
      · nlinarith
      · nlinarith [H.top b]
    · exact l1 (H.one l w l2 lb wu wb (by nlinarith) hw)
  · have e2 : o * p l 0 = o * p w 0 + t * (o * p b 0 - o * p w 0) := by rw [← e0]; ring
    by_cases lu : l = u
    · rw [lu] at e1; nlinarith [H.top b]
    · exact l1 (H.one l w lu l2 wu wb (by nlinarith) hw)

/-- **The robot between `u` and the lower end `b` stays**, or it sinks from the level of `b`. -/
theorem fiveGoal_wait_stay (ho : o = 1 ∨ o = -1) (H : FiveGoalWait o p u b) (wu : w ≠ u) (wb : w ≠ b) (hw : o * p u 0 ≤ o * p w 0) (T : FiveGoalTurn o p w x) :
    x = p w ∨ (FiveFirstPairSunk p w x ∧ p w 1 = p b 1) := by
  obtain ⟨su, sb⟩ := fiveGoal_between_sees ho H.toFiveGoalSide wu wb hw
  have lw := H.low w wu wb hw
  obtain ⟨a, c, K, h⟩ := T
  obtain rfl := fiveGoal_hull_outer K H.hb wb.symm sb
  rcases h with ⟨h', -, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h1, -, -, h⟩
  · exact Or.inr ⟨h', h⟩
  · exact absurd (h u wu.symm su) (not_le.2 lw)
  · exact Or.inl h
  · have := H.lt
    rcases h u wu.symm su with h | h | h
    · rw [h] at this; linarith
    · exact absurd h H.ub
    · linarith

/-- **The robot between `u` and the end `b` on its level stays**, if the other end `e` is lower. -/
theorem fiveGoal_up_stay (ho : o = 1 ∨ o = -1) (hp : Function.Injective p) (H : FiveGoalUp o p u b) (le : p e 1 < p u 1) (wu : w ≠ u) (wb : w ≠ b)
    (we : w ≠ e) (hw : o * p u 0 ≤ o * p w 0) (T : FiveGoalTurn o p w x) : x = p w := by
  obtain ⟨su, sb⟩ := fiveGoal_between_sees ho H.toFiveGoalSide wu wb hw
  have lw := H.low w wu wb hw
  have lev := H.lev
  have eu : e ≠ u := fun h => by rw [h] at le; exact lt_irrefl _ le
  have eb : e ≠ b := fun h => by rw [h] at le; linarith
  obtain ⟨a, c, K, h⟩ := T
  obtain rfl := fiveGoal_hull_outer K H.hb wb.symm sb
  rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h1, -, -, h⟩
  · linarith
  · exact absurd (h u wu.symm su) (not_le.2 lw)
  · exact h
  exfalso
  obtain rfl : u = a := by
    rcases h u wu.symm su with h | h | h
    · exact h
    · exact absurd h H.ub
    · linarith
  have xe : o * p e 0 < o * p u 0 := by
    by_contra h'
    exact we (H.one w e wu wb eu eb hw (not_lt.1 h'))
  have right : ∀ k, k ≠ w → SeesOpaque p w k → o * p u 0 ≤ o * p k 0 := fun k k1 k2 => by
    rcases K.left k k1 k2 with h | ⟨h, -⟩
    · exact h.le
    · rw [h]
  by_cases se : SeesOpaque p w e
  · exact absurd (right e we.symm se) (not_le.2 xe)
  obtain ⟨l, lw', le', ⟨t, t0, t1, e0, e1⟩, sl⟩ := StageInside.nearest hp se
  have e2 : o * p l 0 = o * p w 0 + t * (o * p e 0 - o * p w 0) := by rw [e0]; ring
  have hwb := H.hb.le w
  by_cases lu : l = u
  · rw [lu] at e1; nlinarith
  by_cases lb : l = c
  · rw [lb] at e2; nlinarith
  exact lw' (H.one l w lu lb wu wb (right l lw' sl) hw)

end Side

/-! ## What one round gives -/

section Step

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {i j a b c e h u w l : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

theorem fiveGoal_block (H : SeesOpaque p i j) (li : l ≠ i) (lj : l ≠ j) (B : StageInside.Between p i l j) : False := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  refine H l li lj ⟨1 - t, t, by linarith, t0, by ring, P_ext ?_ ?_⟩
  · have : ((1 - t) • p i + t • p j) 0 = (1 - t) * p i 0 + t * p j 0 := by simp
    rw [this, e0]; ring
  · have : ((1 - t) • p i + t • p j) 1 = (1 - t) * p i 1 + t * p j 1 := by simp
    rw [this, e1]; ring

theorem fiveGoal_between (ho : o = 1 ∨ o = -1) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) (h0 : o * p l 0 = o * p i 0 + t * (o * p j 0 - o * p i 0))
    (h1 : p l 1 = p i 1 + t * (p j 1 - p i 1)) : StageInside.Between p i l j := by
  refine ⟨t, t0, t1, ?_, h1⟩
  rcases ho with rfl | rfl <;> linarith

/-- A robot between two others on their level hides them from each other. -/
theorem fiveGoal_level_block (ho : o = 1 ∨ o = -1) (h1 : o * p i 0 < o * p l 0) (h2 : o * p l 0 < o * p j 0) (e1 : p l 1 = p i 1) (e2 : p j 1 = p i 1) :
    ¬ SeesOpaque p i j := fun H => by
  have h3 : 0 < o * p j 0 - o * p i 0 := by linarith
  have li : l ≠ i := fun h => by rw [h] at h1; exact lt_irrefl _ h1
  have lj : l ≠ j := fun h => by rw [h] at h2; exact lt_irrefl _ h2
  refine fiveGoal_block H li lj
    (fiveGoal_between ho (t := (o * p l 0 - o * p i 0) / (o * p j 0 - o * p i 0)) (div_pos (by linarith) h3) ((div_lt_one h3).2 (by linarith)) ?_ ?_)
  · rw [div_mul_cancel₀ _ h3.ne']; ring
  · rw [e1, e2]; ring

theorem fiveGoal_circ (ho : o = 1 ∨ o = -1) {A B z : P} (hl : A 1 = B 1) (h : o * B 0 < o * A 0) :
    OnCirc A B z ↔ (A 1 - z 1) ^ 2 = (o * z 0 - o * B 0) * (o * A 0 - o * z 0) := by
  rcases ho with rfl | rfl
  · rw [fiveEndlessRun_circ_swap hl, onCirc_iff (by linarith), hl]
    constructor <;> intro h <;> linarith
  · rw [onCirc_iff (by linarith)]
    constructor <;> intro h <;> linarith

theorem fiveGoal_hull_swap (H : FiveGoalHull o p j a b) : FiveGoalHull (-o) p j b a :=
  ⟨H.nb, H.na, H.sb, H.sa, fun k h1 h2 => (H.right k h1 h2).imp (fun h => by linarith) id, fun k h1 h2 => (H.left k h1 h2).imp (fun h => by linarith) id⟩

theorem fiveGoal_ends (H : FiveGoalHull 1 q j a b) :
    leftEnd ((globalView col q j).image Prod.fst) = q a ∧ rightEnd ((globalView col q j).image Prod.fst) = q b := by
  have ma : q a ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨a, H.na, H.sa, rfl⟩
  have mb : q b ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨b, H.nb, H.sb, rfl⟩
  obtain ⟨haS, haL⟩ := left_mem ⟨_, ma⟩
  obtain ⟨hbS, hbL⟩ := right_mem ⟨_, ma⟩
  obtain ⟨k, k1, k2, hk⟩ := mem_vis.1 haS
  obtain ⟨l, l1, l2, hl⟩ := mem_vis.1 hbS
  constructor
  · have h1 := haL _ ma
    rw [← hk] at h1 ⊢
    rcases H.left k k1 k2 with h | ⟨h, h'⟩
    · linarith
    · have h2 := left_low ma (by rw [← hk, h])
      rw [← hk] at h2
      exact P_ext h (le_antisymm h2 h')
  · have h1 := hbL _ mb
    rw [← hl] at h1 ⊢
    rcases H.right l l1 l2 with h | ⟨h, h'⟩
    · linarith
    · have h2 := right_low mb (by rw [← hl, h])
      rw [← hl] at h2
      exact P_ext h (le_antisymm h2 h')

/-- On the circle over the two ends of its view, with a robot on a heir place, itself or in sight, a robot stays or makes a small shift: in its frame. -/
theorem fiveGoal_arc_frame (hχ : Chooser χ) (hq : Function.Injective q) (ho : o = 1 ∨ o = -1) (K : FiveGoalHull o q j c e) (hlev : q c 1 = q e 1)
    (x1 : o * q c 0 < o * q j 0) (x2 : o * q j 0 < o * q e 0) (hlow : q j 1 < q e 1) (hC : (q e 1 - q j 1) ^ 2 = (o * q j 0 - o * q c 0) * (o * q e 0 - o * q j 0))
    (hT : ¬ (LeftTerm (q j) ((globalView col q j).image Prod.fst) ∨ RightTerm (q j) ((globalView col q j).image Prod.fst)))
    (hh : FivePairRoundsHeir m o q e c h) (sh : j = h ∨ SeesOpaque q j h) {y : P} (hy : y = rule5By χ (q j) (globalView col q j)) :
    y = q j ∨ ((q e 1 - y 1) ^ 2 = (o * y 0 - o * q c 0) * (o * q e 0 - o * y 0) ∧ y 1 < q e 1 ∧ FiveFarBrief q j y) := by
  have he : q e ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨e, K.nb, K.sb, rfl⟩
  have hf : q c ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨c, K.na, K.sa, rfl⟩
  obtain ⟨g1, g2⟩ := hh
  unfold fiveFarWidth at g1 g2
  rcases ho with rfl | rfl
  · obtain ⟨ha, hb⟩ := fiveGoal_ends (col := col) K
    have hab : q c 0 < q e 0 := by linarith
    have hR := radius_pos' hab
    have hu : Program.unit (q c) (q e) (q h) = polar 1 (brk m) 1 := by
      refine Prod.ext ?_ ?_ <;> simp only [Program.unit, Program.polar] <;> rw [div_eq_iff hR.ne', radius_of hab]
      · unfold midX; linarith
      · rw [g2, hlev]; ring
    rcases fiveAfterBoth_shift hχ hq hlev hab ha hb hf he hT ((onCirc_iff hab).2 (by rw [hlev]; linarith)) (by rw [hlev]; exact hlow)
      (Or.inl rfl) sh hu hy with h1 | ⟨h1, h2, h3, -⟩
    · exact Or.inl h1
    · rw [onCirc_iff hab, hlev] at h1
      rw [hlev] at h2
      exact Or.inr ⟨by linarith, h2, h3⟩
  · have K' := fiveGoal_hull_swap K
    rw [neg_neg] at K'
    obtain ⟨ha, hb⟩ := fiveGoal_ends (col := col) K'
    have hab : q e 0 < q c 0 := by linarith
    have hR := radius_pos' hab
    have hu : Program.unit (q e) (q c) (q h) = polar (-1) (brk m) 1 := by
      refine Prod.ext ?_ ?_ <;> simp only [Program.unit, Program.polar] <;> rw [div_eq_iff hR.ne', radius_of hab]
      · unfold midX; linarith
      · rw [g2]; ring
    rcases fiveAfterBoth_shift hχ hq hlev.symm hab ha hb he hf hT ((onCirc_iff hab).2 (by linarith)) hlow
      (Or.inr rfl) sh hu hy with h1 | ⟨h1, h2, h3, -⟩
    · exact Or.inl h1
    · rw [onCirc_iff hab] at h1
      exact Or.inr ⟨by linarith, h2, h3⟩

/-- The same in global terms. -/
theorem fiveGoal_arc (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (ho : o = 1 ∨ o = -1)
    (K : FiveGoalHull o p j c e) (hlev : p c 1 = p e 1) (x1 : o * p c 0 < o * p j 0) (x2 : o * p j 0 < o * p e 0) (hlow : p j 1 < p e 1)
    (hC : (p e 1 - p j 1) ^ 2 = (o * p j 0 - o * p c 0) * (o * p e 0 - o * p j 0)) (hh : FivePairRoundsHeir m o p e c h) (sh : j = h ∨ SeesOpaque p j h) :
    step5 χ n m col τ s p j = p j ∨ ((p e 1 - step5 χ n m col τ s p j 1) ^ 2 =
      (o * step5 χ n m col τ s p j 0 - o * p c 0) * (o * p e 0 - o * step5 χ n m col τ s p j 0) ∧ step5 χ n m col τ s p j 1 < p e 1 ∧
      FiveFarBrief p j (step5 χ n m col τ s p j)) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hT := fivePairRounds_mid (col := col) (hs j) hp n1 n2
  have vs : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have e2 : ∀ x : ℝ, o * s j * (s j * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs j) ho).2]
  have K' : FiveGoalHull (o * s j) (fl (s j) p) j c e := by
    refine ⟨K.na, K.nb, (vs c).2 K.sa, (vs e).2 K.sb, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
    · simp only [flip_zero', flip_one', e2]
      exact (K.left k h1 ((vs k).1 h2)).imp id fun h => ⟨by rw [h.1], h.2⟩
    · simp only [flip_zero', flip_one', e2]
      exact (K.right k h1 ((vs k).1 h2)).imp id fun h => ⟨by rw [h.1], h.2⟩
  have M := fiveGoal_arc_frame (col := col) hχ (fl_inj (hs j) hp) (sg_mul (hs j) ho).1 K' (by simp only [flip_one']; exact hlev)
    (by simp only [flip_zero', e2]; exact x1) (by simp only [flip_zero', e2]; exact x2) (by simp only [flip_one']; exact hlow)
    (by simp only [flip_zero', flip_one', e2]; exact hC) hT ((fivePairRounds_heir_flip (hs j) ho).2 hh) (sh.imp_right (vs h).2) rfl
  rw [fiveFirstPair_turn (χ := χ) (m := m) (col := col) hs hσ]
  generalize rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) = y at M ⊢
  rcases M with M | ⟨m1, m2, m3⟩
  · left; rw [M]; exact Program.flip_flip (hs j) _
  · right
    simp only [flip_zero', flip_one', e2] at m1 m2
    have e3 : ∀ z : ℝ, o * (s j * z) = o * s j * z := fun z => by ring
    refine ⟨by rw [flip_zero', flip_one', e3]; exact m1, by rw [flip_one']; exact m2, fun r hr => ?_⟩
    have h2 : fl (s j) p r 0 ≠ fl (s j) p j 0 := fun h => hr (by
      simp only [flip_zero'] at h
      rcases hs j with h' | h' <;> rw [h'] at h <;> linarith)
    have h3 := m3 r h2
    simp only [flip_zero'] at h3 ⊢
    rcases hs j with h' | h' <;> rw [h'] at h3 ⊢
    · simpa only [one_mul] using h3
    · have a1 : |-1 * y 0 - p j 0| = |y 0 - -1 * p j 0| := by rw [← abs_neg]; congr 1; ring
      have a2 : |-1 * p r 0 - -1 * p j 0| = |p r 0 - p j 0| := by rw [← abs_neg]; congr 1; ring
      rw [a1, ← a2]; exact h3

/-- **What an end `e` that goes inside knows**: a partner `c` on its level, a robot `h` on the heir place, all in sight on the circle over `e` and `c`; and where it lands. -/
structure FiveGoalGo (m : ℕ) (o : ℝ) (p : Config n) (e c h : Fin n) (x : P) : Prop where
  hm : 1 < m
  ce : c ≠ e
  sc : SeesOpaque p e c
  lc : p c 1 = p e 1
  xc : o * p c 0 < o * p e 0
  he : h ≠ e
  heir : FivePairRoundsHeir m o p e c h
  low : ∀ i, i ≠ e → i ≠ c → SeesOpaque p e i → p i 1 < p e 1
  circ : ∀ i, i ≠ e → SeesOpaque p e i → (p e 1 - p i 1) ^ 2 = (o * p i 0 - o * p c 0) * (o * p e 0 - o * p i 0)
  top : ∀ i, p i 1 ≤ p e 1
  x1 : (o * p e 0 + o * p c 0) / 2 < o * x 0
  x2 : o * x 0 < o * p h 0
  dep : (o * p e 0 - o * p c 0) / 3 ≤ p e 1 - x 1

theorem fiveGoal_go (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (nl : ¬ Level p)
    (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hlt : o * step5 χ n m col τ s p e 0 < o * p e 0) :
    ∃ c h, FiveGoalGo m o p e c h (step5 χ n m col τ s p e) := by
  have hN : ∀ o e f, ¬ Pair o p e f := fun o e f H => nl (by
    have h1 := H.lt
    have h2 := fun i a b => H.strict (j := i) a b
    rcases H.ho with rfl | rfl
    · exact ⟨f, e, ⟨by linarith, fun i a b => ⟨by linarith [(h2 i b a).1], by linarith [(h2 i b a).2]⟩⟩, H.lev⟩
    · exact ⟨e, f, ⟨by linarith, fun i a b => ⟨by linarith [(h2 i a b).2], by linarith [(h2 i a b).1]⟩⟩, H.lev.symm⟩)
  obtain ⟨hm, c, h, ce, sc, lc, xc, he', hh, low, x1, x2⟩ := fiveFirstPair_inside hp hb ho he hs hlt
  obtain ⟨-, u, v, hu, lu, xu, -, -, -, -, -, dep⟩ := fiveFirstPair_departs hχ hp hb hs hN ho he hlt
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have hσ : e ∈ τ := by
    by_contra h'
    rw [show step5 χ n m col τ s p e = p e from ite_eq_right h'] at hlt; exact lt_irrefl _ hlt
  have top : ∀ j, p j 1 ≤ p e 1 := fun j => by
    by_contra hno
    exact lt_asymm hlt (R.climb o e ho hb he hσ ⟨j, not_le.1 hno⟩).1
  obtain ⟨c2, c2e, xc2, lc2, A⟩ : ∃ c2, c2 ≠ e ∧ o * p c2 0 < o * step5 χ n m col τ s p e 0 ∧ p c2 1 = p e 1 ∧ AllOn p e e c2 := by
    rcases R.top o e ho hb he (fun ⟨j, h⟩ => not_le.2 h (top j)) with h1 | ⟨h1, -⟩ | ⟨-, h⟩
    · rw [h1] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd hlt (lt_asymm h1)
    · exact h
  have hC := fun i ie si => (fiveGoal_circ ho lc2.symm (xc2.trans hlt)).1 (A.2 i ie si)
  have cc : c2 = c := by
    have h1 := hC c ce sc
    rw [lc, sub_self, zero_pow two_ne_zero] at h1
    have h2 : o * p c 0 = o * p c2 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h <;> linarith
    refine hp (P_ext ?_ (lc2.trans lc.symm))
    rcases ho with rfl | rfl <;> linarith
  rw [cc] at hC
  have uc : o * p u 0 ≤ o * p c 0 := by
    by_contra h'
    exact fiveGoal_level_block ho (not_le.1 h') xu (lu.trans lc.symm) lc.symm (StageInside.sees_symm sc)
  exact ⟨c, h, hm, ce, sc, lc, xc, he', hh, low, hC, top, x1, x2, by linarith⟩

/-- The new place of an end that climbs is out by at least twice its height above every place that it knows. -/
theorem fiveGoal_out {A : Finset P} {z : P} (hz : z ∈ A) (hc : 2 ≤ A.card) :
    2 * (farL A 1 - z 1) ≤ z 0 - farL A 0 ∧ 2 * (farR A 1 - z 1) ≤ farR A 0 - z 0 := by
  have h1 := Distinct.lowOf_le hz fun y : P => y 0
  have h2 := Distinct.le_highOf hz fun y : P => y 0
  have h3 := Distinct.lowOf_le hz fun y : P => y 1
  have h4 := Distinct.le_highOf hz fun y : P => y 1
  simp only at h1 h2 h3 h4
  have h5 : highOf A (fun q => q 1) - z 1 ≤ span A ∧ 0 ≤ span A := by
    unfold span; constructor <;> linarith
  have h6 : (2 : ℝ) * span A ≤ A.card * span A := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h5.2
  have e0 : farL A 0 = lowOf A (fun q => q 0) - A.card * span A := by simp [farL]
  have e1 : farL A 1 = highOf A fun q => q 1 := by simp [farL]
  have e2 : farR A 0 = highOf A (fun q => q 0) + A.card * span A := by simp [farR]
  have e3 : farR A 1 = highOf A fun q => q 1 := by simp [farR]
  rw [e0, e1, e2, e3]
  constructor <;> linarith

theorem fiveGoal_out' {A : Finset P} {y z : P} (hz : z ∈ A) (hy : y ∈ A) (hc : 2 ≤ A.card) :
    2 * (z 0 - y 0) ≤ y 0 - farL A 0 ∧ 2 * (y 0 - z 0) ≤ farR A 0 - y 0 := by
  have h1 := Distinct.lowOf_le hz fun y : P => y 0
  have h2 := Distinct.le_highOf hz fun y : P => y 0
  have h3 := Distinct.lowOf_le hz fun y : P => y 1
  have h4 := Distinct.le_highOf hz fun y : P => y 1
  have h1' := Distinct.lowOf_le hy fun y : P => y 0
  have h2' := Distinct.le_highOf hy fun y : P => y 0
  simp only at h1 h2 h3 h4 h1' h2'
  have h5 : z 0 - y 0 ≤ span A ∧ y 0 - z 0 ≤ span A ∧ 0 ≤ span A := by
    unfold span; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h6 : (2 : ℝ) * span A ≤ A.card * span A := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h5.2.2
  have e0 : farL A 0 = lowOf A (fun q => q 0) - A.card * span A := by simp [farL]
  have e2 : farR A 0 = highOf A (fun q => q 0) + A.card * span A := by simp [farR]
  rw [e0, e2]
  constructor <;> linarith [h5.1, h5.2.1]

/-- An end with somebody above it lands far outside. -/
theorem fiveGoal_far (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hσ : e ∈ τ)
    (hov : Over p e) (hi : i = e ∨ SeesOpaque p e i) :
    p i 1 ≤ step5 χ n m col τ s p e 1 ∧ 2 * (step5 χ n m col τ s p e 1 - p i 1) ≤ o * step5 χ n m col τ s p e 0 - o * p i 0 ∧
      2 * (o * p e 0 - o * p i 0) ≤ o * step5 χ n m col τ s p e 0 - o * p e 0 := by
  obtain ⟨hv, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp hb ho he hs hσ
  have hq := fl_inj (hs e) hp
  have hown := own_not (col := col) (i := e) hq
  have hi' : fl (s e) p i ∈ insert (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) := by
    by_cases ie : i = e
    · rw [ie]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_vis.2 ⟨i, ie, (sees_flip (hs e) p e i).2 (hi.resolve_left ie), rfl⟩)
  obtain ⟨l, hl⟩ := hov
  obtain ⟨y, hy, t, t0, -, -, e2⟩ := ray_vis (col := col) hq (i := e) (r := l) fun h => by rw [h] at hl; exact lt_irrefl _ hl
  have hy1 : fl (s e) p e 1 < y 1 := by
    simp only [flip_one'] at e2 ⊢
    have := mul_pos t0 (sub_pos.2 hl)
    linarith
  have hc : 2 ≤ (insert (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)).card := by
    rw [Finset.card_insert_of_notMem hown]
    have := Finset.card_pos.2 ⟨y, hy⟩
    omega
  have h2 := Distinct.le_highOf hi' fun y : P => y 1
  obtain ⟨a1, a2⟩ := fiveGoal_out hi' hc
  have e3 : ∀ x : ℝ, o * (s e * x) = o * s e * x := fun x => by ring
  have e4 : o * p i 0 = o * s e * fl (s e) p i 0 := by rw [flip_zero', ← mul_assoc, (sg_mul (hs e) ho).2]
  have e5 : o * p e 0 = o * s e * fl (s e) p e 0 := by rw [flip_zero', ← mul_assoc, (sg_mul (hs e) ho).2]
  obtain ⟨a3, a4⟩ := fiveGoal_out' hi' (Finset.mem_insert_self (fl (s e) p e) _) hc
  rw [e1, flip_one', flip_zero', e3, e4, e5]
  simp only [flip_one'] at h2 a1 a2 a3 a4
  unfold endRule5
  rw [ite_eq_right fun h => absurd (h.2 y hy) (not_le.2 hy1)]
  rcases hv with ⟨h3, h4⟩ | ⟨h3, -, h4⟩
  · rw [ite_eq_left h4, h3]
    exact ⟨h2, by linarith, by linarith⟩
  · rw [ite_eq_right h4, h3]
    exact ⟨h2, by linarith, by linarith⟩

/-- **One round before the ends are level**: all that the proof below needs. -/
structure FiveGoalStep (m : ℕ) (τ : Set (Fin n)) (p q : Config n) : Prop where
  hn : n = 5
  hp : Function.Injective p
  hq : Function.Injective q
  hb : Broad p
  nl : ¬ Level p
  nl' : ¬ Level q
  R : Round τ p q
  S : Sharp p q
  turn : ∀ j ∈ τ, ¬ Outer 1 p j → ¬ Outer (-1) p j → ∀ o, o = 1 ∨ o = -1 → FiveGoalTurn o p j (q j)
  go : ∀ o e, o = 1 ∨ o = -1 → Outer o p e → o * q e 0 < o * p e 0 → ∃ c h, FiveGoalGo m o p e c h (q e)
  far : ∀ o e, o = 1 ∨ o = -1 → Outer o p e → e ∈ τ → Over p e → ∀ i, i = e ∨ SeesOpaque p e i →
    p i 1 ≤ q e 1 ∧ 2 * (q e 1 - p i 1) ≤ o * q e 0 - o * p i 0 ∧ 2 * (o * p e 0 - o * p i 0) ≤ o * q e 0 - o * p e 0
  arc : ∀ o j c e h, o = 1 ∨ o = -1 → ¬ Outer 1 p j → ¬ Outer (-1) p j → FiveGoalHull o p j c e → p c 1 = p e 1 → o * p c 0 < o * p j 0 →
    o * p j 0 < o * p e 0 → p j 1 < p e 1 → (p e 1 - p j 1) ^ 2 = (o * p j 0 - o * p c 0) * (o * p e 0 - o * p j 0) → FivePairRoundsHeir m o p e c h →
    j = h ∨ SeesOpaque p j h → q j = p j ∨ ((p e 1 - q j 1) ^ 2 = (o * q j 0 - o * p c 0) * (o * p e 0 - o * q j 0) ∧ q j 1 < p e 1 ∧ FiveFarBrief p j (q j))

theorem fiveGoal_step (hn : n = 5) (hχ : Chooser χ) (hp : Function.Injective p) (hq : Function.Injective (step5 χ n m col τ s p)) (hb : Broad p)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (nl : ¬ Level p) (nl' : ¬ Level (step5 χ n m col τ s p)) : FiveGoalStep m τ p (step5 χ n m col τ s p) :=
  ⟨hn, hp, hq, hb, nl, nl', round5 (col := col) hχ hp hs, FiveWidenings.sharp5 hχ hp hs, fun _ h n1 n2 _ ho => fiveGoal_turn hχ hp hb hs n1 n2 h ho,
    fun _ _ ho he h => fiveGoal_go hχ hp hb hs nl ho he h, fun _ _ ho he h ov _ hi => fiveGoal_far hp hb hs ho he h ov hi,
    fun _ _ _ _ _ ho n1 n2 K a1 a2 a3 a4 a5 hh sh => fiveGoal_arc hχ hp hs n1 n2 ho K a1 a2 a3 a4 a5 hh sh⟩

end Step

/-! ## The round of a waiting state -/

section Round

variable {n m : ℕ} {p q : Config n} {o : ℝ} {i j a b c e f h u w l : Fin n} {τ : Set (Fin n)} {L : ℝ}

theorem fiveGoal_dist (ho : o = 1 ∨ o = -1) {y z : ℝ} (hz : o * y < o * z) : |z - y| = o * z - o * y := by
  rcases ho with rfl | rfl
  · rw [abs_of_pos (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; ring

/-- A sunk robot against another column, on the side `o` of it. -/
theorem fiveGoal_sunk (ho : o = 1 ∨ o = -1) {x : P} (H : FiveFirstPairSunk p u x) (h : o * p u 0 < o * p b 0) :
    o * x 0 - o * p u 0 < (o * p b 0 - o * p u 0) / 3 ∧ o * p u 0 - o * x 0 < (o * p b 0 - o * p u 0) / 3 ∧ p u 1 - x 1 < (o * p b 0 - o * p u 0) / 3 := by
  have ne : p b 0 ≠ p u 0 := fun h' => by rw [h'] at h; exact lt_irrefl _ h
  obtain ⟨h1, h2⟩ := H.2 b ne
  obtain ⟨h3, h4⟩ := fiveGoal_abs ho h1 h
  rw [fiveGoal_dist ho h] at h2
  exact ⟨h3, h4, h2⟩

theorem fiveGoal_mid (ho : o = 1 ∨ o = -1) (hb : Outer o p b) (he : Outer (-o) p e) (jb : j ≠ b) (je : j ≠ e) : ¬ Outer 1 p j ∧ ¬ Outer (-1) p j := by
  rcases ho with rfl | rfl
  · exact ⟨fun h => jb (outer_unique h hb), fun h => je (outer_unique h he)⟩
  · rw [neg_neg] at he
    exact ⟨fun h => je (outer_unique h he), fun h => jb (outer_unique h hb)⟩

theorem fiveGoal_strict (hb : Outer o p b) (top : ∀ j, p j 1 ≤ p b 1) (jb : j ≠ b) : o * p j 0 < o * p b 0 := by
  rcases hb j jb with h | ⟨-, h⟩
  · exact h
  · exact absurd (top j) (not_le.2 h)

theorem fiveGoal_level (ho : o = 1 ∨ o = -1) (hb : Outer o p b) (he : Outer (-o) p e) (eb : e ≠ b) (top : ∀ j, p j 1 ≤ p b 1) (h : p e 1 = p b 1) : Level p := by
  have h1 := fun j jb => fiveGoal_strict (j := j) hb top jb
  have h2 := fun j je => fiveGoal_strict (j := j) he (by rw [h]; exact top) je
  have h3 := h1 e eb
  rcases ho with rfl | rfl
  · exact ⟨e, b, ⟨by linarith, fun i a b => ⟨by linarith [h2 i a], by linarith [h1 i b]⟩⟩, h⟩
  · exact ⟨b, e, ⟨by linarith, fun i a b => ⟨by linarith [h1 i a], by linarith [h2 i b]⟩⟩, h.symm⟩

/-- An end goes outwards, or it goes inside from the top level. -/
theorem fiveGoal_ways (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) :
    o * p e 0 ≤ o * q e 0 ∨ ∃ c h, FiveGoalGo m o p e c h (q e) := by
  rcases le_or_gt (o * p e 0) (o * q e 0) with h | h
  · exact Or.inl h
  · exact Or.inr (T.go o e ho he h)

theorem fiveGoal_top (T : FiveGoalStep m τ p q) (top : ∀ i, p i 1 ≤ L) (i : Fin n) : q i 1 ≤ L := by
  by_cases hi : i ∈ τ
  swap
  · rw [T.R.idle i hi]; exact top i
  by_cases ex : ∃ o, (o = 1 ∨ o = -1) ∧ Outer o p i
  · obtain ⟨o, ho, h⟩ := ex
    by_cases ov : Over p i
    · obtain ⟨-, ⟨j, -, e⟩, -⟩ := T.R.climb o i ho T.hb h hi ov
      rw [e]; exact top j
    · rcases T.R.top o i ho T.hb h ov with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
      · rw [h1]; exact top i
      · rw [h1]; exact top i
      · obtain ⟨c, k, G⟩ := T.go o i ho h h1
        linarith [G.dep, G.xc, top i]
  · push Not at ex
    obtain ⟨a, b, -, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h1, -⟩⟩ := T.turn i hi (ex 1 (Or.inl rfl)) (ex (-1) (Or.inr rfl)) 1 (Or.inl rfl)
    · exact h1.1.le.trans (top i)
    · exact h1.1.le.trans (top i)
    · rw [h1]; exact top i
    · exact h1.le.trans (top a)

/-- A robot between the ends stays, or it is below the top level after the round. -/
theorem fiveGoal_stuck (T : FiveGoalStep m τ p q) (top : ∀ i, p i 1 ≤ p c 1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) : q j = p j ∨ q j 1 < p c 1 := by
  by_cases hj : j ∈ τ
  swap
  · exact Or.inl (T.R.idle j hj)
  have K := T.turn j hj n1 n2 1 (Or.inl rfl)
  rcases (top j).lt_or_eq with h | h
  · exact Or.inr (fiveGoal_low K top h)
  · obtain ⟨a, b, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := fiveGoal_high K (by rw [h]; exact top)
    · exact Or.inl h1
    · exact Or.inr (by rw [← h]; exact h1.1)

/-- Nobody but the end `b` passes a top robot `c` towards `b`. -/
theorem fiveGoal_left (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (hb : Outer o p b) (he : Outer (-o) p e) (top : ∀ i, p i 1 ≤ p c 1) (jb : j ≠ b)
    (h : o * p j 0 < o * p c 0) : o * q j 0 < o * p c 0 := by
  by_cases je : j = e
  · rw [je] at h ⊢
    rcases fiveGoal_ways T (fiveInside_neg ho) he with h1 | ⟨f, k, G⟩
    · linarith
    · have h1 := G.x1
      have h2 := G.xc
      by_contra h'
      have h3 : p c 1 = p e 1 := le_antisymm (G.top c) (top e)
      exact fiveGoal_level_block ho h (by linarith) h3 G.lc G.sc
  · obtain ⟨n1, n2⟩ := fiveGoal_mid ho hb he jb je
    exact fiveGoal_behind T.hn T.hp T.R T.S T.nl top n1 n2 ho h

theorem fiveGoal_outer (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (hb : Outer o p b) (h : o * p b 0 ≤ o * q b 0) : Outer o q b := by
  obtain ⟨e, he⟩ := exists_outer T.hp b (fiveInside_neg ho)
  have xe : o * p e 0 < o * p b 0 := outer_opp T.hb ho hb he
  intro j jb
  by_cases je : j = e
  · rw [je]; left
    rcases fiveGoal_ways T (fiveInside_neg ho) he with h1 | ⟨f, k, G⟩
    · linarith
    · linarith [G.x1, G.xc, hb.le f]
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho hb he jb je
  have stay : q b = p b ∨ o * p b 0 < o * q b 0 := by
    by_cases hσ : b ∈ τ
    swap
    · exact Or.inl (T.R.idle b hσ)
    by_cases ov : Over p b
    · exact Or.inr (T.R.climb o b ho T.hb hb hσ ov).1
    · rcases T.R.top o b ho T.hb hb ov with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
      · linarith
  rcases T.R.mid j n1 n2 with h1 | ⟨h1, -, h3⟩ | ⟨a, b', -, -, -, xa, xb, -, -⟩
  · rw [h1]
    rcases hb j jb with h2 | ⟨h2, h4⟩
    · left; linarith
    · rcases stay with h5 | h5
      · right; rw [h5]; exact ⟨h2, h4⟩
      · left; rw [h2]; exact h5
  · left
    by_cases hc : p b 0 = p j 0
    · have := h3 o ho fun r => by rw [← hc]; exact hb.le r
      rw [← hc] at this; linarith
    · have h2 : o * p j 0 < o * p b 0 := (hb j jb).resolve_right fun h => hc h.1.symm
      linarith [(fiveGoal_abs ho (h1 b hc) h2).1]
  · left
    have h1 := hb.le a
    have h2 := hb.le b'
    rcases ho with rfl | rfl <;> linarith

/-- The other end is behind `u`. -/
theorem fiveGoal_end_lt (hn : n = 5) (H : FiveGoalSide o p u b) (he : Outer (-o) p e) : o * p e 0 < o * p u 0 := by
  by_contra h'
  have h1 : ∀ i, o * p u 0 ≤ o * p i 0 := fun i => by linarith [he.le i]
  have h2 : 1 < ((Finset.univ.erase u).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨H.ub.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨i, hi, j, hj, ij⟩ := Finset.one_lt_card.1 h2
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi hj
  exact ij (H.one i j hi.2 hi.1 hj.2 hj.1 (h1 i) (h1 j))

/-- A robot that is on the top level after the round and no end has been there before. -/
theorem fiveGoal_kept (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveGoalSide o p u b) (he : Outer (-o) p e) (cb : c ≠ b)
    (hc : q c 1 = p u 1) (nc : ¬ Outer (-o) q c) : c ≠ e ∧ q c = p c := by
  have ce : c ≠ e := fun h => by
    rw [h] at hc nc
    rcases fiveGoal_ways T (fiveInside_neg ho) he with h1 | ⟨f, k, G⟩
    · exact nc (fiveGoal_outer T (fiveInside_neg ho) he h1)
    · linarith [G.dep, G.xc, H.top e]
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he cb ce
  exact ⟨ce, (fiveGoal_stuck T H.top n1 n2).resolve_right fun h => h.ne hc⟩

theorem fiveGoal_side_stay (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveGoalSide o p u b) (hu : q u = p u) (hX : o * p b 0 ≤ o * q b 0) :
    FiveGoalSide o q u b ∧ (∀ i, i ≠ u → i ≠ b → o * q u 0 ≤ o * q i 0 → o * p u 0 ≤ o * p i 0) ∧ (FiveGoalAlone o p u b → FiveGoalAlone o q u b) := by
  obtain ⟨e, he⟩ := exists_outer T.hp b (fiveInside_neg ho)
  have xe := fiveGoal_end_lt T.hn H he
  have back : ∀ i, i ≠ u → i ≠ b → o * q u 0 ≤ o * q i 0 → o * p u 0 ≤ o * p i 0 := fun i iu ib h => by
    by_contra h'
    have := fiveGoal_left T ho H.hb he H.top ib (not_le.1 h')
    rw [hu] at h; linarith
  refine ⟨⟨fiveGoal_outer T ho H.hb hX, H.ub, by rw [hu]; exact fiveGoal_top T H.top, fun i iu ib h => ?_, fun i j iu ib ju jb hi hj =>
    H.one i j iu ib ju jb (back i iu ib hi) (back j ju jb hj), fun c cu cb hc nc i iu ib ic => ?_⟩, back, fun A c cu cb hc => ?_⟩
  · have h1 := back i iu ib h
    obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he ib fun h => by rw [h] at h1; linarith
    rw [hu]
    rcases fiveGoal_stuck T H.top n1 n2 with h2 | h2
    · rw [h2]; exact H.low i iu ib h1
    · exact h2
  · rw [hu] at hc
    obtain ⟨ce, h1⟩ := fiveGoal_kept T ho H he cb hc nc
    rw [h1] at hc ⊢
    exact fiveGoal_left T ho H.hb he (by rw [hc]; exact H.top) ib (H.row c cu cb hc (fun h => ce (outer_unique h he)) i iu ib ic)
  · by_contra nc
    rw [hu] at hc
    obtain ⟨ce, h1⟩ := fiveGoal_kept T ho H he cb hc nc
    rw [h1] at hc
    exact ce (outer_unique (A c cu cb hc) he)

/-- **`u` sinks, another top robot `c` stays**: `c` takes its place. -/
theorem fiveGoal_side_next (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveGoalSide o p u b) (hu : q u 1 < p u 1) (hX : o * p b 0 ≤ o * q b 0)
    (cu : c ≠ u) (cb : c ≠ b) (hc : p c 1 = p u 1) (nc : ¬ Outer (-o) p c) (hq : q c = p c) :
    FiveGoalSide o q c b ∧ FiveGoalAlone o q c b ∧ ∀ i, i ≠ c → i ≠ b → o * q c 0 ≤ o * q i 0 → i = u := by
  obtain ⟨e, he⟩ := exists_outer T.hp b (fiveInside_neg ho)
  have key : ∀ i, i ≠ c → i ≠ b → o * q c 0 ≤ o * q i 0 → i = u := fun i ic ib h => by
    by_contra iu
    have := fiveGoal_left T ho H.hb he (c := c) (by rw [hc]; exact H.top) ib (H.row c cu cb hc nc i iu ib ic)
    rw [hq] at h; linarith
  have al : FiveGoalAlone o q c b := fun d dc db hd => by
    by_contra nd
    rw [hq, hc] at hd
    obtain ⟨de, h1⟩ := fiveGoal_kept T ho H he db hd nd
    have du : d ≠ u := fun h => by rw [h] at hd; exact hu.ne hd
    have h2 := H.row c cu cb hc nc d du db dc
    have h3 := H.row d du db (by rw [← h1]; exact hd) (fun h => de (outer_unique h he)) c cu cb dc.symm
    linarith
  exact ⟨⟨fiveGoal_outer T ho H.hb hX, cb, by rw [hq, hc]; exact fiveGoal_top T H.top, fun i ic ib h => by rw [key i ic ib h, hq, hc]; exact hu,
    fun i j ic ib jc jb hi hj => (key i ic ib hi).trans (key j jc jb hj).symm, fun d dc db hd nd => absurd (al d dc db hd) nd⟩, al, key⟩

/-- **When `u` sinks, the other end is on its level.** -/
theorem fiveGoal_sink_end (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveGoalWait o p u b) (he : Outer (-o) p e) (hu : q u ≠ p u) :
    p e 1 = p u 1 ∧ FiveFirstPairSunk p u (q u) := by
  have xe := fiveGoal_end_lt T.hn H.toFiveGoalSide he
  have hσ : u ∈ τ := by by_contra h; exact hu (T.R.idle u h)
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he H.ub fun h => by rw [h] at xe; exact lt_irrefl _ xe
  have xb := H.hb.le u
  obtain ⟨a, b', K, ⟨h, -⟩ | ⟨S, hl⟩⟩ := fiveGoal_high (T.turn u hσ n1 n2 o ho) H.top
  · exact absurd h hu
  refine ⟨?_, S⟩
  have hb' : p u 1 ≠ p b' 1 := fun h => by
    have b1 : b' ≠ b := fun h' => by rw [h'] at h; exact H.lt.ne' h
    have b2 : o * p b' 0 < o * p u 0 := by
      by_contra h'
      exact (H.low b' K.nb b1 (not_lt.1 h')).ne' h
    by_cases s : SeesOpaque p u b
    · rcases K.right b H.ub.symm s with h1 | ⟨h1, -⟩
      · linarith
      · rw [h1] at xb; linarith
    · obtain ⟨l, lu, -, ⟨t, t0, t1, e0, -⟩, sl⟩ := StageInside.nearest T.hp s
      have e2 : o * p l 0 = o * p u 0 + t * (o * p b 0 - o * p u 0) := by rw [e0]; ring
      have := mul_nonneg t0.le (sub_nonneg.2 xb)
      rcases K.right l lu sl with h1 | ⟨h1, -⟩
      · linarith
      · rw [h1] at e2; linarith
  have ha := hl.resolve_right hb'
  by_cases ae : a = e
  · rw [← ae]; exact ha.symm
  have ab : a ≠ b := fun h' => by rw [h'] at ha; exact H.lt.ne' ha
  have row := H.row a K.na ab ha.symm fun h => ae (outer_unique h he)
  have eb : e ≠ b := fun h => by rw [h] at xe; linarith
  have h1 := row e (fun h => by rw [h] at xe; exact lt_irrefl _ xe) eb (Ne.symm ae)
  by_cases s : SeesOpaque p u e
  · rcases K.left e (fun h => by rw [h] at xe; exact lt_irrefl _ xe) s with h2 | ⟨h2, -⟩
    · linarith
    · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
  · obtain ⟨l, lu, le, ⟨t, t0, t1, e0, e1⟩, sl⟩ := StageInside.nearest T.hp s
    have e2 : o * p l 0 = o * p u 0 + t * (o * p e 0 - o * p u 0) := by rw [e0]; ring
    have h2 := mul_pos t0 (sub_pos.2 xe)
    by_cases la : l = a
    · rw [la, ← ha] at e1
      have h3 : t * (p e 1 - p u 1) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h <;> linarith
    · have h3 := row l lu (fun h => by rw [h] at e2; linarith) la
      rcases K.left l lu sl with h4 | ⟨h4, -⟩
      · linarith
      · rw [h4] at h3; exact absurd h3 (lt_irrefl _)

end Round

/-! ## The round in which the other end goes inside -/

section Inside

variable {n m : ℕ} {p q : Config n} {o : ℝ} {i j a b c e f h k u w l y : Fin n} {τ : Set (Fin n)} {L : ℝ} {x : P}

/-- The places before an end `e` of the side `-o` goes inside: `f` is its partner, `h` is on the heir place, and `e` sees only robots of the circle over `e` and `f`. -/
structure FiveGoalGeo (o : ℝ) (p : Config n) (e f h : Fin n) : Prop where
  wide : o * p e 0 < o * p f 0
  lev : p f 1 = p e 1
  top : ∀ i, p i 1 ≤ p e 1
  see : SeesOpaque p e f
  circ : ∀ i, i ≠ e → SeesOpaque p e i → (p e 1 - p i 1) ^ 2 = (o * p i 0 - o * p e 0) * (o * p f 0 - o * p i 0)
  h1 : (o * p f 0 - o * p e 0) / 4 < o * p h 0 - o * p e 0
  h2 : o * p h 0 - o * p e 0 < (o * p f 0 - o * p e 0) / 2
  h3 : (p e 1 - p h 1) ^ 2 = (o * p h 0 - o * p e 0) * (o * p f 0 - o * p h 0)
  low : p h 1 < p e 1

theorem fiveGoal_geo (G : FiveGoalGo m (-o) p e f h x) : FiveGoalGeo o p e f h := by
  obtain ⟨c0, c1, s1⟩ := fiveFourWhole_cos G.hm
  have hW : 0 < o * p f 0 - o * p e 0 := by linarith [G.xc]
  obtain ⟨g1, g2⟩ := G.heir
  unfold fiveFarWidth at g1 g2
  have k0 := mul_pos hW c0
  have k1 := mul_lt_mul_of_pos_left c1 hW
  have k2 := mul_lt_mul_of_pos_left s1 hW
  have g1' : o * p h 0 = (o * p e 0 + o * p f 0) / 2 - (o * p f 0 - o * p e 0) / 2 * Real.cos (brk m) := by linarith
  have g2' : p h 1 = p e 1 - (o * p f 0 - o * p e 0) / 2 * Real.sin (brk m) := by linarith
  refine ⟨by linarith, G.lc, G.top, G.sc, fun i ie si => by linarith [G.circ i ie si], by linarith, by linarith, ?_, by linarith⟩
  rw [g1', g2']
  have := Real.sin_sq_add_cos_sq (brk m)
  calc _ = ((o * p f 0 - o * p e 0) / 2) ^ 2 * (Real.sin (brk m) ^ 2) := by ring
    _ = ((o * p f 0 - o * p e 0) / 2) ^ 2 * (1 - Real.cos (brk m) ^ 2) := by rw [← this]; ring
    _ = _ := by ring

/-- **A robot that `e` does not see** is behind a robot of the circle on its ray. -/
theorem fiveGoal_ray (hp : Function.Injective p) (he : Outer (-o) p e) (G : FiveGoalGeo o p e f h) (_ke : k ≠ e) (lk : p k 1 < p e 1) (hk : ¬ SeesOpaque p e k) :
    ∃ l t, l ≠ e ∧ l ≠ k ∧ SeesOpaque p e l ∧ 0 < t ∧ t < 1 ∧ o * p l 0 - o * p e 0 = t * (o * p k 0 - o * p e 0) ∧ p e 1 - p l 1 = t * (p e 1 - p k 1) ∧
      p l 1 < p e 1 ∧ o * p e 0 < o * p l 0 ∧ o * p l 0 < o * p f 0 := by
  obtain ⟨l, le, lk', ⟨t, t0, t1, e0, e1⟩, sl⟩ := StageInside.nearest hp hk
  have e2 : o * p l 0 - o * p e 0 = t * (o * p k 0 - o * p e 0) := by rw [e0]; ring
  have e3 : p e 1 - p l 1 = t * (p e 1 - p k 1) := by rw [e1]; ring
  have h1 := mul_pos t0 (sub_pos.2 lk)
  have h2 := G.circ l le sl
  have h3 : 0 ≤ o * p l 0 - o * p e 0 := by linarith [he.le l]
  have h4 : 0 < (o * p l 0 - o * p e 0) * (o * p f 0 - o * p l 0) := by rw [← h2, e3]; positivity
  have h5 : 0 < o * p l 0 - o * p e 0 := lt_of_le_of_ne h3 fun h => by rw [← h, zero_mul] at h4; exact lt_irrefl _ h4
  exact ⟨l, t, le, lk', sl, t0, t1, e2, e3, by linarith, by linarith, by linarith [pos_of_mul_pos_right h4 h3]⟩

/-- A lower robot that is not nearer than the partner is hidden from `e`. -/
theorem fiveGoal_hidden (G : FiveGoalGeo o p e f h) (ke : k ≠ e) (lk : p k 1 < p e 1) (hk : o * p f 0 ≤ o * p k 0) : ¬ SeesOpaque p e k := fun s => by
  have h1 := G.circ k ke s
  have h2 := pow_pos (sub_pos.2 lk) 2
  have h3 : (o * p k 0 - o * p e 0) * (o * p f 0 - o * p k 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [G.wide]) (by linarith)
  linarith

theorem fiveGoal_ray_eq {t s d W : ℝ} (t0 : 0 < t) (h : (t * d) ^ 2 = t * s * (W - t * s)) : t * d ^ 2 = s * (W - t * s) :=
  mul_left_cancel₀ t0.ne' (by linarith)

theorem fiveGoal_ray_out {t s d W : ℝ} (t0 : 0 < t) (t1 : t < 1) (h : (t * d) ^ 2 = t * s * (W - t * s)) : s * (W - s) ≤ d ^ 2 := by
  have h1 := fiveGoal_ray_eq t0 h
  have h2 := mul_nonneg (sub_nonneg.2 t1.le) (sq_nonneg d)
  have h3 := mul_nonneg (sub_nonneg.2 t1.le) (sq_nonneg s)
  linarith

theorem fiveGoal_ray_deep {t s d W : ℝ} (t0 : 0 < t) (t1 : t < 1) (h : (t * d) ^ 2 = t * s * (W - t * s)) (sW : W ≤ s) (W0 : 0 < W) (d0 : 0 < d)
    (v0 : 0 < W - t * s) : W - t * s ≤ d := by
  have h1 := fiveGoal_ray_eq t0 h
  by_contra h'
  have h2 := not_le.1 h'
  have h3 : d ^ 2 < (W - t * s) ^ 2 := pow_lt_pow_left₀ h2 d0.le two_ne_zero
  have h4 : s * (W - t * s) < t * (W - t * s) * (W - t * s) := by
    rw [← h1]; have := mul_lt_mul_of_pos_left h3 t0; linarith
  have h5 := lt_of_mul_lt_mul_right h4 v0.le
  have h6 : t * (W - t * s) < 1 * (W - t * s) := mul_lt_mul_of_pos_right t1 v0
  have h7 := mul_pos t0 (W0.trans_le sW)
  linarith

/-- Nobody is inside the circle. -/
theorem fiveGoal_outside (hp : Function.Injective p) (he : Outer (-o) p e) (G : FiveGoalGeo o p e f h) (k : Fin n) :
    (o * p k 0 - o * p e 0) * (o * p f 0 - o * p k 0) ≤ (p e 1 - p k 1) ^ 2 := by
  by_cases ke : k = e
  · rw [ke]; simp
  by_cases sk : SeesOpaque p e k
  · exact (G.circ k ke sk).ge
  have xk := he.le k
  rcases (G.top k).lt_or_eq with lk | lk
  · obtain ⟨l, t, le, -, sl, t0, t1, e2, e3, -⟩ := fiveGoal_ray hp he G ke lk sk
    have h1 := G.circ l le sl
    rw [e3, show o * p f 0 - o * p l 0 = (o * p f 0 - o * p e 0) - (o * p l 0 - o * p e 0) by ring, e2] at h1
    have := fiveGoal_ray_out t0 t1 h1
    rwa [show o * p f 0 - o * p e 0 - (o * p k 0 - o * p e 0) = o * p f 0 - o * p k 0 by ring] at this
  · -- on the level of `e`, not in sight: behind the partner
    have h1 : o * p f 0 ≤ o * p k 0 := by
      by_contra h'
      refine sk (Distinct.sees_of fun l l1 l2 t t0 t1 e0 e1 => ?_)
      have e2 : o * p l 0 - o * p e 0 = t * (o * p k 0 - o * p e 0) := by rw [← e0]; ring
      have xs : 0 < o * p k 0 - o * p e 0 := by
        have := fiveGoal_strict he G.top ke; linarith
      have h3 := mul_pos t0 xs
      have h4 := mul_lt_mul_of_pos_right t1 xs
      refine fiveGoal_block G.see l1 (fun h => by rw [h] at e2; linarith) ⟨(o * p l 0 - o * p e 0) / (o * p f 0 - o * p e 0), div_pos (by linarith) (by linarith [G.wide]),
        (div_lt_one (by linarith [G.wide])).2 (by linarith), ?_, by rw [G.lev, ← e1, lk]; ring⟩
      have o0 : o ≠ 0 := fun h => by have := G.wide; rw [h] at this; simp at this
      have hf : o * (p f 0 - p e 0) ≠ 0 := by have := G.wide; intro h; linarith
      rw [show (o * p l 0 - o * p e 0) / (o * p f 0 - o * p e 0) = (o * (p l 0 - p e 0)) / (o * (p f 0 - p e 0)) by ring_nf, mul_div_mul_left _ _ o0,
        div_mul_cancel₀ _ (right_ne_zero_of_mul hf)]
      ring
    rw [lk, sub_self, zero_pow two_ne_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- **Two robots of the circle see each other.** -/
theorem fiveGoal_chord (ho : o = 1 ∨ o = -1) (hp : Function.Injective p) (he : Outer (-o) p e) (G : FiveGoalGeo o p e f h) (ij : i ≠ j)
    (hi : (p e 1 - p i 1) ^ 2 = (o * p i 0 - o * p e 0) * (o * p f 0 - o * p i 0)) (hj : (p e 1 - p j 1) ^ 2 = (o * p j 0 - o * p e 0) * (o * p f 0 - o * p j 0)) :
    SeesOpaque p i j := by
  refine Distinct.sees_of fun l l1 l2 t t0 t1 e0 e1 => ?_
  have h1 := fiveGoal_outside hp he G l
  have e2 : o * p l 0 = o * p i 0 + t * (o * p j 0 - o * p i 0) := by rw [← e0]; ring
  rw [e2, ← e1] at h1
  have h2 : 0 < (o * p j 0 - o * p i 0) ^ 2 + (p j 1 - p i 1) ^ 2 := by
    by_contra h'
    have a1 := sq_nonneg (o * p j 0 - o * p i 0)
    have a2 := sq_nonneg (p j 1 - p i 1)
    have a3 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a1)
    have a4 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a2)
    refine ij (hp (P_ext ?_ (by linarith)))
    rcases ho with rfl | rfl <;> linarith
  have h3 := mul_pos (mul_pos t0 (sub_pos.2 t1)) h2
  nlinarith

theorem fiveGoal_chord_e : (p e 1 - p e 1) ^ 2 = (o * p e 0 - o * p e 0) * (o * p f 0 - o * p e 0) := by ring

/-- **The end `b` sees the last top robot `u`** when `e` goes inside (five robots). -/
theorem fiveGoal_sight (hn : n = 5) (hp : Function.Injective p) (he : Outer (-o) p e) (hb : Outer o p b) (G : FiveGoalGeo o p e f h)
    (lb : p b 1 < p e 1) (lu : p u 1 = p e 1) (fu : o * p f 0 ≤ o * p u 0) : SeesOpaque p b u := by
  have hw := G.wide
  by_contra hno
  obtain ⟨w, wb, wu, ⟨t, t0, t1, e0, e1⟩, -⟩ := StageInside.nearest hp hno
  have xb := hb.le u
  have e2 : o * p w 0 = o * p b 0 + t * (o * p u 0 - o * p b 0) := by rw [e0]; ring
  have xw : o * p u 0 ≤ o * p w 0 := by nlinarith
  have lw : p w 1 < p e 1 := by rw [e1, lu]; nlinarith
  have ne : ∀ {k}, o * p f 0 ≤ o * p k 0 → k ≠ e := fun h h' => by rw [h'] at h; linarith
  obtain ⟨l, r, le, lw', sl, r0, r1, f1, f2, f3, f4, f5⟩ := fiveGoal_ray hp he G (ne (fu.trans xw)) lw (fiveGoal_hidden G (ne (fu.trans xw)) lw (fu.trans xw))
  obtain ⟨l', r', le', lb', sl', r0', r1', f1', f2', f3', f4', f5'⟩ := fiveGoal_ray hp he G (ne (fu.trans xb)) lb (fiveGoal_hidden G (ne (fu.trans xb)) lb (fu.trans xb))
  have lt : ∀ {i j}, o * p i 0 < o * p j 0 → i ≠ j := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have ub : u ≠ b := fun h => by rw [h] at lu; linarith
  by_cases uf : f = u
  swap
  · exact fiveGoal_count hn (l := [l, f, e, u, b, w]) (by
      simp [lt f5, le, (lt (f5.trans_le fu)), (lt (f5.trans_le (fu.trans xb))), lw', lt hw |>.symm, uf, (show f ≠ b from fun h => by have := G.lev; rw [h] at this; linarith),
        (show f ≠ w from fun h => by have := G.lev; rw [h] at this; linarith), (ne fu).symm, (ne (fu.trans xb)).symm, (ne (fu.trans xw)).symm, ub, wu.symm, wb.symm]) rfl
  have ll : l = l' := by
    by_contra h'
    exact fiveGoal_count hn (l := [l, l', e, u, b, w]) (by
      simp [h', le, le', (lt (f5.trans_le fu)), (lt (f5'.trans_le fu)), (lt (f5.trans_le (fu.trans xb))), (lt (f5'.trans_le (fu.trans xb))), lw',
        (lt (f5'.trans_le (fu.trans xw))), (ne fu).symm, (ne (fu.trans xb)).symm, (ne (fu.trans xw)).symm, ub, wu.symm, wb.symm]) rfl
  rw [ll] at f1 f2
  have g1 : p e 1 - p w 1 = (1 - t) * (p e 1 - p b 1) := by rw [e1, lu]; ring
  have g2 : (r * (1 - t) - r') * (p e 1 - p b 1) = 0 := by rw [g1] at f2; linarith
  have g3 : r * (1 - t) = r' := by
    rcases mul_eq_zero.1 g2 with h | h <;> linarith
  have g4 : r * t * (o * p u 0 - o * p e 0) = 0 := by rw [e2] at f1; rw [← g3] at f1'; linarith
  have := mul_pos (mul_pos r0 t0) (show 0 < o * p u 0 - o * p e 0 by linarith)
  linarith

/-- **When an end goes inside, the waiting state holds** (five robots, ends not level). -/
theorem fiveGoal_start (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (he : Outer (-o) p e) (G : FiveGoalGeo o p e f h) : ∃ u b, FiveGoalWait o p u b := by
  have hw := G.wide
  obtain ⟨b, hb⟩ := exists_outer T.hp e ho
  have xeb := outer_opp T.hb ho hb he
  have eb : e ≠ b := fun h => by rw [h] at xeb; exact lt_irrefl _ xeb
  have lb : p b 1 < p e 1 := lt_of_le_of_ne (G.top b) fun h => T.nl (fiveGoal_level ho hb he eb (by rw [h]; exact G.top) h.symm)
  obtain ⟨u, hu, hmax⟩ := (Finset.univ.filter fun i => p i 1 = p e 1).exists_max_image (fun i => o * p i 0) ⟨f, by simp [G.lev]⟩
  have lu : p u 1 = p e 1 := (Finset.mem_filter.1 hu).2
  have hmax : ∀ i, p i 1 = p e 1 → o * p i 0 ≤ o * p u 0 := fun i h => hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have fu := hmax f G.lev
  have xub := hb.le u
  have ub : u ≠ b := fun h => by rw [h] at lu; linarith
  have lt : ∀ {i j}, o * p i 0 < o * p j 0 → i ≠ j := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have low : ∀ i, i ≠ u → i ≠ b → o * p u 0 ≤ o * p i 0 → p i 1 < p u 1 := fun i iu _ h => by
    rw [lu]
    refine lt_of_le_of_ne (G.top i) fun h' => iu (T.hp (P_ext ?_ (h'.trans lu.symm)))
    have := le_antisymm (hmax i h') h
    rcases ho with rfl | rfl <;> linarith
  refine ⟨u, b, ⟨hb, ub, by rw [lu]; exact G.top, low, fun i j iu ib ju jb hi hj => ?_, fun c cu cb hc nc i iu ib ic => ?_⟩, by rw [lu]; exact lb⟩
  · by_contra ij
    have li := low i iu ib hi
    rw [lu] at li
    have ie : i ≠ e := fun h => by rw [h] at hi; linarith
    have je : j ≠ e := fun h => by rw [h] at hj; linarith
    obtain ⟨l, r, le, -, -, -, -, -, -, -, -, f5⟩ := fiveGoal_ray T.hp he G ie li (fiveGoal_hidden G ie li (fu.trans hi))
    exact fiveGoal_count T.hn (l := [l, e, u, b, i, j]) (by
      simp [le, lt (f5.trans_le fu), lt (f5.trans_le (fu.trans xub)), lt (f5.trans_le (fu.trans hi)), lt (f5.trans_le (fu.trans hj)), lt (hw.trans_le fu), eb, ie.symm, je.symm,
        ub, iu.symm, ju.symm, ib.symm, jb.symm, ij]) rfl
  · rw [lu] at hc
    have ce : c ≠ e := fun h => nc (by rw [h]; exact he)
    have xc := fiveGoal_strict he G.top ce
    have fc : o * p f 0 ≤ o * p c 0 := by
      by_contra h'
      exact fiveGoal_level_block ho (by linarith) (not_le.1 h') hc G.lev G.see
    have cu' : o * p c 0 < o * p u 0 := lt_of_le_of_ne (hmax c hc) fun h => cu (T.hp (P_ext (by rcases ho with rfl | rfl <;> linarith) (hc.trans lu.symm)))
    have h1 := G.h1
    have h2 := G.h2
    have hl := G.low
    have xh : o * p h 0 < o * p f 0 := by linarith
    have he' : h ≠ e := (lt (show o * p e 0 < o * p h 0 by linarith)).symm
    have fb : f ≠ b := fun h => by have := G.lev; rw [h] at this; linarith
    have cf : c = f := by
      by_contra cf
      exact fiveGoal_count T.hn (l := [h, e, f, c, u, b]) (by
        simp [he', lt xh, lt (xh.trans_le fc), lt (xh.trans_le fu), lt (xh.trans_le (fu.trans xub)), lt hw, ce.symm, lt (hw.trans_le fu), eb, Ne.symm cf, lt (fc.trans_lt cu'), fb,
          cu, cb, ub]) rfl
    rw [cf] at ic cu' ⊢
    by_cases ie : i = e
    · rw [ie]; exact hw
    by_cases ih : i = h
    · rw [ih]; exact xh
    exact (fiveGoal_count T.hn (l := [h, e, f, i, u, b]) (by
      simp [he', lt xh, Ne.symm ih, lt (xh.trans_le fu), lt (xh.trans_le (fu.trans xub)), lt hw, Ne.symm ie, lt (hw.trans_le fu), eb, ic.symm, lt cu', fb,
        iu, ib, ub]) rfl).elim

theorem fiveGoal_depth {W s s' d : ℝ} (s0 : 0 < s) (sW : s < W) (h1 : s' - s < (W - s) / 3) (h2 : d ^ 2 = s' * (W - s')) (d0 : 0 < d)
    (h3 : W / 6 ≤ s') : (W - s) / 3 < d := by
  refine lt_of_pow_lt_pow_left₀ 2 d0.le ?_
  rw [h2]
  have a1 : 0 < W - s := by linarith
  have a2 : W / 6 * (2 * (W - s) / 3) ≤ s' * (W - s') := mul_le_mul h3 (by linarith) (by linarith) (by linarith)
  nlinarith

/-- **A robot of the circle in the round in which `e` goes inside** stays on it, and its move is small. -/
theorem fiveGoal_circle (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (hb : Outer o p b) (he : Outer (-o) p e) (E : FiveGoalGo m (-o) p e f h x)
    (kb : k ≠ b) (ke : k ≠ e) (lk : p k 1 < p e 1)
    (hk : (p e 1 - p k 1) ^ 2 = (o * p k 0 - o * p e 0) * (o * p f 0 - o * p k 0)) :
    0 < o * p k 0 - o * p e 0 ∧ 0 < o * p f 0 - o * p k 0 ∧ (o * p k 0 - o * p e 0) * (2 / 3) < o * q k 0 - o * p e 0 ∧
      o * q k 0 - o * p k 0 < (o * p f 0 - o * p k 0) / 3 ∧ (p e 1 - q k 1) ^ 2 = (o * q k 0 - o * p e 0) * (o * p f 0 - o * q k 0) ∧ q k 1 < p e 1 := by
  have G := fiveGoal_geo E
  have hw := G.wide
  have h4 : 0 < (o * p k 0 - o * p e 0) * (o * p f 0 - o * p k 0) := by rw [← hk]; exact pow_pos (sub_pos.2 lk) 2
  have a0 : 0 ≤ o * p k 0 - o * p e 0 := by linarith [he.le k]
  have a1 : 0 < o * p k 0 - o * p e 0 := lt_of_le_of_ne a0 fun h => by rw [← h, zero_mul] at h4; exact lt_irrefl _ h4
  have a2 := pos_of_mul_pos_right h4 a0
  refine ⟨a1, a2, ?_⟩
  suffices H : q k = p k ∨ ((p e 1 - q k 1) ^ 2 = (-o * q k 0 - -o * p f 0) * (-o * p e 0 - -o * q k 0) ∧ q k 1 < p e 1 ∧ FiveFarBrief p k (q k)) by
    rcases H with H | ⟨b1, b2, b3⟩
    · rw [H]; exact ⟨by linarith, by linarith, hk, lk⟩
    · have ne1 : p e 0 ≠ p k 0 := fun h => by rw [h] at a1; linarith
      have ne2 : p f 0 ≠ p k 0 := fun h => by rw [h] at a2; linarith
      have c1 := (fiveGoal_abs (fiveInside_neg ho) (b3 e ne1) (by linarith)).1
      have c2 := (fiveGoal_abs ho (b3 f ne2) (by linarith)).1
      exact ⟨by linarith, by linarith, by linarith, b2⟩
  by_cases hσ : k ∈ τ
  swap
  · exact Or.inl (T.R.idle k hσ)
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho hb he kb ke
  have hf : (p e 1 - p f 1) ^ 2 = (o * p f 0 - o * p e 0) * (o * p f 0 - o * p f 0) := by rw [G.lev]; ring
  have se := fiveGoal_chord ho T.hp he G ke hk fiveGoal_chord_e
  have kf : k ≠ f := fun h => by rw [h] at lk; exact lk.ne G.lev
  have sf := fiveGoal_chord ho T.hp he G kf hk hf
  have sh : k = h ∨ SeesOpaque p k h := or_iff_not_imp_left.2 fun kh => fiveGoal_chord ho T.hp he G kh hk G.h3
  obtain ⟨a, b', K, H⟩ := T.turn k hσ n1 n2 (-o) (fiveInside_neg ho)
  obtain rfl := fiveGoal_hull_outer K he ke.symm se
  rcases H with ⟨-, -, H⟩ | ⟨-, -, H⟩ | ⟨H, -⟩ | ⟨H, -, -, H'⟩
  · exact absurd H lk.ne
  · exact absurd (H b' ke.symm se) (not_le.2 lk)
  · exact Or.inl H
  · obtain rfl : f = a := by
      rcases H' f kf.symm sf with h' | h' | h'
      · exact h'
      · rw [h'] at hw; exact absurd hw (lt_irrefl _)
      · rw [H, G.lev] at h'; exact absurd h' (lt_irrefl _)
    exact T.arc (-o) k f b' h (fiveInside_neg ho) n1 n2 K G.lev (by linarith) (by linarith) lk (by linarith) E.heir sh

/-- **The end `b` is deep**, deeper than every sunk top robot, when `e` goes inside. -/
theorem fiveGoal_b_deep (ho : o = 1 ∨ o = -1) (hp : Function.Injective p) (he : Outer (-o) p e) (G : FiveGoalGeo o p e f h) (lb : p b 1 < p e 1) (xb : o * p f 0 ≤ o * p b 0)
    (S : FiveFirstPairSunk p f x) : p b 1 < x 1 := by
  have hw := G.wide
  have be : b ≠ e := fun h => by rw [h] at xb; linarith
  obtain ⟨l, r, le, -, sl, r0, r1, f1, f2, -, f4, f5⟩ := fiveGoal_ray hp he G be lb (fiveGoal_hidden G be lb xb)
  have h1 := G.circ l le sl
  rw [f2, show o * p f 0 - o * p l 0 = (o * p f 0 - o * p e 0) - (o * p l 0 - o * p e 0) by ring, f1] at h1
  have h2 := fiveGoal_ray_deep r0 r1 h1 (by linarith) (by linarith) (by linarith) (by linarith)
  have h3 := (fiveGoal_sunk (fiveInside_neg ho) S (b := l) (by linarith)).2.2
  linarith [G.lev]

set_option maxHeartbeats 1200000 in
/-- **The other end goes inside while the top robots sink and `b` rests**: the waiting state holds again, or the new end of the side `-o` is alone on top. -/
theorem fiveGoal_inside (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveGoalWait o p u b) (he : Outer (-o) p e) (E : FiveGoalGo m (-o) p e f h (q e))
    (hbq : q b = p b) (hu : q u ≠ p u) (none : ∀ j, j ≠ b → j ≠ e → q j 1 < p u 1) :
    (∃ g, FivePairRoundsTop o q g) ∨ ∃ u', FiveGoalWait o q u' b ∧ (FiveGoalAlone o p u b → FiveGoalAlone o q u' b ∧ SeesOpaque q b u') := by
  have G := fiveGoal_geo E
  have hw := G.wide
  have h1 := G.h1
  have h2 := G.h2
  have lf := G.lev
  obtain ⟨leu, S⟩ := fiveGoal_sink_end T ho H he hu
  have xe := fiveGoal_end_lt T.hn H.toFiveGoalSide he
  have xub := H.hb.le u
  have lbu := H.lt
  have fb : f ≠ b := fun h => by rw [h] at lf; linarith
  have fu : o * p f 0 ≤ o * p u 0 := by
    by_contra h'
    have := H.low f (fun h => h' (by rw [h])) fb (not_le.1 h').le
    linarith
  have hO := fiveGoal_outer T ho H.hb (by rw [hbq])
  have lt : ∀ {i j}, o * p i 0 < o * p j 0 → i ≠ j := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have xh : o * p h 0 < o * p f 0 := by linarith
  have heh : h ≠ e := (lt (show o * p e 0 < o * p h 0 by linarith)).symm
  have hhb : h ≠ b := lt (xh.trans_le (fu.trans xub))
  have eb : e ≠ b := lt (xe.trans_le xub)
  have hf : h ≠ f := lt xh
  have ef : e ≠ f := lt hw
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := fiveGoal_circle T ho H.hb he E hhb heh G.low G.h3
  have dh := fiveGoal_depth (W := o * p f 0 - o * p e 0) (s := o * p h 0 - o * p e 0) (s' := o * q h 0 - o * p e 0) (d := p e 1 - q h 1) (by linarith) (by linarith)
    (by linarith) (by rw [c5]; ring) (by linarith) (by linarith)
  have de := E.dep
  have x1 := E.x1
  have x2 := E.x2
  by_cases uf : f = u
  · subst uf
    obtain ⟨s1, s2, s3⟩ := fiveGoal_sunk (fiveInside_neg ho) S (b := h) (by linarith)
    have lbq : q b 1 < q f 1 := by rw [hbq]; exact fiveGoal_b_deep ho T.hp he G (by linarith) xub S
    have xfb : o * q f 0 ≤ o * p b 0 := by rw [← hbq]; exact hO.le f
    have Y : ∀ y, y ≠ b → y ≠ e → y ≠ f → y ≠ h → (q y 1 < q f 1 ∧ (o * q y 0 < o * q f 0 ∨ (q y = p y ∧ ¬ SeesOpaque p e y ∧
        ∃ r, 0 < r ∧ o * p h 0 - o * p e 0 = r * (o * p y 0 - o * p e 0) ∧ p e 1 - p h 1 = r * (p e 1 - p y 1)))) ∨
        o * q y 0 - o * p e 0 < (o * p f 0 - o * p e 0) / 6 := fun y yb ye yf yh => by
      have cnt : ∀ l, l ≠ b → l ≠ e → l ≠ f → l ≠ y → l = h := fun l a1 a2 a3 a4 => by
        by_contra a5
        exact fiveGoal_count T.hn (l := [l, h, e, f, b, y]) (by simp [a1, a2, a3, a4, a5, heh, hf, hhb, yh.symm, ef, eb, ye.symm, fb, yf.symm, yb.symm]) rfl
      have ly : p y 1 < p e 1 := by
        refine lt_of_le_of_ne (G.top y) fun h' => ?_
        by_cases h3 : o * p f 0 ≤ o * p y 0
        · have := H.low y yf yb h3; linarith
        · exact fiveGoal_level_block ho (by linarith [fiveGoal_strict he G.top ye]) (not_le.1 h3) h' lf G.see
      by_cases sy : SeesOpaque p e y
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := fiveGoal_circle T ho H.hb he E yb ye ly (G.circ y ye sy)
        by_cases h6 : o * q y 0 - o * p e 0 < (o * p f 0 - o * p e 0) / 6
        · exact Or.inr h6
        have dy := fiveGoal_depth (W := o * p f 0 - o * p e 0) (s := o * p y 0 - o * p e 0) (s' := o * q y 0 - o * p e 0) (d := p e 1 - q y 1) (by linarith) (by linarith)
          (by linarith) (by rw [a5]; ring) (by linarith) (by linarith)
        obtain ⟨t1, t2, t3⟩ := fiveGoal_sunk (fiveInside_neg ho) S (b := y) (by linarith)
        exact Or.inl ⟨by linarith, Or.inl (by linarith)⟩
      · left
        obtain ⟨l, r, le, ly', sl, r0, r1, f1, f2, -, f4, f5⟩ := fiveGoal_ray T.hp he G ye ly sy
        obtain rfl := cnt l (lt (f5.trans_le xub)) le (lt f5) ly'
        have y0 : 0 < o * p y 0 - o * p e 0 := pos_of_mul_pos_right (by rw [← f1]; exact c1) r0.le
        have xly : o * p l 0 < o * p y 0 := by
          have := mul_lt_mul_of_pos_right r1 y0; linarith
        have dl : o * p l 0 - o * p e 0 < p e 1 - p l 1 := by
          refine lt_of_pow_lt_pow_left₀ 2 (by linarith [G.low]) ?_
          rw [G.h3, sq]; exact mul_lt_mul_of_pos_left (by linarith) c1
        have dy : o * p y 0 - o * p e 0 < p e 1 - p y 1 := by
          rw [f1, f2] at dl; exact lt_of_mul_lt_mul_left dl r0.le
        by_cases xy : o * p f 0 ≤ o * p y 0
        · have stay : q y = p y := by
            by_cases hσ : y ∈ τ
            swap
            · exact T.R.idle y hσ
            obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he yb ye
            refine (fiveGoal_wait_stay ho H yf yb xy (T.turn y hσ n1 n2 o ho)).resolve_right fun ⟨_, h'⟩ => ?_
            have lb : p b 1 < p e 1 := by linarith
            obtain ⟨l', r', le', lb', sl', r0', r1', f1', f2', -, -, f5'⟩ := fiveGoal_ray T.hp he G eb.symm lb (fiveGoal_hidden G eb.symm lb xub)
            have ll := cnt l' lb' le' (lt f5') fun h => sy (by rw [← h]; exact sl')
            rw [ll] at f1' f2'
            have g1 : (r - r') * (p e 1 - p y 1) = 0 := by rw [← h'] at f2'; linarith
            have g2 : r = r' := by rcases mul_eq_zero.1 g1 with h | h <;> linarith
            rw [← g2] at f1'
            have g3 : o * p y 0 - o * p e 0 = o * p b 0 - o * p e 0 := mul_left_cancel₀ r0.ne' (by linarith)
            exact yb (T.hp (P_ext (by rcases ho with rfl | rfl <;> linarith) h'))
          rw [stay]
          exact ⟨by linarith, Or.inr ⟨rfl, sy, r, r0, f1, f2⟩⟩
        · have xy := not_le.1 xy
          have M : q y 1 ≤ p y 1 ∧ o * q y 0 - o * p y 0 < (o * p f 0 - o * p y 0) / 3 := by
            have triv : q y = p y → q y 1 ≤ p y 1 ∧ o * q y 0 - o * p y 0 < (o * p f 0 - o * p y 0) / 3 := fun h => ⟨by rw [h], by rw [h]; linarith⟩
            by_cases hσ : y ∈ τ
            swap
            · exact triv (T.R.idle y hσ)
            obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he yb ye
            obtain ⟨a, b', K, ⟨S', -⟩ | ⟨S', -⟩ | ⟨h', -⟩ | ⟨hl, -, -, H'⟩⟩ := T.turn y hσ n1 n2 o ho
            · exact ⟨S'.1.le, (fiveGoal_sunk ho S' xy).1⟩
            · exact ⟨S'.1.le, (fiveGoal_sunk ho S' xy).1⟩
            · exact triv h'
            exfalso
            have btw : ∀ {j l2}, l2 ≠ y → l2 ≠ j → StageInside.Between p y l2 j → ∃ t, 0 < t ∧ t < 1 ∧ o * p l2 0 = o * p y 0 + t * (o * p j 0 - o * p y 0) :=
              fun _ _ ⟨t, t0, t1, e0, _⟩ => ⟨t, t0, t1, by rw [e0]; ring⟩
            have syl : SeesOpaque p y l := by
              by_contra hno
              obtain ⟨l2, g1, g2, g3, -⟩ := StageInside.nearest T.hp hno
              obtain ⟨t, t0, t1, g4⟩ := btw g1 g2 g3
              have g5 := mul_pos t0 (sub_pos.2 xly)
              have g6 := mul_lt_mul_of_pos_right t1 (sub_pos.2 xly)
              exact g2 (cnt l2 (lt (by linarith)) (lt (by linarith)).symm (lt (by linarith)) g1)
            have syf : SeesOpaque p y f := by
              by_contra hno
              obtain ⟨l2, g1, g2, g3, -⟩ := StageInside.nearest T.hp hno
              obtain ⟨t, t0, t1, g4⟩ := btw g1 g2 g3
              have g5 := mul_pos t0 (sub_pos.2 xy)
              have g6 := mul_lt_mul_of_pos_right t1 (sub_pos.2 xy)
              exact absurd (cnt l2 (lt (by linarith)) (lt (by linarith)).symm (lt (by linarith)) g1) (lt (by linarith)).symm
            have kl : o * p a 0 ≤ o * p l 0 := by
              rcases K.left l ly' syl with h' | ⟨h', -⟩
              · exact h'.le
              · rw [h']
            rcases H' f yf.symm syf with h' | h' | h'
            · rw [← h'] at kl; linarith
            · rw [← h', lf] at hl
              have ae : a ≠ e := fun h => sy (StageInside.sees_symm (by rw [← h]; exact K.sa))
              exact fiveGoal_level_block ho (by linarith [fiveGoal_strict he G.top ae]) (by linarith) hl lf G.see
            · linarith [G.top a]
          obtain ⟨t1, t2, t3⟩ := fiveGoal_sunk (fiveInside_neg ho) S (b := y) (by linarith)
          exact ⟨by linarith [M.1], Or.inl (by linarith [M.2])⟩
    have out : ∀ y, y ≠ b → y ≠ e → y ≠ f → y ≠ h → o * q y 0 - o * p e 0 < (o * p f 0 - o * p e 0) / 6 → ∀ j, j ≠ y → o * q y 0 < o * q j 0 := fun y yb ye yf yh hy j jy => by
      by_cases jb : j = b
      · rw [jb, hbq]; linarith
      by_cases je : j = e
      · rw [je]; linarith
      by_cases jf : j = f
      · rw [jf]; linarith
      by_cases jh : j = h
      · rw [jh]; linarith
      exact (fiveGoal_count T.hn (l := [j, h, e, f, b, y]) (by simp [jy, jb, je, jf, jh, heh, hf, hhb, yh.symm, ef, eb, ye.symm, fb, yf.symm, yb.symm]) rfl).elim
    have le' : q e 1 < q f 1 := by linarith
    have lh' : q h 1 < q f 1 := by linarith
    by_cases hy : ∃ y, y ≠ b ∧ y ≠ e ∧ y ≠ f ∧ y ≠ h ∧ q f 1 < q y 1
    · obtain ⟨y, yb, ye, yf, yh, hy⟩ := hy
      left
      have h6 := (Y y yb ye yf yh).resolve_left fun h => lt_asymm h.1 hy
      refine ⟨y, ⟨out y yb ye yf yh h6, fun j jy => ?_⟩⟩
      by_cases jb : j = b
      · rw [jb]; linarith
      by_cases je : j = e
      · rw [je]; linarith
      by_cases jf : j = f
      · rw [jf]; exact hy
      by_cases jh : j = h
      · rw [jh]; linarith
      exact (fiveGoal_count T.hn (l := [j, h, e, f, b, y]) (by simp [jy, jb, je, jf, jh, heh, hf, hhb, yh.symm, ef, eb, ye.symm, fb, yf.symm, yb.symm]) rfl).elim
    right
    push Not at hy
    have right : ∀ i, i ≠ f → i ≠ b → o * q f 0 ≤ o * q i 0 → i ≠ e ∧ i ≠ h ∧ q i 1 < q f 1 ∧ q i = p i ∧ ¬ SeesOpaque p e i ∧
        ∃ r, 0 < r ∧ o * p h 0 - o * p e 0 = r * (o * p i 0 - o * p e 0) ∧ p e 1 - p h 1 = r * (p e 1 - p i 1) := fun i i1 i2 i3 => by
      have ie : i ≠ e := fun h' => by rw [h'] at i3; linarith
      have ih : i ≠ h := fun h' => by rw [h'] at i3; linarith
      rcases Y i i2 ie i1 ih with ⟨g1, g2 | g2⟩ | g2
      · linarith
      · exact ⟨ie, ih, g1, g2⟩
      · linarith
    have al : FiveGoalAlone o q f b := fun c cf cb hc => by
      by_cases ce : c = e
      · rw [ce] at hc; linarith
      by_cases ch : c = h
      · rw [ch] at hc; linarith
      rcases Y c cb ce cf ch with ⟨g1, -⟩ | g2
      · linarith
      · exact fun j jc => Or.inl (by linarith [out c cb ce cf ch g2 j jc])
    refine ⟨f, ⟨⟨hO, fb, fun j => ?_, fun i i1 i2 i3 => (right i i1 i2 i3).2.2.1, fun i j i1 i2 j1 j2 i3 j3 => ?_, fun c cf cb hc nc => absurd (al c cf cb hc) nc⟩, lbq⟩,
      fun _ => ⟨al, ?_⟩⟩
    · by_cases jb : j = b
      · rw [jb]; exact lbq.le
      by_cases je : j = e
      · rw [je]; exact le'.le
      by_cases jf : j = f
      · rw [jf]
      by_cases jh : j = h
      · rw [jh]; exact lh'.le
      exact hy j jb je jf jh
    · by_contra ij
      obtain ⟨g1, g2, -⟩ := right i i1 i2 i3
      obtain ⟨g3, g4, -⟩ := right j j1 j2 j3
      exact fiveGoal_count T.hn (l := [i, j, h, e, f, b]) (by simp [ij, g1, g2, i1, i2, g3, g4, j1, j2, heh, hf, hhb, ef, eb, fb]) rfl
    · by_contra hno
      obtain ⟨l, l1, l2, ⟨t, t0, t1, e0, e1⟩, -⟩ := StageInside.nearest T.hq hno
      rw [hbq] at e0 e1
      have e2 : o * q l 0 = o * p b 0 + t * (o * q f 0 - o * p b 0) := by rw [e0]; ring
      obtain ⟨g1, g2, -, g4, g5, r, r0, g6, g7⟩ := right l l2 l1 (by nlinarith)
      have lb : p b 1 < p e 1 := by linarith
      obtain ⟨l', r', le'', lb', sl', r0', r1', f1', f2', -, -, f5'⟩ := fiveGoal_ray T.hp he G eb.symm lb (fiveGoal_hidden G eb.symm lb xub)
      have ll : l' = h := by
        by_contra a5
        exact fiveGoal_count T.hn (l := [l', h, e, f, b, l]) (by
          simp [a5, le'', lt f5', lb', (show l' ≠ l from fun h => g5 (by rw [← h]; exact sl')), heh, hf, hhb, g2.symm, ef, eb, g1.symm, fb, l2.symm, l1.symm]) rfl
      rw [ll] at f1' f2'
      rw [g4] at e1 e2
      have k1 : (o * p h 0 - o * p e 0) * (p e 1 - p l 1) = (p e 1 - p h 1) * (o * p l 0 - o * p e 0) := by rw [g6, g7]; ring
      have k2 : (o * p h 0 - o * p e 0) * (p e 1 - p b 1) = (p e 1 - p h 1) * (o * p b 0 - o * p e 0) := by rw [f1', f2']; ring
      have k3 : t * ((o * p h 0 - o * p e 0) * (p e 1 - q f 1) - (p e 1 - p h 1) * (o * q f 0 - o * p e 0)) = 0 := by
        rw [e1, e2] at k1; linear_combination k1 - (1 - t) * k2
      have dl : o * p h 0 - o * p e 0 < p e 1 - p h 1 := by
        refine lt_of_pow_lt_pow_left₀ 2 (by linarith [G.low]) ?_
        rw [G.h3, sq]; exact mul_lt_mul_of_pos_left (by linarith) c1
      have k4 : (o * p h 0 - o * p e 0) * (p e 1 - q f 1) < (p e 1 - p h 1) * (o * q f 0 - o * p e 0) :=
        mul_lt_mul'' dl (by linarith) c1.le (by linarith [S.1])
      rcases mul_eq_zero.1 k3 with h' | h' <;> linarith
  -- two top robots between the ends
  right
  have xfu : o * p f 0 < o * p u 0 := lt_of_le_of_ne fu fun h' => uf (T.hp (P_ext (by rcases ho with rfl | rfl <;> linarith) (lf.trans leu)))
  have hu' : h ≠ u := lt (xh.trans xfu)
  have eu := lt xe
  have ub := H.ub
  have all : ∀ i, i ≠ f → i ≠ u → i ≠ b → i = e ∨ i = h := fun i i1 i2 i3 => by
    by_contra h'
    push Not at h'
    exact fiveGoal_count T.hn (l := [i, h, e, f, u, b]) (by simp [i1, i2, i3, h'.1, h'.2, heh, hf, hu', hhb, ef, eu, eb, uf, fb, ub]) rfl
  have Sf : FiveFirstPairSunk p f (q f) := by
    have nf := none f fb ef.symm
    have hσ : f ∈ τ := by by_contra h'; rw [T.R.idle f h'] at nf; linarith
    obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he fb ef.symm
    obtain ⟨-, -, -, ⟨h', -⟩ | ⟨h', -⟩⟩ := fiveGoal_high (T.turn f hσ n1 n2 o ho) (by rw [lf]; exact G.top)
    · rw [h'] at nf; linarith
    · exact h'
  obtain ⟨s1, s2, s3⟩ := fiveGoal_sunk (fiveInside_neg ho) Sf (b := h) (by linarith)
  obtain ⟨t1, t2, t3⟩ := fiveGoal_sunk ho Sf xfu
  obtain ⟨r1, r2, r3⟩ := fiveGoal_sunk (fiveInside_neg ho) S (b := f) (by linarith)
  have lbq : q b 1 < q f 1 := by rw [hbq]; exact fiveGoal_b_deep ho T.hp he G (by linarith) (fu.trans xub) Sf
  have le' : q e 1 < q f 1 := by linarith
  have lh' : q h 1 < q f 1 := by linarith
  have na : ¬ FiveGoalAlone o p u b := fun A => ef (outer_unique he (A f uf fb (lf.trans leu)))
  have xe' : o * q e 0 < o * q f 0 := by linarith
  have xh' : o * q h 0 < o * q f 0 := by linarith
  have xf' : o * q f 0 < o * q u 0 := by linarith
  have cases4 : ∀ i, i = e ∨ i = h ∨ i = f ∨ i = u ∨ i = b := fun i => by
    by_contra h'
    push Not at h'
    rcases all i h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2 with h'' | h''
    · exact h'.1 h''
    · exact h'.2.1 h''
  by_cases hh : q f 1 ≤ q u 1
  · have nr : ∀ i, i ≠ u → i ≠ b → ¬ o * q u 0 ≤ o * q i 0 := fun i i1 i2 i3 => by
      rcases cases4 i with rfl | rfl | rfl | rfl | rfl
      · linarith
      · linarith
      · linarith
      · exact i1 rfl
      · exact i2 rfl
    refine ⟨u, ⟨⟨hO, ub, fun j => ?_, fun i i1 i2 i3 => absurd i3 (nr i i1 i2), fun i j i1 i2 _ _ i3 _ => absurd i3 (nr i i1 i2), fun c c1 c2 hc _ i i1 i2 i3 => ?_⟩,
      lbq.trans_le hh⟩, fun A => absurd A na⟩
    · rcases cases4 j with rfl | rfl | rfl | rfl | rfl <;> linarith
    · have cf : c = f := by
        by_contra cf
        rcases all c cf c1 c2 with rfl | rfl <;> linarith
      rw [cf] at i3 ⊢
      rcases all i i3 i1 i2 with rfl | rfl <;> assumption
  · have hh := not_le.1 hh
    have nr : ∀ i, i ≠ f → i ≠ b → o * q f 0 ≤ o * q i 0 → i = u := fun i i1 i2 i3 => by
      by_contra iu
      rcases all i i1 iu i2 with rfl | rfl <;> linarith
    refine ⟨f, ⟨⟨hO, fb, fun j => ?_, fun i i1 i2 i3 => by rw [nr i i1 i2 i3]; exact hh, fun i j i1 i2 j1 j2 i3 j3 => (nr i i1 i2 i3).trans (nr j j1 j2 j3).symm,
      fun c c1 c2 hc _ => ?_⟩, lbq⟩, fun A => absurd A na⟩
    · rcases cases4 j with rfl | rfl | rfl | rfl | rfl <;> linarith
    · exfalso
      rcases cases4 c with rfl | rfl | rfl | rfl | rfl
      · linarith
      · linarith
      · exact c1 rfl
      · linarith
      · exact c2 rfl

end Inside

/-! ## The steps of the two states -/

section Steps

variable {n m : ℕ} {p q : Config n} {o : ℝ} {i j b c e f h u w l : Fin n} {τ : Set (Fin n)}

/-- **The way out of the waiting state**: an end is alone on top, or `b` has climbed. -/
def FiveGoalExit (o : ℝ) (q : Config n) (b : Fin n) : Prop :=
  (∃ o' g, (o' = 1 ∨ o' = -1) ∧ FivePairRoundsTop o' q g) ∨ ∃ u, FiveGoalUp o q u b

theorem fiveGoal_low_end (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveGoalSide o p u b) (lb : p b 1 < p u 1) :
    (b ∉ τ ∧ q b = p b) ∨ (b ∈ τ ∧ o * p b 0 < o * q b 0) := by
  by_cases hσ : b ∈ τ
  · exact Or.inr ⟨hσ, (T.R.climb o b ho T.hb H.hb hσ ⟨u, lb⟩).1⟩
  · exact Or.inl ⟨hσ, T.R.idle b hσ⟩

/-- **One round of the waiting state** (five robots). -/
theorem fiveGoal_wait_step (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveGoalWait o p u b) :
    FiveGoalExit o q b ∨ ∃ u', FiveGoalWait o q u' b ∧
      ((b ∉ τ ∧ (FiveGoalAlone o p u b ∧ SeesOpaque p b u → FiveGoalAlone o q u' b ∧ SeesOpaque q b u')) ∨
        (b ∈ τ ∧ ¬ (FiveGoalAlone o p u b ∧ SeesOpaque p b u) ∧ FiveGoalAlone o q u' b ∧ SeesOpaque q b u')) := by
  obtain ⟨e, he⟩ := exists_outer T.hp b (fiveInside_neg ho)
  have xe := fiveGoal_end_lt T.hn H.toFiveGoalSide he
  have xub := H.hb.le u
  have eb : e ≠ b := fun h => by rw [h] at xe; linarith
  have bd := fiveGoal_low_end T ho H.toFiveGoalSide H.lt
  have hX : o * p b 0 ≤ o * q b 0 := by
    rcases bd with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]
    · exact h.le
  have far := fun hσ i hi => T.far o b ho H.hb hσ ⟨u, H.lt⟩ i hi
  have hO := fiveGoal_outer T ho H.hb hX
  have topq := fiveGoal_top T H.top
  by_cases hu : q u = p u
  · obtain ⟨S, back, al⟩ := fiveGoal_side_stay T ho H.toFiveGoalSide hu hX
    have right : ∀ w, w ≠ u → w ≠ b → o * p u 0 ≤ o * p w 0 → q w = p w ∨ (FiveFirstPairSunk p w (q w) ∧ p w 1 = p b 1) := fun w wu wb hw => by
      by_cases hσ : w ∈ τ
      · obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he wb fun h => by rw [h] at hw; linarith
        exact fiveGoal_wait_stay ho H wu wb hw (T.turn w hσ n1 n2 o ho)
      · exact Or.inl (T.R.idle w hσ)
    by_cases lv : q b 1 = p u 1
    · have hσ : b ∈ τ := by
        by_contra h
        rw [T.R.idle b h] at lv; exact H.lt.ne lv
      refine Or.inl (Or.inr ⟨u, ⟨S, by rw [hu]; exact lv, fun w wu wb hw => ?_⟩⟩)
      have hw' := back w wu wb hw
      have lw := H.low w wu wb hw'
      have sw := (fiveGoal_between_sees ho H.toFiveGoalSide wu wb hw').2
      have f1 := (far hσ w (Or.inr (StageInside.sees_symm sw))).2.1
      have f2 := (far hσ b (Or.inl rfl)).2.1
      rw [lv] at f1 f2
      rw [hu]
      rcases right w wu wb hw' with h | ⟨h, h'⟩
      · rw [h]; linarith
      · have xw : o * p w 0 < o * p b 0 := by
          rcases H.hb w wb with h2 | ⟨-, h2⟩
          · exact h2
          · linarith
        obtain ⟨g1, g2, g3⟩ := fiveGoal_sunk ho h xw
        linarith
    · right
      have lt : q b 1 < q u 1 := by rw [hu]; exact lt_of_le_of_ne (topq b) lv
      refine ⟨u, ⟨S, lt⟩, ?_⟩
      -- a robot that hides `u` from `b` after the round
      have hide : ¬ SeesOpaque q b u → ∃ w, w ≠ u ∧ w ≠ b ∧ q b 1 < p w 1 ∧ q w = p w ∧ o * p u 0 ≤ o * p w 0 ∧ StageInside.Between q b w u := fun hno => by
        obtain ⟨w, wb, wu, B, -⟩ := StageInside.nearest T.hq hno
        obtain ⟨t, t0, t1, e0, e1⟩ := id B
        have e2 : o * q w 0 = o * q b 0 + t * (o * q u 0 - o * q b 0) := by rw [e0]; ring
        have hw := back w wu wb (by nlinarith [hO.le u])
        have lw : q b 1 < q w 1 := by rw [e1]; have := mul_pos t0 (sub_pos.2 lt); linarith
        have hb1 : p b 1 ≤ q b 1 := by
          rcases bd with ⟨-, h⟩ | ⟨h, -⟩
          · rw [h]
          · exact (far h b (Or.inl rfl)).1
        rcases right w wu wb hw with h | ⟨h, h'⟩
        · exact ⟨w, wu, wb, by rw [← h]; exact lw, h, hw, B⟩
        · linarith [h.1]
      rcases bd with ⟨hσ, h⟩ | ⟨hσ, h⟩
      · refine Or.inl ⟨hσ, fun ⟨A, s⟩ => ⟨al A, ?_⟩⟩
        by_contra hno
        obtain ⟨w, wu, wb, -, h1, -, B⟩ := hide hno
        unfold StageInside.Between at B
        rw [h1, h, hu] at B
        exact fiveGoal_block s wb wu B
      · have hs : ¬ SeesOpaque p b u := fun s => lv (le_antisymm (topq b) (far hσ u (Or.inr s)).1)
        obtain ⟨w', wb', wu', ⟨t, t0, t1, e0, e1⟩, sw'⟩ := StageInside.nearest T.hp hs
        have e2 : o * p w' 0 = o * p b 0 + t * (o * p u 0 - o * p b 0) := by rw [e0]; ring
        have hw' : o * p u 0 ≤ o * p w' 0 := by nlinarith
        refine Or.inr ⟨hσ, fun h => hs h.2, al fun c cu cb hc => ?_, ?_⟩
        · by_contra nc
          have c1 : c ≠ w' := fun h => by
            have := H.low w' wu' wb' hw'; rw [h] at hc; exact this.ne hc
          have c2 := H.row c cu cb hc nc w' wu' wb' c1.symm
          exact (H.low c cu cb (by linarith)).ne hc
        · by_contra hno
          obtain ⟨w, wu, wb, h1, -, h2, -⟩ := hide hno
          rw [H.one w w' wu wb wu' wb' h2 hw'] at h1
          exact not_le.2 h1 (far hσ w' (Or.inr sw')).1
  obtain ⟨leu, S⟩ := fiveGoal_sink_end T ho H he hu
  by_cases hc : ∃ c, c ≠ u ∧ c ≠ b ∧ p c 1 = p u 1 ∧ ¬ Outer (-o) p c ∧ q c = p c
  · obtain ⟨c, cu, cb, hc, nc, hq⟩ := hc
    obtain ⟨S', al, key⟩ := fiveGoal_side_next T ho H.toFiveGoalSide S.1 hX cu cb hc nc hq
    have xc : o * p c 0 < o * p u 0 := by
      by_contra h; exact (H.low c cu cb (not_lt.1 h)).ne hc
    have sc : SeesOpaque p b c := by
      refine Distinct.sees_of fun l l1 l2 t t0 t1 e0 e1 => ?_
      have e2 : o * p l 0 = o * p b 0 + t * (o * p c 0 - o * p b 0) := by rw [← e0]; ring
      have hlt := H.lt
      by_cases lu : l = u
      · rw [lu, hc] at e1; nlinarith
      · have := H.row c cu cb hc nc l lu l1 l2
        nlinarith
    by_cases lv : q b 1 = p u 1
    · have hσ : b ∈ τ := by
        by_contra h
        rw [T.R.idle b h] at lv; exact H.lt.ne lv
      refine Or.inl (Or.inr ⟨c, ⟨S', by rw [hq, hc]; exact lv, fun i ic ib hi => ?_⟩⟩)
      rw [key i ic ib hi, hq, hc]
      have f1 := (far hσ c (Or.inr sc)).2.2
      obtain ⟨g1, g2, g3⟩ := fiveGoal_sunk (fiveInside_neg ho) S (b := c) (by linarith)
      linarith
    · refine Or.inr ⟨c, ⟨S', by rw [hq, hc]; exact lt_of_le_of_ne (topq b) lv⟩, Or.inl ⟨fun hσ => lv (le_antisymm (topq b) ?_), fun h => absurd (h.1 c cu cb hc) nc⟩⟩
      rw [← hc]; exact (far hσ c (Or.inr sc)).1
  have none : ∀ j, j ≠ b → j ≠ e → q j 1 < p u 1 := fun j jb je => by
    obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he jb je
    rcases fiveGoal_stuck T H.top n1 n2 with h | h
    · rcases (H.top j).lt_or_eq with h1 | h1
      · rw [h]; exact h1
      · by_cases ju : j = u
        · rw [ju] at h; exact absurd h hu
        · exact absurd ⟨j, ju, jb, h1, fun h2 => je (outer_unique h2 he), h⟩ hc
    · exact h
  rcases fiveGoal_ways T (fiveInside_neg ho) he with h1 | ⟨f, h, E⟩
  · have hE := fiveGoal_outer T (fiveInside_neg ho) he h1
    have le' : q e 1 = p u 1 := by
      rcases T.R.top (-o) e (fiveInside_neg ho) T.hb he (fun ⟨j, hj⟩ => by linarith [H.top j]) with h | ⟨-, h⟩ | ⟨h, -⟩
      · rw [h, leu]
      · rw [h, leu]
      · linarith
    have lb' : q b 1 < p u 1 := lt_of_le_of_ne (topq b) fun h => T.nl' (fiveGoal_level ho hO hE eb (by rw [h]; exact topq) (le'.trans h.symm))
    refine Or.inl (Or.inl ⟨o, e, ho, ⟨fun j je => ?_, fun j je => ?_⟩⟩)
    · have := fiveGoal_strict hE (by rw [le']; exact topq) je
      linarith
    · rw [le']
      by_cases jb : j = b
      · rw [jb]; exact lb'
      · exact none j jb je
  · have G := fiveGoal_geo E
    have lf := G.lev
    have hlt := H.lt
    have fb : f ≠ b := fun h => by rw [h] at lf; linarith
    have fu : o * p f 0 ≤ o * p u 0 := by
      by_contra h'
      have := H.low f (fun h => h' (by rw [h])) fb (not_le.1 h').le
      linarith
    have s := fiveGoal_sight T.hn T.hp he H.hb G (by linarith) leu.symm fu
    rcases bd with ⟨hσ, h⟩ | ⟨hσ, -⟩
    · rcases fiveGoal_inside T ho H he E h hu none with ⟨g, h⟩ | ⟨u', W, h'⟩
      · exact Or.inl (Or.inl ⟨o, g, ho, h⟩)
      · exact Or.inr ⟨u', W, Or.inl ⟨hσ, fun A => h' A.1⟩⟩
    · have lv : q b 1 = p u 1 := le_antisymm (topq b) (far hσ u (Or.inr s)).1
      refine Or.inl (Or.inl ⟨-o, b, fiveInside_neg ho, ⟨fun j jb => ?_, fun j jb => ?_⟩⟩)
      · have := fiveGoal_strict hO (by rw [lv]; exact topq) jb
        linarith
      · rw [lv]
        by_cases je : j = e
        · rw [je]; linarith [E.dep, E.xc]
        · exact none j jb je

/-- **One round after `b` has climbed** (five robots): `b` is alone on top; or `u` rests; or another top robot takes the place of `u`, and it is the last one. -/
theorem fiveGoal_up_step (T : FiveGoalStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveGoalUp o p u b) :
    (∃ g, FivePairRoundsTop (-o) q g) ∨ (u ∉ τ ∧ FiveGoalUp o q u b ∧ (FiveGoalAlone o p u b → FiveGoalAlone o q u b)) ∨
      (¬ FiveGoalAlone o p u b ∧ ∃ c, FiveGoalUp o q c b ∧ FiveGoalAlone o q c b) := by
  obtain ⟨e, he⟩ := exists_outer T.hp b (fiveInside_neg ho)
  have xe := fiveGoal_end_lt T.hn H.toFiveGoalSide he
  have xub := H.hb.le u
  have lev := H.lev
  have eb : e ≠ b := fun h => by rw [h] at xe; linarith
  have topb : ∀ j, p j 1 ≤ p b 1 := by rw [lev]; exact H.top
  have le : p e 1 < p u 1 := lt_of_le_of_ne (H.top e) fun h => T.nl (fiveGoal_level ho H.hb he eb topb (h.trans lev.symm))
  have ubs := fiveGoal_strict H.hb topb H.ub
  have hX : o * p b 0 ≤ o * q b 0 := by
    refine (fiveGoal_ways T ho H.hb).resolve_right fun ⟨f, h, E⟩ => ?_
    have lf := E.lc
    have fe : f ≠ e := fun h => by rw [h] at lf; linarith
    have fu : f = u := by
      by_contra fu
      by_cases h' : o * p u 0 ≤ o * p f 0
      · linarith [H.low f fu E.ce h']
      · exact fiveGoal_level_block ho (not_le.1 h') ubs (by linarith) (by linarith) (StageInside.sees_symm E.sc)
    rw [fu] at E
    have G := fiveGoal_geo (o := -o) (by rw [neg_neg]; exact E)
    have g1 := G.h1
    have g2 := G.h2
    have g3 := G.h3
    have g4 := G.low
    have hu : h ≠ u := fun h' => by rw [h'] at g4; linarith
    have hf := H.flat h hu E.he (by linarith)
    have : (-o * p h 0 - -o * p b 0) ^ 2 < (p b 1 - p h 1) ^ 2 := by
      rw [g3, sq]; exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have := lt_of_pow_lt_pow_left₀ 2 (by linarith) this
    linarith
  have hO := fiveGoal_outer T ho H.hb hX
  have topq := fiveGoal_top T H.top
  have lv : q b 1 = p u 1 := by
    rcases T.R.top o b ho T.hb H.hb (fun ⟨j, hj⟩ => not_le.2 hj (topb j)) with h | ⟨-, h⟩ | ⟨h, -⟩
    · rw [h, lev]
    · rw [h, lev]
    · linarith
  have eu : e ≠ u := fun h => by rw [h] at xe; exact lt_irrefl _ xe
  by_cases hu : q u = p u
  · obtain ⟨S, back, al⟩ := fiveGoal_side_stay T ho H.toFiveGoalSide hu hX
    refine Or.inr (Or.inl ⟨fun hσ => ?_, ⟨S, by rw [hu]; exact lv, fun w wu wb hw => ?_⟩, al⟩)
    · obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he H.ub eu.symm
      obtain ⟨a, b', K, ⟨-, -, h⟩ | ⟨h, -⟩⟩ := fiveGoal_high (T.turn u hσ n1 n2 o ho) H.top
      · have s : SeesOpaque p u b := by
          refine Distinct.sees_of fun l l1 l2 t t0 t1 e0 e1 => ?_
          have e2 : o * p l 0 = o * p u 0 + t * (o * p b 0 - o * p u 0) := by rw [← e0]; ring
          have h1 := H.low l l1 l2 (by have := mul_pos t0 (sub_pos.2 ubs); linarith)
          rw [← e1, lev, sub_self, mul_zero, add_zero] at h1
          exact lt_irrefl _ h1
        rw [fiveGoal_hull_outer K H.hb H.ub.symm s] at h
        exact h.ne lev
      · rw [hu] at h; exact lt_irrefl _ h.1
    · have hw' := back w wu wb hw
      have stay : q w = p w := by
        by_cases hσ : w ∈ τ
        · have we : w ≠ e := fun h => by rw [h] at hw'; linarith
          obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he wb we
          exact fiveGoal_up_stay ho T.hp H le wu wb we hw' (T.turn w hσ n1 n2 o ho)
        · exact T.R.idle w hσ
      rw [hu, stay]
      linarith [H.flat w wu wb hw']
  have hσ : u ∈ τ := by by_contra h; exact hu (T.R.idle u h)
  have S : FiveFirstPairSunk p u (q u) := by
    obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he H.ub eu.symm
    obtain ⟨-, -, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := fiveGoal_high (T.turn u hσ n1 n2 o ho) H.top
    · exact absurd h hu
    · exact h
  by_cases hc : ∃ c, c ≠ u ∧ c ≠ b ∧ p c 1 = p u 1 ∧ ¬ Outer (-o) p c ∧ q c = p c
  · obtain ⟨c, cu, cb, hc, nc, hq⟩ := hc
    obtain ⟨S', al, key⟩ := fiveGoal_side_next T ho H.toFiveGoalSide S.1 hX cu cb hc nc hq
    refine Or.inr (Or.inr ⟨fun A => nc (A c cu cb hc), c, ⟨S', by rw [hq, hc]; exact lv, fun i ic ib hi => ?_⟩, al⟩)
    rw [key i ic ib hi, hq, hc]
    obtain ⟨g1, g2, g3⟩ := fiveGoal_sunk ho S ubs
    linarith
  left
  refine ⟨b, ⟨fun j jb => ?_, fun j jb => ?_⟩⟩
  · have := fiveGoal_strict hO (by rw [lv]; exact topq) jb
    linarith
  rw [lv]
  by_cases je : j = e
  · rw [je]
    refine lt_of_le_of_ne (topq e) fun h => ?_
    rcases fiveGoal_ways T (fiveInside_neg ho) he with h1 | ⟨f, k, E⟩
    · exact T.nl' (fiveGoal_level ho hO (fiveGoal_outer T (fiveInside_neg ho) he h1) eb (by rw [lv]; exact topq) (h.trans lv.symm))
    · linarith [E.top u]
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.hb he jb je
  rcases fiveGoal_stuck T H.top n1 n2 with h | h
  · rcases (H.top j).lt_or_eq with h1 | h1
    · rw [h]; exact h1
    · by_cases ju : j = u
      · rw [ju] at h; exact absurd h hu
      · exact absurd ⟨j, ju, jb, h1, fun h2 => je (outer_unique h2 he), h⟩ hc
  · exact h

end Steps

/-! ## The runs -/

section Runs

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {o : ℝ} {b u : Fin n} {t r T N : ℕ}

theorem fiveGoal_phase {P Q : ℕ → Prop} {t r1 : ℕ} (h : t ≤ r1) (h0 : P t) (hs : ∀ r, t ≤ r → r < r1 → P r → P (r + 1) ∨ Q (r + 1)) (ha : P r1 → Q (r1 + 1)) :
    ∃ v, t ≤ v ∧ v ≤ r1 + 1 ∧ Q v := by
  by_contra hno
  push Not at hno
  have key : ∀ k, t ≤ k → k ≤ r1 → P k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => h0
    | succ k hk ih => exact fun h1 => (hs k hk (by omega) (ih (by omega))).resolve_right (hno (k + 1) (by omega) (by omega))
  exact hno (r1 + 1) (by omega) le_rfl (ha (key r1 h le_rfl))

theorem fiveGoal_run_step (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (hb : Broad (c r)) (nl : ¬ Level (c r)) (nl' : ¬ Level (c (r + 1))) :
    FiveGoalStep m (σ r) (c r) (c (r + 1)) := by
  obtain ⟨s, hs, e⟩ := hr.step r
  have hq := hr.inj (r + 1)
  rw [e] at hq nl' ⊢
  exact fiveGoal_step hn hχ (hr.inj r) hq hb hs nl nl'

/-- **From the waiting state the ends are level within 7 epochs** (five robots), for every choice and every schedule. -/
theorem fiveGoal_reach (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FiveGoalWait o (c t) u b)
    (hT : EpochsBetween σ 7 t T) : ∃ v, t ≤ v ∧ v ≤ T ∧ Level (c v) := by
  by_contra hno
  push Not at hno
  have hb : Broad (c t) := by
    obtain ⟨e, he⟩ := exists_outer (hr.inj t) b (fiveInside_neg ho)
    have := fiveGoal_end_lt hn H.toFiveGoalSide he
    rcases ho with rfl | rfl
    · exact ⟨e, u, by linarith⟩
    · exact ⟨u, e, by linarith⟩
  have st : ∀ r, t ≤ r → r + 1 ≤ T → FiveGoalStep m (σ r) (c r) (c (r + 1)) := fun r h1 h2 =>
    fiveGoal_run_step hχ hr hn (run_broad hχ hr hb r h1) (hno r h1 (by omega)) (hno (r + 1) (by omega) h2)
  -- an end alone on top
  have fin : ∀ v o' g, (o' = 1 ∨ o' = -1) → t ≤ v → EpochsBetween σ 3 v T → ¬ FivePairRoundsTop o' (c v) g := fun v o' g ho' h1 h2 K => by
    obtain ⟨w, e, h3, -, L, -, -, -, h4⟩ := fiveEndRounds_over hχ hr hn ho' K
    refine hno w (by omega) (h4 T h2) ?_
    have h1 := L.lt
    have h2 := fun i a b => L.strict (j := i) a b
    rcases L.ho with rfl | rfl
    · exact ⟨g, e, ⟨by linarith, fun i a b => ⟨by linarith [(h2 i b a).1], by linarith [(h2 i b a).2]⟩⟩, L.lev⟩
    · exact ⟨e, g, ⟨by linarith, fun i a b => ⟨by linarith [(h2 i a b).2], by linarith [(h2 i a b).1]⟩⟩, L.lev.symm⟩
  have up2 : ∀ v u', t ≤ v → EpochsBetween σ 4 v T → FiveGoalUp o (c v) u' b → ¬ FiveGoalAlone o (c v) u' b := fun v u' h1 ⟨w, ⟨_, h2⟩, h3⟩ K A => by
    obtain ⟨r1, a1, a2, a3⟩ := h2 u'
    have hw := h3.le
    obtain ⟨x, x1, x2, g, x3⟩ := fiveGoal_phase (P := fun r => FiveGoalUp o (c r) u' b ∧ FiveGoalAlone o (c r) u' b) (Q := fun r => ∃ g, FivePairRoundsTop (-o) (c r) g)
      a1 ⟨K, A⟩ (fun r b1 b2 ⟨K, A⟩ => by
        rcases fiveGoal_up_step (st r (by omega) (by omega)) ho K with h | ⟨-, h, h'⟩ | ⟨h, -⟩
        · exact Or.inr h
        · exact Or.inl ⟨h, h' A⟩
        · exact absurd A h) fun ⟨K, A⟩ => by
        rcases fiveGoal_up_step (st r1 (by omega) (by omega)) ho K with h | ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd a3 h
        · exact absurd A h
    exact fin x (-o) g (fiveInside_neg ho) (by omega) (epochsBetween_start (by omega) h3) x3
  have up1 : ∀ v u', t ≤ v → EpochsBetween σ 5 v T → ¬ FiveGoalUp o (c v) u' b := fun v u' h1 ⟨w, ⟨_, h2⟩, h3⟩ K => by
    obtain ⟨r1, a1, a2, a3⟩ := h2 u'
    have hw := h3.le
    obtain ⟨x, x1, x2, x3⟩ := fiveGoal_phase (P := fun r => FiveGoalUp o (c r) u' b)
      (Q := fun r => (∃ g, FivePairRoundsTop (-o) (c r) g) ∨ ∃ d, FiveGoalUp o (c r) d b ∧ FiveGoalAlone o (c r) d b) a1 K (fun r b1 b2 K => by
        rcases fiveGoal_up_step (st r (by omega) (by omega)) ho K with h | ⟨-, h, -⟩ | ⟨-, h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)) fun K => by
        rcases fiveGoal_up_step (st r1 (by omega) (by omega)) ho K with h | ⟨h, -⟩ | ⟨-, h⟩
        · exact Or.inl h
        · exact absurd a3 h
        · exact Or.inr h
    have h4 := epochsBetween_start (show x ≤ w by omega) h3
    rcases x3 with ⟨g, x3⟩ | ⟨d, x3, x4⟩
    · exact fin x (-o) g (fiveInside_neg ho) (by omega) (h4.mono (by decide)) x3
    · exact up2 x d (by omega) h4 x3 x4
  have exit : ∀ v, t ≤ v → EpochsBetween σ 5 v T → ¬ FiveGoalExit o (c v) b := fun v h1 h2 K => by
    rcases K with ⟨o', g, ho', K⟩ | ⟨u', K⟩
    · exact fin v o' g ho' h1 (h2.mono (by omega)) K
    · exact up1 v u' h1 h2 K
  have wait2 : ∀ v u', t ≤ v → EpochsBetween σ 6 v T → FiveGoalWait o (c v) u' b → ¬ (FiveGoalAlone o (c v) u' b ∧ SeesOpaque (c v) b u') :=
    fun v u' h1 ⟨w, ⟨_, h2⟩, h3⟩ K A => by
    obtain ⟨r1, a1, a2, a3⟩ := h2 b
    have hw := h3.le
    obtain ⟨x, x1, x2, x3⟩ := fiveGoal_phase (P := fun r => ∃ u', FiveGoalWait o (c r) u' b ∧ FiveGoalAlone o (c r) u' b ∧ SeesOpaque (c r) b u')
      (Q := fun r => FiveGoalExit o (c r) b) a1 ⟨u', K, A⟩ (fun r b1 b2 ⟨u', K, A⟩ => by
        rcases fiveGoal_wait_step (st r (by omega) (by omega)) ho K with h | ⟨u'', h, ⟨-, h'⟩ | ⟨-, h', -⟩⟩
        · exact Or.inr h
        · exact Or.inl ⟨u'', h, h' A⟩
        · exact absurd A h') fun ⟨u', K, A⟩ => by
        rcases fiveGoal_wait_step (st r1 (by omega) (by omega)) ho K with h | ⟨u'', h, ⟨h', -⟩ | ⟨-, h', -⟩⟩
        · exact h
        · exact absurd a3 h'
        · exact absurd A h'
    exact exit x (by omega) (epochsBetween_start (by omega) h3) x3
  obtain ⟨w, ⟨_, h2⟩, h3⟩ := hT
  obtain ⟨r1, a1, a2, a3⟩ := h2 b
  have hw := h3.le
  obtain ⟨x, x1, x2, x3⟩ := fiveGoal_phase (P := fun r => ∃ u', FiveGoalWait o (c r) u' b)
    (Q := fun r => FiveGoalExit o (c r) b ∨ ∃ u', FiveGoalWait o (c r) u' b ∧ FiveGoalAlone o (c r) u' b ∧ SeesOpaque (c r) b u') a1 ⟨u, H⟩ (fun r b1 b2 ⟨u', K⟩ => by
      rcases fiveGoal_wait_step (st r (by omega) (by omega)) ho K with h | ⟨u'', h, -⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨u'', h⟩) fun ⟨u', K⟩ => by
      rcases fiveGoal_wait_step (st r1 (by omega) (by omega)) ho K with h | ⟨u'', h, ⟨h', -⟩ | ⟨-, -, h'⟩⟩
      · exact Or.inl h
      · exact absurd a3 h'
      · exact Or.inr ⟨u'', h, h'⟩
  have h4 := epochsBetween_start (show x ≤ w by omega) h3
  rcases x3 with x3 | ⟨u', x3, x4⟩
  · exact exit x (by omega) (h4.mono (by decide)) x3
  · exact wait2 x u' (by omega) h4 x3 x4

theorem fiveGoal_between_of {t u : ℕ → ℕ} (hE : Epochs σ N t u) : ∀ k j, j + k ≤ N → EpochsBetween σ k (t j) (t (j + k))
  | 0, _, _ => le_rfl
  | k + 1, j, h => ⟨u j, (hE j (by omega)).1, epochsBetween_start (hE j (by omega)).2 (by
      have := fiveGoal_between_of hE k (j + 1) (by omega)
      rwa [show j + 1 + k = j + (k + 1) by ring] at this)⟩

/-- **`Lifts5` for five robots, for all epochs**: from every start, for every choice and every schedule, there are at most 20 epochs before the ends are level. -/
theorem fiveGoal_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) {t u : ℕ → ℕ} (hE : Epochs σ N t u)
    (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (c r)) : N ≤ 20 := by
  by_contra hN
  have e0 : Fin n := ⟨0, by omega⟩
  by_cases hd : ∃ r, t 1 ≤ r ∧ r < t N ∧ Departure (c r) (c (r + 1))
  swap
  · have h1 := epochs_before_level hχ hr e0 (by omega) hE hL
    have h2 : departures c (t 1) (t N) = ∅ := Finset.filter_eq_empty_iff.2 fun r h h' => hd ⟨r, (Finset.mem_Ico.1 h).1, (Finset.mem_Ico.1 h).2, h'⟩
    unfold leaveCost at h1
    rw [h2, Finset.sum_empty] at h1
    omega
  obtain ⟨r1, r2, D⟩ := Nat.find_spec hd
  have first := fun r => Nat.find_min hd (m := r)
  generalize Nat.find hd = r at r1 r2 D first
  have hj : ∃ j, r < t j := ⟨N, r2⟩
  have j1 := Nat.find_spec hj
  have j2 := fun k => Nat.find_min hj (m := k)
  have j3 : Nat.find hj ≤ N := Nat.find_min' hj r2
  generalize Nat.find hj = j at j1 j2 j3
  have m1 := fun {a b} (h : a ≤ b) (hb : b ≤ N) => hE.mono h hb
  have j4 : 2 ≤ j := by
    by_contra h
    have := m1 (show j ≤ 1 by omega) (by omega)
    omega
  have j5 : t (j - 1) ≤ r := not_lt.1 (j2 (j - 1) (by omega))
  -- the epochs before the first round in which an end goes inside
  have h1 := epochs_before_level (N := j - 1) hχ hr e0 (by omega) (fun k hk => hE k (by omega)) fun x a1 a2 => hL x a1 (a2.trans_le (m1 (by omega) le_rfl))
  have h2 : departures c (t 1) (t (j - 1)) = ∅ := Finset.filter_eq_empty_iff.2 fun x h h' =>
    first x (by have := (Finset.mem_Ico.1 h).2; omega) ⟨(Finset.mem_Ico.1 h).1, by have := (Finset.mem_Ico.1 h).2; omega, h'⟩
  unfold leaveCost at h1
  rw [h2, Finset.sum_empty] at h1
  -- the epochs after it
  have hB := fiveGoal_between_of hE 7 j (by omega)
  have hB := epochsBetween_start j1.le hB
  have lt : t (j + 7) < t N := by
    obtain ⟨h3, h4⟩ := hE (j + 7) (by omega)
    obtain ⟨x, x1, x2, -⟩ := h3.2 e0
    have := m1 (show j + 7 + 1 ≤ N by omega) le_rfl
    omega
  have h01 := m1 (show 0 ≤ 1 by omega) (by omega)
  have r3 := hB.le
  have r4 : r + 1 ≤ t (j + 7) := by have := m1 (show j ≤ j + 7 by omega) (by omega); omega
  have hb0 := broad_of_epoch hr.inj (run_rounds hχ hr) (hE 0 (by omega)).1 (two_robots hr e0) fun x a1 a2 =>
    hL x a1 (a2.trans_le ((hE 0 (by omega)).2.trans (m1 (by omega) le_rfl)))
  have hb := run_broad hχ hr hb0 r ((hE 0 (by omega)).2.trans r1)
  have S := fiveGoal_run_step hχ hr hn hb (hL r (by omega) r2) (hL (r + 1) (by omega) (by omega))
  obtain ⟨o, e, ho, he, hlt⟩ := D
  obtain ⟨f, h, E⟩ := S.go o e ho he hlt
  obtain ⟨u', b, W⟩ := fiveGoal_start (o := -o) S (fiveInside_neg ho) (by rw [neg_neg]; exact he) (fiveGoal_geo (by rw [neg_neg]; exact E))
  obtain ⟨v, v1, v2, v3⟩ := fiveGoal_reach hχ hr hn (fiveInside_neg ho) W hB
  exact hL v (by omega) (by omega) v3

/-- **(2) `Lifts5` with the constant 4, for five robots**: the statement `EndEpochs (step5 χ) 4 _ Level` at `n = 5`. -/
theorem fiveGoal_lifts (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (N : ℕ) (t s : ℕ → ℕ)
    (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1) ∧ ∃ r, t i ≤ r ∧ r < s i ∧ ∃ e, Extreme (c r) e ∧ c (r + 1) e ≠ c r e)
    (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (c r)) : N ≤ 4 * n := by
  have := fiveGoal_epochs hχ hr hn (u := s) (fun i hi => ⟨(hE i hi).1, (hE i hi).2.1⟩) hL
  omega

/-- **Level ends within 21 epochs from every start** (five robots), for every choice and every schedule. -/
theorem fiveGoal_level_leads (hχ : Chooser χ) : FiveCircleFlagLeads χ 5 21 (fun _ _ _ _ => True) fun _ _ _ p => Level p := by
  intro m col σ c hr t T _ hT
  obtain ⟨u, u0, hN, hE⟩ := epochs_of_between hT
  by_contra hno
  push Not at hno
  have := fiveGoal_epochs hχ hr rfl hE fun r h h' => hno r (u0 ▸ h) (by omega)
  omega

/-- **(3) `Goal3` for five robots from the three other open statements**: `Lifts5` is no hypothesis any more.  `Leaves5`, `Wides5` and `Quiet5` are open. -/
theorem fiveGoal_goal (hχ : Chooser χ) {k w d : ℕ} (h1 : Leaves5 k) (h2 : Wides5 w) (h3 : Quiet5 d) : FiveCircleFlagGoal χ 5 (21 + (k + w + d + 3) * 5) := by
  intro m col σ p hr t T _ hT
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
  obtain ⟨t', t1, t2, hL⟩ := fiveGoal_level_leads hχ m col σ p hr t v trivial hT1
  have hE := epochsBetween_start t2 hT2
  obtain ⟨u, u0, hN, hE⟩ := epochs_of_between hE
  by_contra hno
  push Not at hno
  have hG : ∀ r, u 0 ≤ r → r < u ((k + w + d + 3) * 5) → ¬ Goal3 5 m col (p r) := fun r h h' => hno r (t1.trans (u0 ▸ h)) (by omega)
  have h5 : ((Finset.range ((k + w + d + 3) * 5)).filter fun i => Moving p (u i) (u (i + 1))).card ≤ (k + w + 2) * 5 :=
    moving_epochs h1 h2 χ hχ 5 m col σ p hr _ u _ hE (by rw [u0]; exact hL) hG
  have h6 : ((Finset.range ((k + w + d + 3) * 5)).filter fun i => ¬ Moving p (u i) (u (i + 1))).card ≤ d * 5 := by
    have h := h3 χ hχ 5 m col σ p hr _ u _ hE (by rw [u0]; exact hL) hG
    convert h
  have h7 := Finset.card_filter_add_card_filter_not (s := Finset.range ((k + w + d + 3) * 5)) fun i => Moving p (u i) (u (i + 1))
  rw [Finset.card_range] at h7
  omega

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.FiveGoal
