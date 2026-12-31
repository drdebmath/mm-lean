module

public import MobilityMatters.Survey.Separation.Opaque.FiveGoal

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: five robots, ends that go inside or further out, counted in epochs

Hub task #7373 (continues #7370, `Opaque/FiveGoal.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that widen and go inside belong to Lemma 3, pp. 18-19).

**This is a partial result.  Neither bound of the task is proved or refuted: `Leaves5` and `Wides5` for five robots stay OPEN**, and so does `Goal3` within a fixed number of epochs
for five robots.  Proved is (1), that weaker statements for five robots are enough, and some facts for (3).  No survey row is booked.

`Pair o p e f`: `e` (side `o`) and `f` are the two ends, level, all others strictly lower.  `Departure`: an end goes inside in this round.  `Circle`: all robots are on one full
semicircle.  `Goal3`: `Circle`, or two colours and a legal last stage.  `Run`: a fair SSYNC run with distinct positions and every colour on two robots.  An heir place is the place on
the semicircle over the ends that calls an end inside.  `m` is the number of colours in the palette.

| source | Lean name | status |
|---|---|---|
| an epoch with an end that goes inside, with one that goes further out, with a climb | `FiveEndMovesIn`, `FiveEndMovesOut`, `FiveEndMovesUp` | DEFINED |
| the climbs are paid by the potential, and one epoch takes at most `2 n` from it (every `n`) | `fiveEndMoves_climbs` | PROVED, hypotheses: `Chooser χ`, `Run`, consecutive epochs, `Broad` at the start |
| the epochs in which an end moves, from epochs only: at most `2 n + (2 n + 1) I + W` (every `n`) | `fiveEndMoves_moving` | PROVED, the same hypotheses |
| at most `k` epochs of a kind from level ends until `Goal3`, five robots | `FiveEndMovesFew` | DEFINED |
| Lemma 3, pp. 18-19: few epochs in which an end goes inside, five robots | `FiveEndMovesLeaves χ k` | OPEN |
| Lemma 3, pp. 18-19: few epochs in which an end goes further out, five robots | `FiveEndMovesWides χ w` | OPEN |
| few quiet epochs, five robots (hub task #7372) | `FiveEndMovesQuiet χ d` | OPEN alone; `FiveQuiet.fiveQuiet_goal` does without it |
| they follow from the statements for every `n` | `fiveEndMoves_ofLeaves`, `fiveEndMoves_ofWides`, `fiveEndMoves_ofQuiet` | PROVED (CONDITIONAL: `Leaves5 k`, `Wides5 w`, `Quiet5 d`, one each), hypothesis: `Chooser χ` |
| **(1) `Goal3` within `21 + (11 k + w + d + 11)` epochs, five robots** | `fiveEndMoves_goal` | PROVED (CONDITIONAL: `FiveEndMovesLeaves χ k`, `FiveEndMovesWides χ w`, `FiveEndMovesQuiet χ d`), hypothesis: `Chooser χ` |
| `z` is strictly outside the disc over the ends | `FiveEndMovesFar` | DEFINED |
| an end goes inside: a robot `z` strictly outside the disc is hidden from it behind a robot of the circle (every `n`) | `fiveEndMoves_outside` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, not `Circle`, the end goes inside |
| with all robots in the closed disc no end goes inside (every `n`) | `fiveEndMoves_inDisc` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, not `Circle`, nobody strictly outside |
| `e` went out and saw `z`: if `z` is still outside, it is more than three times as deep as its distance to the column of `f` (every `n`) | `fiveEndMoves_steep` | PROVED, hypotheses: `Run`, `Pair`, `e` goes out on its level, `z` in its sight, `z` and `f` keep their places |
| a robot of the circle that hides such a `z` from `f` is within a tenth of the distance of the ends from `f` | `fiveEndMoves_close` | PROVED, hypotheses: `Pair`, `z` as deep as said, the robot is on the circle, between `f` and `z` |
| so it is on no heir place | `fiveEndMoves_noHeir` | PROVED, hypotheses: `Pair`, `z` as deep as said, two colours in the palette or more |
| a robot below sees neither end; all robots below are on one line with an end; one of the two | `FiveEndMovesHidden`, `FiveEndMovesRow`, `FiveEndMovesShut` | DEFINED |
| two robots below hide the ends from it, one each (every `n`) | `fiveEndMoves_shape` | PROVED, hypotheses: distinct places, `Pair`, the robot sees neither end |
| five robots: if only this robot moves, then nobody is hidden from both ends afterwards | `fiveEndMoves_after` | PROVED, hypotheses: distinct places and `Pair` before and after |
| five robots: a single move makes no row; it hides somebody from both ends only from a row | `fiveEndMoves_rowKeep`, `fiveEndMoves_fresh` | PROVED, hypotheses: distinct places, `Pair`, the new place is on no line through two robots in sight; for the second also: the mover saw both ends |
| both ends rest and at most one robot moves, to such a place; a robot moves that sees neither end | `FiveEndMovesCalm`, `FiveEndMovesStir` | DEFINED |
| **five robots: at most `1 + 2 B` rounds in which a robot moves that sees neither end**, where `B` counts the rounds that are not calm | `fiveEndMoves_calm`, `fiveEndMoves_stirs` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` with the same ends in all these rounds |
| from a pair with nobody outside the disc, two or more movers in a round included: at most one round with a widening, and at most 907 epochs to `Goal3` | `FiveSettledRun.fiveSettledRun_once`, `FiveSettledRun.fiveSettledRun_goal` (not in this file) | PROVED there, hypotheses: `Chooser χ`, `Run`, `n = 5`, no end goes inside in these rounds; for the first also: no `Circle` |
| a bound on `B` from the other pairs | no name | OPEN |
| Theorem 1, pp. 17-23 | `OpaqueModel.Theorem1` | OPEN |

A row marked CONDITIONAL is an implication; its hypotheses are proved nowhere.

## Why epochs in place of rounds

`Leaves5` bounds the number of rounds in which an end goes inside, with the losses of the potential in them.  One epoch can have any number of rounds.  But the potential of `FiveLifts` is
between `0` and `2 n`, so what one epoch takes from it is at most `2 n`, however many of its rounds have an end that goes inside.  So a bound on the epochs with such a round is
enough, and a proof may use what must happen within an epoch, for example that each end was active.  The epochs are consecutive here (each begins where the last one ends).

## The search before the proof

`ownscratch/lane3/t7373` (`s5.py`, `s6.py`), on the program of #7046 with 1500 bits; **not exact arithmetic**: two places count as one if they agree to 250 digits.  The free places are
samples.  Five robots, one or two colours on them, palettes of 2 to 16 colours, stages 3 to 5 for robots with a complete view.  About 6 CPU-minutes, 103063 trajectories from
level ends to `Goal3`; about half of them go on from a stored state after an end went inside.  Starts: planted pairs with robots on heir places, grid places and code
places and one hidden behind another; three on the highest level; the family of #7346; pairs whose two ends move at once; random ones on many scales.

* All came to `Goal3`, in at most 4 epochs, with at most 1 round in which an end goes inside, at most 3 epochs with a widening and at most 4 quiet ones.  No counterexample.
* Control (41480 of them): 1988 times a robot was on an heir place after a round and nobody before it.
* An heir can also come from a `Pair`: if both ends go out in one round and do not see the robot in question (starts with palettes of 8 colours or more).
* Limit: moves of robots with a complete view before `Goal3` are rare there, 78 in the control runs, 31 of them long.  So the search says little about them.

## What is left, as a flat list

1. `FiveEndMovesLeaves χ k` for some `k`: OPEN.  By `fiveEndMoves_inDisc` only pairs with a robot outside the disc matter; starts with more robots on the highest level are not treated.
2. `FiveEndMovesWides χ w` for some `w`: OPEN.  While the pair stays and no end goes inside, `FiveBills.fiveBills_settled` bounds the widenings by the landings outside the disc.
   For five robots `Opaque/FiveSettledRun.lean` proves at most one widening from a pair with nobody outside the disc, as long as no end goes inside.  Missing: pairs with a robot
   outside the disc that is deeper than a landing can be, an end that goes inside before the first widening, and starts with more robots on the highest level.
3. `FiveEndMovesQuiet χ d` for some `d` is not proved alone, but it is not needed any more: `FiveQuiet.fiveQuiet_goal` (#7372) gives `Goal3` from bounds for 1 and 2 only.
4. Six robots or more: `fiveGoal_level_leads` is for five robots only.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveEndMoves

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveToSemicircle
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal

noncomputable section

open Classical

/-! ## (1) Epochs in place of rounds -/

section Epochs

variable {n m N M : ℕ} {χ : Choice} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} {t : ℕ → ℕ}

/-- Epoch `i` of the sequence `t` has a round in which an end goes inside. -/
def FiveEndMovesIn (p : ℕ → Config n) (t : ℕ → ℕ) (i : ℕ) : Prop := ∃ r, t i ≤ r ∧ r < t (i + 1) ∧ Departure (p r) (p (r + 1))

/-- Epoch `i` has a round in which an end on the highest level goes further out. -/
def FiveEndMovesOut (p : ℕ → Config n) (t : ℕ → ℕ) (i : ℕ) : Prop := ∃ r, t i ≤ r ∧ r < t (i + 1) ∧ WideRound (p r) (p (r + 1))

/-- Epoch `i` has a round in which an active end has somebody above it. -/
def FiveEndMovesUp (σ : RoundSchedule (Fin n)) (p : ℕ → Config n) (t : ℕ → ℕ) (i : ℕ) : Prop := ∃ r, t i ≤ r ∧ r < t (i + 1) ∧ ClimbRound (σ r) (p r)

/-- **The epochs with a climb and without an end that goes inside** are paid by the potential of `FiveLifts`; an epoch with an end that goes inside, however many such rounds it
has, takes at most `2 n` from it, since the potential is never more than `2 n`. -/
theorem fiveEndMoves_climbs (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (hE : Epochs σ N t fun i => t (i + 1)) (hb : Broad (p (t 0))) : ∀ M, M ≤ N →
    ((Finset.range M).filter fun i => FiveEndMovesUp σ p t i ∧ ¬ FiveEndMovesIn p t i).card + pot (p (t 0)) ≤
      pot (p (t M)) + 2 * n * ((Finset.range M).filter fun i => FiveEndMovesIn p t i).card
  | 0, _ => by simp
  | M + 1, h => by
    have ih := fiveEndMoves_climbs hχ hr hE hb M (by omega)
    have h0 : t 0 ≤ t M := hE.mono (Nat.zero_le _) (by omega)
    have h1 : t M ≤ t (M + 1) := hE.mono (by omega) h
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    by_cases hd : FiveEndMovesIn p t M
    · rw [ite_eq_right (fun h => h.2 hd), ite_eq_left hd, Finset.card_insert_of_notMem (by simp)]
      have := pot_le (p (t M))
      rw [Nat.mul_add]; omega
    · rw [ite_eq_right hd]
      have e0 : departures p (t M) (t (M + 1)) = ∅ := Finset.filter_eq_empty_iff.2 fun r h h' => hd ⟨r, (Finset.mem_Ico.1 h).1, (Finset.mem_Ico.1 h).2, h'⟩
      have h2 := losses5_eq (s := t M) (T := t (M + 1)) hχ hr (run_broad hχ hr hb _ h0)
      unfold leaveCost at h2
      rw [e0, Finset.sum_empty] at h2
      have h3 := climbs_le (σ := σ) (p := p) h1
      by_cases hu : FiveEndMovesUp σ p t M
      · rw [ite_eq_left ⟨hu, hd⟩, Finset.card_insert_of_notMem (by simp)]
        obtain ⟨r, r1, r2, r3⟩ := hu
        have : 0 < ((Finset.Ico (t M) (t (M + 1))).filter fun r => ClimbRound (σ r) (p r)).card :=
          Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨r1, r2⟩, r3⟩⟩
        omega
      · rw [ite_eq_right (fun h => hu h.1)]; omega

/-- **The epochs in which an end moves**, for every number of robots: only epochs are counted, no rounds and no losses. -/
theorem fiveEndMoves_moving (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (hE : Epochs σ N t fun i => t (i + 1)) (hb : Broad (p (t 0))) :
    ((Finset.range N).filter fun i => Moving p (t i) (t (i + 1))).card ≤
      2 * n + (2 * n + 1) * ((Finset.range N).filter fun i => FiveEndMovesIn p t i).card + ((Finset.range N).filter fun i => FiveEndMovesOut p t i).card := by
  have h1 := fiveEndMoves_climbs hχ hr hE hb N le_rfl
  have h2 := pot_le (p (t N))
  have h3 : ((Finset.range N).filter fun i => Moving p (t i) (t (i + 1))) ⊆
      (((Finset.range N).filter fun i => FiveEndMovesUp σ p t i ∧ ¬ FiveEndMovesIn p t i) ∪ (Finset.range N).filter fun i => FiveEndMovesIn p t i) ∪
        (Finset.range N).filter fun i => FiveEndMovesOut p t i := by
    intro i hi
    obtain ⟨hN, r, r1, r2, e, he, hne⟩ := Finset.mem_filter.1 hi
    have hN' := Finset.mem_range.1 hN
    obtain ⟨o, ho, he⟩ := extreme_outer he
    have hbr := run_broad hχ hr hb r ((hE.mono (Nat.zero_le i) hN'.le).trans r1)
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hd : FiveEndMovesIn p t i
    · exact Or.inl (Or.inr ⟨hN, hd⟩)
    rcases end_moves (run_rounds hχ hr r) hbr ho he hne with h | h | h
    · exact Or.inl (Or.inl ⟨hN, ⟨r, r1, r2, h⟩, hd⟩)
    · exact Or.inr ⟨hN, r, r1, r2, h⟩
    · exact absurd ⟨r, r1, r2, h⟩ hd
  have h4 := (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Nat.add_mul, one_mul]; omega

end Epochs

/-! ## (1) The statements for five robots -/

section Five

variable {χ : Choice} {k w d : ℕ}

/-- **At most `k` epochs of a kind**, for five robots, among consecutive epochs from level ends as long as `Goal3` does not hold. -/
def FiveEndMovesFew (χ : Choice) (k : ℕ) (K : (ℕ → Config 5) → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ∀ (m : ℕ) (col : Fin 5 → Fin m) (σ : RoundSchedule (Fin 5)) (p : ℕ → Config 5), Run (step5 χ) col σ p → ∀ (N : ℕ) (t : ℕ → ℕ),
    Epochs σ N t (fun i => t (i + 1)) → Level (p (t 0)) → (∀ r, t 0 ≤ r → r < t N → ¬ Goal3 5 m col (p r)) →
      ((Finset.range N).filter fun i => K p t i).card ≤ k

/-- **`Leaves5` for five robots, in epochs**: at most `k` epochs have a round in which an end goes inside.  OPEN. -/
def FiveEndMovesLeaves (χ : Choice) (k : ℕ) : Prop := FiveEndMovesFew χ k FiveEndMovesIn

/-- **`Wides5` for five robots**: at most `w` epochs have a round in which an end on the highest level goes further out.  OPEN. -/
def FiveEndMovesWides (χ : Choice) (w : ℕ) : Prop := FiveEndMovesFew χ w FiveEndMovesOut

/-- `Quiet5` for five robots: in at most `d` epochs no end moves.  OPEN (hub task #7372). -/
def FiveEndMovesQuiet (χ : Choice) (d : ℕ) : Prop := FiveEndMovesFew χ d fun p t i => ¬ Moving p (t i) (t (i + 1))

/-- `Leaves5` gives its version for five robots. -/
theorem fiveEndMoves_ofLeaves (hχ : Chooser χ) (h : Leaves5 k) : FiveEndMovesLeaves χ (k * 5) := fun m col σ p hr N t hE hL hG => by
  have h1 := h χ hχ 5 m col σ p hr (t 0) (t N) hL hG
  have h2 := epochs_card hE fun r => Departure (p r) (p (r + 1))
  have h3 : ((Finset.Ico (t 0) (t N)).filter fun r => Departure (p r) (p (r + 1))).card ≤ leaveCost σ p (t 0) (t N) := by
    show (departures p (t 0) (t N)).card ≤ _
    unfold leaveCost
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun r _ => Nat.le_add_left 1 _
  have h4 : ((Finset.range N).filter fun i => FiveEndMovesIn p t i).card ≤ ((Finset.Ico (t 0) (t N)).filter fun r => Departure (p r) (p (r + 1))).card := by
    exact (Finset.card_le_card fun i hi => Finset.mem_filter.2 (Finset.mem_filter.1 hi)).trans h2
  omega

theorem fiveEndMoves_ofWides (hχ : Chooser χ) (h : Wides5 w) : FiveEndMovesWides χ (w * 5) := fun m col σ p hr N t hE hL hG => by
  exact (Finset.card_le_card fun i hi => Finset.mem_filter.2 (Finset.mem_filter.1 hi)).trans (h χ hχ 5 m col σ p hr N t _ hE hL hG)

theorem fiveEndMoves_ofQuiet (hχ : Chooser χ) (h : Quiet5 d) : FiveEndMovesQuiet χ (d * 5) := fun m col σ p hr N t hE hL hG => by
  convert h χ hχ 5 m col σ p hr N t _ hE hL hG

/-- **(1) The three statements for five robots are enough** in the place of `Leaves5`, `Wides5` and `Quiet5` in `fiveGoal_goal`.  All three are hypotheses. -/
theorem fiveEndMoves_goal (hχ : Chooser χ) (h1 : FiveEndMovesLeaves χ k) (h2 : FiveEndMovesWides χ w) (h3 : FiveEndMovesQuiet χ d) :
    FiveCircleFlagGoal χ 5 (21 + (11 * k + w + d + 11)) := by
  intro m col σ p hr s T _ hT
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
  obtain ⟨t', t1, t2, hL⟩ := fiveGoal_level_leads hχ m col σ p hr s v trivial hT1
  obtain ⟨t, t0, hN, hE⟩ := epochs_of_between (epochsBetween_start t2 hT2)
  by_contra hno
  push Not at hno
  have hL : Level (p (t 0)) := by rw [t0]; exact hL
  have hG : ∀ r, t 0 ≤ r → r < t (11 * k + w + d + 11) → ¬ Goal3 5 m col (p r) := fun r h h' => hno r (t1.trans (t0 ▸ h)) (by omega)
  have a1 := h1 m col σ p hr _ t hE hL hG
  have a2 := h2 m col σ p hr _ t hE hL hG
  have a3 := h3 m col σ p hr _ t hE hL hG
  have a4 := fiveEndMoves_moving hχ hr hE (broad_of_level hL)
  have a5 := Finset.card_filter_add_card_filter_not (s := Finset.range (11 * k + w + d + 11)) fun i => Moving p (t i) (t (i + 1))
  rw [Finset.card_range] at a5
  have a6 : ((Finset.range (11 * k + w + d + 11)).filter fun i => ¬ Moving p (t i) (t (i + 1))).card ≤ d := by convert a3
  omega

end Five

/-! ## (3) From a pair, an end goes inside only if a robot is hidden outside the disc -/

section Outside

variable {n m : ℕ} {χ : Choice} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {p : Config n} {o : ℝ} {e f j w z : Fin n} {r : ℕ}

/-- `z` is strictly outside the disc over the level ends `e`, `f`. -/
def FiveEndMovesFar (o : ℝ) (p : Config n) (e f z : Fin n) : Prop := (o * p e 0 - o * p z 0) * (o * p z 0 - o * p f 0) < (p z 1 - p e 1) ^ 2

theorem fiveEndMoves_swap (H : Pair o p e f) : Pair (-o) p f e :=
  ⟨by rcases H.ho with rfl | rfl <;> simp, H.hf, by rw [neg_neg]; exact H.he, by linarith [H.lt], H.lev.symm, fun j a b => by rw [H.lev]; exact H.low j b a⟩

theorem fiveEndMoves_farSwap (H : Pair o p e f) : FiveEndMovesFar (-o) p f e z ↔ FiveEndMovesFar o p e f z := by
  unfold FiveEndMovesFar
  rw [H.lev, show (-o * p f 0 - -o * p z 0) * (-o * p z 0 - -o * p e 0) = (o * p e 0 - o * p z 0) * (o * p z 0 - o * p f 0) by ring]

/-- **An end goes inside before the full semicircle only if somebody is hidden from it outside the disc**, for every number of robots: behind a robot `w` of the circle that it sees. -/
theorem fiveEndMoves_outside (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hC : ¬ Circle (c r)) (h : o * c (r + 1) e 0 < o * c r e 0) :
    ∃ w z, w ≠ e ∧ w ≠ f ∧ z ≠ e ∧ z ≠ f ∧ z ≠ w ∧ SeesOpaque (c r) e w ∧ ¬ SeesOpaque (c r) e z ∧ StageInside.Between (c r) e w z ∧
      (c r w 1 - c r e 1) ^ 2 = (o * c r e 0 - o * c r w 0) * (o * c r w 0 - o * c r f 0) ∧ FiveEndMovesFar o (c r) e f z := by
  have hov : ¬ Over (c r) e := by
    rintro ⟨j, hj⟩
    by_cases je : j = e
    · rw [je] at hj; exact lt_irrefl _ hj
    by_cases jf : j = f
    · rw [jf, H.lev] at hj; exact lt_irrefl _ hj
    · linarith [H.low j je jf]
  have hb : Broad (c r) := by
    have := H.lt
    rcases H.ho with rfl | rfl
    · exact ⟨f, e, by linarith⟩
    · exact ⟨e, f, by linarith⟩
  obtain ⟨-, g, ge, -, gl, hA⟩ : Departs o (c r) e (c (r + 1) e) := by
    rcases (run_rounds hχ hr r).top o e H.ho hb H.he hov with h1 | ⟨h1, -⟩ | h1
    · rw [h1] at h; exact absurd h (lt_irrefl _)
    · linarith
    · exact h1
  have gf : g = f := by by_contra gf; exact (H.low g ge gf).ne gl
  rw [gf] at hA
  have rim : ∀ i, i ≠ e → SeesOpaque (c r) e i → (c r i 1 - c r e 1) ^ 2 = (o * c r e 0 - o * c r i 0) * (o * c r i 0 - o * c r f 0) := fun i ie si => by
    rw [fiveToSemicircle_rim.1 (hA.2 i ie si)]
    rcases H.ho with rfl | rfl <;> ring
  have hz : ∃ z, z ≠ e ∧ z ≠ f ∧ (c r z 1 - c r e 1) ^ 2 ≠ (o * c r e 0 - o * c r z 0) * (o * c r z 0 - o * c r f 0) := by
    by_contra hno
    push Not at hno
    exact hC (fiveFourWhole_circle H fun j a b => hno j a b)
  obtain ⟨z, ze, zf, hz⟩ := hz
  have nz : ¬ SeesOpaque (c r) e z := fun s => hz (rim z ze s)
  obtain ⟨w, we, wz, B, sw⟩ := StageInside.nearest (hr.inj r) nz
  have B' := B
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  have lz := H.low z ze zf
  have lw : c r w 1 < c r e 1 := by
    have := mul_pos t0 (sub_pos.2 lz)
    rw [e1]; linarith
  have wf : w ≠ f := fun h => by rw [h, H.lev] at lw; exact lt_irrefl _ lw
  refine ⟨w, z, we, wf, ze, zf, wz.symm, sw, nz, B', rim w we sw, ?_⟩
  have h1 := rim w we sw
  have x0 := H.he.le z
  have s1 : o * c r e 0 - o * c r w 0 = t * (o * c r e 0 - o * c r z 0) := by rw [e0]; ring
  have s2 : o * c r w 0 - o * c r f 0 = (o * c r e 0 - o * c r f 0) - t * (o * c r e 0 - o * c r z 0) := by rw [← s1]; ring
  have s3 : c r w 1 - c r e 1 = t * (c r z 1 - c r e 1) := by rw [e1]; ring
  rw [s1, s2, s3] at h1
  have h2 := fiveGoal_ray_eq t0 h1
  have h3 : 0 < (t * (c r z 1 - c r e 1)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero t0.ne' (sub_ne_zero.2 lz.ne))
  have h4 : o * c r e 0 - o * c r z 0 ≠ 0 := fun h' => by rw [h1, h', mul_zero, zero_mul] at h3; exact lt_irrefl _ h3
  have h5 := mul_pos (mul_pos (lt_of_le_of_ne (sub_nonneg.2 x0) h4.symm) (sub_pos.2 H.lt)) (sub_pos.2 t1)
  unfold FiveEndMovesFar
  refine lt_of_mul_lt_mul_left ?_ t0.le
  linear_combination h5 - h2

/-- **While all robots are in the closed disc over a pair, no end goes inside before the full semicircle**, for every number of robots. -/
theorem fiveEndMoves_inDisc (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hC : ¬ Circle (c r))
    (hD : ∀ z, z ≠ e → z ≠ f → ¬ FiveEndMovesFar o (c r) e f z) : ¬ Departure (c r) (c (r + 1)) := fun h => by
  rcases fiveFourWhole_who H h with h | h
  · obtain ⟨-, z, -, -, ze, zf, -, -, -, -, -, hz⟩ := fiveEndMoves_outside hχ hr H hC h
    exact hD z ze zf hz
  · obtain ⟨-, z, -, -, zf, ze, -, -, -, -, -, hz⟩ := fiveEndMoves_outside hχ hr (fiveEndMoves_swap H) hC h
    exact hD z ze zf ((fiveEndMoves_farSwap H).1 hz)

/-- **What a widening settles**: the end `e` goes out and saw `z`; `z` and `f` stay.  If `z` is still outside the disc, then it is steep below `f`: more than three times as deep as
its distance to the column of `f`. -/
theorem fiveEndMoves_steep (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (h : o * c r e 0 < o * c (r + 1) e 0) (ze : z ≠ e) (zf : z ≠ f)
    (sz : SeesOpaque (c r) e z) (hz : c (r + 1) z = c r z) (hf : c (r + 1) f = c r f) (he : c (r + 1) e 1 = c r e 1)
    (hF : FiveEndMovesFar o (c (r + 1)) e f z) : 3 * (o * c r z 0 - o * c r f 0) < c r e 1 - c r z 1 := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have hb : Broad (c r) := by
    have := H.lt
    rcases H.ho with rfl | rfl
    · exact ⟨f, e, by linarith⟩
    · exact ⟨e, f, by linarith⟩
  have h3 : 3 * (|c r e 0 - c r z 0| + |c r e 1 - c r z 1|) ≤ o * c (r + 1) e 0 - o * c r e 0 := by
    rcases fiveFourWhole_turn (m := m) (col := col) (χ := χ) (τ := σ r) (hr.inj r) hb H.ho H.he H.ne hs with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [es, h1] at h; exact absurd h (lt_irrefl _)
    · rw [es] at h; linarith
    · rw [es]; exact h1 z f ze H.ne zf sz H.sees
  have lz := H.low z ze zf
  have x0 := H.he.le z
  have a1 := abs_nonneg (c r e 0 - c r z 0)
  rw [abs_of_pos (sub_pos.2 lz)] at h3
  by_contra hno
  unfold FiveEndMovesFar at hF
  rw [hz, hf, he] at hF
  have b1 : 3 * (c r e 1 - c r z 1) ≤ o * c (r + 1) e 0 - o * c r z 0 := by linarith
  have b2 : (c r e 1 - c r z 1) / 3 ≤ o * c r z 0 - o * c r f 0 := by linarith
  have b3 := mul_le_mul b1 b2 (by linarith) (by linarith)
  linarith [sq (c r z 1 - c r e 1), show 3 * (c r e 1 - c r z 1) * ((c r e 1 - c r z 1) / 3) = (c r z 1 - c r e 1) ^ 2 by ring]

/-- **Who hides a steep robot from `f` on the circle is close to `f`**: within a tenth of the distance of the ends.  So it is on no heir place (`fiveFourWhole_far`). -/
theorem fiveEndMoves_close (H : Pair o p e f) (zf : z ≠ f) (ze : z ≠ e) (hS : 3 * (o * p z 0 - o * p f 0) < p e 1 - p z 1) (B : StageInside.Between p f w z)
    (hw : (p w 1 - p e 1) ^ 2 = (o * p e 0 - o * p w 0) * (o * p w 0 - o * p f 0)) : 10 * (o * p w 0 - o * p f 0) < o * p e 0 - o * p f 0 := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  have lz := H.low z ze zf
  have x0 := H.hf.le z
  have s1 : o * p w 0 - o * p f 0 = t * (o * p z 0 - o * p f 0) := by rw [e0]; ring
  have s2 : p e 1 - p w 1 = t * (p e 1 - p z 1) := by rw [e1, H.lev]; ring
  have h1 : 3 * (o * p w 0 - o * p f 0) < p e 1 - p w 1 := by rw [s1, s2]; nlinarith
  have h2 : 0 ≤ o * p w 0 - o * p f 0 := by rw [s1]; exact mul_nonneg t0.le (by linarith)
  have h3 : 0 < p e 1 - p w 1 := by linarith
  have h4 : (3 * (o * p w 0 - o * p f 0)) ^ 2 < (p e 1 - p w 1) ^ 2 := pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
  have h5 : 0 < o * p w 0 - o * p f 0 := lt_of_le_of_ne h2 fun h => by
    rw [← h, mul_zero] at hw
    nlinarith
  by_contra hno
  have h6 := mul_le_mul_of_nonneg_right (not_lt.1 hno) h2
  nlinarith

/-- **A robot on an heir place does not hide a steep robot from `f`.** -/
theorem fiveEndMoves_noHeir (hm : 1 < m) (H : Pair o p e f) (zf : z ≠ f) (ze : z ≠ e) (hS : 3 * (o * p z 0 - o * p f 0) < p e 1 - p z 1)
    (hw : FivePairRounds.FivePairRoundsHeir m o p e f w ∨ FivePairRounds.FivePairRoundsHeir m (-o) p f e w) :
    ¬ StageInside.Between p f w z := fun B => by
  have h1 := (fiveFourWhole_far hm H hw).1
  have h2 := H.lt
  have on : (p w 1 - p e 1) ^ 2 = (o * p e 0 - o * p w 0) * (o * p w 0 - o * p f 0) := by
    rcases hw with hw | hw
    · exact fiveFourWhole_on hw
    · have := fiveFourWhole_on hw
      rw [H.lev] at this; linear_combination this
  have h3 := fiveEndMoves_close H zf ze hS B on
  have e : FiveFar.fiveFarWidth o p e f = o * p e 0 - o * p f 0 := rfl
  linarith

end Outside

/-! ## (3) Five robots below a pair: who is hidden from both ends, and how often such a robot moves -/

section Hidden

/-- `L` is strictly between the places `A` and `B`. -/
def FiveEndMovesBtw (A L B : P) : Prop := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ L 0 = A 0 + t * (B 0 - A 0) ∧ L 1 = A 1 + t * (B 1 - A 1)

section Places

variable {A B C E F J K V W X Y Z : P}

/-- Three places on the line through `A` and `B` are on one line. -/
theorem fiveEndMoves_line (hAB : A ≠ B) (hX : Revised.turn A B X = 0) (hY : Revised.turn A B Y = 0) (hZ : Revised.turn A B Z = 0) :
    Revised.turn X Y Z = 0 := by
  unfold Revised.turn at *
  by_cases h0 : B 0 - A 0 = 0
  · have h1 : B 1 - A 1 ≠ 0 := fun h1 => hAB (P_ext (by linarith) (by linarith))
    apply mul_left_cancel₀ h1
    rw [mul_zero]
    linear_combination (Y 1 - X 1) * (hZ - hX) - (Z 1 - X 1) * (hY - hX)
  · apply mul_left_cancel₀ h0
    rw [mul_zero]
    linear_combination (Y 0 - X 0) * (hZ - hX) - (Z 0 - X 0) * (hY - hX)

theorem fiveEndMoves_fst (A B : P) : Revised.turn A B A = 0 := by unfold Revised.turn; ring

theorem fiveEndMoves_snd (A B : P) : Revised.turn A B B = 0 := by unfold Revised.turn; ring

theorem fiveEndMoves_cyc (h : Revised.turn A B C = 0) : Revised.turn B C A = 0 := by
  unfold Revised.turn at *; linear_combination h

theorem fiveEndMoves_perm (h : Revised.turn A B C = 0) : Revised.turn B A C = 0 := by
  unfold Revised.turn at *; linear_combination -h

/-- A place between two others is on their line. -/
theorem fiveEndMoves_on (h : FiveEndMovesBtw A X B) : Revised.turn A B X = 0 ∧ Revised.turn A X B = 0 ∧ Revised.turn X B A = 0 := by
  obtain ⟨t, -, -, e0, e1⟩ := h
  unfold Revised.turn
  rw [e0, e1]
  exact ⟨by ring, by ring, by ring⟩

/-- Two places are not each between `A` and the other one. -/
theorem fiveEndMoves_anti (hAC : A ≠ C) (h : FiveEndMovesBtw A B C) (h' : FiveEndMovesBtw A C B) : False := by
  obtain ⟨t, t0, t1, e0, e1⟩ := h
  obtain ⟨s, s0, s1, g0, g1⟩ := h'
  have k : 1 - s * t ≠ 0 := by
    have := mul_pos t0 (sub_pos.2 s1)
    linarith
  have z0 := (mul_eq_zero.1 (show (1 - s * t) * (C 0 - A 0) = 0 by linear_combination g0 + s * e0)).resolve_left k
  have z1 := (mul_eq_zero.1 (show (1 - s * t) * (C 1 - A 1) = 0 by linear_combination g1 + s * e1)).resolve_left k
  exact hAC (P_ext (by linarith) (by linarith))

/-- **Two robots cannot change their sides**: if `W` hides `E` and `V` hides `F` from `J`, which is below the level ends, then there is no place from which `V` hides `E` and `W` hides `F`. -/
theorem fiveEndMoves_cross (hl : F 1 = E 1) (hne : E 0 ≠ F 0) (hJ : J 1 < E 1) (w : FiveEndMovesBtw J W E) (v : FiveEndMovesBtw J V F)
    (v' : FiveEndMovesBtw X V E) (w' : FiveEndMovesBtw X W F) : False := by
  obtain ⟨t, t0, t1, w0a, w1a⟩ := w
  obtain ⟨s, s0, s1, v0a, v1a⟩ := v
  obtain ⟨a, a0, a1, v0b, v1b⟩ := v'
  obtain ⟨b, b0, b1, w0b, w1b⟩ := w'
  rw [hl] at v1a w1b
  have h1 : (1 - t) * (E 1 - J 1) = (1 - b) * (E 1 - X 1) := by linear_combination w1a - w1b
  have h2 : (1 - s) * (E 1 - J 1) = (1 - a) * (E 1 - X 1) := by linear_combination v1a - v1b
  have h3 := w0a.symm.trans w0b
  have h4 := v0a.symm.trans v0b
  have k1 : (1 - b) * ((E 1 - J 1) * (X 0 - F 0) - (E 1 - X 1) * (J 0 - F 0)) = (E 1 - J 1) * t * (E 0 - F 0) := by
    linear_combination -(E 1 - J 1) * h3 + (J 0 - F 0) * h1
  have k2 : (1 - a) * ((E 1 - J 1) * (X 0 - F 0) - (E 1 - X 1) * (J 0 - F 0)) = -((E 1 - J 1) * a * (E 0 - F 0)) := by
    linear_combination -(E 1 - J 1) * h4 + (J 0 - F 0) * h2
  have k3 : ((E 1 - J 1) * ((1 - b) * a + (1 - a) * t)) * (E 0 - F 0) = 0 := by linear_combination (1 - b) * k2 - (1 - a) * k1
  have k4 : 0 < (E 1 - J 1) * ((1 - b) * a + (1 - a) * t) :=
    mul_pos (sub_pos.2 hJ) (add_pos (mul_pos (sub_pos.2 b1) a0) (mul_pos (sub_pos.2 a1) t0))
  exact hne (sub_eq_zero.1 ((mul_eq_zero.1 k3).resolve_left k4.ne'))

/-- If `W` hides `E` and `V` hides `F` from `J`, and `V` also hides `F` from `W`, then `E`, `F`, `J` are on one line. -/
theorem fiveEndMoves_same (hJW : J ≠ W) (hVF : V ≠ F) (w : FiveEndMovesBtw J W E) (v : FiveEndMovesBtw J V F) (h : FiveEndMovesBtw W V F) :
    Revised.turn E F J = 0 :=
  fiveEndMoves_line hJW (fiveEndMoves_on w).2.1 (fiveEndMoves_line hVF (fiveEndMoves_on v).2.2 (fiveEndMoves_on h).2.2 (fiveEndMoves_snd V F))
    (fiveEndMoves_fst J W)

/-- The same if `V` hides `E` from `W`. -/
theorem fiveEndMoves_past (hJV : J ≠ V) (hWE : W ≠ E) (w : FiveEndMovesBtw J W E) (v : FiveEndMovesBtw J V F) (h : FiveEndMovesBtw W V E) :
    Revised.turn E F J = 0 :=
  fiveEndMoves_line hJV (fiveEndMoves_line hWE (fiveEndMoves_on w).2.2 (fiveEndMoves_on h).1 (fiveEndMoves_snd W E)) (fiveEndMoves_on v).2.1
    (fiveEndMoves_fst J V)

end Places

variable {n m : ℕ} {χ : Choice} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {p q : Config n} {o : ℝ} {e f j k w v x : Fin n} {r t T : ℕ}

/-- Robot `j` below the ends sees neither of them. -/
def FiveEndMovesHidden (p : Config n) (e f j : Fin n) : Prop := j ≠ e ∧ j ≠ f ∧ ¬ SeesOpaque p j e ∧ ¬ SeesOpaque p j f

/-- All robots below the ends are on one line with one of the ends. -/
def FiveEndMovesRow (p : Config n) (e f : Fin n) : Prop :=
  ∃ g, (g = e ∨ g = f) ∧ ∀ a b, a ≠ e → a ≠ f → b ≠ e → b ≠ f → Revised.turn (p g) (p a) (p b) = 0

theorem fiveEndMoves_top (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) : Revised.turn (p e) (p f) (p j) ≠ 0 := by
  unfold Revised.turn
  rw [H.lev]
  intro h
  have h1 : (p f 0 - p e 0) * (p j 1 - p e 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have := H.lt
    rw [sub_eq_zero.1 h2] at this
    exact lt_irrefl _ this
  · linarith [H.low j je jf]

theorem fiveEndMoves_low (H : Pair o p e f) {l : Fin n} (h : p l 1 < p e 1) : l ≠ e ∧ l ≠ f :=
  ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h, fun h' => by rw [h', H.lev] at h; exact lt_irrefl _ h⟩

/-- Who hides a robot below the ends from another one is below the ends. -/
theorem fiveEndMoves_byLow (hp : Function.Injective p) (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e) (kf : k ≠ f) (h : ¬ SeesOpaque p j k) :
    ∃ l, l ≠ e ∧ l ≠ f ∧ l ≠ j ∧ l ≠ k ∧ FiveEndMovesBtw (p j) (p l) (p k) := by
  obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest hp h
  have hl : p l 1 < p e 1 := by
    obtain ⟨t, t0, t1, -, e1⟩ := B
    rw [e1]
    nlinarith [mul_pos t0 (sub_pos.2 (H.low k ke kf)), mul_pos (sub_pos.2 t1) (sub_pos.2 (H.low j je jf))]
  obtain ⟨le, lf⟩ := fiveEndMoves_low H hl
  exact ⟨l, le, lf, l1, l2, B⟩

/-- Who hides an end from a robot below the ends is below the ends. -/
theorem fiveEndMoves_byEnd (hp : Function.Injective p) (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) (h : ¬ SeesOpaque p j e) :
    ∃ l, l ≠ e ∧ l ≠ f ∧ l ≠ j ∧ FiveEndMovesBtw (p j) (p l) (p e) := by
  obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest hp h
  have hl : p l 1 < p e 1 := by
    obtain ⟨t, t0, t1, -, e1⟩ := B
    rw [e1]
    nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 (H.low j je jf))]
  obtain ⟨le, lf⟩ := fiveEndMoves_low H hl
  exact ⟨l, le, lf, l1, B⟩

/-- **What hides a robot from both ends**, for every number of robots: two different robots below the ends. -/
theorem fiveEndMoves_shape (hp : Function.Injective p) (H : Pair o p e f) (h : FiveEndMovesHidden p e f j) :
    ∃ w v, w ≠ e ∧ w ≠ f ∧ w ≠ j ∧ v ≠ e ∧ v ≠ f ∧ v ≠ j ∧ w ≠ v ∧ FiveEndMovesBtw (p j) (p w) (p e) ∧ FiveEndMovesBtw (p j) (p v) (p f) := by
  obtain ⟨je, jf, h1, h2⟩ := h
  obtain ⟨w, we, wf, wj, W⟩ := fiveEndMoves_byEnd hp H je jf h1
  obtain ⟨v, vf, ve, vj, V⟩ := fiveEndMoves_byEnd hp (fiveEndMoves_swap H) jf je h2
  refine ⟨w, v, we, wf, wj, ve, vf, vj, fun h => ?_, W, V⟩
  rw [← h] at V
  exact fiveEndMoves_top H je jf (fiveEndMoves_line (hp.ne wj.symm) (fiveEndMoves_on W).2.1 (fiveEndMoves_on V).2.1 (fiveEndMoves_fst _ _))

/-- With five robots there are exactly two more besides three different ones. -/
theorem fiveEndMoves_three (hn : n = 5) (fe : f ≠ e) (xe : x ≠ e) (xf : x ≠ f) :
    ∃ a b, a ≠ e ∧ a ≠ f ∧ a ≠ x ∧ b ≠ e ∧ b ≠ f ∧ b ≠ x ∧ a ≠ b ∧ ∀ i, i ≠ e → i ≠ f → i ≠ x → i = a ∨ i = b := by
  have h3 : ({e, f, x} : Finset (Fin n)).card = 3 := Finset.card_eq_three.2 ⟨e, f, x, fe.symm, xe.symm, xf.symm, rfl⟩
  have h2 : (({e, f, x} : Finset (Fin n))ᶜ).card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, h3]; omega
  obtain ⟨a, b, ab, h⟩ := Finset.card_eq_two.1 h2
  have mem : ∀ i, (i ≠ e ∧ i ≠ f ∧ i ≠ x) ↔ (i = a ∨ i = b) := fun i => by
    have := Finset.ext_iff.1 h i
    simpa only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using this
  obtain ⟨a1, a2, a3⟩ := (mem a).2 (Or.inl rfl)
  obtain ⟨b1, b2, b3⟩ := (mem b).2 (Or.inr rfl)
  exact ⟨a, b, a1, a2, a3, b1, b2, b3, ab, fun i i1 i2 i3 => (mem i).1 ⟨i1, i2, i3⟩⟩

/-- Three different robots below the ends are all, if there are five robots. -/
theorem fiveEndMoves_all (hn : n = 5) (fe : f ≠ e) (je : j ≠ e) (jf : j ≠ f) (we : w ≠ e) (wf : w ≠ f) (wj : w ≠ j) (ve : v ≠ e) (vf : v ≠ f) (vj : v ≠ j)
    (wv : w ≠ v) {i : Fin n} (ie : i ≠ e) (jf' : i ≠ f) : i = j ∨ i = w ∨ i = v := by
  obtain ⟨a, b, -, -, -, -, -, -, -, all⟩ := fiveEndMoves_three hn fe je jf
  by_cases ij : i = j
  · exact Or.inl ij
  rcases all w we wf wj with h1 | h1 <;> rcases all v ve vf vj with h2 | h2 <;> rcases all i ie jf' ij with h3 | h3 <;>
    first
    | exact absurd (h1.trans h2.symm) wv
    | exact Or.inr (Or.inl (h3.trans h1.symm))
    | exact Or.inr (Or.inr (h3.trans h2.symm))

/-- A robot hidden from both ends, and a row: not both. -/
theorem fiveEndMoves_notRow (hp : Function.Injective p) (H : Pair o p e f) (h : FiveEndMovesHidden p e f j) : ¬ FiveEndMovesRow p e f := by
  obtain ⟨w, v, we, wf, wj, ve, vf, vj, -, W, V⟩ := fiveEndMoves_shape hp H h
  rintro ⟨g, hg, R⟩
  rcases hg with rfl | rfl
  · exact fiveEndMoves_top H h.1 h.2.1 (fiveEndMoves_line (hp.ne vj.symm) (fiveEndMoves_cyc (R j v h.1 h.2.1 ve vf)) (fiveEndMoves_on V).2.1 (fiveEndMoves_fst _ _))
  · exact fiveEndMoves_top H h.1 h.2.1 (fiveEndMoves_line (hp.ne wj.symm) (fiveEndMoves_on W).2.1 (fiveEndMoves_cyc (R j w h.1 h.2.1 we wf)) (fiveEndMoves_fst _ _))

/-- **No single good move makes a row**, for five robots. -/
theorem fiveEndMoves_rowKeep (hn : n = 5) (hp : Function.Injective p) (H : Pair o p e f) (xe : x ≠ e) (xf : x ≠ f) (hq : ∀ i, i ≠ x → q i = p i)
    (hc : FiveLonely.FiveLonelyClear p x (q x)) (h : FiveEndMovesRow q e f) : FiveEndMovesRow p e f := by
  obtain ⟨a, b, ae, af, ax, be, bf, bx, ab, all⟩ := fiveEndMoves_three hn H.ne xe xf
  obtain ⟨g, hg, R⟩ := h
  have gx : g ≠ x := by rcases hg with rfl | rfl; exacts [xe.symm, xf.symm]
  have ga : g ≠ a := by rcases hg with rfl | rfl; exacts [ae.symm, af.symm]
  have hab := R a b ae af be bf
  have hax := R a x ae af xe xf
  rw [hq g gx, hq a ax] at hax
  rw [hq g gx, hq a ax, hq b bx] at hab
  have key : Revised.turn (p a) (p b) (p x) = 0 := by
    by_cases sa : SeesOpaque p x a
    swap
    · obtain ⟨l, le, lf, lx, la, B⟩ := fiveEndMoves_byLow hp H xe xf ae af sa
      rw [(all l le lf lx).resolve_left la] at B
      exact fiveEndMoves_perm (fiveEndMoves_on B).2.2
    by_cases sb : SeesOpaque p x b
    swap
    · obtain ⟨l, le, lf, lx, lb, B⟩ := fiveEndMoves_byLow hp H xe xf be bf sb
      rw [(all l le lf lx).resolve_right lb] at B
      exact (fiveEndMoves_on B).2.2
    exact absurd (fiveEndMoves_line (hp.ne ga) (fiveEndMoves_snd _ _) hab hax)
      (hc a (FiveLonely.fiveLonely_mem_view.2 ⟨ax, sa⟩) b (FiveLonely.fiveLonely_mem_view.2 ⟨bx, sb⟩) ab)
  have on : ∀ i, i ≠ e → i ≠ f → Revised.turn (p a) (p b) (p i) = 0 := fun i ie jf => by
    by_cases ix : i = x
    · rw [ix]; exact key
    · rcases all i ie jf ix with h | h <;> rw [h]
      exacts [fiveEndMoves_fst _ _, fiveEndMoves_snd _ _]
  exact ⟨g, hg, fun i l ie jf le lf => fiveEndMoves_line (hp.ne ab) (fiveEndMoves_cyc hab) (on i ie jf) (on l le lf)⟩

/-- **After a move of the robot that is hidden from both ends, nobody is hidden from both ends**, if all others rest, for five robots and wherever it goes. -/
theorem fiveEndMoves_after (hn : n = 5) (hp : Function.Injective p) (hqi : Function.Injective q) (H : Pair o p e f) (H' : Pair o q e f)
    (hj : FiveEndMovesHidden p e f j) (hq : ∀ i, i ≠ j → q i = p i) (hm : q j ≠ p j) : ¬ FiveEndMovesHidden q e f k := fun hk => by
  obtain ⟨je, jf, -, -⟩ := id hj
  obtain ⟨ke, kf, -, -⟩ := id hk
  obtain ⟨w, v, we, wf, wj, ve, vf, vj, wv, W, V⟩ := fiveEndMoves_shape hp H hj
  obtain ⟨w', v', we', wf', wk', ve', vf', vk', wv', W', V'⟩ := fiveEndMoves_shape hqi H' hk
  have all : ∀ i, i ≠ e → i ≠ f → i = j ∨ i = w ∨ i = v := fun i => fiveEndMoves_all hn H.ne je jf we wf wj ve vf vj wv
  have top := fiveEndMoves_top H je jf
  rw [hq e je.symm] at W'
  rw [hq f jf.symm] at V'
  rcases all k ke kf with rfl | rfl | rfl
  · rw [hq w' wk'] at W'
    rw [hq v' vk'] at V'
    rcases (all w' we' wf').resolve_left wk' with rfl | rfl
    · rw [((all v' ve' vf').resolve_left vk').resolve_left wv'.symm] at V'
      have h1 := fiveEndMoves_line (hp.ne we) (fiveEndMoves_on W).2.2 (fiveEndMoves_on W').2.2 (fiveEndMoves_snd _ _)
      have h2 := fiveEndMoves_line (hp.ne vf) (fiveEndMoves_on V).2.2 (fiveEndMoves_on V').2.2 (fiveEndMoves_snd _ _)
      exact top (fiveEndMoves_line hm.symm h1 h2 (fiveEndMoves_fst _ _))
    · rw [((all v' ve' vf').resolve_left vk').resolve_right wv'.symm] at V'
      refine fiveEndMoves_cross H.lev (fun h => ?_) (H.low k je jf) W V W' V'
      have := H.lt
      rw [h] at this
      exact lt_irrefl _ this
  · rw [hq k wj] at W' V'
    rcases all w' we' wf' with rfl | h | rfl
    · rw [((all v' ve' vf').resolve_left wv'.symm).resolve_left vk', hq v vj] at V'
      exact top (fiveEndMoves_same (hp.ne wj.symm) (hp.ne vf) W V V')
    · exact wk' h
    · rw [hq w' vj] at W'
      exact top (fiveEndMoves_past (hp.ne vj.symm) (hp.ne we) W V W')
  · rw [hq k vj] at W' V'
    rcases all w' we' wf' with rfl | rfl | h
    · rw [((all v' ve' vf').resolve_left wv'.symm).resolve_right vk', hq w wj] at V'
      exact top (fiveEndMoves_perm (fiveEndMoves_past (hp.ne wj.symm) (hp.ne vf) V W V'))
    · rw [hq w' wj] at W'
      exact top (fiveEndMoves_perm (fiveEndMoves_same (hp.ne vj.symm) (hp.ne we) V W W'))
    · exact wk' h

/-- **How a robot gets hidden from both ends by a single good move**, for five robots: only from a row, if the mover saw both ends and nobody was hidden from both before. -/
theorem fiveEndMoves_fresh (hn : n = 5) (hp : Function.Injective p) (hqi : Function.Injective q) (H : Pair o p e f) (H' : Pair o q e f) (xe : x ≠ e) (xf : x ≠ f)
    (se : SeesOpaque p x e) (sf : SeesOpaque p x f) (hq : ∀ i, i ≠ x → q i = p i) (hc : FiveLonely.FiveLonelyClear p x (q x))
    (hR : ¬ FiveEndMovesRow p e f) : ¬ FiveEndMovesHidden q e f k := fun hk => by
  obtain ⟨ke, kf, -, -⟩ := id hk
  obtain ⟨w, v, we, wf, wk, ve, vf, vk, wv, W, V⟩ := fiveEndMoves_shape hqi H' hk
  have all : ∀ i, i ≠ e → i ≠ f → i = k ∨ i = w ∨ i = v := fun i => fiveEndMoves_all hn H.ne ke kf we wf wk ve vf vk wv
  have clear : ∀ a b, a ≠ x → b ≠ x → a ≠ b → SeesOpaque p x a → SeesOpaque p x b → Revised.turn (p a) (p b) (q x) ≠ 0 := fun a b ax bx ab sa sb =>
    hc a (FiveLonely.fiveLonely_mem_view.2 ⟨ax, sa⟩) b (FiveLonely.fiveLonely_mem_view.2 ⟨bx, sb⟩) ab
  rw [hq e xe.symm] at W
  rw [hq f xf.symm] at V
  rcases all x xe xf with rfl | rfl | rfl
  · rw [hq w wk] at W
    rw [hq v vk] at V
    have nw : ¬ SeesOpaque p x w := fun s => clear w e wk xe.symm we s se (fiveEndMoves_on W).2.2
    have nv : ¬ SeesOpaque p x v := fun s => clear v f vk xf.symm vf s sf (fiveEndMoves_on V).2.2
    obtain ⟨l, le, lf, lx, lw, B⟩ := fiveEndMoves_byLow hp H xe xf we wf nw
    rw [((all l le lf).resolve_left lx).resolve_left lw] at B
    obtain ⟨l', le', lf', lx', lv', B'⟩ := fiveEndMoves_byLow hp H xe xf ve vf nv
    rw [((all l' le' lf').resolve_left lx').resolve_right lv'] at B'
    exact fiveEndMoves_anti (hp.ne wk.symm) B B'
  · rw [hq k wk.symm] at W V
    rw [hq v wv.symm] at V
    have nk : ¬ SeesOpaque p x k := fun s => clear k e wk.symm xe.symm ke s se (fiveEndMoves_on W).1
    obtain ⟨l, le, lf, lx, lk, B⟩ := fiveEndMoves_byLow hp H xe xf ke kf nk
    rw [((all l le lf).resolve_left lk).resolve_left lx] at B
    have on : ∀ i, i ≠ e → i ≠ f → Revised.turn (p k) (p v) (p i) = 0 := fun i ie jf => by
      rcases all i ie jf with h | h | h <;> rw [h]
      exacts [fiveEndMoves_fst _ _, fiveEndMoves_perm (fiveEndMoves_on B).2.2, fiveEndMoves_snd _ _]
    exact hR ⟨f, Or.inr rfl, fun a b ae af be bf => fiveEndMoves_line (hp.ne vk.symm) (fiveEndMoves_on V).2.1 (on a ae af) (on b be bf)⟩
  · rw [hq k vk.symm] at W V
    rw [hq w wv] at W
    have nk : ¬ SeesOpaque p x k := fun s => clear k f vk.symm xf.symm kf s sf (fiveEndMoves_on V).1
    obtain ⟨l, le, lf, lx, lk, B⟩ := fiveEndMoves_byLow hp H xe xf ke kf nk
    rw [((all l le lf).resolve_left lk).resolve_right lx] at B
    have on : ∀ i, i ≠ e → i ≠ f → Revised.turn (p k) (p w) (p i) = 0 := fun i ie jf => by
      rcases all i ie jf with h | h | h <;> rw [h]
      exacts [fiveEndMoves_fst _ _, fiveEndMoves_snd _ _, fiveEndMoves_perm (fiveEndMoves_on B).2.2]
    exact hR ⟨e, Or.inl rfl, fun a b ae af be bf => fiveEndMoves_line (hp.ne wk.symm) (fiveEndMoves_on W).2.1 (on a ae af) (on b be bf)⟩

/-- In round `r` both ends rest, and at most one robot moves, to a place on no line through two robots that it saw. -/
def FiveEndMovesCalm (c : ℕ → Config n) (e f : Fin n) (r : ℕ) : Prop := FiveLonely.FiveLonelySolo c r ∧ c (r + 1) e = c r e ∧ c (r + 1) f = c r f

/-- In round `r` a robot moves that sees neither end. -/
def FiveEndMovesStir (c : ℕ → Config n) (e f : Fin n) (r : ℕ) : Prop := ∃ j, FiveEndMovesHidden (c r) e f j ∧ c (r + 1) j ≠ c r j

/-- There is a row, or somebody is hidden from both ends. -/
def FiveEndMovesShut (p : Config n) (e f : Fin n) : Prop := FiveEndMovesRow p e f ∨ ∃ j, FiveEndMovesHidden p e f j

/-- **One calm round**, for five robots and every choice: it never makes the state `FiveEndMovesShut`, and a move of a robot that sees neither end leaves it. -/
theorem fiveEndMoves_calm (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (H : Pair o (c r) e f) (H' : Pair o (c (r + 1)) e f)
    (h : FiveEndMovesCalm c e f r) : (FiveEndMovesShut (c (r + 1)) e f → FiveEndMovesShut (c r) e f) ∧
      (FiveEndMovesStir c e f r → FiveEndMovesShut (c r) e f ∧ ¬ FiveEndMovesShut (c (r + 1)) e f) := by
  obtain ⟨⟨x, hx, hm⟩, he, hf⟩ := h
  by_cases hmv : c (r + 1) x = c r x
  · have same : c (r + 1) = c r := funext fun i => by
      by_cases hi : i = x
      · rw [hi, hmv]
      · exact hx i hi
    refine ⟨fun h => by rwa [same] at h, ?_⟩
    rintro ⟨j, -, hj⟩
    exact absurd (by rw [same]) hj
  have hc := hm.resolve_left hmv
  have xe : x ≠ e := fun h => hmv (by rw [h]; exact he)
  have xf : x ≠ f := fun h => hmv (by rw [h]; exact hf)
  by_cases hid : FiveEndMovesHidden (c r) e f x
  · have nS : ¬ FiveEndMovesShut (c (r + 1)) e f := by
      rintro (h | ⟨k, hk⟩)
      · exact fiveEndMoves_notRow (hr.inj r) H hid (fiveEndMoves_rowKeep hn (hr.inj r) H xe xf hx hc h)
      · exact fiveEndMoves_after hn (hr.inj r) (hr.inj (r + 1)) H H' hid hx hmv hk
    exact ⟨fun h => absurd h nS, fun _ => ⟨Or.inr ⟨x, hid⟩, nS⟩⟩
  · have so : SeesOpaque (c r) x e ∨ SeesOpaque (c r) x f := by
      by_contra hno
      exact hid ⟨xe, xf, fun h => hno (Or.inl h), fun h => hno (Or.inr h)⟩
    obtain ⟨s, hs, es⟩ := hr.step r
    have M := pair_mid (χ := χ) (col := col) hχ (hr.inj r) H (τ := σ r) hs xe xf so
    rw [← es] at M
    obtain ⟨se, sf, -⟩ := M.resolve_left hmv
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨k, hk⟩)
      · exact Or.inl (fiveEndMoves_rowKeep hn (hr.inj r) H xe xf hx hc h)
      · by_contra hno
        exact fiveEndMoves_fresh hn (hr.inj r) (hr.inj (r + 1)) H H' xe xf se sf hx hc (fun h => hno (Or.inl h)) hk
    · rintro ⟨j, hj, hjm⟩
      have : j = x := by by_contra hne; exact hjm (hx j hne)
      rw [this] at hj
      exact absurd hj hid

/-- **The moves of robots that see neither end, over all series**, for five robots and every choice: from `t` to `T` the ends stay level and above all others.  The rounds with such a
move are at most `1` and twice the rounds that are not calm.  How many rounds are not calm is not bounded here. -/
theorem fiveEndMoves_stirs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f) :
    ((Finset.Ico t T).filter fun r => FiveEndMovesStir c e f r).card ≤ 1 + 2 * ((Finset.Ico t T).filter fun r => ¬ FiveEndMovesCalm c e f r).card := by
  have key : ((Finset.Ico t T).filter fun r => FiveEndMovesStir c e f r).card + (if FiveEndMovesShut (c T) e f then 1 else 0) ≤
      1 + 2 * ((Finset.Ico t T).filter fun r => ¬ FiveEndMovesCalm c e f r).card := by
    induction T, htT using Nat.le_induction with
    | base => simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty]; split_ifs <;> omega
    | succ T htT ih =>
      have ih := ih fun r a b => H r a (by omega)
      simp only [Finset.card_filter, Finset.sum_Ico_succ_top htT] at ih ⊢
      by_cases hK : FiveEndMovesCalm c e f T
      · obtain ⟨h1, h2⟩ := fiveEndMoves_calm hχ hr hn (H T htT (by omega)) (H (T + 1) (by omega) le_rfl) hK
        split_ifs at ih ⊢ <;> first | omega | (exfalso; tauto)
      · split_ifs at ih ⊢ <;> omega
  omega

end Hidden

end

end MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
