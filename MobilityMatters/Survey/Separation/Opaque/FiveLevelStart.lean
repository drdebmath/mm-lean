module

public import MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): five robots, from every start

Hub task #7420 (continues #7408, `Opaque/FiveDepartureBound.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**Five robots reach a `Pair` within 23 epochs from every start that is not one column, `Goal3` within 23676 epochs from every start, and the separated state within 95198 epochs from every admitted
world.**  This is not Theorem 1: it is about our program and exactly five robots.  No survey row is booked.  **The number of rounds with a `Departure` before the first `Pair` is NOT bounded here.**

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of
the side `o` (`1` or `-1`).  `Pair o p e f`: `e` (side `o`) and `f` are the two ends, level, all others strictly lower.  `Broad p`: not all robots are in one column.  `Level p`: the ends are level.
`Departure p q`: an end goes inwards in this round.  `Circle p`: the full semicircle; `Goal3` is `Circle` or the last state of Lemma 3.

| source | Lean name | status |
|---|---|---|
| **(1) from `Level` ends a `Pair` within 23 epochs** | `fiveLevelStart_leads` | PROVED, five robots, hypotheses: `Chooser χ`, `Run`, `Level` at the start |
| (1) the same from every start that is not one column | `fiveLevelStart_pair` | PROVED, five robots, hypotheses: `Chooser χ`, `Run`, `Broad` at the start |
| (1) a bound on the rounds with a `Departure` before the first `Pair` | `FiveLevelStartFew` | OPEN (a definition), not proved for any number |
| **(2) from `Level` ends `Goal3` within 23655 epochs** | `fiveLevelStart_goal`; from `Broad`: `fiveLevelStart_broadGoal` | PROVED, five robots, hypotheses: `Chooser χ`, `Run`, `Level` or `Broad` at the start |
| (2) from every start `Goal3` within 23676 epochs | `fiveLevelStart_all` | PROVED: `FiveCircleFlagGoal χ 5 23676`, hypothesis: `Chooser χ` |
| **p. 23, for five robots: separation within 95198 epochs** | `fiveLevelStart_separate`, `fiveLevelStart_solves` | PROVED, for `program5 χ`, hypotheses: `Chooser χ`, a world of `model_v_opaque` with exactly five robots |
| (3) `FiveQuietLeaves` | `fiveLevelStart_leaves` | PROVED ONLY FROM the open `FiveLevelStartFew χ D`, with `k = 12 (D + 1)`; other hypothesis: `Chooser χ` |
| (4) `FiveQuietWides` | `fiveLevelStart_wides` | PROVED with 23655, hypothesis: `Chooser χ` |
| at most 23655 epochs of any kind from `Level` ends before `Goal3` | `fiveLevelStart_epochs` | PROVED, hypothesis: `Chooser χ` |
| within 12 epochs a `Pair`, or an end goes inwards | `fiveLevelStart_first` | PROVED, hypotheses: `Chooser χ`, `Run`, `Broad` at the start |
| after a round in which an end goes inwards a `Pair` within 11 epochs | `fiveLevelStart_after` | PROVED, hypotheses: `Chooser χ`, `Run`, `Broad`, no `Pair` but a `Departure` in this round |
| one round with one robot alone on its side of a top robot | `fiveLevelStart_one_step` | PROVED, hypotheses: `FiveLevelStartStep` (one round without a `Pair` before it), `FiveLevelStartOne` |
| one round with two robots on each side of a top robot | `FiveLevelStartTwo.step`, `FiveLevelStartTwo.start` | PROVED, hypotheses: `FiveLevelStartStep`, `FiveLevelStartTwo`, and that the end cannot, or does, go inwards |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

**While no end goes inwards** at most 10 rounds have an end that climbs (`FiveLifts.climbs_le`).  So one of 11 epochs has none, and it ends with both ends on the top level.  In the next epoch
every robot between them sinks, and there is a `Pair`.

**If an end `u` goes inwards**, it does so on the top level, from a partner `t` on this level, and its heir `j` is on the same side of `t`.  We look at the sides of `t`.

*One robot `f` alone on its side.*  Nothing can make `f` go inwards.  When `f` is active, it comes to the level of `t`; when `t` is active after that, it sinks, and only ends are on the top
level: at most 2 epochs.  Before that the other end may go inwards again and again, as far as this proof knows: this is why the rounds are not counted.

*Two robots on each side.*  The new end `j` is too deep to be a partner, and when it climbs to the top level, it goes out so far that the robot next to it is not deep enough to be an heir.  So this
side has no second departure.  The end becomes the highest of its side when it is active, comes to the level of `t` when it is active again, and then `t` sinks when it is active: at most 3 epochs, and
3 more if the end of the other side goes inwards once.  After this an end is on the top level with no robot between the ends there, or one robot is alone on its side of a new top robot.

*An end alone on top* gives a `Pair` within 3 epochs (`FiveEndRounds.fiveEndRounds_over`).  In all `12 + 3 + 3 + 2 + 3 = 23` epochs.

**To the goal.**  From a `Pair` it is at most 23631 epochs (`fiveDepartureBound_goal`), from any start to `Level` ends at most 21 (`fiveGoal_level_leads`), and `fiveCircleFlag_separate` turns
`FiveCircleFlagGoal` into separation.  So neither `FiveQuietLeaves` nor `FiveQuietWides` is needed for the separation of five robots.

## The search before the proof

A scratch program in Python (an earlier session of this task, under 7 CPU-minutes, not exact), about 540000 runs of five robots: every run came to a `Pair` within 2 epochs, and none had two rounds with a `Departure` before it.
This is no proof, and no theorem uses it.  Starts in special position may be missing in it.

## What is left, as a flat list

1. `FiveLevelStartFew χ D` for some `D`, and with it `FiveQuietLeaves`.  By hand, not in Lean, only the state `FiveLevelStartOne` is left: the end of the side with three robots goes inwards in a round in which `t` or `f` may be asleep.
2. `OpaqueModel.Theorem1`: it asks for one program and one linear bound for every number of robots.  For four and five robots `FiveCircleFlagGoal` holds (`fiveCircleFlag_four`,
   `fiveLevelStart_all`); for more than five it is open.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveLevelStart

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
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound

noncomputable section

open Classical

/-! ## One round before the first pair -/

section Round

variable {m : ℕ} {p q : Config 5} {col : Fin 5 → Fin m} {o L : ℝ} {b c e f h i j k t u z : Fin 5} {χ : Choice} {τ : Set (Fin 5)} {s : Fin 5 → ℝ}

/-- **An end that goes inside, when there is no `Pair`** (`FiveGoal.fiveGoal_go` asks for ends that are not level). -/
theorem fiveLevelStart_go (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hN : ∀ o e f, ¬ Pair o p e f)
    (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hlt : o * step5 χ 5 m col τ s p e 0 < o * p e 0) :
    ∃ c h, FiveGoalGo m o p e c h (step5 χ 5 m col τ s p e) := by
  obtain ⟨hm, c, h, ce, sc, lc, xc, he', hh, low, x1, x2⟩ := fiveFirstPair_inside hp hb ho he hs hlt
  obtain ⟨-, u, v, hu, lu, xu, -, -, -, -, -, dep⟩ := fiveFirstPair_departs hχ hp hb hs hN ho he hlt
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have hσ : e ∈ τ := by
    by_contra h'
    rw [show step5 χ 5 m col τ s p e = p e from ite_eq_right h'] at hlt; exact lt_irrefl _ hlt
  have top : ∀ j, p j 1 ≤ p e 1 := fun j => by
    by_contra hno
    exact lt_asymm hlt (R.climb o e ho hb he hσ ⟨j, not_le.1 hno⟩).1
  obtain ⟨c2, c2e, xc2, lc2, A⟩ : ∃ c2, c2 ≠ e ∧ o * p c2 0 < o * step5 χ 5 m col τ s p e 0 ∧ p c2 1 = p e 1 ∧ AllOn p e e c2 := by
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

/-- **Where a top robot between the ends sinks to**: to no level of a robot in sight, and not as low as a robot in its column. -/
theorem fiveLevelStart_good (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j)
    (hσ : j ∈ τ) (top : ∀ i, p i 1 ≤ p j 1) : step5 χ 5 m col τ s p j = p j ∨
      ∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≠ step5 χ 5 m col τ s p j 1 ∧ (p k 0 = p j 0 → p k 1 < step5 χ 5 m col τ s p j 1) := by
  rw [fiveFirstPair_turn (χ := χ) (m := m) (col := col) hs hσ]
  have hq := fl_inj (hs j) hp
  have hT := fivePairRounds_mid (col := col) (hs j) hp n1 n2
  have hc := fiveFirstPair_other (col := col) hq (fiveFirstPair_broad (hs j) hb) j
  have hown := own_not (col := col) (i := j) hq
  have topq : ∀ y ∈ (globalView col (fl (s j) p) j).image Prod.fst, y 1 ≤ fl (s j) p j 1 := fun y hy => by
    obtain ⟨k, -, -, rfl⟩ := mem_vis.1 hy
    rw [flip_one', flip_one']; exact top k
  obtain ⟨haS, -⟩ := left_mem (hc.imp fun _ h => h.1)
  have key : ∀ a b, ∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≠ Program.flip (s j) (sinkBy χ a b (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst)) 1 ∧
      (p k 0 = p j 0 → p k 1 < Program.flip (s j) (sinkBy χ a b (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst)) 1) := fun a b k kj sk => by
    have hk : fl (s j) p k ∈ (globalView col (fl (s j) p) j).image Prod.fst := mem_vis.2 ⟨k, kj, (sees_flip (hs j) p j k).2 sk, rfl⟩
    have h1 := (sink_good5 (a := a) (b := b) hχ hc hown).2.1 _ hk
    have h2 := (sink_low (a := a) (b := b) hχ hc hown).2
    rw [flip_one'] at h1 h2
    rw [flip_one']
    refine ⟨h1, fun h0 => ?_⟩
    have h3 := fiveQuiet_near (z := fl (s j) p j) hk (by rw [flip_zero', flip_zero', h0])
    have h4 := min_le_left (near (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst)) (horiz (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst))
    have h5 : p k 1 < p j 1 := lt_of_le_of_ne (top k) fun h => kj (hp (P_ext h0 h))
    rw [flip_one', flip_one', abs_of_neg (by linarith)] at h3
    linarith
  have key0 : Program.flip (s j) (fl (s j) p j) = p j := Program.flip_flip (hs j) _
  unfold rule5By
  rw [ite_eq_right hT]
  unfold midRule5By
  generalize leftEnd ((globalView col (fl (s j) p) j).image Prod.fst) = a at haS ⊢
  generalize rightEnd ((globalView col (fl (s j) p) j).image Prod.fst) = b
  by_cases c1 : ¬ (a 1 = b 1 ∧ a 0 < b 0)
  · rw [ite_eq_left c1]
    split_ifs
    · exact Or.inr (key _ _)
    · exact Or.inl key0
  rw [ite_eq_right c1]
  by_cases c3 : fl (s j) p j 1 = a 1
  · rw [ite_eq_left c3]; exact Or.inr (key _ _)
  rw [ite_eq_right c3, ite_eq_left (Or.inl (lt_of_le_of_ne (topq _ haS) (Ne.symm c3)))]
  exact Or.inl key0

/-- **One round of five robots without a `Pair` before it**: all that the proof below needs. -/
structure FiveLevelStartStep (m : ℕ) (τ : Set (Fin 5)) (p q : Config 5) : Prop where
  hp : Function.Injective p
  hq : Function.Injective q
  hb : Broad p
  hN : ∀ o e f, ¬ Pair o p e f
  R : Round τ p q
  S : Sharp p q
  turn : ∀ j ∈ τ, ¬ Outer 1 p j → ¬ Outer (-1) p j → ∀ o, o = 1 ∨ o = -1 → FiveGoalTurn o p j (q j)
  go : ∀ o e, o = 1 ∨ o = -1 → Outer o p e → o * q e 0 < o * p e 0 → ∃ c h, FiveGoalGo m o p e c h (q e)
  climb : ∀ o e, o = 1 ∨ o = -1 → Outer o p e → e ∈ τ → (∃ j, p e 1 < p j 1) → FiveDepartureBoundClimb o p e (q e)
  arc : ∀ o j c e h, o = 1 ∨ o = -1 → ¬ Outer 1 p j → ¬ Outer (-1) p j → FiveGoalHull o p j c e → p c 1 = p e 1 → o * p c 0 < o * p j 0 →
    o * p j 0 < o * p e 0 → p j 1 < p e 1 → (p e 1 - p j 1) ^ 2 = (o * p j 0 - o * p c 0) * (o * p e 0 - o * p j 0) → FivePairRoundsHeir m o p e c h →
    j = h ∨ SeesOpaque p j h → q j = p j ∨ ((p e 1 - q j 1) ^ 2 = (o * q j 0 - o * p c 0) * (o * p e 0 - o * q j 0) ∧ q j 1 < p e 1 ∧ FiveFarBrief p j (q j))
  good : ∀ j ∈ τ, ¬ Outer 1 p j → ¬ Outer (-1) p j → (∀ i, p i 1 ≤ p j 1) →
    q j = p j ∨ ∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≠ q j 1 ∧ (p k 0 = p j 0 → p k 1 < q j 1)

theorem fiveLevelStart_step {σ : RoundSchedule (Fin 5)} {c : ℕ → Config 5} {r : ℕ} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r))
    (hN : ∀ o e f, ¬ Pair o (c r) e f) : FiveLevelStartStep m (σ r) (c r) (c (r + 1)) := by
  obtain ⟨s, hs, e⟩ := hr.step r
  have hq := hr.inj (r + 1)
  have R := run_rounds hχ hr r
  have S := run_sharp hχ hr r
  have hp := hr.inj r
  rw [e] at hq R S ⊢
  exact ⟨hp, hq, hb, hN, R, S, fun _ h n1 n2 _ ho => fiveGoal_turn hχ hp hb hs n1 n2 h ho, fun _ _ ho he h => fiveLevelStart_go hχ hp hb hs hN ho he h,
    fun _ _ ho he h ov => fiveDepartureBound_climb hp hb ho he hs h ov, fun _ _ _ _ _ ho n1 n2 K a1 a2 a3 a4 a5 hh sh => fiveGoal_arc hχ hp hs n1 n2 ho K a1 a2 a3 a4 a5 hh sh,
    fun _ h n1 n2 top => fiveLevelStart_good hχ hp hb hs n1 n2 h top⟩

/-- Nobody comes above the highest level. -/
theorem fiveLevelStart_top (T : FiveLevelStartStep m τ p q) (top : ∀ i, p i 1 ≤ L) (i : Fin 5) : q i 1 ≤ L := by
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
theorem fiveLevelStart_stuck (T : FiveLevelStartStep m τ p q) (top : ∀ i, p i 1 ≤ p c 1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) : q j = p j ∨ q j 1 < p c 1 := by
  by_cases hj : j ∈ τ
  swap
  · exact Or.inl (T.R.idle j hj)
  have K := T.turn j hj n1 n2 1 (Or.inl rfl)
  rcases (top j).lt_or_eq with h | h
  · exact Or.inr (fiveGoal_low K top h)
  · obtain ⟨a, b, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := fiveGoal_high K (by rw [h]; exact top)
    · exact Or.inl h1
    · exact Or.inr (by rw [← h]; exact h1.1)

/-- A place on the circle sees no point strictly inside the diameter behind another place of the circle. -/
theorem fiveLevelStart_chord {W x y d t : ℝ} (hd : d ^ 2 = x * (W - x)) (t0 : 0 < t) (t1 : t < 1) (y0 : 0 < y) (yW : y < W)
    (hk : ((1 - t) * d) ^ 2 = (x + t * (y - x)) * (W - (x + t * (y - x)))) : False := by
  have h1 : (x + t * (y - x)) * (W - (x + t * (y - x))) = (1 - t) * (x * (W - x)) + t * (y * (W - y)) + t * (1 - t) * (y - x) ^ 2 := by ring
  rw [h1, ← hd] at hk
  have h2 : 0 < t * (y * (W - y)) := mul_pos t0 (mul_pos y0 (by linarith))
  have h3 : 0 ≤ t * (1 - t) * (y - x) ^ 2 := mul_nonneg (mul_nonneg t0.le (by linarith)) (sq_nonneg _)
  have h4 : 0 ≤ t * (1 - t) * d ^ 2 := mul_nonneg (mul_nonneg t0.le (by linarith)) (sq_nonneg _)
  nlinarith

/-- **Nobody between the ends passes a top robot**, also if the ends are level (`FiveGoal.fiveGoal_behind` asks for ends that are not level). -/
theorem fiveLevelStart_behind (T : FiveLevelStartStep m τ p q) (top : ∀ i, p i 1 ≤ p c 1)
    (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (ho : o = 1 ∨ o = -1) (h : o * p j 0 < o * p c 0) : o * q j 0 < o * p c 0 := by
  by_cases hL : Level p
  swap
  · exact fiveGoal_behind rfl T.hp T.R T.S hL top n1 n2 ho h
  have ne : p c 0 ≠ p j 0 := fun h' => by rw [h'] at h; exact lt_irrefl _ h
  by_contra hno
  have hno := not_lt.1 hno
  have far : |p c 0 - p j 0| / 3 ≤ |q j 0 - p j 0| := by
    by_contra h'
    have := (fiveGoal_abs ho (not_le.1 h') h).1
    linarith
  have hj : j ∈ longs p q := Finset.mem_filter.2 ⟨Finset.mem_univ _, n1, n2, c, ne, far⟩
  rcases T.R.mid j n1 n2 with h1 | ⟨h1, -, -⟩ | ⟨a, b, hl, ha, hb, xa, xb, -, hA⟩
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
  · have hj2 := (onCirc_iff (ha.trans hb)).1 hA.1
    have hns : ¬ SeesOpaque p j c := fun h' => by
      have h1 := (onCirc_iff (ha.trans hb)).1 (hA.2 c cj h')
      rw [la, sub_self] at h1
      have := mul_pos (sub_pos.2 ca) (sub_pos.2 cb)
      linarith [zero_pow (M₀ := ℝ) two_ne_zero]
    obtain ⟨k, kj, kc, ⟨t, t0, t1, k0, k1⟩, sk⟩ := StageInside.nearest T.hp hns
    have hk2 := (onCirc_iff (ha.trans hb)).1 (hA.2 k kj sk)
    refine fiveLevelStart_chord (W := p b 0 - p a 0) (x := p j 0 - p a 0) (y := p c 0 - p a 0) (d := p j 1 - p a 1) (t := t) (by linarith) t0 t1 (by linarith) (by linarith) ?_
    rw [k0, k1, ← la] at hk2
    calc _ = (p j 1 + t * (p a 1 - p j 1) - p a 1) ^ 2 := by ring
      _ = _ := hk2
      _ = _ := by ring
  · obtain ⟨u, v, e1, e2, e3, e4, e5⟩ := T.S j hj (-o) (fiveInside_neg ho)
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
      exact fiveGoal_count rfl (l := [u, v, c, j, a, b]) (by
        simp [uc, vc, uv, uj, vj, ua, va, ub, vb, cj, ac.symm, bc.symm, aj.symm, bj.symm, ab]) rfl

/-- An end goes outwards, or it goes inside from the top level. -/
theorem fiveLevelStart_ways (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) :
    o * p e 0 ≤ o * q e 0 ∨ ∃ c h, FiveGoalGo m o p e c h (q e) := by
  rcases le_or_gt (o * p e 0) (o * q e 0) with h | h
  · exact Or.inl h
  · exact Or.inr (T.go o e ho he h)

theorem fiveLevelStart_dep {x : P} (G : FiveGoalGo m o p e c h x) : x 1 < p e 1 := by linarith [G.dep, G.xc]

/-- **Nobody but the end `b` passes a top robot `c` towards `b`.** -/
theorem fiveLevelStart_left (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (hb : Outer o p b) (top : ∀ i, p i 1 ≤ p c 1) (jb : j ≠ b)
    (h : o * p j 0 < o * p c 0) : o * q j 0 < o * p c 0 := by
  obtain ⟨e, he⟩ := exists_outer T.hp b (fiveInside_neg ho)
  by_cases je : j = e
  · rw [je] at h ⊢
    rcases fiveLevelStart_ways T (fiveInside_neg ho) he with h1 | ⟨f, k, G⟩
    · linarith
    · have h1 := G.x1
      have h2 := G.xc
      by_contra h'
      have h3 : p c 1 = p e 1 := le_antisymm (G.top c) (top e)
      exact fiveGoal_level_block ho h (by linarith) h3 G.lc G.sc
  · obtain ⟨n1, n2⟩ := fiveGoal_mid ho hb he jb je
    exact fiveLevelStart_behind T top n1 n2 ho h

/-- The same on the other side: who is on the side `o` of a top robot stays there. -/
theorem fiveLevelStart_right (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (hf : Outer (-o) p f) (top : ∀ i, p i 1 ≤ p c 1) (jf : j ≠ f)
    (h : o * p c 0 < o * p j 0) : o * p c 0 < o * q j 0 := by
  have := fiveLevelStart_left T (fiveInside_neg ho) hf top jf (by linarith)
  linarith

/-- An end that does not go inside stays the end of its side. -/
theorem fiveLevelStart_outer (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (hb : Outer o p b) (h : o * p b 0 ≤ o * q b 0) : Outer o q b := by
  obtain ⟨e, he⟩ := exists_outer T.hp b (fiveInside_neg ho)
  have xe : o * p e 0 < o * p b 0 := outer_opp T.hb ho hb he
  intro j jb
  by_cases je : j = e
  · rw [je]; left
    rcases fiveLevelStart_ways T (fiveInside_neg ho) he with h1 | ⟨f, k, G⟩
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

/-- An end on the top level that does not go inside keeps its level. -/
theorem fiveLevelStart_keep (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (top : ∀ i, p i 1 ≤ p e 1) (h : o * p e 0 ≤ o * q e 0) : q e 1 = p e 1 := by
  rcases T.R.top o e ho T.hb he (fun ⟨j, hj⟩ => not_le.2 hj (top j)) with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
  · rw [h1]
  · exact h1
  · linarith

/-- **An end alone on top, or a pair.** -/
def FiveLevelStartOver (q : Config 5) : Prop := (∃ o f, (o = 1 ∨ o = -1) ∧ FivePairRoundsTop o q f) ∨ ∃ o e f, Pair o q e f

/-- If only ends are on the top level, an end is alone on top or there is a pair. -/
theorem fiveLevelStart_over (ho : o = 1 ∨ o = -1) (hu : Outer o q u) (hf : Outer (-o) q f) (top : ∀ k, q k 1 ≤ L)
    (low : ∀ k, k ≠ u → k ≠ f → q k 1 < L) (h : q u 1 = L ∨ q f 1 = L) : FiveLevelStartOver q := by
  have alone : ∀ o' g, (o' = 1 ∨ o' = -1) → Outer o' q g → q g 1 = L → (∀ k, k ≠ g → q k 1 < L) → FiveLevelStartOver q := fun o' g ho' hg lg hl =>
    Or.inl ⟨-o', g, fiveInside_neg ho', fun k hk => by linarith [fiveGoal_strict hg (fun i => by rw [lg]; exact top i) hk], fun k hk => by rw [lg]; exact hl k hk⟩
  by_cases uf : u = f
  · rw [← uf] at low h
    exact alone o u ho hu (h.elim id id) fun k hk => low k hk hk
  by_cases h1 : q u 1 = L
  · by_cases h2 : q f 1 = L
    · have := fiveGoal_strict hu (fun i => by rw [h1]; exact top i) (Ne.symm uf)
      exact Or.inr ⟨o, u, f, ho, hu, hf, this, h2.trans h1.symm, fun k a b => by rw [h1]; exact low k a b⟩
    · refine alone o u ho hu h1 fun k hk => ?_
      by_cases kf : k = f
      · rw [kf]; exact lt_of_le_of_ne (top f) h2
      · exact low k hk kf
  · refine alone (-o) f (fiveInside_neg ho) hf (h.resolve_left h1) fun k hk => ?_
    by_cases ku : k = u
    · rw [ku]; exact lt_of_le_of_ne (top u) h1
    · exact low k ku hk

/-- The fifth robot. -/
theorem fiveLevelStart_fifth (h1 : b ≠ c) (h2 : b ≠ e) (h3 : b ≠ f) (h4 : c ≠ e) (h5 : c ≠ f) (h6 : e ≠ f) :
    ∃ z, z ≠ b ∧ z ≠ c ∧ z ≠ e ∧ z ≠ f ∧ ∀ k, k = b ∨ k = c ∨ k = e ∨ k = f ∨ k = z := by
  have : ∃ z, z ∉ ({b, c, e, f} : Finset (Fin 5)) := by
    by_contra h
    push Not at h
    have h7 := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset (Fin 5)) ⊆ {b, c, e, f})
    have h8 : ({b, c, e, f} : Finset (Fin 5)).card ≤ 4 := Finset.card_le_four
    rw [Finset.card_univ, Fintype.card_fin] at h7
    omega
  obtain ⟨z, hz⟩ := this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  refine ⟨z, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, fun k => ?_⟩
  by_contra hk
  push Not at hk
  exact fiveDepartureBound_six h1.symm h2.symm h4.symm h3.symm h5.symm h6.symm hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2

/-- The new place of a robot that moved by less than a third of the way to the column of `r`. -/
theorem fiveLevelStart_near {x : P} (ho : o = 1 ∨ o = -1) (H : FiveFarBrief p j x) (h : o * p j 0 < o * p k 0) :
    o * x 0 - o * p j 0 < (o * p k 0 - o * p j 0) / 3 ∧ o * p j 0 - o * x 0 < (o * p k 0 - o * p j 0) / 3 :=
  fiveGoal_abs ho (H k fun h' => by rw [h'] at h; exact lt_irrefl _ h) h

theorem fiveLevelStart_near' {x : P} (ho : o = 1 ∨ o = -1) (H : FiveFarBrief p j x) (h : o * p k 0 < o * p j 0) :
    o * x 0 - o * p j 0 < (o * p j 0 - o * p k 0) / 3 ∧ o * p j 0 - o * x 0 < (o * p j 0 - o * p k 0) / 3 := by
  have := fiveLevelStart_near (fiveInside_neg ho) H (by linarith : -o * p j 0 < -o * p k 0)
  constructor <;> linarith [this.1, this.2]

theorem fiveLevelStart_brief {x : P} (H : FiveFirstPairSunk p j x) : FiveFarBrief p j x := fun r hr => (H.2 r hr).1

/-- How far down a robot sinks, against the column of `k`. -/
theorem fiveLevelStart_down {x : P} (ho : o = 1 ∨ o = -1) (H : FiveFirstPairSunk p j x) (h : o * p j 0 < o * p k 0) : p j 1 - x 1 < (o * p k 0 - o * p j 0) / 3 := (fiveGoal_sunk ho H h).2.2

theorem fiveLevelStart_down' {x : P} (ho : o = 1 ∨ o = -1) (H : FiveFirstPairSunk p j x) (h : o * p k 0 < o * p j 0) : p j 1 - x 1 < (o * p j 0 - o * p k 0) / 3 := by
  linarith [fiveLevelStart_down (fiveInside_neg ho) H (by linarith : -o * p j 0 < -o * p k 0)]

end Round

/-! ## One robot alone on its side of a top robot -/

section One

variable {m : ℕ} {p q : Config 5} {o : ℝ} {a b e f g h i j k l t u z : Fin 5} {τ : Set (Fin 5)}

/-- **What hides `j` from `i`**: a robot `l` in sight of `i`, strictly between the two. -/
structure FiveLevelStartHides (o : ℝ) (p : Config 5) (i j l : Fin 5) : Prop where
  li : l ≠ i
  lj : l ≠ j
  see : SeesOpaque p i l
  x1 : o * p i 0 < o * p j 0 → o * p i 0 < o * p l 0 ∧ o * p l 0 < o * p j 0
  x2 : o * p j 0 < o * p i 0 → o * p j 0 < o * p l 0 ∧ o * p l 0 < o * p i 0
  x3 : o * p i 0 = o * p j 0 → o * p l 0 = o * p i 0
  y1 : p i 1 < p j 1 → p i 1 < p l 1 ∧ p l 1 < p j 1
  y2 : p j 1 < p i 1 → p j 1 < p l 1 ∧ p l 1 < p i 1
  y3 : p i 1 = p j 1 → p l 1 = p i 1

theorem fiveLevelStart_hides (hp : Function.Injective p) (o : ℝ) (h : ¬ SeesOpaque p i j) : ∃ l, FiveLevelStartHides o p i j l := by
  obtain ⟨l, li, lj, ⟨t, t0, t1, e0, e1⟩, sl⟩ := StageInside.nearest hp h
  have e2 : o * p l 0 = o * p i 0 + t * (o * p j 0 - o * p i 0) := by rw [e0]; ring
  refine ⟨l, li, lj, sl, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · rw [e2, ← h]; ring
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · rw [e1, ← h]; ring

/-- The end of a side in sight is the end of the view. -/
theorem fiveLevelStart_hullLeft (H : FiveGoalHull o p j a b) (hf : Outer (-o) p f) (fj : f ≠ j) (h : SeesOpaque p j f) : a = f :=
  fiveGoal_hull_outer (fiveGoal_hull_swap H) hf fj h

/-- A top robot between the ends that moves: it sinks, and an end of its view is on its level. -/
theorem fiveLevelStart_sinks (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p t 1) (n1 : ¬ Outer 1 p t) (n2 : ¬ Outer (-1) p t) (h : q t ≠ p t) :
    t ∈ τ ∧ FiveFirstPairSunk p t (q t) ∧ (∀ k, k ≠ t → SeesOpaque p t k → p k 1 ≠ q t 1 ∧ (p k 0 = p t 0 → p k 1 < q t 1)) ∧
      ∃ a b, FiveGoalHull o p t a b ∧ (p a 1 = p t 1 ∨ p b 1 = p t 1) := by
  have ht : t ∈ τ := by by_contra h'; exact h (T.R.idle t h')
  obtain ⟨a, b, K, ⟨h1, -⟩ | ⟨h1, h2⟩⟩ := fiveGoal_high (T.turn t ht n1 n2 o ho) top
  · exact absurd h1 h
  · exact ⟨ht, h1, (T.good t ht n1 n2 top).resolve_left h, a, b, K, h2.imp Eq.symm Eq.symm⟩

/-- **An active top robot between the ends sinks if it sees an end on its level.** -/
theorem fiveLevelStart_sinksNow (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p t 1) (n1 : ¬ Outer 1 p t) (n2 : ¬ Outer (-1) p t)
    (ht : t ∈ τ) (he : Outer o p e) (et : e ≠ t) (se : SeesOpaque p t e) (le : p e 1 = p t 1) : q t ≠ p t := by
  obtain ⟨a, b, K, ⟨-, -, h2⟩ | ⟨h1, -⟩⟩ := fiveGoal_high (T.turn t ht n1 n2 o ho) top
  · rw [fiveGoal_hull_outer K he et se, le] at h2; exact absurd h2 (lt_irrefl _)
  · exact fun h => by have := h1.1; rw [h] at this; exact lt_irrefl _ this

/-- **An end `f` with nobody between its column and the one of the top robot `t` does not go inside**, and when it is active it comes to the top level. -/
theorem fiveLevelStart_free (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (hf : Outer (-o) p f) (tf : t ≠ f) (top : ∀ i, p i 1 ≤ p t 1)
    (xs : ∀ k, k ≠ t → k ≠ f → o * p t 0 < o * p k 0) :
    -o * p f 0 ≤ -o * q f 0 ∧ (p f 1 = p t 1 → q f 1 = p t 1) ∧ (f ∈ τ → q f 1 = p t 1) := by
  have ho' := fiveInside_neg ho
  have xf : o * p f 0 ≤ o * p t 0 := by have := hf.le t; linarith
  by_cases lf : p f 1 = p t 1
  · have topf : ∀ i, p i 1 ≤ p f 1 := fun i => by rw [lf]; exact top i
    have h1 : -o * p f 0 ≤ -o * q f 0 := by
      rcases fiveLevelStart_ways T ho' hf with h | ⟨c, h, G⟩
      · exact h
      exfalso
      have xft := fiveGoal_strict hf topf tf
      by_cases ct : c = t
      · have h1 := G.x1
        have h2 := G.x2
        rw [ct] at h1
        have ht : h ≠ t := fun h' => by rw [h'] at h2; linarith
        have := xs h ht G.he
        linarith
      · have := xs c ct G.ce
        exact fiveGoal_level_block ho (by linarith) this lf.symm G.lc G.sc
    have h2 := (fiveLevelStart_keep T ho' hf topf h1).trans lf
    exact ⟨h1, fun _ => h2, fun _ => h2⟩
  · have lf' := lt_of_le_of_ne (top f) lf
    by_cases hσ : f ∈ τ
    · have C := T.climb _ f ho' hf hσ ⟨t, lf'⟩
      have see : SeesOpaque p f t := by
        by_contra h
        obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o h
        have := xs l B.lj B.li
        rcases xf.lt_or_eq with h | h
        · linarith [(B.x1 h).2]
        · linarith [B.x3 h]
      refine ⟨by linarith [C.one f f (Or.inl rfl) (Or.inl rfl), C.up], fun h => absurd h lf, fun _ => le_antisymm (fiveLevelStart_top T top f) (C.high t tf see)⟩
    · rw [T.R.idle f hσ]
      exact ⟨le_rfl, fun h => absurd h lf, fun h => absurd h hσ⟩

/-- **`f` is the end of the side `-o`, `t` is a top robot, all others are strictly on the side `o` of `t`**, and lower than `t` if they are no ends. -/
structure FiveLevelStartOne (o : ℝ) (p : Config 5) (t f : Fin 5) : Prop where
  tf : t ≠ f
  out : Outer (-o) p f
  xs : ∀ k, k ≠ t → k ≠ f → o * p t 0 < o * p k 0
  top : ∀ k, p k 1 ≤ p t 1
  low : ∀ k, k ≠ t → k ≠ f → ¬ Outer o p k → p k 1 < p t 1

/-- A robot that moves shortly along the circle, not too near to its far end, stays deeper than `t` sinks. -/
theorem fiveLevelStart_deep {x a x' a' d δ : ℝ} (hd : d ^ 2 = x' * a') (d0 : 0 < d) (hx : 2 * x / 3 < x') (ha : 2 * a / 3 < a') (h4 : x < 4 * a) (x0 : 0 < x) (a0 : 0 < a)
    (δ0 : 0 < δ) (hδ : δ < x / 3) : δ < d := by
  have h1 : 2 * x / 3 * (2 * a / 3) < x' * a' := mul_lt_mul'' hx ha (by positivity) (by positivity)
  have h2 : δ ^ 2 < (x / 3) ^ 2 := pow_lt_pow_left₀ hδ δ0.le two_ne_zero
  have h3 : x * x < x * (4 * a) := mul_lt_mul_of_pos_left h4 x0
  exact lt_of_pow_lt_pow_left₀ 2 d0.le (by nlinarith)

/-- **A robot of the circle over `t` and `u`** rests in this round, or it moves shortly along the circle. -/
theorem fiveLevelStart_onArc (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveLevelStartOne o p t f) (lf : p f 1 < p t 1)
    (hu : Outer o p u) (G : FiveGoalGo m o p u t i (q u))
    (kt : k ≠ t) (kf : k ≠ f) (ku : k ≠ u) (sk : SeesOpaque p u k) :
    (p u 1 - q k 1) ^ 2 = (o * q k 0 - o * p t 0) * (o * p u 0 - o * q k 0) ∧ q k 1 < p u 1 ∧ FiveFarBrief p k (q k) := by
  have ho' := fiveInside_neg ho
  have ut : u ≠ t := G.ce.symm
  have xut := G.xc
  have xft : o * p f 0 ≤ o * p t 0 := by have := H.out.le t; linarith
  have lu := G.lc
  have nou : ∀ k, k ≠ u → ¬ Outer o p k := fun k h h' => h (outer_unique h' hu)
  have topu : ∀ k, p k 1 ≤ p u 1 := G.top
  have geo := fiveGoal_geo (o := -o) (by rw [neg_neg]; exact G)
  have he : Outer (-(-o)) p u := by rw [neg_neg]; exact hu
  have ck := G.circ k ku sk
  have lk := H.low k kt kf (nou k ku)
  have self : FiveFarBrief p k (p k) := fun r hr => by
    rw [sub_self, abs_zero]; exact div_pos (abs_pos.2 (sub_ne_zero.2 hr)) (by norm_num)
  by_cases hk : k ∈ τ
  swap
  · rw [T.R.idle k hk]; exact ⟨ck, by rw [← lu]; exact lk, self⟩
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho hu H.out ku kf
  obtain ⟨a, b, V, hV⟩ := T.turn k hk n1 n2 o ho
  have bu := fiveGoal_hull_outer V hu ku.symm (StageInside.sees_symm sk)
  rw [bu] at V hV
  rcases hV with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h1, -, -, -⟩
  · linarith
  · have := h u ku.symm (StageInside.sees_symm sk); linarith
  · rw [h]; exact ⟨ck, by rw [← lu]; exact lk, self⟩
  have sees : ∀ x, x ≠ k → (p u 1 - p x 1) ^ 2 = (-o * p x 0 - -o * p u 0) * (-o * p t 0 - -o * p x 0) → SeesOpaque p k x := fun x xk hx =>
    fiveGoal_chord ho' T.hp he geo xk.symm (by linarith) hx
  have st : SeesOpaque p k t := sees t kt.symm (by rw [lu]; ring)
  have xk := H.xs k kt kf
  have at' : a = t := by
    rcases V.left t kt.symm st with h | ⟨h, h'⟩
    · by_contra hne
      by_cases af : a = f
      · rw [af] at h1; linarith
      by_cases au : a = u
      · rw [au] at h; linarith
      · have := H.low a hne af (nou a au); linarith
    · exact (T.hp (P_ext h (le_antisymm (by rw [h1]; exact topu t) h'))).symm
  rw [at'] at V
  have ih : k = i ∨ SeesOpaque p k i := by
    by_cases ki : k = i
    · exact Or.inl ki
    · exact Or.inr (sees i (Ne.symm ki) geo.h3)
  rcases T.arc o k t u i ho n1 n2 V lu xk (fiveGoal_strict hu topu ku) (by rw [← lu]; exact lk) (by linarith) G.heir ih with h | h
  · rw [h]; exact ⟨ck, by rw [← lu]; exact lk, self⟩
  · exact h

/-- **A robot hidden from `u`** rests in this round, and it is lower than the robot `i` on the heir place, which hides it. -/
theorem fiveLevelStart_unseen (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveLevelStartOne o p t f)
    (hu : Outer o p u) (G : FiveGoalGo m o p u t i (q u))
    (jt : j ≠ t) (jf : j ≠ f) (ju : j ≠ u) (ji : j ≠ i) (all : ∀ k, k = t ∨ k = f ∨ k = u ∨ k = i ∨ k = j) (su : ¬ SeesOpaque p u j) :
    q j = p j ∧ p j 1 < p i 1 ∧ o * p j 0 < o * p i 0 := by
  have ho' := fiveInside_neg ho
  have ut : u ≠ t := G.ce.symm
  have xut := G.xc
  have xft : o * p f 0 ≤ o * p t 0 := by have := H.out.le t; linarith
  have lu := G.lc
  have nou : ∀ k, k ≠ u → ¬ Outer o p k := fun k h h' => h (outer_unique h' hu)
  have topu : ∀ k, p k 1 ≤ p u 1 := G.top
  have geo := fiveGoal_geo (o := -o) (by rw [neg_neg]; exact G)
  have i2 := geo.h2
  have il := geo.low
  have xj := H.xs j jt jf
  have lj := H.low j jt jf (nou j ju)
  have xju := fiveGoal_strict hu topu ju
  obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o (fun h => su (StageInside.sees_symm h) : ¬ SeesOpaque p j u)
  have li' : l = i := by
    obtain ⟨b1, b2⟩ := B.x1 xju
    rcases all l with h | h | h | h | h
    · rw [h] at b1; linarith
    · rw [h] at b1; linarith
    · exact absurd h B.lj
    · exact h
    · exact absurd h B.li
  rw [li'] at B
  obtain ⟨b1, b2⟩ := B.x1 xju
  have b3 := (B.y1 (by linarith)).1
  have sjt : SeesOpaque p j t := by
    by_contra h
    obtain ⟨l, B'⟩ := fiveLevelStart_hides T.hp o h
    obtain ⟨c1, c2⟩ := B'.x2 xj
    rcases all l with h | h | h | h | h
    · exact B'.lj h
    · rw [h] at c1; linarith
    · rw [h] at c2; linarith
    · rw [h] at c2; linarith
    · exact B'.li h
  have rest : q j = p j := by
    by_cases hk : j ∈ τ
    swap
    · exact T.R.idle j hk
    obtain ⟨n1, n2⟩ := fiveGoal_mid ho hu H.out ju jf
    obtain ⟨a, b, V, hV⟩ := T.turn j hk n1 n2 o ho
    have bi' : b = i := by
      have h1 := V.right i ji.symm B.see
      rcases all b with h | h | h | h | h
      · rw [h] at h1; rcases h1 with h1 | ⟨h1, -⟩
        · linarith
        · rw [h1] at b1; linarith
      · rw [h] at h1; rcases h1 with h1 | ⟨h1, -⟩
        · linarith
        · rw [h1] at b1; linarith
      · have := V.sb; rw [h] at this; exact absurd (StageInside.sees_symm this) su
      · exact h
      · exact absurd h V.nb
    rcases hV with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h1, -, -, h⟩
    · rw [bi'] at h; linarith
    · have := h t jt.symm sjt; linarith
    · exact h
    · have h2 : p b 1 < p t 1 := by rw [bi']; linarith
      rcases h t jt.symm sjt with h | h | h
      · rw [← h] at h1; linarith
      · rw [← h] at h2; exact absurd h2 (lt_irrefl _)
      · linarith
  exact ⟨rest, b3, b1⟩

/-- **The round in which `t` sinks and the end `u` goes inside**, `f` asleep and low: `f` or the new end of the other side is on top, or all is as before. -/
theorem fiveLevelStart_one_empty (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveLevelStartOne o p t f) (lf : p f 1 < p t 1) (hf : q f = p f)
    (hu : Outer o p u) (K : FiveFirstPairSunk p t (q t)) (G : FiveGoalGo m o p u t i (q u)) : FiveLevelStartOver q ∨ FiveLevelStartOne o q t f := by
  have ho' := fiveInside_neg ho
  have tf := H.tf
  have ut : u ≠ t := G.ce.symm
  have xut := G.xc
  have xft : o * p f 0 ≤ o * p t 0 := by have := H.out.le t; linarith
  have uf : u ≠ f := fun h => by rw [h] at xut; linarith
  have lu := G.lc
  have geo := fiveGoal_geo (o := -o) (by rw [neg_neg]; exact G)
  have i1 := geo.h1
  have i2 := geo.h2
  have i3 := geo.h3
  have il := geo.low
  have hx := G.x1
  have hx2 := G.x2
  have hdep := G.dep
  have iu := G.he
  have it : i ≠ t := fun h => by rw [h] at i2; linarith
  have i_f : i ≠ f := fun h => by rw [h] at i2; linarith
  obtain ⟨j, jt, jf, ju, ji, all⟩ := fiveLevelStart_fifth tf ut.symm it.symm uf.symm i_f.symm iu.symm
  have xj := H.xs j jt jf
  have nou : ∀ k, k ≠ u → ¬ Outer o p k := fun k h h' => h (outer_unique h' hu)
  have lj := H.low j jt jf (nou j ju)
  have topu : ∀ k, p k 1 ≤ p u 1 := G.top
  have xju := fiveGoal_strict hu topu ju
  have he : Outer (-(-o)) p u := by rw [neg_neg]; exact hu
  have s1 := K.1
  have sW := fiveLevelStart_down ho K xut
  have si := fiveLevelStart_down ho K (show o * p t 0 < o * p i 0 by linarith)
  have sj := fiveLevelStart_down ho K xj
  have bt := fiveLevelStart_brief K
  have ui : SeesOpaque p u i := StageInside.sees_symm (fiveGoal_chord ho' T.hp he geo iu (by linarith) fiveGoal_chord_e)
  -- the heir
  obtain ⟨ci, li, bi⟩ := fiveLevelStart_onArc T ho H lf hu G it i_f iu ui
  have ni1 := fiveLevelStart_near' ho bi (k := t) (by linarith)
  have ni2 := fiveLevelStart_near ho bi (k := u) (by linarith)
  have qi : q i 1 < q t 1 := by
    have := fiveLevelStart_deep (x := o * p i 0 - o * p t 0) (a := o * p u 0 - o * p i 0) (δ := p t 1 - q t 1) ci (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) si
    linarith
  have qu : q u 1 < q t 1 := by linarith
  have tt := fiveLevelStart_near ho bt (k := i) (by linarith)
  have tj := fiveLevelStart_near ho bt xj
  have xti : o * q t 0 < o * q i 0 := by linarith
  have xtu : o * q t 0 < o * q u 0 := by linarith
  -- the fifth robot
  have hj : o * q t 0 < o * q j 0 ∧ (Outer o q j ∨ q j 1 < q t 1) := by
    by_cases su : SeesOpaque p u j
    · obtain ⟨cj, lj', bj⟩ := fiveLevelStart_onArc T ho H lf hu G jt jf ju su
      have nj1 := fiveLevelStart_near' ho bj xj
      have nj2 := fiveLevelStart_near ho bj xju
      refine ⟨by linarith, ?_⟩
      by_cases h4 : o * p j 0 - o * p t 0 < 4 * (o * p u 0 - o * p j 0)
      · right
        have := fiveLevelStart_deep (x := o * p j 0 - o * p t 0) (a := o * p u 0 - o * p j 0) (δ := p t 1 - q t 1) cj (by linarith) (by linarith) (by linarith) h4 (by linarith) (by linarith)
          (by linarith) sj
        linarith
      · left
        have xij : o * p i 0 < o * p j 0 := by linarith
        have g1 := fiveLevelStart_near' ho bj xij
        have g2 := fiveLevelStart_near ho bi xij
        intro k kj
        left
        rcases all k with rfl | rfl | rfl | rfl | rfl
        · linarith
        · rw [hf]; linarith
        · linarith
        · linarith
        · exact absurd rfl kj
    · obtain ⟨rest, b3, b1⟩ := fiveLevelStart_unseen T ho H hu G jt jf ju ji all su
      rw [rest]
      refine ⟨by linarith, Or.inr ?_⟩
      have := fiveLevelStart_deep (x := o * p i 0 - o * p t 0) (a := o * p u 0 - o * p i 0) (x' := o * p i 0 - o * p t 0) (a' := o * p u 0 - o * p i 0) (d := p u 1 - p i 1) (δ := p t 1 - q t 1)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) si
      linarith
  obtain ⟨v, hv⟩ := exists_outer T.hq f ho
  have outf : Outer (-o) q f := fiveLevelStart_outer T ho' H.out (by rw [hf])
  have low : ∀ k, k ≠ t → k ≠ f → ¬ Outer o q k → q k 1 < q t 1 := fun k kt kf nk => by
    rcases all k with h | h | h | h | h
    · exact absurd h kt
    · exact absurd h kf
    · rw [h]; exact qu
    · rw [h]; exact qi
    · rw [h]; exact hj.2.resolve_left fun h' => nk (by rw [h]; exact h')
  by_cases hm : q v 1 ≤ q t 1 ∧ q f 1 ≤ q t 1
  · refine Or.inr ⟨tf, outf, fun k kt kf => ?_, fun k => ?_, low⟩
    · rcases all k with h | h | h | h | h
      · exact absurd h kt
      · exact absurd h kf
      · rw [h]; exact xtu
      · rw [h]; exact xti
      · rw [h]; exact hj.1
    · by_cases kt : k = t
      · rw [kt]
      by_cases kf : k = f
      · rw [kf]; exact hm.2
      by_cases kv : Outer o q k
      · rw [outer_unique kv hv]; exact hm.1
      · exact (low k kt kf kv).le
  · left
    have hL : q t 1 < max (q v 1) (q f 1) := by
      by_contra h
      have := not_lt.1 h
      exact hm ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
    have lw : ∀ k, k ≠ v → k ≠ f → q k 1 < max (q v 1) (q f 1) := fun k kv kf => by
      by_cases kt : k = t
      · rw [kt]; exact hL
      · exact (low k kt kf fun h => kv (outer_unique h hv)).trans hL
    refine fiveLevelStart_over (L := max (q v 1) (q f 1)) ho hv outf (fun k => ?_) lw ?_
    · by_cases kv : k = v
      · rw [kv]; exact le_max_left _ _
      by_cases kf : k = f
      · rw [kf]; exact le_max_right _ _
      · exact (lw k kv kf).le
    · rcases le_total (q v 1) (q f 1) with h | h
      · right; rw [max_eq_right h]
      · left; rw [max_eq_left h]

/-- **One round with one robot alone on its side of `t`.** -/
theorem fiveLevelStart_one_step (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (H : FiveLevelStartOne o p t f) :
    FiveLevelStartOver q ∨ (FiveLevelStartOne o q t f ∧ (f ∈ τ → q f 1 = q t 1) ∧ (p f 1 = p t 1 → q f 1 = q t 1 ∧ t ∉ τ)) := by
  have ho' := fiveInside_neg ho
  have tf := H.tf
  obtain ⟨u, hu⟩ := exists_outer T.hp f ho
  have xft : o * p f 0 ≤ o * p t 0 := by have := H.out.le t; linarith
  have xtu : o * p t 0 < o * p u 0 := by
    obtain ⟨k, k1, k2⟩ : ∃ k : Fin 5, k ≠ t ∧ k ≠ f := by
      have h : 1 < ({t, f}ᶜ : Finset (Fin 5)).card := by rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair tf]; norm_num
      obtain ⟨k, hk⟩ := Finset.card_pos.1 (by omega : 0 < ({t, f}ᶜ : Finset (Fin 5)).card)
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ⟨k, hk⟩
    exact (H.xs k k1 k2).trans_le (hu.le k)
  have ut : u ≠ t := fun h => by rw [h] at xtu; exact lt_irrefl _ xtu
  have uf : u ≠ f := fun h => by rw [h] at xtu; linarith
  obtain ⟨f1, f2, f3⟩ := fiveLevelStart_free T ho H.out tf H.top H.xs
  have outf := fiveLevelStart_outer T ho' H.out f1
  have topq := fiveLevelStart_top T H.top
  have low : ∀ k, k ≠ t → k ≠ f → ¬ Outer o q k → q k 1 < p t 1 := fun k kt kf nk => by
    by_cases ku : k = u
    · rw [ku] at nk ⊢
      rcases fiveLevelStart_ways T ho hu with h | ⟨c, h, G⟩
      · exact absurd (fiveLevelStart_outer T ho hu h) nk
      · exact (fiveLevelStart_dep G).trans_le (H.top u)
    · obtain ⟨n1, n2⟩ := fiveGoal_mid ho hu H.out ku kf
      rcases fiveLevelStart_stuck T H.top n1 n2 with h | h
      · rw [h]; exact H.low k kt kf fun h' => ku (outer_unique h' hu)
      · exact h
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho hu H.out ut.symm tf
  by_cases ht : q t = p t
  · right
    refine ⟨⟨tf, outf, fun k kt kf => ?_, fun k => by rw [ht]; exact topq k, fun k a b c => by rw [ht]; exact low k a b c⟩, fun h => by rw [ht]; exact f3 h,
      fun h => ⟨by rw [ht]; exact f2 h, fun hσ => ?_⟩⟩
    · rw [ht]; exact fiveLevelStart_right T ho H.out H.top kf (H.xs k kt kf)
    · refine fiveLevelStart_sinksNow T ho' H.top n1 n2 hσ H.out tf.symm ?_ h ht
      by_contra h'
      obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o h'
      have := H.xs l B.li B.lj
      have hlt := fiveGoal_strict H.out (fun i => by rw [h]; exact H.top i) tf
      linarith [(B.x2 (by linarith)).2]
  · obtain ⟨hσ, K, -, a, b, V, hV⟩ := fiveLevelStart_sinks T ho H.top n1 n2 ht
    have ltq : q t 1 < p t 1 := K.1
    have fin : (q u 1 = p t 1 ∧ o * p u 0 ≤ o * q u 0) ∨ q f 1 = p t 1 → FiveLevelStartOver q := fun h => by
      obtain ⟨v, hv⟩ := exists_outer T.hq f ho
      refine fiveLevelStart_over (L := p t 1) ho hv outf topq (fun k kv kf => ?_) ?_
      · by_cases kt : k = t
        · rw [kt]; exact ltq
        · exact low k kt kf fun h => kv (outer_unique h hv)
      · rcases h with ⟨h1, h2⟩ | h
        · left; rw [outer_unique hv (fiveLevelStart_outer T ho hu h2)]; exact h1
        · exact Or.inr h
    by_cases hf : f ∈ τ
    · exact Or.inl (fin (Or.inr (f3 hf)))
    by_cases lf : p f 1 = p t 1
    · exact Or.inl (fin (Or.inr (f2 lf)))
    have lf' := lt_of_le_of_ne (H.top f) lf
    have lu : p u 1 = p t 1 := by
      have : ∀ x, x ≠ t → p x 1 = p t 1 → p u 1 = p t 1 := fun x xt hx => by
        have xf : x ≠ f := fun h => by rw [h] at hx; exact lf hx
        by_contra h
        have := H.low x xt xf fun h' => h (by rw [← outer_unique h' hu]; exact hx)
        linarith
      exact hV.elim (this a V.na) (this b V.nb)
    have topu : ∀ i, p i 1 ≤ p u 1 := fun i => by rw [lu]; exact H.top i
    rcases fiveLevelStart_ways T ho hu with h | ⟨c, i, G⟩
    · exact Or.inl (fin (Or.inl ⟨(fiveLevelStart_keep T ho hu topu h).trans lu, h⟩))
    have ct : c = t := by
      by_contra ct
      have cf : c ≠ f := fun h => by have := G.lc; rw [h] at this; linarith
      have := H.low c ct cf fun h => G.ce (outer_unique h hu)
      linarith [G.lc]
    rw [ct] at G
    exact (fiveLevelStart_one_empty T ho H lf' (T.R.idle f hf) hu K G).imp id fun h => ⟨h, fun h => absurd h hf, fun h => absurd h lf⟩

end One

/-! ## Two robots on each side of a top robot -/

section Two

variable {m : ℕ} {p q : Config 5} {o : ℝ} {a b c e f g h i j k l t u w z : Fin 5} {τ : Set (Fin 5)} {x : P}

/-- **The side `o` of the top robot `t`**: the end `u` and one lower robot `j`, both strictly on this side, and nobody else. -/
structure FiveLevelStartSide (o : ℝ) (p : Config 5) (t u j : Fin 5) : Prop where
  out : Outer o p u
  uj : u ≠ j
  xu : o * p t 0 < o * p u 0
  xj : o * p t 0 < o * p j 0
  lj : p j 1 < p t 1
  only : ∀ k, o * p t 0 < o * p k 0 → k = u ∨ k = j

/-- **The end `u` cannot go inside**: it is lower than `t`, or `j` is not deep. -/
def FiveLevelStartFresh (o : ℝ) (p : Config 5) (t u j : Fin 5) : Prop := p u 1 < p t 1 ∨ 3 * (p t 1 - p j 1) ≤ o * p u 0 - o * p t 0

/-- **Two robots on each side of `t`**; on the side `-o` they may be in the column of `t`. -/
structure FiveLevelStartTwo (o : ℝ) (p : Config 5) (t u j f z : Fin 5) : Prop where
  side : FiveLevelStartSide o p t u j
  top : ∀ k, p k 1 ≤ p t 1
  ft : f ≠ t
  zt : z ≠ t
  zf : z ≠ f
  out : Outer (-o) p f
  xz : o * p z 0 ≤ o * p t 0

/-- Neither end can go inside. -/
def FiveLevelStartBoth (o : ℝ) (p : Config 5) (t u j f z : Fin 5) : Prop :=
  FiveLevelStartTwo o p t u j f z ∧ FiveLevelStartFresh o p t u j ∧ FiveLevelStartSide (-o) p t f z ∧ FiveLevelStartFresh (-o) p t f z

theorem FiveLevelStartTwo.xf (H : FiveLevelStartTwo o p t u j f z) : o * p f 0 ≤ o * p t 0 := by have := H.out.le t; linarith

theorem FiveLevelStartTwo.all (H : FiveLevelStartTwo o p t u j f z) (k : Fin 5) : k = t ∨ k = u ∨ k = j ∨ k = f ∨ k = z := by
  by_contra h
  push Not at h
  have S := H.side
  have lt : ∀ {a b}, o * p a 0 < o * p b 0 → a ≠ b := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  exact fiveDepartureBound_six (lt S.xu).symm (lt S.xj).symm S.uj.symm H.ft (lt (H.xf.trans_lt S.xu)) (lt (H.xf.trans_lt S.xj)) H.zt (lt (H.xz.trans_lt S.xu)) (lt (H.xz.trans_lt S.xj)) H.zf
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- **The robot `j` between `t` and the end `u`** rests, or it sinks from the common level of `u` and of a robot on the other side. -/
theorem fiveLevelStart_inner (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (hu : Outer o p u) (top : ∀ i, p i 1 ≤ p t 1) (jt : j ≠ t) (ju : j ≠ u) (lj : p j 1 < p t 1)
    (xj : o * p t 0 ≤ o * p j 0) (ut : u ≠ t) (only1 : ∀ k, o * p t 0 < o * p k 0 → k = u ∨ k = j) (only2 : ∀ k, k ≠ t → o * p j 0 ≤ o * p k 0 → k = u ∨ k = j)
    (hw : ∃ w, w ≠ t ∧ o * p w 0 ≤ o * p t 0 ∧ o * p w 0 < o * p j 0) :
    q j = p j ∨ (FiveFirstPairSunk p j (q j) ∧ p j 1 = p u 1 ∧ ∃ a, a ≠ t ∧ o * p a 0 ≤ o * p t 0 ∧ p a 1 = p j 1) := by
  by_cases hk : j ∈ τ
  swap
  · exact Or.inl (T.R.idle j hk)
  have xju := hu.le j
  have lowl : ∀ {k l}, FiveLevelStartHides o p j k l → p l 1 < p t 1 := fun {k l} B => by
    rcases lt_trichotomy (p j 1) (p k 1) with h | h | h
    · exact (B.y1 h).2.trans_le (top k)
    · rw [B.y3 h]; exact lj
    · exact (B.y2 h).2.trans lj
  have st : SeesOpaque p j t := by
    by_contra h
    obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o h
    rcases xj.lt_or_eq with h1 | h1
    · obtain ⟨b1, b2⟩ := B.x2 h1
      rcases only1 l b1 with h | h
      · rw [h] at b2; linarith
      · exact B.li h
    · have b1 := B.x3 h1.symm
      have b2 := (B.y1 lj).1
      rcases only2 l B.lj b1.ge with h | h
      · rw [h] at b1 b2
        rcases hu j ju with h | ⟨-, h⟩ <;> linarith
      · exact B.li h
  have su : SeesOpaque p j u := by
    by_contra h
    obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o h
    have b1 : o * p j 0 ≤ o * p l 0 := by
      rcases xju.lt_or_eq with h1 | h1
      · exact (B.x1 h1).1.le
      · exact (B.x3 h1).ge
    rcases only2 l (fun h => by have := lowl B; rw [h] at this; exact lt_irrefl _ this) b1 with h | h
    · exact B.lj h
    · exact B.li h
  obtain ⟨w, wt, xw, xwj, sw⟩ : ∃ w, w ≠ t ∧ o * p w 0 ≤ o * p t 0 ∧ o * p w 0 < o * p j 0 ∧ SeesOpaque p j w := by
    obtain ⟨w, wt, xw, xwj⟩ := hw
    by_cases h : SeesOpaque p j w
    · exact ⟨w, wt, xw, xwj, h⟩
    obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o h
    obtain ⟨-, b2⟩ := B.x2 xwj
    refine ⟨l, fun h => by have := lowl B; rw [h] at this; exact lt_irrefl _ this, not_lt.1 fun h => ?_, b2, B.see⟩
    rcases only1 l h with h | h
    · rw [h] at b2; linarith
    · exact B.li h
  obtain ⟨n1, n2⟩ : ¬ Outer 1 p j ∧ ¬ Outer (-1) p j := by
    have h1 : ¬ Outer o p j := fun h => ju (outer_unique h hu)
    have h2 : ¬ Outer (-o) p j := fun h => by have := h.le w; linarith
    exact fiveFirstPair_sides ho h1 h2
  obtain ⟨a, b, V, hV⟩ := T.turn j hk n1 n2 o ho
  have bu := fiveGoal_hull_outer V hu ju.symm su
  rw [bu] at V hV
  have wj : w ≠ j := fun h => by rw [h] at xwj; exact lt_irrefl _ xwj
  have at' : a ≠ t := fun h => by
    rcases V.left w wj sw with h1 | ⟨h1, h2⟩
    · rw [h] at h1; linarith
    · rw [h] at h1 h2; exact wt (T.hp (P_ext h1 (le_antisymm (top w) h2)))
  rcases hV with ⟨h1, h2, h3⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h1, -, -, h⟩
  · refine Or.inr ⟨h1, h3, a, at', ?_, h2.symm⟩
    rcases V.left w wj sw with h | ⟨h, -⟩
    · linarith
    · rw [← h]; exact xw
  · have := h t jt.symm st; linarith
  · exact Or.inl h
  · rcases h t jt.symm st with h | h | h
    · exact absurd h.symm at'
    · exact absurd h.symm ut
    · have := top a; linarith

theorem FiveLevelStartSide.ut (S : FiveLevelStartSide o p t u j) : u ≠ t := fun h => by have := S.xu; rw [h] at this; exact lt_irrefl _ this
theorem FiveLevelStartSide.jt (S : FiveLevelStartSide o p t u j) : j ≠ t := fun h => by have := S.xj; rw [h] at this; exact lt_irrefl _ this

theorem FiveLevelStartSide.inner (S : FiveLevelStartSide o p t u j) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p t 1)
    (hw : ∃ w, w ≠ t ∧ o * p w 0 ≤ o * p t 0) :
    q j = p j ∨ (FiveFirstPairSunk p j (q j) ∧ p j 1 = p u 1 ∧ ∃ a, a ≠ t ∧ o * p a 0 ≤ o * p t 0 ∧ p a 1 = p j 1) :=
  fiveLevelStart_inner T ho S.out top S.jt S.uj.symm S.lj S.xj.le S.ut S.only (fun k _ h => S.only k (S.xj.trans_le h)) (hw.imp fun _ h => ⟨h.1, h.2, h.2.trans_lt S.xj⟩)

/-- **An end `u` that goes inside** has the partner `t`, and `j` is on its heir place. -/
theorem FiveLevelStartSide.goes (S : FiveLevelStartSide o p t u j) (ho : o = 1 ∨ o = -1) (hp : Function.Injective p) (top : ∀ i, p i 1 ≤ p t 1) (G : FiveGoalGo m o p u c i x) : c = t ∧ i = j := by
  have lu : p u 1 = p t 1 := le_antisymm (top u) (G.top t)
  have xc := G.xc
  have ct : c = t := by
    by_contra ct
    rcases lt_trichotomy (o * p c 0) (o * p t 0) with h | h | h
    · exact fiveGoal_level_block ho h S.xu (lu.symm.trans G.lc.symm) G.lc.symm (StageInside.sees_symm G.sc)
    · exact ct (hp (P_ext (by rcases ho with rfl | rfl <;> linarith) (G.lc.trans lu)))
    · rcases S.only c h with h | h
      · exact G.ce h
      · have := S.lj; rw [← h, G.lc, lu] at this; exact lt_irrefl _ this
  refine ⟨ct, ?_⟩
  have h1 := G.x1
  have h2 := G.x2
  rw [ct] at h1 xc
  exact (S.only i (by linarith)).resolve_left G.he

/-- With a robot `j` that is not deep the end does not go inside. -/
theorem FiveLevelStartSide.stays (S : FiveLevelStartSide o p t u j) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p t 1) (F : FiveLevelStartFresh o p t u j) :
    o * p u 0 ≤ o * q u 0 := by
  rcases fiveLevelStart_ways T ho S.out with h | ⟨c, i, G⟩
  · exact h
  exfalso
  obtain ⟨rfl, rfl⟩ := S.goes ho T.hp top G
  have hh := G.heir.2
  unfold fiveFarWidth at hh
  obtain ⟨-, -, s1⟩ := fiveFourWhole_cos G.hm
  have xu := S.xu
  have h2 := mul_lt_mul_of_pos_left s1 (show 0 < (o * p u 0 - o * p c 0) / 2 by linarith)
  have lu := G.lc
  rcases F with h | h <;> linarith

/-- **One round of a side whose end does not go inside.** -/
structure FiveLevelStartKept (o : ℝ) (τ : Set (Fin 5)) (p q : Config 5) (t u j : Fin 5) : Prop where
  out : Outer o q u
  lj : q j 1 ≤ p j 1
  fresh : q u 1 < p t 1 ∨ 3 * (p t 1 - q j 1) ≤ o * q u 0 - o * p t 0
  up : u ∈ τ → q j 1 ≤ q u 1
  up' : p j 1 ≤ p u 1 → q j 1 ≤ q u 1
  high : u ∈ τ → p j 1 ≤ p u 1 → q u 1 = p t 1
  high' : p u 1 = p t 1 → q u 1 = p t 1

theorem FiveLevelStartSide.kept (S : FiveLevelStartSide o p t u j) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p t 1)
    (hw : ∃ w, w ≠ t ∧ o * p w 0 ≤ o * p t 0) (F : FiveLevelStartFresh o p t u j) : FiveLevelStartKept o τ p q t u j := by
  have hx := S.stays T ho top F
  have hO := fiveLevelStart_outer T ho S.out hx
  have I := S.inner T ho top hw
  have lj := S.lj
  have xu := S.xu
  have xj := S.xj
  have xju := S.out.le j
  have h1 : q j 1 ≤ p j 1 := I.elim (fun h => by rw [h]) fun h => h.1.1.le
  have topq := fiveLevelStart_top T top
  by_cases lu : p u 1 = p t 1
  · have rest : q j = p j := I.resolve_right fun h => by have := h.2.1; linarith
    have hl := (fiveLevelStart_keep T ho S.out (fun i => by rw [lu]; exact top i) hx).trans lu
    have le : q j 1 ≤ q u 1 := by rw [rest, hl]; exact lj.le
    refine ⟨hO, h1, Or.inr ?_, fun _ => le, fun _ => le, fun _ _ => hl, fun _ => hl⟩
    rw [rest]
    rcases F with h | h <;> linarith
  have lu' := lt_of_le_of_ne (top u) lu
  by_cases hσ : u ∈ τ
  swap
  · have e := T.R.idle u hσ
    exact ⟨hO, h1, Or.inl (by rw [e]; exact lu'), fun h => absurd h hσ, fun h => by rw [e]; linarith, fun h => absurd h hσ, fun h => absurd h lu⟩
  have C := T.climb o u ho S.out hσ ⟨t, lu'⟩
  have suj : SeesOpaque p u j := by
    by_contra h
    obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o h
    have : o * p j 0 ≤ o * p l 0 := by
      rcases xju.lt_or_eq with h1 | h1
      · exact (B.x2 h1).1.le
      · rw [B.x3 h1.symm]; exact h1.le
    rcases S.only l (by linarith) with h | h
    · exact B.li h
    · exact B.lj h
  have le : q j 1 ≤ q u 1 := h1.trans (C.high j S.uj.symm suj)
  refine ⟨hO, h1, ?_, fun _ => le, fun _ => le, fun _ h => ?_, fun h => absurd h lu⟩
  · rcases (topq u).lt_or_eq with h | h
    · exact Or.inl h
    right
    obtain ⟨w, wu, sw, lw⟩ := C.who
    have jw : j ≠ w := fun h' => by rw [← h', h] at lw; linarith
    have h2 := C.two j w jw S.uj.symm wu suj sw u j (Or.inl rfl) (Or.inr suj)
    rw [h] at h2
    rcases I with h3 | ⟨h3, -⟩
    · rw [h3]; linarith
    · have := fiveLevelStart_down' ho h3 xj
      linarith
  · have see : SeesOpaque p u t := by
      by_contra h'
      obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o h'
      rcases S.only l (B.x2 xu).1 with h' | h'
      · exact B.li h'
      · have := (B.y1 lu').1
        rw [h'] at this; linarith
    exact le_antisymm (topq u) (C.high t S.ut.symm see)

/-- If `u` is on the level of `t`, `t` rests only when it is asleep. -/
theorem FiveLevelStartSide.asleep (S : FiveLevelStartSide o p t u j) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p t 1)
    (hf : Outer (-o) p f) (ft : f ≠ t) (lu : p u 1 = p t 1) (ht : q t = p t) : t ∉ τ := fun hσ => by
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho S.out hf S.ut.symm ft.symm
  refine fiveLevelStart_sinksNow T ho top n1 n2 hσ S.out S.ut ?_ lu ht
  by_contra h'
  obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o h'
  rcases S.only l (B.x1 S.xu).1 with h | h
  · exact B.lj h
  · have := B.y3 lu.symm
    rw [h] at this; linarith [S.lj]

theorem FiveLevelStartTwo.mid (H : FiveLevelStartTwo o p t u j f z) (ho : o = 1 ∨ o = -1) (kf : k ≠ f) (ku : k ≠ u) : ¬ Outer 1 p k ∧ ¬ Outer (-1) p k := fiveGoal_mid ho H.side.out H.out ku kf

/-- If the end `f` goes inside, its partner is `t` and `z` is on its heir place. -/
theorem FiveLevelStartTwo.goes (H : FiveLevelStartTwo o p t u j f z) (ho : o = 1 ∨ o = -1) (G : FiveGoalGo m (-o) p f c i x) :
    c = t ∧ i = z ∧ p f 1 = p t 1 ∧ FiveLevelStartSide (-o) p t f z := by
  have S := H.side
  have lf : p f 1 = p t 1 := le_antisymm (H.top f) (G.top t)
  have xt := fiveGoal_strict H.out (fun i => by rw [lf]; exact H.top i) H.ft.symm
  have xu := S.xu
  have xj := S.xj
  have xz := H.xz
  have h1 := G.x1
  have h2 := G.x2
  have xc := G.xc
  have ci : -o * p c 0 < -o * p i 0 := by linarith
  have ct : c = t := by
    rcases H.all c with h | h | h | h | h
    · exact h
    · exfalso; rw [h] at xc
      have hs := G.sc
      have hl := G.lc
      rw [h] at hs hl
      exact fiveGoal_level_block ho (by linarith) xu lf.symm hl hs
    · have := S.lj; rw [← h, G.lc, lf] at this; exact absurd this (lt_irrefl _)
    · exact absurd h G.ce
    · exfalso; rw [h] at ci
      rcases H.all i with h' | h' | h' | h' | h'
      · rw [h'] at ci; linarith
      · rw [h'] at ci; linarith
      · rw [h'] at ci; linarith
      · exact G.he h'
      · rw [h'] at ci; exact lt_irrefl _ ci
  rw [ct] at ci
  have iz : i = z := by
    rcases H.all i with h' | h' | h' | h' | h'
    · rw [h'] at ci; exact absurd ci (lt_irrefl _)
    · rw [h'] at ci; linarith
    · rw [h'] at ci; linarith
    · exact absurd h' G.he
    · exact h'
  have low := (fiveGoal_geo (o := o) (G)).low
  rw [iz] at low ci
  refine ⟨ct, iz, lf, H.out, H.zf.symm, xt, ci, by rw [← lf]; exact low, fun k hk => ?_⟩
  rcases H.all k with h | h | h | h | h
  · rw [h] at hk; exact absurd hk (lt_irrefl _)
  · rw [h] at hk; linarith
  · rw [h] at hk; linarith
  · exact Or.inl h
  · exact Or.inr h

/-- Who can be on the old top level after the round. -/
theorem FiveLevelStartTwo.lowq (H : FiveLevelStartTwo o p t u j f z) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (h1 : k ≠ f → k ≠ u → p k 1 = p t 1 → q k ≠ p k)
    (h2 : ¬ Outer o q k) (h3 : ¬ Outer (-o) q k) : q k 1 < p t 1 := by
  by_cases kf : k = f
  · rw [kf] at h3 ⊢
    rcases fiveLevelStart_ways T (fiveInside_neg ho) H.out with h | ⟨c, i, G⟩
    · exact absurd (fiveLevelStart_outer T (fiveInside_neg ho) H.out h) h3
    · exact (fiveLevelStart_dep G).trans_le (H.top f)
  by_cases ku : k = u
  · rw [ku] at h2 ⊢
    rcases fiveLevelStart_ways T ho H.side.out with h | ⟨c, i, G⟩
    · exact absurd (fiveLevelStart_outer T ho H.side.out h) h2
    · exact (fiveLevelStart_dep G).trans_le (H.top u)
  obtain ⟨n1, n2⟩ := H.mid ho kf ku
  rcases fiveLevelStart_stuck T H.top n1 n2 with h | h
  · rw [h]; exact lt_of_le_of_ne (H.top k) fun h' => h1 kf ku h' h
  · exact h

/-- **If `t` and all other top robots between the ends sink and an end stays on top**, only ends are on top. -/
theorem FiveLevelStartTwo.over (H : FiveLevelStartTwo o p t u j f z) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (ht : q t ≠ p t) (hz : p z 1 = p t 1 → q z ≠ p z)
    (h : (q u 1 = p t 1 ∧ o * p u 0 ≤ o * q u 0) ∨ (q f 1 = p t 1 ∧ -o * p f 0 ≤ -o * q f 0)) : FiveLevelStartOver q := by
  obtain ⟨v, hv⟩ := exists_outer T.hq f ho
  obtain ⟨g, hg⟩ := exists_outer T.hq f (fiveInside_neg ho)
  refine fiveLevelStart_over (L := p t 1) ho hv hg (fiveLevelStart_top T H.top) (fun k kv kg => H.lowq T ho (fun kf ku lk => ?_) (fun h => kv (outer_unique h hv)) fun h => kg (outer_unique h hg)) ?_
  · rcases H.all k with h | h | h | h | h
    · rw [h]; exact ht
    · exact absurd h ku
    · have := H.side.lj; rw [← h, lk] at this; exact absurd this (lt_irrefl _)
    · exact absurd h kf
    · rw [h] at lk ⊢; exact hz lk
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [outer_unique hv (fiveLevelStart_outer T ho H.side.out h2)]; exact h1
    · right; rw [outer_unique hg (fiveLevelStart_outer T (fiveInside_neg ho) H.out h2)]; exact h1

/-- **`z` stays on the top level and `t` sinks**: `f` is alone on its side of `z`. -/
theorem FiveLevelStartTwo.next (H : FiveLevelStartTwo o p t u j f z) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (ht : q t ≠ p t) (lz : p z 1 = p t 1) (hz : q z = p z) :
    FiveLevelStartOne o q z f := by
  have ho' := fiveInside_neg ho
  have S := H.side
  have xzt : o * p z 0 < o * p t 0 := lt_of_le_of_ne H.xz fun h => H.zt (T.hp (P_ext (by rcases ho with rfl | rfl <;> linarith) lz))
  have topz : ∀ i, p i 1 ≤ p z 1 := fun i => by rw [lz]; exact H.top i
  have xz : ∀ k, k ≠ z → k ≠ f → o * p z 0 < o * p k 0 := fun k kz kf => by
    rcases H.all k with h | h | h | h | h
    · rw [h]; exact xzt
    · rw [h]; exact xzt.trans S.xu
    · rw [h]; exact xzt.trans S.xj
    · exact absurd h kf
    · exact absurd h kz
  obtain ⟨f1, -, -⟩ := fiveLevelStart_free T ho H.out H.zf topz xz
  have hO := fiveLevelStart_outer T ho' H.out f1
  refine ⟨H.zf, hO, fun k kz kf => ?_, fun k => ?_, fun k kz kf nk => ?_⟩
  · rw [hz]; exact fiveLevelStart_right T ho H.out topz kf (xz k kz kf)
  · rw [hz]; exact fiveLevelStart_top T topz k
  · rw [hz, lz]
    refine H.lowq T ho (fun _ ku lk => ?_) nk fun h => kf (outer_unique h hO)
    rcases H.all k with h | h | h | h | h
    · rw [h]; exact ht
    · exact absurd h ku
    · have := S.lj; rw [← h, lk] at this; exact absurd this (lt_irrefl _)
    · exact absurd h kf
    · exact absurd h kz

/-- **A top robot `z` that sinks** sees the end `f` on its level, and `f` stays there. -/
theorem FiveLevelStartTwo.sunk (H : FiveLevelStartTwo o p t u j f z) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (lz : p z 1 = p t 1) (hz : q z ≠ p z) :
    q f 1 = p t 1 ∧ -o * p f 0 ≤ -o * q f 0 := by
  have ho' := fiveInside_neg ho
  have S := H.side
  have xzt : o * p z 0 < o * p t 0 := lt_of_le_of_ne H.xz fun h => H.zt (T.hp (P_ext (by rcases ho with rfl | rfl <;> linarith) lz))
  have topz : ∀ i, p i 1 ≤ p z 1 := fun i => by rw [lz]; exact H.top i
  have zu : z ≠ u := fun h => by have := H.xz; rw [h] at this; linarith [S.xu]
  obtain ⟨n1, n2⟩ := H.mid ho H.zf zu
  obtain ⟨-, -, -, a, b, V, hV⟩ := fiveLevelStart_sinks T ho topz n1 n2 hz
  have xf : o * p f 0 ≤ o * p z 0 := by have := H.out.le z; linarith
  -- `z` sees somebody on the side `o` of `t`
  obtain ⟨w, sw, xw, wz⟩ : ∃ w, SeesOpaque p z w ∧ o * p t 0 < o * p w 0 ∧ w ≠ z := by
    by_cases h : SeesOpaque p z j
    · exact ⟨j, h, S.xj, fun h => by have := H.xz; rw [← h] at this; linarith [S.xj]⟩
    obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o h
    have b1 := (B.x1 (xzt.trans S.xj)).1
    have b2 := (B.y2 (by rw [lz]; exact S.lj)).2
    refine ⟨l, B.see, ?_, B.li⟩
    rcases H.all l with h | h | h | h | h
    · rw [h, lz] at b2; exact absurd b2 (lt_irrefl _)
    · rw [h]; exact S.xu
    · exact absurd h B.lj
    · rw [h] at b1; linarith
    · exact absurd h B.li
  have xb : o * p t 0 < o * p b 0 := by
    rcases V.right w wz sw with h | ⟨h, -⟩
    · linarith
    · rw [← h]; exact xw
  have nb : p b 1 ≠ p z 1 := fun h => by
    rcases S.only b xb with h' | h'
    · have := V.sb
      rw [h'] at this h
      exact fiveGoal_level_block ho xzt S.xu lz.symm h this
    · have := S.lj; rw [← h', h, lz] at this; exact lt_irrefl _ this
  have la := hV.resolve_right nb
  have af : a = f := by
    by_contra af
    have xa : o * p a 0 < o * p z 0 := by
      have h1 : o * p a 0 ≤ o * p z 0 := by
        by_contra h
        have h := not_le.1 h
        have sf : SeesOpaque p z f := by
          by_contra h'
          obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o h'
          have hle : o * p l 0 ≤ o * p z 0 ∧ (o * p f 0 = o * p z 0 → o * p l 0 = o * p z 0) := by
            rcases xf.lt_or_eq with h | h
            · exact ⟨(B.x2 h).2.le, fun h' => absurd h' h.ne⟩
            · exact ⟨(B.x3 h.symm).le, fun _ => B.x3 h.symm⟩
          rcases H.all l with h | h | h | h | h
          · rw [h] at hle; linarith [hle.1]
          · rw [h] at hle; linarith [hle.1, S.xu]
          · rw [h] at hle; linarith [hle.1, S.xj]
          · exact B.lj h
          · exact B.li h
        rcases V.left f H.zf.symm sf with h' | ⟨h', -⟩
        · linarith
        · rw [h'] at xf; linarith
      exact lt_of_le_of_ne h1 fun h => V.na (T.hp (P_ext (by rcases ho with rfl | rfl <;> linarith) la))
    rcases H.all a with h | h | h | h | h
    · rw [h] at xa; linarith
    · rw [h] at xa; linarith [S.xu]
    · rw [h] at xa; linarith [S.xj]
    · exact af h
    · exact V.na h
  rw [af, lz] at la
  have hx : -o * p f 0 ≤ -o * q f 0 := by
    rcases fiveLevelStart_ways T ho' H.out with h | ⟨c, i, G⟩
    · exact h
    · have := (H.goes ho G).2.2.2.lj
      rw [lz] at this; exact absurd this (lt_irrefl _)
  exact ⟨(fiveLevelStart_keep T ho' H.out (fun i => by rw [la]; exact H.top i) hx).trans la, hx⟩

end Two

/-! ## The round in which an end goes inside, and the step with two robots on each side -/

section Step

variable {m : ℕ} {p q : Config 5} {o : ℝ} {a b c f i j k t u z : Fin 5} {τ : Set (Fin 5)} {x : P}

theorem FiveLevelStartTwo.flip (H : FiveLevelStartTwo o p t u j f z) (S : FiveLevelStartSide (-o) p t f z) : FiveLevelStartTwo (-o) p t f z u j :=
  ⟨S, H.top, H.side.ut, H.side.jt, H.side.uj.symm, by rw [neg_neg]; exact H.side.out, by linarith [H.side.xj]⟩

theorem FiveLevelStartTwo.otherside (H : FiveLevelStartTwo o p t u j f z) : ∃ w, w ≠ t ∧ o * p w 0 ≤ o * p t 0 := ⟨z, H.zt, H.xz⟩
theorem FiveLevelStartTwo.otherside' (H : FiveLevelStartTwo o p t u j f z) : ∃ w, w ≠ t ∧ -o * p w 0 ≤ -o * p t 0 := ⟨j, H.side.jt, by linarith [H.side.xj]⟩

/-- **After the end `u` went inside**: `j` is the new end, `u` is between `t` and `j`, and both are lower than `t`, also when `t` sinks. -/
structure FiveLevelStartGone (o : ℝ) (p q : Config 5) (t u j : Fin 5) : Prop where
  rest : q j = p j
  xu : o * q t 0 < o * q u 0
  uj : o * q u 0 < o * q j 0
  lu : q u 1 < q t 1
  lj : q j 1 < q t 1
  xt : o * p t 0 < o * q u 0

theorem FiveLevelStartSide.gone (S : FiveLevelStartSide o p t u j) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p t 1)
    (hw : ∃ w, w ≠ t ∧ o * p w 0 ≤ o * p t 0) (G : FiveGoalGo m o p u c i (q u)) (ht : q t = p t ∨ FiveFirstPairSunk p t (q t)) : FiveLevelStartGone o p q t u j := by
  obtain ⟨rfl, rfl⟩ := S.goes ho T.hp top G
  have lu : p u 1 = p c 1 := G.lc.symm
  have lj := S.lj
  have xj := S.xj
  have rest : q i = p i := (S.inner T ho top hw).resolve_right fun h => by have := h.2.1; linarith
  obtain ⟨c0, c1, s1⟩ := fiveFourWhole_cos G.hm
  obtain ⟨g1, g2⟩ := G.heir
  unfold fiveFarWidth at g1 g2
  have hW : 0 < o * p u 0 - o * p c 0 := by linarith [G.xc]
  have k1 := mul_lt_mul_of_pos_left c1 hW
  have k2 := mul_lt_mul_of_pos_left s1 hW
  have x1 := G.x1
  have x2 := G.x2
  have dep := G.dep
  have key : o * q c 0 - o * p c 0 < (o * p i 0 - o * p c 0) / 3 ∧ p c 1 - q c 1 < (o * p i 0 - o * p c 0) / 3 := by
    rcases ht with h | h
    · rw [h]; constructor <;> linarith
    · exact ⟨(fiveGoal_sunk ho h xj).1, (fiveGoal_sunk ho h xj).2.2⟩
  obtain ⟨n1, n2⟩ := key
  refine ⟨rest, by linarith, by rw [rest]; exact x2, by linarith, by rw [rest]; linarith, by linarith⟩

/-- The side after the end went inside. -/
theorem FiveLevelStartGone.side (K : FiveLevelStartGone o p q t u j) (uj : u ≠ j) (oth : ∀ k, k ≠ u → k ≠ j → o * q k 0 ≤ o * q t 0) : FiveLevelStartSide o q t j u := by
  have h1 := K.xu
  have h2 := K.uj
  refine ⟨fun k kj => Or.inl ?_, uj.symm, by linarith, h1, K.lu, fun k hk => ?_⟩
  · by_cases ku : k = u
    · rw [ku]; exact h2
    · have := oth k ku kj; linarith
  · by_contra h
    push Not at h
    have := oth k h.2 h.1; linarith

/-- The side after a round in which `t` rests and the end does not go inside. -/
theorem FiveLevelStartSide.next (S : FiveLevelStartSide o p t u j) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p t 1) (hf : Outer (-o) p f) (jf : j ≠ f)
    (K : FiveLevelStartKept o τ p q t u j) (hx : o * p u 0 ≤ o * q u 0) (ht : q t = p t) (oth : ∀ k, k ≠ u → k ≠ j → o * q k 0 ≤ o * p t 0) :
    FiveLevelStartSide o q t u j ∧ FiveLevelStartFresh o q t u j := by
  have xu := S.xu
  have hj := fiveLevelStart_right T ho hf top jf S.xj
  refine ⟨⟨K.out, S.uj, by rw [ht]; linarith, by rw [ht]; exact hj, by rw [ht]; exact K.lj.trans_lt S.lj, fun k hk => ?_⟩, ?_⟩
  · by_contra h
    push Not at h
    have := oth k h.1 h.2
    rw [ht] at hk; linarith
  · unfold FiveLevelStartFresh; rw [ht]; exact K.fresh

theorem FiveLevelStartTwo.fx (H : FiveLevelStartTwo o p t u j f z) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) : o * q f 0 ≤ o * p t 0 := by
  have h0 := H.xf
  rcases fiveLevelStart_ways T (fiveInside_neg ho) H.out with h | ⟨c, i, G⟩
  · linarith
  · obtain ⟨rfl, rfl, -, S⟩ := H.goes ho G
    linarith [G.x1, G.xc]

/-- The inner robot of the side `-o` rests, or it sinks from the level of `f`. -/
theorem FiveLevelStartTwo.innerz (H : FiveLevelStartTwo o p t u j f z) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (lz : p z 1 < p t 1) :
    q z = p z ∨ (FiveFirstPairSunk p z (q z) ∧ p z 1 = p f 1) := by
  have S := H.side
  have xz := H.xz
  have only : ∀ k, k ≠ t → -o * p t 0 ≤ -o * p k 0 → k = f ∨ k = z := fun k kt hk => by
    rcases H.all k with h | h | h | h | h
    · exact absurd h kt
    · rw [h] at hk; linarith [S.xu]
    · rw [h] at hk; linarith [S.xj]
    · exact Or.inl h
    · exact Or.inr h
  exact (fiveLevelStart_inner T (fiveInside_neg ho) H.out H.top H.zt H.zf lz (by linarith) H.ft
    (fun k hk => only k (fun h => by rw [h] at hk; exact lt_irrefl _ hk) hk.le) (fun k kt hk => only k kt (by linarith))
    ⟨j, S.jt, by linarith [S.xj], by linarith [S.xj]⟩).imp id fun h => ⟨h.1, h.2.1⟩

/-- **A round in which `t` rests**, with the side `o` known after it. -/
theorem FiveLevelStartTwo.rest (H : FiveLevelStartTwo o p t u j f z) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (ht : q t = p t) (S : FiveLevelStartSide o q t a b)
    (all : ∀ k, k = t ∨ k = a ∨ k = b ∨ k = f ∨ k = z) :
    FiveLevelStartOne o q t f ∨ (-o * p f 0 ≤ -o * q f 0 ∧ FiveLevelStartTwo o q t a b f z) ∨
      (¬ FiveLevelStartFresh (-o) p t f z ∧ FiveLevelStartTwo o q t a b z f ∧ FiveLevelStartSide (-o) q t z f ∧ FiveLevelStartFresh (-o) q t z f) := by
  have ho' := fiveInside_neg ho
  have topq : ∀ k, q k 1 ≤ q t 1 := fun k => by rw [ht]; exact fiveLevelStart_top T H.top k
  have xu := S.xu
  have xj := S.xj
  have fx := H.fx T ho
  rw [← ht] at fx
  have zu : z ≠ u := fun h => by have := H.xz; rw [h] at this; linarith [H.side.xu]
  rcases fiveLevelStart_ways T ho' H.out with h | ⟨c, i, G⟩
  · have outf := fiveLevelStart_outer T ho' H.out h
    by_cases xz : o * q z 0 ≤ o * q t 0
    · exact Or.inr (Or.inl ⟨h, S, topq, H.ft, H.zt, H.zf, outf, xz⟩)
    left
    have xz := not_le.1 xz
    have tie : p z 1 < p t 1 := by
      refine lt_of_le_of_ne (H.top z) fun h' => ?_
      have xzt : o * p z 0 < o * p t 0 := lt_of_le_of_ne H.xz fun h => H.zt (T.hp (P_ext (by rcases ho with rfl | rfl <;> linarith) h'))
      have := fiveLevelStart_left T ho H.side.out H.top zu xzt
      rw [ht] at xz; linarith
    refine ⟨H.ft.symm, outf, fun k kt kf => ?_, topq, fun k kt kf nk => ?_⟩
    · rcases all k with h | h | h | h | h
      · exact absurd h kt
      · rw [h]; exact xu
      · rw [h]; exact xj
      · exact absurd h kf
      · rw [h]; exact xz
    · rcases all k with h | h | h | h | h
      · exact absurd h kt
      · rw [h] at nk; exact absurd S.out nk
      · rw [h]; exact S.lj
      · exact absurd h kf
      · rw [h, ht]
        obtain ⟨n1, n2⟩ := H.mid ho H.zf zu
        rcases fiveLevelStart_stuck T H.top n1 n2 with h | h
        · rw [h]; exact tie
        · exact h
  · right; right
    obtain ⟨-, -, -, S'⟩ := H.goes ho G
    have K := S'.gone T ho' H.top H.otherside' G (Or.inl ht)
    have h1 := K.xu
    have h2 := K.uj
    have hS := K.side H.zf.symm fun k kf kz => by
      rcases all k with h | h | h | h | h
      · rw [h]
      · rw [h]; linarith
      · rw [h]; linarith
      · exact absurd h kf
      · exact absurd h kz
    refine ⟨fun F => ?_, ⟨S, topq, H.zt, H.ft, H.zf.symm, hS.out, by linarith⟩, hS, Or.inl K.lj⟩
    have := S'.stays T ho' H.top F
    linarith [G.x2, S'.out.le i, (H.goes ho G).2.1 ▸ S'.out.le z, mul_comm o (p f 0), (fiveGoal_geo G).h1, (fiveGoal_geo G).wide, G.xc]

/-- A top robot sees the inner robot of a side. -/
theorem FiveLevelStartSide.sees (S : FiveLevelStartSide o p t u j) (hp : Function.Injective p) : SeesOpaque p t j := by
  by_contra h
  obtain ⟨l, B⟩ := fiveLevelStart_hides hp o h
  obtain ⟨h1, h2⟩ := B.x1 S.xj
  rcases S.only l h1 with h | h
  · rw [h] at h2; linarith [S.out.le j]
  · exact B.lj h

theorem FiveLevelStartTwo.sees (H : FiveLevelStartTwo o p t u j f z) (hp : Function.Injective p) (lz : p z 1 < p t 1) : SeesOpaque p t z := by
  by_contra h
  obtain ⟨l, B⟩ := fiveLevelStart_hides hp o h
  have S := H.side
  have hf := H.out z H.zf
  have xz : o * p l 0 ≤ o * p t 0 ∧ (l = f → False) := by
    rcases H.xz.lt_or_eq with h | h
    · obtain ⟨h1, h2⟩ := B.x2 h
      refine ⟨h2.le, fun h => ?_⟩
      rw [h] at h1
      have := H.out.le z; linarith
    · have h1 := B.x3 h.symm
      refine ⟨h1.le, fun h' => ?_⟩
      have h2 := (B.y2 lz).1
      rw [h'] at h1 h2
      rcases hf with h3 | ⟨-, h3⟩ <;> linarith
  rcases H.all l with h | h | h | h | h
  · exact B.li h
  · rw [h] at xz; linarith [xz.1, S.xu]
  · rw [h] at xz; linarith [xz.1, S.xj]
  · exact xz.2 h
  · exact B.lj h

/-- **`t` sinks to the highest place, the end `u` was low and does not come to its level.** -/
theorem FiveLevelStartSide.freshSink (S : FiveLevelStartSide o p t u j) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p t 1)
    (hw : ∃ w, w ≠ t ∧ o * p w 0 ≤ o * p t 0) (lt : q t 1 < p t 1) (good : ∀ k, k ≠ t → SeesOpaque p t k → p k 1 ≠ q t 1) (lu : p u 1 < p t 1) (hj : q j 1 < q t 1) (hu : q u 1 ≤ q t 1)
    (oth : ∀ k, k ≠ t → k ≠ u → k ≠ j → p k 1 ≠ q t 1) : FiveLevelStartFresh o q t u j := by
  refine Or.inl (lt_of_le_of_ne hu fun e => ?_)
  by_cases hσ : u ∈ τ
  · obtain ⟨w, wu, -, lw⟩ := (T.climb o u ho S.out hσ ⟨t, lu⟩).who
    rw [e] at lw
    by_cases wt : w = t
    · rw [wt] at lw; linarith
    by_cases wj : w = j
    · exact good j S.jt (S.sees T.hp) (by rw [← wj]; exact lw.symm)
    · exact oth w wt wu wj lw.symm
  · have r := T.R.idle u hσ
    by_cases su : SeesOpaque p t u
    · exact good u S.ut su (by rw [← r]; exact e)
    obtain ⟨l, B⟩ := fiveLevelStart_hides T.hp o su
    have lj := (S.only l (B.x1 S.xu).1).resolve_left B.lj
    have h1 := (B.y2 lu).1
    rw [lj] at h1
    rcases S.inner T ho top hw with h | h
    · rw [h] at hj; rw [r] at e; linarith
    · linarith [h.2.1]

/-- **The round in which the end `u` goes inside.** -/
theorem FiveLevelStartTwo.start (H : FiveLevelStartTwo o p t u j f z) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) (G : FiveGoalGo m o p u c i (q u)) :
    FiveLevelStartOver q ∨ (∃ o t f, (o = 1 ∨ o = -1) ∧ FiveLevelStartOne o q t f) ∨
      ∃ f' z', FiveLevelStartTwo o q t j u f' z' ∧ FiveLevelStartFresh o q t j u ∧
        (FiveLevelStartSide (-o) p t f z → FiveLevelStartFresh (-o) p t f z → FiveLevelStartSide (-o) q t f' z' ∧ FiveLevelStartFresh (-o) q t f' z') := by
  have ho' := fiveInside_neg ho
  have S := H.side
  have xj := S.xj
  have lu : p u 1 = p t 1 := le_antisymm (H.top u) (G.top t)
  have zu : z ≠ u := fun h => by have := H.xz; rw [h] at this; linarith [S.xu]
  have uf : u ≠ f := fun h => by have := H.xf; rw [← h] at this; linarith [S.xu]
  have fx := H.fx T ho
  obtain ⟨n1, n2⟩ := H.mid ho H.ft.symm S.ut.symm
  by_cases ht : q t = p t
  · have K := S.gone T ho H.top H.otherside G (Or.inl ht)
    have k1 := K.xu
    have k2 := K.uj
    -- the side `o` in the order `t`, `u`, `j`; `z` may come over the column of `t`, but not to `j`
    have xz3 : o * q z 0 < o * q j 0 := by
      rw [K.rest]
      rcases H.xz.lt_or_eq with h | h
      · have := fiveLevelStart_left T ho S.out H.top zu h; linarith
      · have lz : p z 1 < p t 1 := lt_of_le_of_ne (H.top z) fun h' => H.zt (T.hp (P_ext (by rcases ho with rfl | rfl <;> linarith) h'))
        rcases H.innerz T ho lz with h' | ⟨h', -⟩
        · rw [h']; linarith
        · have := (fiveLevelStart_near ho (fiveLevelStart_brief h') (k := j) (by linarith)).1; linarith
    by_cases xz : o * q z 0 ≤ o * q t 0
    · have hS := K.side S.uj fun k ku kj => by
        rcases H.all k with h | h | h | h | h
        · rw [h]
        · exact absurd h ku
        · exact absurd h kj
        · rw [h, ht]; exact fx
        · rw [h]; exact xz
      rcases H.rest T ho ht hS (fun k => by rcases H.all k with h | h | h | h | h <;> simp [h]) with h | ⟨h, h'⟩ | ⟨h, h', h1, h2⟩
      · exact Or.inr (Or.inl ⟨o, t, f, ho, h⟩)
      · refine Or.inr (Or.inr ⟨f, z, h', Or.inl K.lj, fun S' F' => ?_⟩)
        refine S'.next T ho' H.top (f := u) (by rw [neg_neg]; exact S.out) zu (S'.kept T ho' H.top H.otherside' F') h ht fun k kf kz => ?_
        rcases H.all k with h | h | h | h | h
        · rw [h, ht]
        · rw [h]; rw [ht] at k1; linarith
        · rw [h]; rw [ht] at k1; linarith
        · exact absurd h kf
        · exact absurd h kz
      · exact Or.inr (Or.inr ⟨z, f, h', Or.inl K.lj, fun _ F' => absurd F' h⟩)
    · have xz := not_le.1 xz
      refine Or.inr (Or.inl ⟨o, t, f, ho, H.ft.symm, ?_, fun k kt kf => ?_, fun k => by rw [ht]; exact fiveLevelStart_top T H.top k, fun k kt kf nk => ?_⟩)
      · rcases fiveLevelStart_ways T ho' H.out with h | ⟨c, i, G'⟩
        · exact fiveLevelStart_outer T ho' H.out h
        · have := fiveLevelStart_left T ho S.out H.top zu (by linarith [(H.goes ho G').2.2.2.xj])
          rw [ht] at xz; linarith
      · rcases H.all k with h | h | h | h | h
        · exact absurd h kt
        · rw [h]; exact k1
        · rw [h]; linarith
        · exact absurd h kf
        · rw [h]; exact xz
      · rcases H.all k with h | h | h | h | h
        · exact absurd h kt
        · rw [h]; exact K.lu
        · rw [h]; exact K.lj
        · exact absurd h kf
        · rw [h] at nk ⊢
          rw [ht]
          refine lt_of_le_of_ne (fiveLevelStart_top T H.top z) fun h' => ?_
          obtain ⟨a1, a2⟩ := H.mid ho H.zf zu
          rcases fiveLevelStart_stuck T H.top a1 a2 with h1 | h1
          · rw [h1] at h' xz
            rw [ht] at xz; linarith [H.xz]
          · linarith
  obtain ⟨-, K0, good, -⟩ := fiveLevelStart_sinks T ho H.top n1 n2 ht
  by_cases lz : p z 1 = p t 1
  · by_cases hz : q z = p z
    · exact Or.inr (Or.inl ⟨o, z, f, ho, H.next T ho ht lz hz⟩)
    · exact Or.inl (H.over T ho ht (fun _ => hz) (Or.inr (H.sunk T ho lz hz)))
  have lz := lt_of_le_of_ne (H.top z) lz
  have K := S.gone T ho H.top H.otherside G (Or.inr K0)
  have k1 := K.xu
  have k2 := K.uj
  rcases fiveLevelStart_ways T ho' H.out with h | ⟨c', i', G'⟩
  swap
  · obtain ⟨-, -, -, S'⟩ := H.goes ho G'
    have K' := S'.gone T ho' H.top H.otherside' G' (Or.inr K0)
    have k1' := K'.xu
    have k2' := K'.uj
    have hS := K.side S.uj fun k ku kj => by
      rcases H.all k with h | h | h | h | h
      · rw [h]
      · exact absurd h ku
      · exact absurd h kj
      · rw [h]; linarith
      · rw [h]; linarith
    have hS' := K'.side H.zf.symm fun k kf kz => by
      rcases H.all k with h | h | h | h | h
      · rw [h]
      · rw [h]; linarith
      · rw [h]; linarith
      · exact absurd h kf
      · exact absurd h kz
    refine Or.inr (Or.inr ⟨z, f, ⟨hS, fun k => ?_, H.zt, H.ft, H.zf.symm, hS'.out, by linarith⟩, Or.inl K.lj, fun _ _ => ⟨hS', Or.inl K'.lj⟩⟩)
    rcases H.all k with h | h | h | h | h <;> rw [h]
    · exact K.lu.le
    · exact K.lj.le
    · exact K'.lu.le
    · exact K'.lj.le
  have outf := fiveLevelStart_outer T ho' H.out h
  by_cases lf : p f 1 = p t 1
  · exact Or.inl (H.over T ho ht (fun h => absurd h lz.ne) (Or.inr ⟨(fiveLevelStart_keep T ho' H.out (fun i => by rw [lf]; exact H.top i) h).trans lf, h⟩))
  have lf := lt_of_le_of_ne (H.top f) lf
  have I := H.innerz T ho lz
  have sz := H.sees T.hp lz
  obtain ⟨g1, g2⟩ := good z H.zt sz
  have zf : q z ≠ p z → q z 1 < q f 1 := fun hz => by
    obtain ⟨h1, h2⟩ := I.resolve_left hz
    have h3 := h1.1
    by_cases hσ : f ∈ τ
    · have := (T.climb (-o) f ho' H.out hσ ⟨t, lf⟩).up; linarith
    · rw [T.R.idle f hσ]; linarith
  -- the columns: `t` stays right of `z` and `f` if it was there
  have xzt : o * p z 0 < o * p t 0 → o * q z 0 < o * q t 0 := fun hx => by
    have h1 := (fiveLevelStart_near' ho (fiveLevelStart_brief K0) hx).2
    rcases I with h2 | ⟨h2, -⟩
    · rw [h2]; linarith
    · have := (fiveLevelStart_near ho (fiveLevelStart_brief h2) hx).1; linarith
  have xfz : o * p f 0 ≤ o * p z 0 := by have := H.out.le z; linarith
  have right : ∀ k, k = u ∨ k = j → o * q t 0 < o * q k 0 ∧ q k 1 < q t 1 := fun k hk => by
    rcases hk with h | h <;> rw [h]
    · exact ⟨k1, K.lu⟩
    · exact ⟨by linarith, K.lj⟩
  have xft : o * q f 0 ≤ o * q t 0 := by
    rcases H.xf.lt_or_eq with hx | hx
    · have h1 := (fiveLevelStart_near' ho (fiveLevelStart_brief K0) hx).2
      linarith
    · -- `f` in the column of `t`: then `z` is there too, above `f`, and `t` does not go left
      by_contra h9
      have h9 := not_le.1 h9
      have := outf.le t
      linarith
  have outj : Outer o q j := fun k kj => Or.inl (by
    rcases H.all k with h | h | h | h | h
    · rw [h]; linarith
    · rw [h]; exact k2
    · exact absurd h kj
    · rw [h]; linarith
    · rw [h]
      rcases H.xz.lt_or_eq with hx | hx
      · linarith [xzt hx]
      · rw [K.rest]
        rcases I with h2 | ⟨h2, -⟩
        · rw [h2]; linarith
        · have := (fiveLevelStart_near ho (fiveLevelStart_brief h2) (k := j) (by linarith)).1; linarith)
  by_cases A : q t 1 < q f 1 ∧ q z 1 < q f 1
  · refine Or.inl (fiveLevelStart_over (L := q f 1) ho outj outf (fun k => ?_) (fun k kj kf => ?_) (Or.inr rfl))
    · rcases H.all k with h | h | h | h | h <;> rw [h]
      · exact A.1.le
      · linarith [K.lu, A.1]
      · linarith [K.lj, A.1]
      · exact A.2.le
    · rcases H.all k with h | h | h | h | h
      · rw [h]; exact A.1
      · rw [h]; linarith [K.lu, A.1]
      · exact absurd h kj
      · exact absurd h kf
      · rw [h]; exact A.2
  by_cases B : q t 1 ≤ q z 1
  · have fz : q f 1 ≤ q z 1 := by
      by_contra h'
      have h' := not_le.1 h'
      exact A ⟨by linarith, h'⟩
    have rz : q z = p z := by
      by_contra h'
      linarith [zf h']
    have tz : q t 1 < q z 1 := lt_of_le_of_ne B fun h' => g1 (by rw [← rz]; exact h'.symm)
    have hx : o * p z 0 < o * p t 0 := lt_of_le_of_ne H.xz fun h' => by
      have := g2 (by rcases ho with rfl | rfl <;> linarith)
      rw [rz] at tz; linarith
    have h1 := xzt hx
    refine Or.inr (Or.inl ⟨o, z, f, ho, H.zf, outf, fun k kz kf => ?_, fun k => ?_, fun k kz kf nk => ?_⟩)
    · rcases H.all k with h | h | h | h | h
      · rw [h]; exact h1
      · exact h1.trans (right k (Or.inl h)).1
      · exact h1.trans (right k (Or.inr h)).1
      · exact absurd h kf
      · exact absurd h kz
    · rcases H.all k with h | h | h | h | h
      · rw [h]; exact B
      · exact ((right k (Or.inl h)).2.trans tz).le
      · exact ((right k (Or.inr h)).2.trans tz).le
      · rw [h]; exact fz
      · rw [h]
    · rcases H.all k with h | h | h | h | h
      · rw [h]; exact tz
      · exact (right k (Or.inl h)).2.trans tz
      · exact (right k (Or.inr h)).2.trans tz
      · exact absurd h kf
      · exact absurd h kz
  have B := not_le.1 B
  have ft : q f 1 ≤ q t 1 := by
    by_contra h'
    have h' := not_le.1 h'
    exact A ⟨h', by linarith⟩
  have topq : ∀ k, q k 1 ≤ q t 1 := fun k => by
    rcases H.all k with h | h | h | h | h
    · rw [h]
    · exact (right k (Or.inl h)).2.le
    · exact (right k (Or.inr h)).2.le
    · rw [h]; exact ft
    · rw [h]; exact B.le
  by_cases xz : o * q z 0 ≤ o * q t 0
  · have hS := K.side S.uj fun k ku kj => by
      rcases H.all k with h | h | h | h | h
      · rw [h]
      · exact absurd h ku
      · exact absurd h kj
      · rw [h]; exact xft
      · rw [h]; exact xz
    refine Or.inr (Or.inr ⟨f, z, ⟨hS, topq, H.ft, H.zt, H.zf, outf, xz⟩, Or.inl K.lj, fun S' _ => ⟨?_, ?_⟩⟩)
    · have h1 := xzt (by linarith [S'.xj])
      have h2 := outf.le z
      refine ⟨outf, H.zf.symm, by linarith, by linarith, B, fun k hk => ?_⟩
      rcases H.all k with h | h | h | h | h
      · rw [h] at hk; exact absurd hk (lt_irrefl _)
      · linarith [(right k (Or.inl h)).1]
      · linarith [(right k (Or.inr h)).1]
      · exact Or.inl h
      · exact Or.inr h
    · refine S'.freshSink T ho' H.top H.otherside' K0.1 (fun k h1 h2 => (good k h1 h2).1) lf B ft fun k kt kf kz h' => ?_
      rcases H.all k with h | h | h | h | h
      · exact kt h
      · rw [h, lu] at h'; linarith [K0.1]
      · have := K.lj
        rw [K.rest, ← h] at this; linarith
      · exact kf h
      · exact kz h
  · have xz := not_le.1 xz
    refine Or.inr (Or.inl ⟨o, t, f, ho, H.ft.symm, outf, fun k kt kf => ?_, topq, fun k kt kf nk => ?_⟩)
    · rcases H.all k with h | h | h | h | h
      · exact absurd h kt
      · exact (right k (Or.inl h)).1
      · exact (right k (Or.inr h)).1
      · exact absurd h kf
      · rw [h]; exact xz
    · rcases H.all k with h | h | h | h | h
      · exact absurd h kt
      · exact (right k (Or.inl h)).2
      · exact (right k (Or.inr h)).2
      · exact absurd h kf
      · rw [h]; exact B

/-- **What a round without a change of the names brings.** -/
structure FiveLevelStartFlag (τ : Set (Fin 5)) (p q : Config 5) (t u j : Fin 5) : Prop where
  up : u ∈ τ → q j 1 ≤ q u 1
  keep : p j 1 ≤ p u 1 → q j 1 ≤ q u 1
  high : u ∈ τ → p j 1 ≤ p u 1 → q u 1 = q t 1
  stay : p u 1 = p t 1 → q u 1 = q t 1 ∧ t ∉ τ

/-- **One round with two robots on each side of `t`**, when the end `u` cannot go inside. -/
theorem FiveLevelStartTwo.step (H : FiveLevelStartTwo o p t u j f z) (F : FiveLevelStartFresh o p t u j) (T : FiveLevelStartStep m τ p q) (ho : o = 1 ∨ o = -1) :
    FiveLevelStartOver q ∨ (∃ o t f, (o = 1 ∨ o = -1) ∧ FiveLevelStartOne o q t f) ∨
      (FiveLevelStartTwo o q t u j f z ∧ FiveLevelStartFresh o q t u j ∧ FiveLevelStartFlag τ p q t u j ∧
        (FiveLevelStartSide (-o) p t f z ∧ FiveLevelStartFresh (-o) p t f z → FiveLevelStartSide (-o) q t f z ∧ FiveLevelStartFresh (-o) q t f z)) ∨
      (¬ (FiveLevelStartSide (-o) p t f z ∧ FiveLevelStartFresh (-o) p t f z) ∧ ∃ o t u j f z, (o = 1 ∨ o = -1) ∧ FiveLevelStartBoth o q t u j f z) := by
  have ho' := fiveInside_neg ho
  have S := H.side
  have hx := S.stays T ho H.top F
  have K := S.kept T ho H.top H.otherside F
  have zu : z ≠ u := fun h => by have := H.xz; rw [h] at this; linarith [S.xu]
  have jf : j ≠ f := fun h => by have := H.xf; rw [← h] at this; linarith [S.xj]
  have fx := H.fx T ho
  obtain ⟨n1, n2⟩ := H.mid ho H.ft.symm S.ut.symm
  by_cases ht : q t = p t
  · by_cases xz : o * q z 0 ≤ o * p t 0
    · obtain ⟨hS, hF⟩ := S.next T ho H.top H.out jf K hx ht fun k ku kj => by
        rcases H.all k with h | h | h | h | h
        · rw [h, ht]
        · exact absurd h ku
        · exact absurd h kj
        · rw [h]; exact fx
        · rw [h]; exact xz
      rcases H.rest T ho ht hS H.all with h | ⟨h, h'⟩ | ⟨h, h', h1, h2⟩
      · exact Or.inr (Or.inl ⟨o, t, f, ho, h⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨h', hF, ⟨K.up, K.up', fun a b => by rw [ht]; exact K.high a b, fun a => ⟨by rw [ht]; exact K.high' a, S.asleep T ho H.top H.out H.ft a ht⟩⟩, fun ⟨S', F'⟩ => ?_⟩))
        refine S'.next T ho' H.top (f := u) (by rw [neg_neg]; exact S.out) zu (S'.kept T ho' H.top H.otherside' F') h ht fun k kf kz => ?_
        have a1 := hS.xu
        have a2 := hS.xj
        rw [ht] at a1 a2
        rcases H.all k with h | h | h | h | h
        · rw [h, ht]
        · rw [h]; linarith
        · rw [h]; linarith
        · exact absurd h kf
        · exact absurd h kz
      · exact Or.inr (Or.inr (Or.inr ⟨fun h9 => h h9.2, o, t, u, j, z, f, ho, h', hF, h1, h2⟩))
    · -- `z` leaves the column of `t` towards `u`
      have xz := not_le.1 xz
      have hzt : ¬ o * p z 0 < o * p t 0 := fun h => by have := fiveLevelStart_left T ho S.out H.top zu h; linarith
      have stay : -o * p f 0 ≤ -o * q f 0 := by
        rcases fiveLevelStart_ways T ho' H.out with h | ⟨c, i, G⟩
        · exact h
        · exact absurd (by linarith [(H.goes ho G).2.2.2.xj]) hzt
      have hj := fiveLevelStart_right T ho H.out H.top jf S.xj
      refine Or.inr (Or.inl ⟨o, t, f, ho, H.ft.symm, fiveLevelStart_outer T ho' H.out stay, fun k kt kf => ?_, fun k => by rw [ht]; exact fiveLevelStart_top T H.top k, fun k kt kf nk => ?_⟩)
      · rw [ht]
        rcases H.all k with h | h | h | h | h
        · exact absurd h kt
        · rw [h]; linarith [S.xu]
        · rw [h]; exact hj
        · exact absurd h kf
        · rw [h]; exact xz
      · rw [ht]
        rcases H.all k with h | h | h | h | h
        · exact absurd h kt
        · rw [h] at nk; exact absurd K.out nk
        · rw [h]; exact K.lj.trans_lt S.lj
        · exact absurd h kf
        · rw [h]
          obtain ⟨a1, a2⟩ := H.mid ho H.zf zu
          rcases fiveLevelStart_stuck T H.top a1 a2 with h1 | h1
          · rw [h1] at xz; linarith [H.xz]
          · exact h1
  obtain ⟨-, K0, good, a, b, V, hV⟩ := fiveLevelStart_sinks T ho H.top n1 n2 ht
  by_cases lz : p z 1 = p t 1
  · by_cases hz : q z = p z
    · exact Or.inr (Or.inl ⟨o, z, f, ho, H.next T ho ht lz hz⟩)
    · exact Or.inl (H.over T ho ht (fun _ => hz) (Or.inr (H.sunk T ho lz hz)))
  by_cases lu : p u 1 = p t 1
  · exact Or.inl (H.over T ho ht (fun h => absurd h lz) (Or.inl ⟨K.high' lu, hx⟩))
  have lf : p f 1 = p t 1 := by
    have : ∀ x, x ≠ t → p x 1 = p t 1 → p f 1 = p t 1 := fun x xt h' => by
      rcases H.all x with h | h | h | h | h
      · exact absurd h xt
      · rw [h] at h'; exact absurd h' lu
      · rw [h] at h'; exact absurd h' S.lj.ne
      · rw [h] at h'; exact h'
      · rw [h] at h'; exact absurd h' lz
    exact hV.elim (this a V.na) (this b V.nb)
  rcases fiveLevelStart_ways T ho' H.out with h | ⟨c, i, G⟩
  · exact Or.inl (H.over T ho ht (fun h => absurd h lz) (Or.inr ⟨(fiveLevelStart_keep T ho' H.out (fun i => by rw [lf]; exact H.top i) h).trans lf, h⟩))
  obtain ⟨-, iz, -, S'⟩ := H.goes ho G
  rcases (H.flip S').start T ho' G with h | h | ⟨f', z', h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨h4, h5⟩ := h3 (by rw [neg_neg]; exact S) (by rw [neg_neg]; exact F)
    refine Or.inr (Or.inr (Or.inr ⟨fun h9 => ?_, -o, t, z, f, f', z', ho', h1, h2, h4, h5⟩))
    have := S'.stays T ho' H.top h9.2
    have := G.x2
    rw [iz] at this
    linarith [S'.out.le z]

end Step

/-! ## The epochs -/

section Epoch

variable {m : ℕ} {col : Fin 5 → Fin m} {σ : RoundSchedule (Fin 5)} {c : ℕ → Config 5} {χ : Choice} {o : ℝ} {a b e f j r s t u v w z T : ℕ} {i t' u' j' f' z' : Fin 5}

/-- An end stays an end while no end goes inside. -/
theorem fiveLevelStart_ends (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c s)) (hd : ∀ r, s ≤ r → r < w → ¬ Departure (c r) (c (r + 1))) (ho : o = 1 ∨ o = -1)
    (he : Outer o (c s) i) : ∀ r, s ≤ r → r ≤ w → Outer o (c r) i := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact fun _ => he
  | succ r h ih => exact fun h' => (run_rounds hχ hr r).outer (run_broad hχ hr hb r h) (hd r h (by omega)) ho (ih (by omega))

/-- An end on the top level stays there while no end goes inside. -/
theorem fiveLevelStart_high (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c s)) (hd : ∀ r, s ≤ r → r < w → ¬ Departure (c r) (c (r + 1)))
    (hN : ∀ r, s ≤ r → r < w → ∀ o e f, ¬ Pair o (c r) e f) (ho : o = 1 ∨ o = -1) (he : ∀ r, s ≤ r → r ≤ w → Outer o (c r) i) (hs : s ≤ v) (top : ∀ k, c v k 1 ≤ c v i 1) :
    ∀ r, v ≤ r → r ≤ w → ∀ k, c r k 1 ≤ c r i 1 := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact fun _ => top
  | succ r h ih =>
    intro h' k
    have ih := ih (by omega)
    have S := fiveLevelStart_step hχ hr (run_broad hχ hr hb r (hs.trans h)) (hN r (hs.trans h) (by omega))
    have ho' := he r (hs.trans h) (by omega)
    have hx : o * c r i 0 ≤ o * c (r + 1) i 0 := not_lt.1 fun h1 => hd r (hs.trans h) (by omega) ⟨o, i, ho, ho', h1⟩
    rw [fiveLevelStart_keep S ho ho' ih hx]
    exact fiveLevelStart_top S ih k

/-- **An epoch in which no end climbs or goes inside** ends with both ends on the top level. -/
theorem fiveLevelStart_calm (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : RoundEpoch σ s w) (hb : Broad (c s)) (hd : ∀ r, s ≤ r → r < w → ¬ Departure (c r) (c (r + 1)))
    (hN : ∀ r, s ≤ r → r < w → ∀ o e f, ¬ Pair o (c r) e f) (hC : ∀ r, s ≤ r → r < w → ¬ ClimbRound (σ r) (c r)) : ∃ a b, FiveQuietTop (c w) a b := by
  obtain ⟨i0, -, -⟩ := id hb
  obtain ⟨b, hB⟩ := exists_outer (hr.inj s) i0 (o := 1) (Or.inl rfl)
  obtain ⟨a, hA⟩ := exists_outer (hr.inj s) i0 (o := -1) (Or.inr rfl)
  have key : ∀ {o i}, (o = 1 ∨ o = -1) → Outer o (c s) i → Outer o (c w) i ∧ ∀ k, c w k 1 ≤ c w i 1 := fun {o i} ho hi => by
    have h1 := fiveLevelStart_ends hχ hr hb hd ho hi
    obtain ⟨r, r1, r2, r3⟩ := hE.2 i
    refine ⟨h1 w hE.1 le_rfl, fiveLevelStart_high hχ hr hb hd hN ho h1 r1 (fun k => not_lt.1 fun h => ?_) w r2.le le_rfl⟩
    exact hC r r1 r2 ⟨o, i, ho, h1 r r1 r2.le, r3, k, h⟩
  obtain ⟨a1, a2⟩ := key (Or.inr rfl) hA
  obtain ⟨b1, b2⟩ := key (Or.inl rfl) hB
  obtain ⟨x, y, hxy⟩ := run_broad hχ hr hb w hE.1
  exact ⟨a, b, a1, b1, by linarith [a1.le x, b1.le y], le_antisymm (a2 b) (b2 a), a2⟩

/-- **One more epoch**: all robots between the ends sink, and there is a `Pair`. -/
theorem fiveLevelStart_drop (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : RoundEpoch σ s w) (hd : ∀ r, s ≤ r → r < w → ¬ Departure (c r) (c (r + 1)))
    (hN : ∀ r, s ≤ r → r < w → ∀ o e f, ¬ Pair o (c r) e f) {a b : Fin 5} (H : FiveQuietTop (c s) a b) : Pair 1 (c w) b a := by
  have hb : Broad (c s) := ⟨a, b, H.lt⟩
  have h1 := fiveLevelStart_ends hχ hr hb hd (Or.inr rfl) H.left
  have h2 := fiveLevelStart_ends hχ hr hb hd (Or.inl rfl) H.right
  have t1 := fiveLevelStart_high hχ hr hb hd hN (Or.inr rfl) h1 le_rfl H.top
  have t2 := fiveLevelStart_high hχ hr hb hd hN (Or.inl rfl) h2 le_rfl (fun k => by rw [H.lev]; exact H.top k)
  have key : ∀ r, s ≤ r → r ≤ w → FiveQuietTop (c r) a b := fun r h h' => by
    obtain ⟨x, y, hxy⟩ := run_broad hχ hr hb r h
    exact ⟨h1 r h h', h2 r h h', by linarith [(h1 r h h').le x, (h2 r h h').le y], le_antisymm (t1 r h h' b) (t2 r h h' a), t1 r h h'⟩
  have K := key w hE.1 le_rfl
  have ab : a ≠ b := fun h => by have := H.lt; rw [h] at this; exact lt_irrefl _ this
  refine ⟨Or.inl rfl, K.right, K.left, by linarith [K.lt], K.lev.symm, fun j jb ja => ?_⟩
  have hj := fiveQuiet_inner.2 ⟨ja, jb⟩
  have la : ∀ r, s ≤ r → r < w → c (r + 1) a 1 = c r a 1 := fun r h h' => by
    have S := fiveLevelStart_step hχ hr (run_broad hχ hr hb r h) (hN r h h')
    exact fiveLevelStart_keep S (Or.inr rfl) (h1 r h h'.le) (t1 r h h'.le) (not_lt.1 fun h3 => hd r h h' ⟨-1, a, Or.inr rfl, h1 r h h'.le, h3⟩)
  have go : ∀ r, s ≤ r → r < w → (c r j 1 < c r a 1 ∨ j ∈ σ r) → c (r + 1) j 1 < c (r + 1) a 1 := fun r h h' h3 => by
    obtain ⟨s', hs', e⟩ := hr.step r
    have h4 := (fiveQuiet_leave (col := col) (τ := σ r) hχ (hr.inj r) (key r h h'.le) (fiveQuiet_card rfl ab) hs' hj).2 h3
    rw [la r h h']
    rw [e]; exact h4
  obtain ⟨r, r1, r2, r3⟩ := hE.2 j
  have : ∀ k, r + 1 ≤ k → k ≤ w → c k j 1 < c k a 1 := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => go r r1 r2 (Or.inr r3)
    | succ k h ih => exact fun h' => go k (by omega) (by omega) (Or.inl (ih (by omega)))
  rw [K.lev]
  exact this w r2 le_rfl

/-- **Within 12 epochs a `Pair`, or an end goes inside.** -/
theorem fiveLevelStart_first (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c s)) (hT : EpochsBetween σ 12 s T) :
    ∃ v, s ≤ v ∧ ((v ≤ T ∧ ∃ o e f, Pair o (c v) e f) ∨ (v < T ∧ Departure (c v) (c (v + 1)) ∧ ∀ o e f, ¬ Pair o (c v) e f)) := by
  by_contra hno
  push Not at hno
  obtain ⟨t, t0, tT, hE⟩ := epochs_of_between hT
  have N0 : ∀ r, s ≤ r → r ≤ T → ∀ o e f, ¬ Pair o (c r) e f := fun r h h' => (hno r h).1 h'
  have D0 : ∀ r, s ≤ r → r < T → ¬ Departure (c r) (c (r + 1)) := fun r h h' hD => by
    obtain ⟨o, e, f, h⟩ := (hno r h).2 h' hD
    exact N0 r ‹_› h'.le o e f h
  have m0 : ∀ i, i ≤ 12 → s ≤ t i ∧ t i ≤ T := fun i hi => ⟨t0 ▸ hE.mono (Nat.zero_le i) hi, (hE.mono hi le_rfl).trans tT⟩
  have hE1 : ∀ i, i < 12 → RoundEpoch σ (t i) (t (i + 1)) := fun i hi => (hE i hi).1
  have hE' : Epochs σ 11 t fun i => t (i + 1) := fun i hi => hE i (by omega)
  have h1 := epochs_card hE' fun r => ClimbRound (σ r) (c r)
  have h2 := climbs_le (σ := σ) (p := c) (hE'.mono (Nat.zero_le 11) le_rfl)
  have h3 := losses5_eq (T := t 11) hχ hr (s := t 0) (by rw [t0]; exact hb)
  have h4 : departures c (t 0) (t 11) = ∅ := Finset.filter_eq_empty_iff.2 fun r hr' => by
    have := Finset.mem_Ico.1 hr'
    exact D0 r (by omega) (this.2.trans_le (m0 11 (by omega)).2)
  have h5 : leaveCost σ c (t 0) (t 11) = 0 := by unfold leaveCost; rw [h4]; rfl
  have h6 := pot_le (c (t 11))
  obtain ⟨i, hi, hC⟩ : ∃ i, i < 11 ∧ ∀ r, t i ≤ r → r < t (i + 1) → ¬ ClimbRound (σ r) (c r) := by
    by_contra h
    push Not at h
    rw [Finset.filter_true_of_mem fun i hi => (h i (Finset.mem_range.1 hi)), Finset.card_range] at h1
    omega
  have a1 := m0 i (by omega)
  have a2 := m0 (i + 1) (by omega)
  have a3 := m0 (i + 1 + 1) (by omega)
  obtain ⟨a, b, H⟩ := fiveLevelStart_calm hχ hr (hE1 i (by omega)) (run_broad hχ hr hb _ a1.1) (fun r h h' => D0 r (by omega) (by omega)) (fun r h h' => N0 r (by omega) (by omega)) hC
  exact N0 _ a3.1 a3.2 _ _ _ (fiveLevelStart_drop hχ hr (hE1 (i + 1) (by omega)) (fun r h h' => D0 r (by omega) (by omega)) (fun r h h' => N0 r (by omega) (by omega)) H)

theorem fiveLevelStart_noPair {q : Config 5} (h : ¬ FiveLevelStartOver q) : ∀ o e f, ¬ Pair o q e f := fun o e f H => h (Or.inr ⟨o, e, f, H⟩)

/-- **From an end alone on top**: a `Pair` within 3 epochs. -/
theorem fiveLevelStart_overLeads (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : FiveLevelStartOver (c s)) (hT : EpochsBetween σ 3 s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ ∃ o e f, Pair o (c v) e f := by
  rcases H with ⟨o, f, ho, H⟩ | H
  · obtain ⟨v, e, h1, -, h2, -, -, -, h3⟩ := FiveEndRounds.fiveEndRounds_over hχ hr rfl ho H
    exact ⟨v, h1.le, h3 T hT, o, e, f, h2⟩
  · exact ⟨s, le_rfl, hT.le, H⟩

/-- **From one robot alone on its side**: an end alone on top or a `Pair` within 2 epochs. -/
theorem fiveLevelStart_oneLeads (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c s)) (ho : o = 1 ∨ o = -1) (H : FiveLevelStartOne o (c s) t' f') (hT : EpochsBetween σ 2 s T) :
    ∃ v, s ≤ v ∧ v ≤ T ∧ FiveLevelStartOver (c v) := by
  obtain ⟨s1, E1, s2, E2, hT⟩ := hT
  have hT : s2 ≤ T := hT
  by_cases h0 : FiveLevelStartOver (c s)
  · exact ⟨s, le_rfl, E1.1.trans (E2.1.trans hT), h0⟩
  have one := fun r (h : s ≤ r) (h1 : FiveLevelStartOne o (c r) t' f') (h2 : ¬ FiveLevelStartOver (c r)) =>
    fiveLevelStart_one_step (fiveLevelStart_step hχ hr (run_broad hχ hr hb r h) (fiveLevelStart_noPair h2)) ho h1
  obtain ⟨r1, a1, a2, a3⟩ := E1.2 f'
  obtain ⟨v, v1, v2, hv⟩ := fiveGoal_phase (P := fun r => FiveLevelStartOne o (c r) t' f' ∧ ¬ FiveLevelStartOver (c r))
    (Q := fun r => FiveLevelStartOver (c r) ∨ (FiveLevelStartOne o (c r) t' f' ∧ ¬ FiveLevelStartOver (c r) ∧ c r f' 1 = c r t' 1)) a1 ⟨H, h0⟩
    (fun r h _ hP => by
      by_cases h3 : FiveLevelStartOver (c (r + 1))
      · exact Or.inr (Or.inl h3)
      · exact Or.inl ⟨((one r h hP.1 hP.2).resolve_left h3).1, h3⟩)
    (fun hP => by
      by_cases h3 : FiveLevelStartOver (c (r1 + 1))
      · exact Or.inl h3
      · have h4 := (one r1 a1 hP.1 hP.2).resolve_left h3
        exact Or.inr ⟨h4.1, h3, h4.2.1 a3⟩)
  rcases hv with hv | hv
  · exact ⟨v, v1, by have := E2.1; omega, hv⟩
  obtain ⟨r2, b1, b2, b3⟩ := E2.2 t'
  obtain ⟨w, w1, w2, hw⟩ := fiveGoal_phase (P := fun r => FiveLevelStartOne o (c r) t' f' ∧ ¬ FiveLevelStartOver (c r) ∧ c r f' 1 = c r t' 1)
    (Q := fun r => FiveLevelStartOver (c r)) (show v ≤ r2 by omega) hv
    (fun r h _ hP => by
      by_cases h3 : FiveLevelStartOver (c (r + 1))
      · exact Or.inr h3
      · have h4 := (one r (by omega) hP.1 hP.2.1).resolve_left h3
        exact Or.inl ⟨h4.1, h3, (h4.2.2 hP.2.2).1⟩)
    (fun hP => (one r2 (by omega) hP.1 hP.2.1).resolve_right fun h4 => (h4.2.2 hP.2.2).2 b3)
  exact ⟨w, by omega, by omega, hw⟩

/-- **From two robots on each side**: within 3 epochs an end alone on top, a `Pair`, one robot alone on its side, or both sides with ends that cannot go inside. -/
theorem fiveLevelStart_twoLeads (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c s)) (ho : o = 1 ∨ o = -1) (H : FiveLevelStartTwo o (c s) t' u' j' f' z')
    (F : FiveLevelStartFresh o (c s) t' u' j') (hT : EpochsBetween σ 3 s T) :
    ∃ v, s ≤ v ∧ v ≤ T ∧ (FiveLevelStartOver (c v) ∨ (∃ o t f, (o = 1 ∨ o = -1) ∧ FiveLevelStartOne o (c v) t f) ∨
      (¬ (FiveLevelStartSide (-o) (c s) t' f' z' ∧ FiveLevelStartFresh (-o) (c s) t' f' z') ∧ ∃ o t u j f z, (o = 1 ∨ o = -1) ∧ FiveLevelStartBoth o (c v) t u j f z)) := by
  obtain ⟨s1, E1, s2, E2, s3, E3, hT⟩ := hT
  have hT : s3 ≤ T := hT
  have e1 := E1.1
  have e2 := E2.1
  have e3 := E3.1
  set X : ℕ → Prop := fun v => FiveLevelStartOver (c v) ∨ (∃ o t f, (o = 1 ∨ o = -1) ∧ FiveLevelStartOne o (c v) t f) ∨
      (¬ (FiveLevelStartSide (-o) (c s) t' f' z' ∧ FiveLevelStartFresh (-o) (c s) t' f' z') ∧ ∃ o t u j f z, (o = 1 ∨ o = -1) ∧ FiveLevelStartBoth o (c v) t u j f z) with hX
  set I : ℕ → Prop := fun r => ¬ X r ∧ FiveLevelStartTwo o (c r) t' u' j' f' z' ∧ FiveLevelStartFresh o (c r) t' u' j' ∧
    (FiveLevelStartSide (-o) (c s) t' f' z' ∧ FiveLevelStartFresh (-o) (c s) t' f' z' → FiveLevelStartSide (-o) (c r) t' f' z' ∧ FiveLevelStartFresh (-o) (c r) t' f' z') with hI
  have step : ∀ r, s ≤ r → I r → X (r + 1) ∨ (I (r + 1) ∧ FiveLevelStartFlag (σ r) (c r) (c (r + 1)) t' u' j') := fun r h ⟨h1, h2, h3, h4⟩ => by
    by_cases h5 : X (r + 1)
    · exact Or.inl h5
    have S := fiveLevelStart_step hχ hr (run_broad hχ hr hb r h) (fiveLevelStart_noPair fun h => h1 (Or.inl h))
    rcases h2.step h3 S ho with h6 | h6 | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7⟩
    · exact Or.inl (Or.inl h6)
    · exact Or.inl (Or.inr (Or.inl h6))
    · exact Or.inr ⟨⟨h5, h6, h7, fun h => h9 (h4 h)⟩, h8⟩
    · exact Or.inl (Or.inr (Or.inr ⟨fun h => h6 (h4 h), h7⟩))
  by_cases h0 : X s
  · exact ⟨s, le_rfl, by omega, h0⟩
  obtain ⟨r1, a1, a2, a3⟩ := E1.2 u'
  obtain ⟨v, v1, v2, hv⟩ := fiveGoal_phase (P := I) (Q := fun r => X r ∨ (I r ∧ c r j' 1 ≤ c r u' 1)) a1 ⟨h0, H, F, id⟩
    (fun r h _ hP => (step r h hP).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl h.1)
    (fun hP => (step r1 a1 hP).imp id fun h => ⟨h.1, h.2.up a3⟩)
  rcases hv with hv | hv
  · exact ⟨v, v1, by omega, hv⟩
  obtain ⟨r2, b1, b2, b3⟩ := E2.2 u'
  obtain ⟨w, w1, w2, hw⟩ := fiveGoal_phase (P := fun r => I r ∧ c r j' 1 ≤ c r u' 1) (Q := fun r => X r ∨ (I r ∧ c r u' 1 = c r t' 1)) (show v ≤ r2 by omega) hv
    (fun r h _ hP => (step r (by omega) hP.1).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl ⟨h.1, h.2.keep hP.2⟩)
    (fun hP => (step r2 (by omega) hP.1).imp id fun h => ⟨h.1, h.2.high b3 hP.2⟩)
  rcases hw with hw | hw
  · exact ⟨w, by omega, by omega, hw⟩
  obtain ⟨r3, d1, d2, d3⟩ := E3.2 t'
  obtain ⟨y, y1, y2, hy⟩ := fiveGoal_phase (P := fun r => I r ∧ c r u' 1 = c r t' 1) (Q := X) (show w ≤ r3 by omega) hw
    (fun r h _ hP => (step r (by omega) hP.1).elim Or.inr fun h => Or.inl ⟨h.1, (h.2.stay hP.2).1⟩)
    (fun hP => (step r3 (by omega) hP.1).resolve_right fun h => (h.2.stay hP.2).2 d3)
  exact ⟨y, by omega, by omega, hy⟩

/-- **The round in which the first end goes inside**: one robot is alone on its side of the partner `t`, or there are two robots on each side. -/
theorem fiveLevelStart_enter {p q : Config 5} {τ : Set (Fin 5)} (S : FiveLevelStartStep m τ p q) (hD : Departure p q) :
    ∃ o, (o = 1 ∨ o = -1) ∧ ((∃ t f, FiveLevelStartOne o p t f) ∨ ∃ t u j f z c i, FiveLevelStartTwo o p t u j f z ∧ FiveGoalGo m o p u c i (q u)) := by
  obtain ⟨o, u, ho, hu, hlt⟩ := hD
  obtain ⟨t, j, G⟩ := S.go o u ho hu hlt
  refine ⟨o, ho, ?_⟩
  obtain ⟨f, hf⟩ := exists_outer S.hp u (fiveInside_neg ho)
  have xt := G.xc
  have x1 := G.x1
  have x2 := G.x2
  have xft : o * p f 0 ≤ o * p t 0 := by have := hf.le t; linarith
  have tl : ∀ k, p k 1 ≤ p t 1 := fun k => by rw [G.lc]; exact G.top k
  have low : ∀ k, k ≠ u → o * p t 0 < o * p k 0 → p k 1 < p t 1 := fun k ku hk =>
    lt_of_le_of_ne (tl k) fun h => fiveGoal_level_block ho hk (fiveGoal_strict hu G.top ku) h G.lc.symm (StageInside.sees_symm G.sc)
  have xj : o * p t 0 < o * p j 0 := by linarith
  have ne : ∀ {a b}, o * p a 0 < o * p b 0 → a ≠ b := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have tf : t ≠ f := fun h => by
    refine S.hN o u f ⟨ho, hu, hf, by rw [← h]; exact xt, by rw [← h]; exact G.lc, fun k ku kf => ?_⟩
    rw [← G.lc]
    refine low k ku ?_
    have := fiveGoal_strict hf (fun i => by rw [← h]; exact tl i) kf
    rw [h]; linarith
  obtain ⟨z, zu, zt, zf, zj, all⟩ := fiveLevelStart_fifth G.ce.symm (ne (xft.trans_lt xt)).symm G.he.symm tf (ne xj) (ne (xft.trans_lt xj))
  by_cases xz : o * p t 0 < o * p z 0
  · refine Or.inl ⟨t, f, tf, hf, fun k kt kf => ?_, tl, fun k kt kf nk => ?_⟩
    · rcases all k with h | h | h | h | h
      · rw [h]; exact xt
      · exact absurd h kt
      · exact absurd h kf
      · rw [h]; exact xj
      · rw [h]; exact xz
    · have ku : k ≠ u := fun h => nk (by rw [h]; exact hu)
      refine low k ku ?_
      rcases all k with h | h | h | h | h
      · exact absurd h ku
      · exact absurd h kt
      · exact absurd h kf
      · rw [h]; exact xj
      · rw [h]; exact xz
  · refine Or.inr ⟨t, u, j, f, z, t, j, ⟨⟨hu, G.he.symm, xt, xj, low j G.he xj, fun k hk => ?_⟩, tl, tf.symm, zt, zf, hf, not_lt.1 xz⟩, G⟩
    rcases all k with h | h | h | h | h
    · exact Or.inl h
    · rw [h] at hk; exact absurd hk (lt_irrefl _)
    · rw [h] at hk; linarith
    · exact Or.inr h
    · rw [h] at hk; exact absurd hk xz

/-- **After the first end goes inside**: a `Pair` within 11 epochs. -/
theorem fiveLevelStart_after (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c s)) (hN : ∀ o e f, ¬ Pair o (c s) e f) (hD : Departure (c s) (c (s + 1)))
    (hT : EpochsBetween σ 11 (s + 1) T) : ∃ v, s ≤ v ∧ v ≤ T ∧ ∃ o e f, Pair o (c v) e f := by
  obtain ⟨s1, T1, hT⟩ := epochsBetween_split (a := 3) (b := 8) hT
  obtain ⟨s2, T2, hT⟩ := epochsBetween_split (a := 3) (b := 5) hT
  obtain ⟨s3, T3, T4⟩ := epochsBetween_split (a := 2) (b := 3) hT
  have b' := run_broad hχ hr hb
  have l1 := T1.le
  have l2 := T2.le
  have l3 := T3.le
  have fromOver : ∀ v, s ≤ v → v ≤ s3 → FiveLevelStartOver (c v) → ∃ v, s ≤ v ∧ v ≤ T ∧ ∃ o e f, Pair o (c v) e f := fun v h h' H => by
    obtain ⟨w, h1, h2, h3⟩ := fiveLevelStart_overLeads hχ hr H (epochsBetween_start h' T4)
    exact ⟨w, h.trans h1, h2, h3⟩
  have fromOne : ∀ v, s ≤ v → v ≤ s2 → (∃ o t f, (o = 1 ∨ o = -1) ∧ FiveLevelStartOne o (c v) t f) → ∃ v, s ≤ v ∧ v ≤ T ∧ ∃ o e f, Pair o (c v) e f := fun v h h' ⟨o, t, f, ho, H⟩ => by
    obtain ⟨w, h1, h2, h3⟩ := fiveLevelStart_oneLeads hχ hr (b' v h) ho H (epochsBetween_start h' T3)
    exact fromOver w (h.trans h1) h2 h3
  have S := fiveLevelStart_step hχ hr hb hN
  obtain ⟨o, ho, ⟨t, f, H⟩ | ⟨t, u, j, f, z, c', i, H, G⟩⟩ := fiveLevelStart_enter S hD
  · exact fromOne s le_rfl (by omega) ⟨o, t, f, ho, H⟩
  rcases H.start S ho G with h | h | ⟨f', z', h1, h2, -⟩
  · exact fromOver (s + 1) (by omega) (by omega) h
  · exact fromOne (s + 1) (by omega) (by omega) h
  obtain ⟨v, v1, v2, h | h | ⟨-, o', t', u', j', f'', z'', ho', h3, h4, h5⟩⟩ := fiveLevelStart_twoLeads hχ hr (b' (s + 1) (by omega)) ho h1 h2 T1
  · exact fromOver v (by omega) (by omega) h
  · exact fromOne v (by omega) (by omega) h
  obtain ⟨w, w1, w2, h | h | ⟨h, -⟩⟩ := fiveLevelStart_twoLeads hχ hr (b' v (by omega)) ho' h3 h4 (epochsBetween_start v2 T2)
  · exact fromOver w (by omega) (by omega) h
  · exact fromOne w (by omega) (by omega) h
  · exact absurd h5 h

/-- **(1) A `Pair` within 23 epochs** from every start of five robots that are not all in one column. -/
theorem fiveLevelStart_pair (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c s)) (hT : EpochsBetween σ 23 s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ ∃ o e f, Pair o (c v) e f := by
  obtain ⟨s1, T1, T2⟩ := epochsBetween_split (a := 12) (b := 11) hT
  obtain ⟨v, h1, ⟨h2, h3⟩ | ⟨h2, h3, h4⟩⟩ := fiveLevelStart_first hχ hr hb T1
  · exact ⟨v, h1, h2.trans T2.le, h3⟩
  · obtain ⟨w, h5, h6, h7⟩ := fiveLevelStart_after hχ hr (run_broad hχ hr hb v h1) h4 h3 (epochsBetween_start h2 T2)
    exact ⟨w, h1.trans h5, h6, h7⟩

/-- **(1) From every start with level ends**, in the words of `FiveCircleFlag`. -/
theorem fiveLevelStart_leads (hχ : Chooser χ) : FiveCircleFlagLeads χ 5 23 (fun _ _ _ p => Level p) fun _ _ _ p => ∃ o e f, Pair o p e f :=
  fun _ _ _ _ hr _ _ hL hT => fiveLevelStart_pair hχ hr (broad_of_level hL) hT

/-- **(2) `Goal3` within 23655 epochs** from every start of five robots that are not all in one column. -/
theorem fiveLevelStart_broadGoal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c s)) (hT : EpochsBetween σ 23655 s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ Goal3 5 m col (c v) := by
  obtain ⟨s1, T1, T2⟩ := epochsBetween_split (a := 23) (b := 23632) hT
  obtain ⟨v, h1, h2, o, e, f, H⟩ := fiveLevelStart_pair hχ hr hb T1
  obtain ⟨t, t0, tN, hE⟩ := epochs_of_between (epochsBetween_start h2 T2)
  by_contra hno
  push Not at hno
  have := fiveDepartureBound_goal hχ hr rfl (fun i hi => (hE i hi).1) (by rw [t0]; exact H) fun r h h' => hno r (by omega) (by omega)
  omega

/-- **(2) `Goal3` within 23655 epochs** from every start with level ends. -/
theorem fiveLevelStart_goal (hχ : Chooser χ) : FiveCircleFlagLeads χ 5 23655 (fun _ _ _ p => Level p) Goal3 :=
  fun _ _ _ _ hr _ _ hL hT => fiveLevelStart_broadGoal hχ hr (broad_of_level hL) hT

/-- **`Goal3` within 23676 epochs from every start of five robots**: the hypothesis `FiveCircleFlagGoal` holds for `n = 5`. -/
theorem fiveLevelStart_all (hχ : Chooser χ) : FiveCircleFlagGoal χ 5 23676 := by
  intro m col σ c hr s T _ hT
  obtain ⟨s1, T1, T2⟩ := epochsBetween_split (a := 21) (b := 23655) hT
  obtain ⟨v, h1, h2, hL⟩ := fiveGoal_level_leads hχ m col σ c hr s s1 trivial T1
  obtain ⟨w, h3, h4, h5⟩ := fiveLevelStart_goal hχ m col σ c hr v T hL (epochsBetween_start h2 T2)
  exact ⟨w, h1.trans h3, h4, h5⟩

open MobilityMatters.Assemble.Plane.Separation MobilityMatters.Survey.Separation.OpaqueModel in
/-- **Separation of five robots** by the revised program `step5` within 95198 epochs, from every admitted world. -/
theorem fiveLevelStart_separate (hχ : Chooser χ) (w : model_v_opaque.World) (hn : w.1.n = 5) : TimeBound axes_v_opaque opaqueGoal (program5 χ) w.1 w.junk 95198 := by
  have G : FiveCircleFlagGoal χ w.1.n 23676 := by rw [hn]; exact fiveLevelStart_all hχ
  have h := fiveCircleFlag_separate hχ w G
  have e : 4 * 23676 + 97 * w.1.n + 9 = 95198 := by omega
  rwa [e] at h

/-- Consecutive epochs, also with rounds between them. -/
theorem fiveLevelStart_chain {t u : ℕ → ℕ} : ∀ {N : ℕ}, Epochs σ N t u → EpochsBetween σ N (t 0) (t N) := fun {N} hE => by
  have key : ∀ k, k ≤ N → EpochsBetween σ k (t (N - k)) (t N) := fun k => by
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro h
      obtain ⟨h1, h2⟩ := hE (N - (k + 1)) (by omega)
      have e : N - (k + 1) + 1 = N - k := by omega
      rw [e] at h2
      exact ⟨t (N - k), ⟨h1.1.trans h2, fun i => (h1.2 i).imp fun r hr => ⟨hr.1, hr.2.1.trans_le h2, hr.2.2⟩⟩, ih (by omega)⟩
  have := key N le_rfl
  rwa [Nat.sub_self] at this

/-- **Every kind of epochs from level ends to `Goal3` is bounded**: there are at most 23655 epochs. -/
theorem fiveLevelStart_epochs (hχ : Chooser χ) (K : (ℕ → Config 5) → ℕ → ℕ → Prop) : FiveQuietEpochs χ 23655 K := by
  intro m col σ c hr N t u hE hL hG
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_range]
  by_contra h
  obtain ⟨v, h1, h2, h3⟩ := fiveLevelStart_goal hχ m col σ c hr (t 0) (t 23655) hL (fiveLevelStart_chain (u := u) fun i hi => hE i (by omega))
  obtain ⟨r, r1, r2, -⟩ := (hE 23655 (by omega)).1.2 0
  have h4 := (hE 23655 (by omega)).2
  have h5 := hE.mono (show 23655 + 1 ≤ N by omega) le_rfl
  exact hG v h1 (by omega) h3

/-- **`FiveQuietWides` holds.** -/
theorem fiveLevelStart_wides (hχ : Chooser χ) : FiveQuietWides χ 23655 := fiveLevelStart_epochs hχ _

/-- **What is left of `FiveQuietLeaves`**: at most `D` rounds before the first `Pair` have an end that goes inside.  NOT PROVED for any `D`. -/
def FiveLevelStartFew (χ : Choice) (D : ℕ) : Prop :=
  ∀ (m : ℕ) (col : Fin 5 → Fin m) (σ : RoundSchedule (Fin 5)) (c : ℕ → Config 5), Run (step5 χ) col σ c → ∀ t T, Level (c t) →
    (∀ r, t ≤ r → r < T → ∀ o e f, ¬ Pair o (c r) e f) → (departures c t T).card ≤ D

/-- **(3) `FiveQuietLeaves` from this bound**: from the first `Pair` on there is at most one such round. -/
theorem fiveLevelStart_leaves (hχ : Chooser χ) {D : ℕ} (h : FiveLevelStartFew χ D) : FiveQuietLeaves χ (12 * (D + 1)) := by
  intro m col σ c hr t T hL hG
  have h1 : leaveCost σ c t T ≤ (departures c t T).card * 12 := by
    unfold leaveCost
    refine Finset.sum_le_card_nsmul _ _ 12 fun r _ => ?_
    have := loss_le_all (σ r) (c r) (c (r + 1))
    omega
  suffices h2 : (departures c t T).card ≤ D + 1 by omega
  by_cases hP : ∃ r, t ≤ r ∧ r < T ∧ ∃ o e f, Pair o (c r) e f
  swap
  · push Not at hP
    exact (h m col σ c hr t T hL hP).trans (Nat.le_succ D)
  obtain ⟨a1, a2, o, e, f, H⟩ := Nat.find_spec hP
  set v := Nat.find hP with hv
  have h3 := h m col σ c hr t v hL fun r r1 r2 o e f H => Nat.find_min hP r2 ⟨r1, by omega, o, e, f, H⟩
  have h4 : (departures c v T).card ≤ 1 := fiveDepartureBound_card hχ hr H fun k a b h => hG k (a1.trans a) b (Or.inl h)
  have h5 : departures c t T = departures c t v ∪ departures c v T := by
    unfold departures
    rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico a1 a2.le]
  rw [h5]
  exact (Finset.card_union_le _ _).trans (by omega)

open MobilityMatters.Assemble.Plane.Separation MobilityMatters.Survey.Separation.OpaqueModel in
/-- **The revised program solves separation for five robots**, from every admitted world. -/
theorem fiveLevelStart_solves (hχ : Chooser χ) (w : model_v_opaque.World) (hn : w.1.n = 5) : model_v_opaque.Solves (program5 χ) w :=
  solves_of_timeBound (fiveLevelStart_separate hχ w hn)

end Epoch

end

end MobilityMatters.Survey.Separation.Opaque.FiveLevelStart
