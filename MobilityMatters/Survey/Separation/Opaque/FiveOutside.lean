module

public import MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
public import MobilityMatters.Survey.Separation.Opaque.FiveFlagFive

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: five robots, pairs with a robot outside the disc: no constant for rounds, and when an end has done its part

Hub task #7386, item (1) (continues #7373, `Opaque/FiveSettledRun.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as
printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; Lemma 3, pp. 18-19).

`Pair (-1) p a b`: `a` (left) and `b` (right) are the two ends, level, all others strictly lower.  The disc is the closed one over the ends.  `Departure`: an end goes inside in this
round.  `WideRound`: an end goes further out in this round.  `FiveSettledRunSoft p a b`: such a pair, and every robot below is less deep than a landing can be.  `Goal3`: all robots on
one full semicircle, or two colours and a legal last stage.  Any set of robots may move in one round (SSYNC).

**This is a partial result: `FiveQuietLeaves` and `FiveQuietWides` stay OPEN, and so does `Goal3` within a fixed number of epochs for five robots.**  Item (1) asked for a constant
bound on the ROUNDS until `FiveSettledRunSoft`, or a run against it: there is no such constant (`fiveOutside_many`).  A constant bound on the EPOCHS is neither proved nor refuted.

| source | Lean name | status |
|---|---|---|
| `Goal3` leaves nobody outside the disc (every `n`) | `fiveOutside_goal` | PROVED, hypotheses: `Pair`, a robot below outside the disc |
| `z` is at most a third as deep below the end `e` as it is far from the column of `e` | `FiveOutsideSettled` | DEFINED |
| an end that goes out settles its side for every robot that it saw and that stays (every `n`) | `fiveOutside_seen` | PROVED, hypotheses: `Run`, `Pair`, the end goes out on its level |
| settled on both sides: in the disc (every `n`) | `fiveOutside_both` | PROVED, hypothesis: `Pair` |
| settled at one end and still outside: steep below the other end (every `n`) | `fiveOutside_other` | PROVED, hypothesis: `Pair` |
| a robot that moves lands less deep than the bound, with robots outside the disc at any depth | `fiveOutside_landing` | PROVED, hypotheses: `Chooser χ`, distinct places, `Pair`, at most three robots between the ends |
| one round: the pair stays, the ends rest or go out, each robot below rests or lands flat | `FiveOutsideRound`, `fiveOutside_round` | DEFINED, PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, at most three robots between the ends, no `Departure` in this round |
| the end has done its part for `z`; this stays; an active end that sees `z` does it | `FiveOutsideDone`, `fiveOutside_keep`, `fiveOutside_act`, `fiveOutside_run` | DEFINED, PROVED, the same hypotheses |
| **`FiveSettledRunSoft` after each end, active, saw each robot below** | `fiveOutside_soft` | PROVED (CONDITIONAL: that each end sees each robot below at some activation), the same hypotheses |
| **at most six rounds in which an active end sees a robot for which it has not done its part** | `FiveOutsideNew`, `fiveOutside_six` | DEFINED, PROVED, the same hypotheses |
| five robots: at most 907 epochs to `Goal3` from `FiveSettledRunSoft` | `fiveOutside_after` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, no `Departure` before `Goal3` |
| **five robots: at most `k + 907` epochs to `Goal3`, robots outside at any depth** | `fiveOutside_epochs` | PROVED (CONDITIONAL: in the first `k` epochs each end sees each robot below at some activation), hypotheses: `Chooser χ`, `Run`, `n = 5`, a `Pair` at the start, no `Departure` before `Goal3` |
| **no constant bounds the rounds with a widening before `FiveSettledRunSoft`** | `fiveOutside_many` | PROVED for every `Chooser χ` and every `K`: a fair run, five robots, two colours, idle start |
| a bound on the epochs without the condition on sight | no name | OPEN |
| `FiveQuietLeaves`, `FiveQuietWides`; Theorem 1, pp. 17-23 | no name here | OPEN |

A row marked CONDITIONAL is an implication; its condition is proved nowhere.

## The run without a constant

Ends `(0, 0)` and `(X, 0)`, three robots at depth `1` in the columns `ε`, `2 ε`, `3 ε`.  Only the right end is active.  It sees a robot outside the disc and goes out to at most `11 X`.
The three robots stay outside as long as `3 ε X < 1`, and the first of them is deeper than a landing as long as `4 ε X ≤ 3`.  With `ε = 1 / (4 * 11 ^ K)` this holds for `K` rounds.
The left end sleeps in them, so they are less than one epoch.  When it is active it goes out too (by hand, not in Lean).  So the bounds `FiveQuietWides` and `FiveQuietLeaves`, which count epochs and the
losses at departures, are not touched.

## What is left, as a flat list

1. A bound on the epochs in which an end `a` rests although `z` is outside and `a` has not done its part for it: at each activation of `a` a robot of the disc hides `z`.
   Not proved; a plan by hand is in the notes of #7386.
2. Rounds in which an end goes out because of a robot that landed outside, while `z` is hidden from it: `fiveOutside_six` does not count them.
3. An end that goes inside before the first widening (item (2) of the task), starts with more robots on the highest level (item (3)): not treated.

No search was run for this task: the run of `fiveOutside_many` was found by hand and is proved here.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveOutside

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
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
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
open MobilityMatters.Survey.Separation.Opaque.FiveSettled
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam)
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (diam_ends ends_unique)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside (disc_all)
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveFlagFive (fiveFlagFive_step fiveFlagFive_five)
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun

noncomputable section

open Classical

/-! ## One robot: when it is settled -/

section One

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {c : ℕ → Config n} {σ : RoundSchedule (Fin n)} {χ : Choice} {a b e f z j : Fin n} {o : ℝ} {r : ℕ}

/-- **`Goal3` leaves nobody outside the disc over the ends**, for every number of robots. -/
theorem fiveOutside_goal (H : Pair (-1) p a b) (hj : j ∈ fiveQuietInner a b) (out : ¬ InDisc (p a) (p b) (p j)) : ¬ Goal3 n m col p := by
  have E : Ends p a b := ⟨fiveQuiet_lt H, fun i ia ib => fiveQuiet_strict H (fiveQuiet_inner.2 ⟨ia, ib⟩)⟩
  have key : ∀ {a' b'}, Diam p a' b' → False := fun {a' b'} D => by
    obtain ⟨rfl, rfl⟩ := ends_unique E (diam_ends D)
    exact out (disc_all D j)
  rintro (⟨a', b', D, -⟩ | ⟨-, a', b', D, -⟩) <;> exact key D

/-- **The side of the end `e` is settled for `z`**: `z` is at most a third as deep below `e` as it is far from the column of `e`. -/
def FiveOutsideSettled (p : Config n) (e z : Fin n) : Prop := 3 * (p e 1 - p z 1) ≤ |p e 0 - p z 0|

/-- **An end that goes out settles its side for every robot that it saw** and that stays, for every number of robots. -/
theorem fiveOutside_seen (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (h : o * c r e 0 < o * c (r + 1) e 0) (ze : z ≠ e) (zf : z ≠ f)
    (sz : SeesOpaque (c r) e z) (hz : c (r + 1) z = c r z) (he : c (r + 1) e 1 = c r e 1) : FiveOutsideSettled (c (r + 1)) e z := by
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
  have x0 := H.he.le z
  have a1 := abs_nonneg (c r e 0 - c r z 0)
  have a2 := le_abs_self (c r e 1 - c r z 1)
  have a3 : o * c (r + 1) e 0 - o * c r z 0 ≤ |c (r + 1) e 0 - c r z 0| := by
    rw [← mul_sub]
    rcases H.ho with rfl | rfl
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  unfold FiveOutsideSettled
  rw [hz, he]
  linarith

/-- **Settled on both sides: `z` is in the disc**, so it is less deep than a landing can be. -/
theorem fiveOutside_both (H : Pair (-1) p a b) (hz : z ∈ fiveQuietInner a b) (ha : FiveOutsideSettled p a z) (hb : FiveOutsideSettled p b z) :
    InDisc (p a) (p b) (p z) := by
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  have hl := fiveQuiet_low H hz
  unfold FiveOutsideSettled at ha hb
  rw [abs_of_neg (by linarith)] at ha
  rw [abs_of_pos (by linarith), H.lev] at hb
  refine (inDisc_iff (fiveQuiet_lt H)).2 ?_
  have h := mul_le_mul (show p a 1 - p z 1 ≤ p z 0 - p a 0 by linarith) (show p a 1 - p z 1 ≤ p b 0 - p z 0 by linarith) (by linarith) (by linarith)
  linarith [show (p z 1 - p a 1) ^ 2 = (p a 1 - p z 1) * (p a 1 - p z 1) by ring]

/-- **Settled at one end and still outside: steep below the other end**, more than three times as deep as its distance to the column of that end. -/
theorem fiveOutside_other (H : Pair o p e f) (ze : z ≠ e) (zf : z ≠ f) (he : FiveOutsideSettled p e z) (out : FiveEndMovesFar o p e f z) :
    3 * |p f 0 - p z 0| < p e 1 - p z 1 := by
  obtain ⟨z0, z1⟩ := H.strict ze zf
  have hl := H.low z ze zf
  have ab : ∀ x y : ℝ, |x - y| = |o * x - o * y| := fun x y => by
    rw [← mul_sub, abs_mul]; rcases H.ho with h | h <;> rw [h] <;> norm_num
  unfold FiveOutsideSettled at he
  unfold FiveEndMovesFar at out
  rw [ab, abs_of_pos (by linarith)] at he
  rw [ab, abs_of_neg (by linarith)]
  by_contra hno
  have h := mul_le_mul he (show (p e 1 - p z 1) / 3 ≤ o * p z 0 - o * p f 0 by linarith) (by linarith) (by linarith)
  linarith [show 3 * (p e 1 - p z 1) * ((p e 1 - p z 1) / 3) = (p z 1 - p e 1) ^ 2 by ring]

/-- A place that is less deep than a landing stays so when the ends go further out on their level. -/
theorem fiveOutside_flatWide {A B A' B' y : P} (h : FiveSettledRunFlat A B y) (hA : A' 0 ≤ A 0) (hB : B 0 ≤ B' 0) (h1 : A' 1 = A 1) : FiveSettledRunFlat A' B' y := by
  obtain ⟨y0, y1, y2, f1, f2, f3⟩ := h
  have k1 : 4 * (B 0 - A 0) * (y 0 - A 0) ≤ 4 * (B' 0 - A' 0) * (y 0 - A' 0) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have k2 : 4 * (B 0 - A 0) * (B 0 - y 0) ≤ 4 * (B' 0 - A' 0) * (B' 0 - y 0) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by rw [h1]; exact y2, by rw [h1]; linarith, by rw [h1]; linarith, by rw [h1]; linarith⟩

/-- **A robot that moves lands less deep than the bound**, whatever the other robots are: here they may be anywhere below the ends. -/
theorem fiveOutside_landing {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (few : (fiveQuietInner a b).card ≤ 3)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (hj : j ∈ fiveQuietInner a b) :
    step5 χ n m col τ s p j = p j ∨ FiveSettledRunFlat (p a) (p b) (step5 χ n m col τ s p j) := by
  have hab := fiveQuiet_lt H
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
  have circ : ∀ {x : P}, OnCirc (p a) (p b) x → InDisc (p a) (p b) x := fun h => le_of_eq h
  rcases fiveQuiet_kind (m := m) (col := col) (τ := τ) hχ hp H few hs hj with h | ⟨sa, sb, M⟩ | ⟨u, w, B⟩ | F
  · exact Or.inl h
  · rcases M.kind with ⟨hC, dn, -⟩ | ⟨-, h, -⟩
    swap
    · exact Or.inr (fiveSettledRun_flat hab M.low h)
    have hm : step5 χ n m col τ s p j ≠ p j := fun h => M.ne (by rw [h])
    rcases fiveSettledRun_drop hχ hp H hs ja jb (Or.inl sa) hC hm with ⟨hO, -⟩ | ⟨-, -, dh⟩
    · exact Or.inr (fiveSettledRun_flat hab M.low (circ hO))
    obtain ⟨c1, c2⟩ := fiveSettledRun_inward hχ hp H hs hj sa hC hm
    have h1 := dh a j0.ne
    have h2 := dh b j1.ne'
    have s1 := M.short a j0.ne
    have s2 := M.short b j1.ne'
    rw [abs_of_neg (sub_neg.2 j0)] at h1 s1
    rw [abs_of_pos (sub_pos.2 j1)] at h2 s2
    have hD := (inDisc_iff hab).1 M.disc
    have low := M.low
    generalize step5 χ n m col τ s p j = x at *
    obtain ⟨t1, t2⟩ := abs_lt.1 s1
    obtain ⟨t3, t4⟩ := abs_lt.1 s2
    have e : (p j 0 - p a 0) + (p b 0 - p j 0) = p b 0 - p a 0 := by ring
    have e' : (p b 0 - p j 0) + (p j 0 - p a 0) = p b 0 - p a 0 := by ring
    have X := fiveSettledRun_sink (A := p j 0 - p a 0) (B := p b 0 - p j 0) (A' := x 0 - p a 0) (d := p a 1 - p j 1) (d' := p a 1 - x 1) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by rw [e]; exact c1.imp (fun h => by linarith) id)
    have Y := fiveSettledRun_sink (A := p b 0 - p j 0) (B := p j 0 - p a 0) (A' := p b 0 - x 0) (d := p a 1 - p j 1) (d' := p a 1 - x 1) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by rw [e']; exact c2.imp (fun h => by linarith) id)
    rw [e] at X; rw [e'] at Y
    exact Or.inr ⟨by linarith, by linarith, low, X.1, Y.1, X.2⟩
  · exact Or.inr (fiveSettledRun_flat hab (B.low.trans (fiveQuiet_low H B.hu)) B.land.1)
  · refine Or.inr (fiveSettledRun_flat hab F.low ?_)
    rcases F.land with h | h
    · exact circ h
    · exact h.2

end One

/-! ## Rounds without an end that goes inside -/

section Rounds

variable {n m N k : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {a b e f z : Fin n} {o : ℝ} {r u v T : ℕ}

/-- The end `e` has nothing left to do for `z`: `z` is less deep than a landing can be, or the side of `e` is settled for it. -/
def FiveOutsideDone (p : Config n) (a b e z : Fin n) : Prop := FiveSettledRunFlat (p a) (p b) (p z) ∨ FiveOutsideSettled p e z

/-- What one round does if no end goes inside: the pair stays, its ends rest or go further out, and every robot below rests or lands flat. -/
structure FiveOutsideRound (p q : Config n) (a b : Fin n) : Prop where
  pair : Pair (-1) q a b
  left : q a 0 ≤ p a 0
  right : p b 0 ≤ q b 0
  levA : q a 1 = p a 1
  levB : q b 1 = p b 1
  mid : ∀ z ∈ fiveQuietInner a b, q z = p z ∨ FiveSettledRunFlat (q a) (q b) (q z)

theorem fiveOutside_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (H : Pair (-1) (c r) a b)
    (nd : ¬ Departure (c r) (c (r + 1))) : FiveOutsideRound (c r) (c (r + 1)) a b := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have H1 := fiveSettledRun_right H
  have hab := fiveQuiet_lt H
  have hb : Broad (c r) := ⟨a, b, hab⟩
  obtain ⟨oa, ob⟩ := fiveSettledRun_noOver H
  have F := fun j hj => fiveOutside_landing (m := m) (col := col) (τ := σ r) hχ (hr.inj r) few hs H (j := j) hj
  rw [← es] at F
  obtain ⟨a0, a1⟩ : c (r + 1) a 0 ≤ c r a 0 ∧ c (r + 1) a 1 = c r a 1 := by
    rcases (run_rounds hχ hr r).top (-1) a (Or.inr rfl) hb H.he oa with h | ⟨h, h'⟩ | h
    · rw [h]; exact ⟨le_rfl, rfl⟩
    · exact ⟨by linarith, h'⟩
    · exact absurd ⟨-1, a, Or.inr rfl, H.he, h.1⟩ nd
  obtain ⟨b0, b1⟩ : c r b 0 ≤ c (r + 1) b 0 ∧ c (r + 1) b 1 = c r b 1 := by
    rcases (run_rounds hχ hr r).top 1 b (Or.inl rfl) hb H1.he ob with h | ⟨h, h'⟩ | h
    · rw [h]; exact ⟨le_rfl, rfl⟩
    · exact ⟨by linarith, h'⟩
    · exact absurd ⟨1, b, Or.inl rfl, H1.he, h.1⟩ nd
  refine ⟨fiveSettledRun_pair (by linarith) (by rw [a1, b1, H.lev]) fun j hj => ?_, a0, b0, a1, b1, fun j hj => (F j hj).imp id fun h => fiveOutside_flatWide h a0 b0 a1⟩
  rcases F j hj with h | h
  · obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
    rw [h, a1]; exact ⟨by linarith, by linarith, fiveQuiet_low H hj⟩
  · rw [a1]; exact ⟨by linarith [h.left], by linarith [h.right], h.low⟩

/-- What an end has done for `z` stays done. -/
theorem fiveOutside_keep {p q : Config n} (R : FiveOutsideRound p q a b) (H : Pair (-1) p a b) (hz : z ∈ fiveQuietInner a b) (he : e = a ∨ e = b)
    (D : FiveOutsideDone p a b e z) : FiveOutsideDone q a b e z := by
  rcases R.mid z hz with h | h
  swap
  · exact Or.inl h
  rcases D with D | D
  · left; rw [h]; exact fiveOutside_flatWide D R.left R.right R.levA
  right
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  have h0 := R.left
  have h1 := R.right
  unfold FiveOutsideSettled at D ⊢
  rw [h]
  rcases he with rfl | rfl
  · rw [abs_of_neg (by linarith)] at D ⊢; rw [R.levA]; linarith
  · rw [abs_of_pos (by linarith)] at D ⊢; rw [R.levB]; linarith

/-- **An active end that sees `z` has done its part for `z` after the round.** -/
theorem fiveOutside_act (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (H : Pair (-1) (c r) a b)
    (nd : ¬ Departure (c r) (c (r + 1))) (hz : z ∈ fiveQuietInner a b) (he : e = a ∨ e = b) (ha : e ∈ σ r) (sz : SeesOpaque (c r) e z) :
    FiveOutsideDone (c (r + 1)) a b e z := by
  have R := fiveOutside_round hχ hr few H nd
  by_cases D : FiveSettledRunFlat (c r a) (c r b) (c r z)
  · exact fiveOutside_keep R H hz he (Or.inl D)
  have out : ¬ InDisc (c r a) (c r b) (c r z) := fun h => D (fiveSettledRun_flat (fiveQuiet_lt H) (fiveQuiet_low H hz) h)
  rcases R.mid z hz with st | st
  swap
  · exact Or.inl st
  right
  obtain ⟨s, hs, es⟩ := hr.step r
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
  have G := fiveQuiet_end_sees (χ := χ) (col := col) (τ := σ r) (hr.inj r) H hs hz out
  rw [← es] at G
  have H1 := fiveSettledRun_right H
  have hb : Broad (c r) := ⟨a, b, fiveQuiet_lt H⟩
  obtain ⟨oa, ob⟩ := fiveSettledRun_noOver H
  rcases he with rfl | rfl
  · rcases (run_rounds hχ hr r).top (-1) e (Or.inr rfl) hb H.he oa with h | ⟨h, h'⟩ | h
    · exact absurd sz (G.1 ha h)
    · exact fiveOutside_seen hr H h za zb sz st h'
    · exact absurd ⟨-1, e, Or.inr rfl, H.he, h.1⟩ nd
  · rcases (run_rounds hχ hr r).top 1 e (Or.inl rfl) hb H1.he ob with h | ⟨h, h'⟩ | h
    · exact absurd sz (G.2 ha h)
    · exact fiveOutside_seen hr H1 h zb za sz st h'
    · exact absurd ⟨1, e, Or.inl rfl, H1.he, h.1⟩ nd

/-- While no end goes inside, the pair stays, and what is done stays done. -/
theorem fiveOutside_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (H : Pair (-1) (c u) a b)
    (nd : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) (h : u ≤ r) (h' : r ≤ T) :
    Pair (-1) (c r) a b ∧ ∀ e z, (e = a ∨ e = b) → z ∈ fiveQuietInner a b → FiveOutsideDone (c u) a b e z → FiveOutsideDone (c r) a b e z := by
  induction r, h using Nat.le_induction with
  | base => exact ⟨H, fun _ _ _ _ D => D⟩
  | succ r h ih =>
    obtain ⟨K, D⟩ := ih (by omega)
    have R := fiveOutside_round hχ hr few K (nd r h (by omega))
    exact ⟨R.pair, fun e z he hz D0 => fiveOutside_keep R K hz he (D e z he hz D0)⟩

/-- **If each end, at some time in which it is active, sees each robot below, then all are less deep than a landing afterwards**: `FiveSettledRunSoft` holds.  The robots outside the
disc may be as deep as they like. -/
theorem fiveOutside_soft (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (H : Pair (-1) (c u) a b) (uT : u ≤ T)
    (nd : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1)))
    (see : ∀ e z, (e = a ∨ e = b) → z ∈ fiveQuietInner a b → FiveOutsideDone (c u) a b e z ∨ ∃ r, u ≤ r ∧ r < T ∧ e ∈ σ r ∧ SeesOpaque (c r) e z) :
    FiveSettledRunSoft (c T) a b := by
  have K := fun {r} (h : u ≤ r) (h' : r ≤ T) => fiveOutside_run hχ hr few H nd h h'
  have done : ∀ e z, (e = a ∨ e = b) → z ∈ fiveQuietInner a b → FiveOutsideDone (c T) a b e z := fun e z he hz => by
    rcases see e z he hz with h | ⟨r, r1, r2, r3, r4⟩
    · exact (K uT le_rfl).2 e z he hz h
    · have D := fiveOutside_act hχ hr few (K r1 r2.le).1 (nd r r1 r2) hz he r3 r4
      exact (fiveOutside_run hχ hr few (K (by omega : u ≤ r + 1) r2).1 (fun x h h' => nd x (by omega) h') r2 le_rfl).2 e z he hz D
  have P := (K uT le_rfl).1
  refine ⟨P, fun z hz => ?_⟩
  rcases done a z (Or.inl rfl) hz with h | h
  · exact h
  rcases done b z (Or.inr rfl) hz with h' | h'
  · exact h'
  exact fiveSettledRun_flat (fiveQuiet_lt P) (fiveQuiet_low P hz) (fiveOutside_both P hz h h')

/-- An active end sees a robot for which it has not yet done its part. -/
def FiveOutsideNew (σ : RoundSchedule (Fin n)) (c : ℕ → Config n) (a b : Fin n) (r : ℕ) : Prop :=
  ∃ e z, (e = a ∨ e = b) ∧ z ∈ fiveQuietInner a b ∧ e ∈ σ r ∧ SeesOpaque (c r) e z ∧ ¬ FiveOutsideDone (c r) a b e z

/-- **At most six rounds in which an active end sees a robot for which it has not done its part**, as long as no end goes inside. -/
theorem fiveOutside_six (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (H : Pair (-1) (c u) a b)
    (nd : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) : ((Finset.Ico u T).filter (FiveOutsideNew σ c a b)).card ≤ 6 := by
  have hc : (({a, b} : Finset (Fin n)) ×ˢ fiveQuietInner a b).card ≤ 6 := by
    rw [Finset.card_product]
    have h1 : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    calc _ ≤ 2 * 3 := Nat.mul_le_mul h1 few
      _ = 6 := rfl
  refine le_trans ?_ hc
  have key : ∀ r ∈ (Finset.Ico u T).filter (FiveOutsideNew σ c a b), ∃ x ∈ ({a, b} : Finset (Fin n)) ×ˢ fiveQuietInner a b,
      ¬ FiveOutsideDone (c r) a b x.1 x.2 ∧ ∀ r', r < r' → r' ≤ T → FiveOutsideDone (c r') a b x.1 x.2 := fun r h => by
    obtain ⟨h1, e, z, he, hz, h2, h3, h4⟩ := Finset.mem_filter.1 h
    obtain ⟨r1, r2⟩ := Finset.mem_Ico.1 h1
    refine ⟨(e, z), Finset.mem_product.2 ⟨by simpa using he, hz⟩, h4, fun r' h5 h6 => ?_⟩
    have P := (fiveOutside_run hχ hr few H nd r1 r2.le).1
    have P' := (fiveOutside_run hχ hr few H nd (by omega : u ≤ r + 1) r2).1
    exact (fiveOutside_run hχ hr few P' (fun x h h' => nd x (by omega) h') h5 h6).2 e z he hz (fiveOutside_act hχ hr few P (nd r r1 r2) hz he h2 h3)
  have : Nonempty (Fin n × Fin n) := ⟨(a, b)⟩
  choose! g g1 g2 g3 using key
  refine Finset.card_le_card_of_injOn g g1 fun r hr r' hr' e => ?_
  by_contra hne
  have l1 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hr).1).2
  have l2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hr').1).2
  rcases lt_or_gt_of_ne hne with h | h
  · have := g3 r hr r' h l2.le
    rw [e] at this; exact g2 r' hr' this
  · have := g3 r' hr' r h l1.le
    rw [← e] at this; exact g2 r hr this

/-- `fiveSettledRun_goal` from `FiveSettledRunSoft`: five robots, at most 907 epochs to `Goal3`, if no end goes inside before. -/
theorem fiveOutside_after (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1)))
    (S : FiveSettledRunSoft (c (t 0)) a b) (nG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r))
    (nd : ∀ r, t 0 ≤ r → r < t N → ¬ Departure (c r) (c (r + 1))) : N ≤ 907 := by
  have ab : a ≠ b := fun h => by have := fiveQuiet_lt S.pair; rw [h] at this; exact lt_irrefl _ this
  have few := fiveQuiet_card hn ab
  obtain ⟨P, R⟩ := fiveSettledRun_history hχ hr hn S (fun r h h' h2 => nG r h h' (Or.inl h2)) nd
  rcases R with R | ⟨x, x1, x2, R⟩
  · exact (fiveQuiet_stretch_le hχ ⟨hr, few, P, R, nG⟩ hE le_rfl le_rfl).trans (by norm_num)
  have E : Epochs σ N t fun i => t (i + 1) := fun i hi => ⟨hE i hi, le_rfl⟩
  have mn : ∀ {i j}, i ≤ j → j ≤ N → t i ≤ t j := fun h h' => E.mono h h'
  obtain ⟨i, i1, i2, i3⟩ := fiveQuiet_find x1 x2
  have k1 : i ≤ 453 := fiveQuiet_stretch_le (s := t 0) (T := t i) hχ
    ⟨hr, few, fun r h h' => P r h (h'.trans (mn i1.le le_rfl)), fun r h h' => R r h (h'.trans_le (mn i1.le le_rfl)) (by omega), fun r h h' => nG r h (h'.trans_le (mn i1.le le_rfl))⟩
    (fun k hk => hE k (by omega)) le_rfl le_rfl
  have h0 : t 0 ≤ t (i + 1) := mn (by omega) (by omega)
  have k2 : N - (i + 1) ≤ 453 := fiveQuiet_stretch_le (s := t (i + 1)) (T := t N) (t := fun k => t (i + 1 + k)) hχ
    ⟨hr, few, fun r h h' => P r (h0.trans h) h', fun r h h' => R r (h0.trans h) h' (by omega), fun r h h' => nG r (h0.trans h) h'⟩
    (fun k hk => hE (i + 1 + k) (by omega)) le_rfl (by show t (i + 1 + (N - (i + 1))) ≤ t N; rw [show i + 1 + (N - (i + 1)) = N by omega])
  omega

/-- **Five robots: at most `k + 907` epochs to `Goal3`**, from level ends above all others with robots outside the disc at any depth, if no end goes inside before and if in the first
`k` epochs each end, at some time in which it is active, sees each robot below. -/
theorem fiveOutside_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (kN : k ≤ N)
    (H : Pair (-1) (c (t 0)) a b) (nG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r)) (nd : ∀ r, t 0 ≤ r → r < t N → ¬ Departure (c r) (c (r + 1)))
    (see : ∀ e z, (e = a ∨ e = b) → z ∈ fiveQuietInner a b → FiveOutsideDone (c (t 0)) a b e z ∨ ∃ r, t 0 ≤ r ∧ r < t k ∧ e ∈ σ r ∧ SeesOpaque (c r) e z) :
    N ≤ k + 907 := by
  have ab : a ≠ b := fun h => by have := fiveQuiet_lt H; rw [h] at this; exact lt_irrefl _ this
  have E : Epochs σ N t fun i => t (i + 1) := fun i hi => ⟨hE i hi, le_rfl⟩
  have h0 : t 0 ≤ t k := E.mono (Nat.zero_le _) kN
  have h1 : t k ≤ t N := E.mono kN le_rfl
  have S := fiveOutside_soft hχ hr (fiveQuiet_card hn ab) H h0 (fun r h h' => nd r h (h'.trans_le h1)) see
  have e : k + (N - k) = N := by omega
  have := fiveOutside_after (N := N - k) (t := fun i => t (k + i)) hχ hr hn (fun i hi => hE (k + i) (by omega)) S
    (fun r h h' => nG r (h0.trans h) (by simpa only [e] using h')) fun r h h' => nd r (h0.trans h) (by simpa only [e] using h')
  omega

end Rounds

/-! ## No constant bounds the rounds -/

section Many

/-- Level ends at `0` and `X`, and three robots at depth `1` close to the column of the left end. -/
def fiveOutsideCfg (ε X : ℝ) : Config 5 := ![!₂[0, 0], !₂[X, 0], !₂[ε, -1], !₂[2 * ε, -1], !₂[3 * ε, -1]]

variable {ε X : ℝ} {χ : Choice}

theorem fiveOutside_cfgA (ε X : ℝ) : fiveOutsideCfg ε X 0 0 = 0 ∧ fiveOutsideCfg ε X 0 1 = 0 := by simp [fiveOutsideCfg]

theorem fiveOutside_cfgB (ε X : ℝ) : fiveOutsideCfg ε X 1 0 = X ∧ fiveOutsideCfg ε X 1 1 = 0 := by simp [fiveOutsideCfg]

theorem fiveOutside_cfgIn (h : 0 < ε) {j : Fin 5} (hj : j ∈ fiveQuietInner (0 : Fin 5) 1) :
    ε ≤ fiveOutsideCfg ε X j 0 ∧ fiveOutsideCfg ε X j 0 ≤ 3 * ε ∧ fiveOutsideCfg ε X j 1 = -1 := by
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  rcases fiveFlagFive_five j with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl j0
  · exact absurd rfl j1
  all_goals simp [fiveOutsideCfg]; try constructor
  all_goals linarith

theorem fiveOutside_cfgPair (h : 0 < ε) (hX : 1 ≤ X) (hs : 3 * ε * X < 1) : Pair (-1) (fiveOutsideCfg ε X) 0 1 := by
  obtain ⟨a0, a1⟩ := fiveOutside_cfgA ε X
  obtain ⟨b0, b1⟩ := fiveOutside_cfgB ε X
  have h3 : 3 * ε < 1 := by nlinarith
  refine fiveSettledRun_pair (by rw [a0, b0]; linarith) (by rw [a1, b1]) fun j hj => ?_
  obtain ⟨j0, j1, j2⟩ := fiveOutside_cfgIn (X := X) h hj
  rw [a0, a1, b0, j2]; exact ⟨by linarith, by linarith, by norm_num⟩

theorem fiveOutside_cfgOut (h : 0 < ε) (hX : 1 ≤ X) (hs : 3 * ε * X < 1) {j : Fin 5} (hj : j ∈ fiveQuietInner (0 : Fin 5) 1) :
    ¬ InDisc (fiveOutsideCfg ε X 0) (fiveOutsideCfg ε X 1) (fiveOutsideCfg ε X j) := by
  intro hD
  have hD := (inDisc_iff (fiveQuiet_lt (fiveOutside_cfgPair h hX hs))).1 hD
  obtain ⟨a0, a1⟩ := fiveOutside_cfgA ε X
  obtain ⟨b0, -⟩ := fiveOutside_cfgB ε X
  obtain ⟨j0, j1, j2⟩ := fiveOutside_cfgIn (X := X) h hj
  rw [a0, a1, b0, j2] at hD
  nlinarith

theorem fiveOutside_cfgInj (h : 0 < ε) (hX : 1 ≤ X) (hs : 3 * ε * X < 1) : Function.Injective (fiveOutsideCfg ε X) := by
  have h3 : 3 * ε < 1 := by nlinarith
  intro i j hij
  have e0 := congrArg (fun y : P => y 0) hij
  have e1 := congrArg (fun y : P => y 1) hij
  rcases fiveFlagFive_five i with rfl | rfl | rfl | rfl | rfl <;> rcases fiveFlagFive_five j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; simp [fiveOutsideCfg] at e0 e1; done)
    | (exfalso; simp [fiveOutsideCfg] at e0 e1; linarith)

/-- **One round in which only the right end is active**: it goes further out, to at most `11 X`, and nobody else moves. -/
theorem fiveOutside_step {m : ℕ} (col : Fin 5 → Fin m) (h : 0 < ε) (hX : 1 ≤ X) (hs : 3 * ε * X < 1) :
    ∃ X', step5 χ 5 m col {1} (fun _ => 1) (fiveOutsideCfg ε X) = fiveOutsideCfg ε X' ∧ X < X' ∧ X' ≤ 11 * X := by
  have H := fiveOutside_cfgPair h hX hs
  have H1 := fiveSettledRun_right H
  have hp := fiveOutside_cfgInj h hX hs
  obtain ⟨a0, a1⟩ := fiveOutside_cfgA ε X
  obtain ⟨b0, b1⟩ := fiveOutside_cfgB ε X
  have h3 : 3 * ε < 1 := by nlinarith
  have hIn := fun {j} hj => fiveOutside_cfgIn (X := X) h (j := j) hj
  have hOut := fun {j} hj => fiveOutside_cfgOut h hX hs (j := j) hj
  have stay : ∀ i : Fin 5, i ≠ 1 → step5 χ 5 m col {1} (fun _ => 1) (fiveOutsideCfg ε X) i = fiveOutsideCfg ε X i := fun i hi => ite_eq_right (by simpa using hi)
  have go := fiveFlagFive_step (χ := χ) (col := col) (p := fiveOutsideCfg ε X) (i := 1) (τ := {1}) rfl
  have other : ∀ (Y : ℝ) (i : Fin 5), i ≠ 1 → fiveOutsideCfg ε X i = fiveOutsideCfg ε Y i := fun Y i hi => by
    rcases fiveFlagFive_five i with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | rfl
  -- the right end sees a robot below
  obtain ⟨l, hl, sl⟩ : ∃ l ∈ fiveQuietInner (0 : Fin 5) 1, SeesOpaque (fiveOutsideCfg ε X) 1 l := by
    have h2 : (2 : Fin 5) ∈ fiveQuietInner (0 : Fin 5) 1 := fiveQuiet_inner.2 ⟨by decide, by decide⟩
    by_cases s2 : SeesOpaque (fiveOutsideCfg ε X) 1 2
    · exact ⟨2, h2, s2⟩
    · obtain ⟨l, hl, -, -, -, s⟩ := fiveQuiet_hider hp H (Or.inr (fiveQuiet_low H h2)) s2
      exact ⟨l, hl, s⟩
  generalize hp' : fiveOutsideCfg ε X = p at *
  generalize hS : (globalView col p 1).image Prod.fst = S at *
  have memA : p 0 ∈ S := by rw [← hS]; exact mem_vis.2 ⟨0, by decide, H1.sees, rfl⟩
  have memL : p l ∈ S := by rw [← hS]; exact mem_vis.2 ⟨l, (fiveQuiet_inner.1 hl).2, sl, rfl⟩
  have cases' : ∀ y ∈ S, y = p 0 ∨ ∃ j ∈ fiveQuietInner (0 : Fin 5) 1, y = p j := fun y hy => by
    rw [← hS] at hy
    obtain ⟨j, j1, -, rfl⟩ := mem_vis.1 hy
    by_cases j0 : j = 0
    · exact Or.inl (by rw [j0])
    · exact Or.inr ⟨j, fiveQuiet_inner.2 ⟨j0, j1⟩, rfl⟩
  have bd : ∀ y ∈ S, 0 ≤ y 0 ∧ y 0 < X ∧ -1 ≤ y 1 ∧ y 1 ≤ 0 := fun y hy => by
    rcases cases' y hy with rfl | ⟨j, hj, rfl⟩
    · rw [a0, a1]; exact ⟨le_rfl, by linarith, by norm_num, le_rfl⟩
    · obtain ⟨j0, j1, j2⟩ := hIn hj
      rw [j2]; exact ⟨by linarith, by linarith, le_rfl, by norm_num⟩
  have right : RightTerm (p 1) S := fun y hy => Or.inl (by rw [b0]; exact (bd y hy).2.1)
  have nleft : ¬ LeftTerm (p 1) S := fun h' => by
    rcases h' _ memA with h' | ⟨h', -⟩ <;> rw [a0, b0] at h' <;> linarith
  have lend : leftEnd S = p 0 := by
    obtain ⟨l1, l2⟩ := left_mem (S := S) ⟨_, memA⟩
    rcases cases' _ l1 with h' | ⟨j, hj, h'⟩
    · exact h'
    · have := l2 _ memA
      rw [h', a0] at this
      linarith [(hIn hj).1]
  have wide : Wide5 (leftEnd S) (p 1) S := by
    rw [lend]
    exact ⟨by rw [a1, b1], p l, memL, by rw [(hIn hl).2.2, a1]; norm_num, hOut hl⟩
  have val : rule5By χ (p 1) (globalView col p 1) = farR (insert (p 1) S) := by
    unfold rule5By
    rw [hS, ite_eq_left (Or.inr right)]
    unfold endRule5
    rw [ite_eq_left ⟨fun y hy => by rw [b0]; exact (bd y hy).2.1.ne, fun y hy => by rw [b1]; exact (bd y hy).2.2.2⟩, ite_eq_right nleft, ite_eq_left wide]
  -- the numbers
  have mB : p 1 ∈ insert (p 1) S := Finset.mem_insert_self _ _
  have bd' : ∀ y ∈ insert (p 1) S, 0 ≤ y 0 ∧ y 0 ≤ X ∧ -1 ≤ y 1 ∧ y 1 ≤ 0 := fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [b0, b1]; exact ⟨by linarith, le_rfl, by norm_num, le_rfl⟩
    · obtain ⟨y0, y1, y2, y3⟩ := bd y hy; exact ⟨y0, y1.le, y2, y3⟩
  have e1 : highOf (insert (p 1) S) (fun y : P => y 0) = X := (FiveFresh.highOf_eq mB fun y hy => by rw [b0]; exact (bd' y hy).2.1).trans b0
  have e2 : highOf (insert (p 1) S) (fun y : P => y 1) = 0 := (FiveFresh.highOf_eq mB fun y hy => by rw [b1]; exact (bd' y hy).2.2.2).trans b1
  have e3 : lowOf (insert (p 1) S) (fun y : P => y 0) = 0 := FiveMirror.low_eq (fun y hy => (bd' y hy).1) ⟨_, Finset.mem_insert_of_mem memA, a0⟩
  have e4 : lowOf (insert (p 1) S) (fun y : P => y 1) = -1 := FiveMirror.low_eq (fun y hy => (bd' y hy).2.2.1) ⟨_, Finset.mem_insert_of_mem memL, (hIn hl).2.2⟩
  have es : span (insert (p 1) S) = X + 1 := by unfold span; rw [e1, e2, e3, e4]; ring
  have k1 : (1 : ℝ) ≤ (insert (p 1) S).card := by exact_mod_cast Finset.card_pos.2 ⟨_, mB⟩
  have k2 : ((insert (p 1) S).card : ℝ) ≤ 5 := by
    have : (insert (p 1) S).card ≤ 5 := by
      calc _ ≤ (Finset.univ.image p).card := Finset.card_le_card fun y hy => by
            rcases Finset.mem_insert.1 hy with rfl | hy
            · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            · rcases cases' y hy with rfl | ⟨j, -, rfl⟩ <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
        _ = 5 := by simp
    exact_mod_cast this
  refine ⟨X + (insert (p 1) S).card * (X + 1), funext fun i => ?_, by nlinarith, by nlinarith⟩
  by_cases hi : i = 1
  · rw [hi, go, val]
    unfold farR
    rw [e1, e2, es]; rfl
  · rw [stay i hi]; exact other _ i hi

/-- Two colours, one on both ends and one on the three others. -/
def fiveOutsideCol : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]

/-- **No constant bounds the rounds with a widening before `FiveSettledRunSoft`, not even within the first epoch**: for every choice and every `K` there is a fair run of five robots with
two colours that starts from level ends above all others.  In each of its first `K` rounds an end goes further out and no end goes inside.  Up to round `K` the same pair stays,
`Goal3` does not hold and `FiveSettledRunSoft` does not hold for any two robots.  The left end is not active in these rounds, so all this is less than one epoch: a bound on EPOCHS is
not refuted. -/
theorem fiveOutside_many (hχ : Chooser χ) (K : ℕ) : ∃ (σ : RoundSchedule (Fin 5)) (c : ℕ → Config 5), Run (step5 χ) fiveOutsideCol σ c ∧ TwoColours fiveOutsideCol ∧
    (∀ r, r < K → WideRound (c r) (c (r + 1)) ∧ ¬ Departure (c r) (c (r + 1))) ∧
    (∀ r, r ≤ K → Pair (-1) (c r) 0 1 ∧ ¬ Goal3 5 2 fiveOutsideCol (c r) ∧ ∀ a b, ¬ FiveSettledRunSoft (c r) a b) ∧
    ∀ u, u ≤ K → ¬ RoundEpoch σ 0 u := by
  let σ : RoundSchedule (Fin 5) := fun t => if t < K then {1} else Set.univ
  have hσ : IsSSync σ := by
    refine ⟨fun t => ?_, fun a t => ⟨t + K, by omega, ?_⟩⟩
    · show (if t < K then ({1} : Set (Fin 5)) else Set.univ).Nonempty
      split_ifs
      · exact ⟨1, rfl⟩
      · exact ⟨1, trivial⟩
    · show a ∈ (if t + K < K then ({1} : Set (Fin 5)) else Set.univ)
      rw [ite_eq_right (by omega)]; trivial
  let ε : ℝ := 1 / (4 * 11 ^ K)
  have pK : (0 : ℝ) < 11 ^ K := by positivity
  have h0 : 0 < ε := by positivity
  have hsm : ∀ {r : ℕ} {X : ℝ}, r ≤ K → X ≤ 11 ^ r → 3 * ε * X < 1 := fun {r X} h h' => by
    have h1 : X ≤ 11 ^ K := h'.trans (pow_le_pow_right₀ (by norm_num) h)
    have h2 : ε * 11 ^ K = 1 / 4 := by show 1 / (4 * 11 ^ K) * 11 ^ K = (1 : ℝ) / 4; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
  have tw : Twice fiveOutsideCol := by unfold Twice; decide
  have hr := fiveNextPair_isRun (col := fiveOutsideCol) hχ tw hσ (s := fun _ _ => 1) (fun _ _ => Or.inl rfl)
    (fiveOutside_cfgInj (X := 1) h0 le_rfl (hsm (Nat.zero_le K) (by norm_num)))
  have st : ∀ r, fiveNextPairRun χ fiveOutsideCol σ (fun _ _ => 1) (fiveOutsideCfg ε 1) (r + 1) =
    step5 χ 5 2 fiveOutsideCol (σ r) (fun _ => 1) (fiveNextPairRun χ fiveOutsideCol σ (fun _ _ => 1) (fiveOutsideCfg ε 1) r) := fun _ => rfl
  have s0 : fiveNextPairRun χ fiveOutsideCol σ (fun _ _ => 1) (fiveOutsideCfg ε 1) 0 = fiveOutsideCfg ε 1 := rfl
  generalize fiveNextPairRun χ fiveOutsideCol σ (fun _ _ => 1) (fiveOutsideCfg ε 1) = c at hr st s0
  have key : ∀ r, r ≤ K → ∃ X, c r = fiveOutsideCfg ε X ∧ 1 ≤ X ∧ X ≤ 11 ^ r := fun r => by
    induction r with
    | zero => exact fun _ => ⟨1, s0, le_rfl, by norm_num⟩
    | succ r ih =>
      intro h
      obtain ⟨X, e, x1, x2⟩ := ih (by omega)
      obtain ⟨X', e', x3, x4⟩ := fiveOutside_step (χ := χ) fiveOutsideCol h0 x1 (hsm (by omega) x2)
      refine ⟨X', ?_, by linarith, by rw [pow_succ]; linarith⟩
      rw [st, show σ r = {1} from ite_eq_left (by omega), e, e']
  refine ⟨σ, c, hr, ⟨0, 2, by decide⟩, fun r h => ?_, fun r h => ?_, fun u h hE => ?_⟩
  · obtain ⟨X, e, x1, x2⟩ := key r h.le
    have sm := hsm h.le x2
    obtain ⟨X', e', x3, -⟩ := fiveOutside_step (χ := χ) fiveOutsideCol h0 x1 sm
    have e2 : c (r + 1) = fiveOutsideCfg ε X' := by rw [st, show σ r = {1} from ite_eq_left h, e, e']
    have H := fiveOutside_cfgPair h0 x1 sm
    have H1 := fiveSettledRun_right H
    rw [e, e2]
    refine ⟨⟨1, 1, Or.inl rfl, H1.he, (fiveSettledRun_noOver H).2, ?_⟩, fun D => ?_⟩
    · rw [(fiveOutside_cfgB _ _).1, (fiveOutside_cfgB _ _).1]; linarith
    · rcases fiveFourWhole_who H D with h | h
      · rw [(fiveOutside_cfgA _ _).1, (fiveOutside_cfgA _ _).1] at h; exact lt_irrefl _ h
      · rw [(fiveOutside_cfgB _ _).1, (fiveOutside_cfgB _ _).1] at h; linarith
  · obtain ⟨X, e, x1, x2⟩ := key r h
    have sm := hsm h x2
    have H := fiveOutside_cfgPair h0 x1 sm
    have h2 : (2 : Fin 5) ∈ fiveQuietInner (0 : Fin 5) 1 := fiveQuiet_inner.2 ⟨by decide, by decide⟩
    rw [e]
    refine ⟨H, fiveOutside_goal H h2 (fiveOutside_cfgOut h0 x1 sm h2), fun a b S => ?_⟩
    have ea : a = 0 := outer_unique S.pair.he H.he
    have eb : b = 1 := outer_unique S.pair.hf H.hf
    subst ea eb
    have f := (S.flat 2 h2).f1
    have c2 : fiveOutsideCfg ε X 2 0 = ε ∧ fiveOutsideCfg ε X 2 1 = -1 := by simp [fiveOutsideCfg]
    rw [(fiveOutside_cfgA _ _).1, (fiveOutside_cfgA _ _).2, (fiveOutside_cfgB _ _).1, c2.1, c2.2] at f
    linarith
  · obtain ⟨r, -, r2, h3⟩ := hE.2 0
    have : (0 : Fin 5) ∈ (if r < K then ({1} : Set (Fin 5)) else Set.univ) := h3
    rw [ite_eq_left (by omega)] at this
    exact absurd this (by decide)

end Many

end

end MobilityMatters.Survey.Separation.Opaque.FiveOutside
