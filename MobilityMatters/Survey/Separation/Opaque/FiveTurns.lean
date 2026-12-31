module

public import MobilityMatters.Survey.Separation.Opaque.FiveRelays

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: the turns per epoch

Hub task #7135, on **our** revised program (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed,
for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23).  The task is to prove or refute `∃ c, Lifts5 c`: before the
ends are level, an end moves in at most `c n` epochs.  **`Lifts5` and `Relays5` stay OPEN: neither proved nor refuted, and no run with two
turns was constructed.**  What is proved: a necessary condition for a second turn (`turn5_steep`), and that `Lifts5` is the same as a
linear bound on certain epochs (`lifts5_iff_answers`).

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16, the bound before level ends | `RevisedFive.Lifts5` | OPEN: neither proved nor refuted |
| what is left, per epoch | `Answers5` | STATED ONLY; not refuted either |
| the same bound, from `Answers5 k` | `lifts5_of_answers` | PROVED (CONDITIONAL: `Answers5 k`), gives `Lifts5 (2 k + 5)` |
| nothing is lost by this | `answers5_of_lifts`, `lifts5_iff_answers` | PROVED: `Lifts5 c` gives `Answers5 c`, so `(∃ c, Lifts5 c) ↔ ∃ k, Answers5 k` |
| the relays of #7098 | `FiveLosses.Relays5` | OPEN; not used here |
| an end that does not go inwards goes out at least twice as far as up | `end_far`, `wide5`, `run_wide` | PROVED for every choice, hypotheses: distinct robots, not in one column, signs `1` or `-1` |
| the steep robot in one configuration | `steep` | PROVED, hypotheses: distinct robots; `o = 1 ∨ o = -1`; `c'` is further in than `b`; `b` sees only robots of the circle over itself and `c'`; `k` is lower than `b` and at least twice as far away in the columns as in the levels |
| no round brings a robot above the highest level | `top_mono` | PROVED, hypotheses: `Round`, `Sharp`, `Broad` |
| two turns next to each other: a steep robot moved, or the partner or the robot of the shade moved | `turn_steep` | PROVED for every step rule, hypotheses: `Rounds5`, `Wide` in every round, no end goes inside between the two rounds |
| the same for the fifth revision | `turn5_steep` | PROVED, hypotheses: `Chooser χ`, a run, not in one column at the start, ends not level, no end goes inside between the two rounds |
| two epochs in a row in which no side is slow hold a turn, a move of a robot that is no end, and the answer | `answer_of_tops`, `answer_of_quick` | PROVED for every step rule with `Rounds5` |
| slow epochs before the first departure of the side: at most `n` for each side | `first_slow` | PROVED for every step rule with `Rounds5` (consecutive epochs, at least one robot) |
| at most `2 R + 4 n + 2` epochs, `R` the number of restless ones | `epochs_restless` | PROVED for every step rule with `Rounds5` from the second epoch on (consecutive epochs, at least one robot) |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

No survey row is booked.

## The count per epoch

A side is **slow** in an epoch if somebody is above its end in every round of it (`Slow`).  Take two epochs in a row in which no side is slow.  In
the first one both ends are at the top at some time, first that of a side `o`, then the other one.  The ends are not level, so the end of the
side `o` went inside between.  In the second epoch the end of the side `o` is at the top again, so the other end went inside too.  This is a turn
and its answer, and by `FiveRelays.turn_needs_inner` a robot that is no end moved between (`Answer`).  So of two epochs in a row one is slow, or the two
hold an answered turn.  Slow epochs before the first departure of the side cost at most `n` for each side, since the front grows in each of
them.  Left are the **restless** epochs: an answered turn, or a slow side whose end went inside before (`Relapse`).

`Answers5` counts epochs, not rounds: many turns in one epoch count once, and moves of robots that lie in no answered turn count nothing.  Since `Lifts5`
gives it back, a refutation of `Answers5` for every `k` refutes `Lifts5` for every `c`.

## What a second turn needs

Let the left end go inside with the partner `c`, and let `k` be the robot of the shade (`FiveRelays.shade`).  A right end that climbs goes out at least
twice as far as up.  So when it is at the top it sees the way to `k` under a slope of at most `1 / 2`.  If it goes inside, with the partner `c'`, the
first robot `u` on this way is on the circle over the two, and the angle at `u` is a right one.  So `u` hangs below `c'` **at least twice as deep as it is
away from the column of `c'`**.  If `c` and `k` did not move, `u` did.

BY HAND, not proved: this is why the planted starts of #7114 gave no second turn.
* A robot that sinks once from the highest level goes down by less than a third of the way to the next column in sight.  So one sink does not
  make it steep, if the robot of that column stays.  Each further sink from below asks for ends in sight on the own level of the robot.
* A long move onto a circle over robots of the highest level can make it steep.  But then no third robot of this level may be in sight.  So `c'` is
  one end of the circle, and all lower robots on the other side of `c'` are hidden; or `c'` is hidden.  The robot next to `c'` on this side, among those
  higher than `k`, cannot hide anything so, since what hides must lie between.
* Not excluded: many sinks of one robot, with a new robot on its level each time; long moves along a false circle by the stages 3 to 5; a partner or a robot of
  the shade that moves; a highest level that all robots leave.  So this is **no proof that a second turn is impossible**, and no run with one was found.

BY HAND, not proved: after an end went inside, the new end is on the emptied circle and sees `c`, so it is at the top after one climb, unless a robot that is no end
moved first.  So a relapse needs such a move too.

## Tests

No new program was run for this file.  The searches of #7090, #7098 and #7114 (1500 bits, **not exact arithmetic**) never had two rounds in one run in
which an end goes inside, so they say nothing on a second turn.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveTurns

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveLosses
open MobilityMatters.Survey.Separation.Opaque.FiveRelays

noncomputable section

open Classical

/-! ## An end goes out at least twice as far as it goes up -/

section Far

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {A : Finset P} {z : P} {o : ℝ} {e : Fin n}

theorem span_ge (hz : z ∈ A) : highOf A (fun q => q 1) - z 1 ≤ span A ∧ 0 ≤ span A := by
  have h1 := Distinct.lowOf_le hz fun y : P => y 0
  have h2 := Distinct.le_highOf hz fun y : P => y 0
  have h3 := Distinct.lowOf_le hz fun y : P => y 1
  have h4 := Distinct.le_highOf hz fun y : P => y 1
  simp only at h1 h2 h3 h4
  unfold span
  constructor <;> linarith

/-- The way of the left end to its new place. -/
theorem farL_far (hz : z ∈ A) (hc : 2 ≤ A.card) : 2 * (farL A 1 - z 1) ≤ z 0 - farL A 0 := by
  obtain ⟨h1, h2⟩ := span_ge hz
  have h3 := Distinct.lowOf_le hz fun y : P => y 0
  have h4 : (2 : ℝ) * span A ≤ A.card * span A := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h2
  have e0 : farL A 0 = lowOf A (fun q => q 0) - A.card * span A := by simp [farL]
  have e1 : farL A 1 = highOf A fun q => q 1 := by simp [farL]
  simp only at h3
  rw [e0, e1]; linarith

/-- The way of the right end to its new place. -/
theorem farR_far (hz : z ∈ A) (hc : 2 ≤ A.card) : 2 * (farR A 1 - z 1) ≤ farR A 0 - z 0 := by
  obtain ⟨h1, h2⟩ := span_ge hz
  have h3 := Distinct.le_highOf hz fun y : P => y 0
  have h4 : (2 : ℝ) * span A ≤ A.card * span A := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h2
  have e0 : farR A 0 = highOf A (fun q => q 0) + A.card * span A := by simp [farR]
  have e1 : farR A 1 = highOf A fun q => q 1 := by simp [farR]
  simp only at h3
  rw [e0, e1]; linarith

/-- An end that goes inside does not go up, in its frame. -/
theorem inside_down (hm : 0 < m) {a b : P} (hab : a 0 < b 0) (ha : a 1 = q e 1) (ho : o = 1 ∨ o = -1) :
    endDest3 a b (q e) (globalView col q e) ((globalView col q e).image Prod.fst) o = q e ∨
      endDest3 a b (q e) (globalView col q e) ((globalView col q e).image Prod.fst) o 1 ≤ q e 1 := by
  unfold endDest3
  split_ifs with d
  · obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := chart (viewAt a b (q e) (globalView col q e))) hm o
    obtain ⟨-, g2, -, -⟩ := go_spec (D := viewAt a b (q e) (globalView col q e)) hm (z := q e)
      ((globalView col q e).image Prod.fst) hab (target_grid hm ho f1 f2.le)
    right; rw [← ha]; exact g2.le
  · exact Or.inl rfl

/-- **The new place of an end in its frame**: if it does not go inwards, it goes out at least twice as far as up. -/
theorem end_far (hm : 0 < m) (hq : Function.Injective q) (hS : ((globalView col q e).image Prod.fst).Nonempty) :
    (LeftTerm (q e) ((globalView col q e).image Prod.fst) →
      endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 ≤ q e 0 →
      2 * (endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 1 - q e 1) ≤
        q e 0 - endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0) ∧
    (¬ LeftTerm (q e) ((globalView col q e).image Prod.fst) → RightTerm (q e) ((globalView col q e).image Prod.fst) →
      q e 0 ≤ endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 →
      2 * (endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 1 - q e 1) ≤
        endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 - q e 0) := by
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hc : 2 ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by
    rw [Finset.card_insert_of_notMem (own_not hq)]
    have := hS.card_pos
    omega
  have hL := farL_far hz hc
  have hR := farR_far hz hc
  constructor
  · intro h
    unfold endRule5
    rw [ite_eq_left h, ite_eq_left h]
    by_cases hs : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
        ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1
    · rw [ite_eq_left hs]
      split_ifs
      · exact fun _ => hL
      · obtain ⟨hbS, -⟩ := right_mem hS
        have hab : q e 0 < rightEnd ((globalView col q e).image Prod.fst) 0 := by
          rcases h _ hbS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (hs.1 _ hbS)
        intro h0
        rcases inside_down (col := col) (q := q) (e := e) hm hab rfl (Or.inr rfl) with h1 | h1
        · rw [h1]; linarith
        · linarith
    · rw [ite_eq_right hs]; exact fun _ => hL
  · intro h h'
    unfold endRule5
    rw [ite_eq_right h, ite_eq_right h]
    by_cases hs : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
        ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1
    · rw [ite_eq_left hs]
      split_ifs
      · exact fun _ => hR
      · obtain ⟨haS, -⟩ := left_mem hS
        have hab : leftEnd ((globalView col q e).image Prod.fst) 0 < q e 0 := by
          rcases h' _ haS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (hs.1 _ haS)
        intro h0
        by_cases d : Leaves3 (leftEnd ((globalView col q e).image Prod.fst)) (q e) (q e) (globalView col q e)
            ((globalView col q e).image Prod.fst) 1
        · rcases inside_down (col := col) (q := q) (e := e) hm hab d.1 (Or.inl rfl) with h1 | h1
          · rw [h1]; linarith
          · linarith
        · have h1 : endDest3 (leftEnd ((globalView col q e).image Prod.fst)) (q e) (q e) (globalView col q e)
              ((globalView col q e).image Prod.fst) 1 = q e := by unfold endDest3; rw [ite_eq_right d]
          rw [h1]; linarith
    · rw [ite_eq_right hs]; exact fun _ => hR

/-- **What is used of a round besides `Round` and `Sharp`**: an end that does not go inwards goes out at least twice as far as up. -/
def Wide (p q : Config n) : Prop := ∀ o e, o = 1 ∨ o = -1 → Outer o p e → o * p e 0 ≤ o * q e 0 →
  2 * (q e 1 - p e 1) ≤ o * q e 0 - o * p e 0

/-- **The rounds of the fifth revision are wide**, for every choice. -/
theorem wide5 (hp : Function.Injective p) (hb : Broad p) {σ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : Wide p (step5 χ n m col σ s p) := by
  intro o e ho he
  by_cases h : e ∈ σ
  · have st : step5 χ n m col σ s p e =
        Program.flip (s e) (rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
      rw [← dest5 (hs e)]; exact ite_eq_left h
    have hq := fl_inj (hs e) hp
    have ss : s e * s e = 1 := by rcases hs e with h | h <;> rw [h] <;> norm_num
    have h1 := outer_fl (hs e) he
    have ez : fl (s e) p e 0 = s e * p e 0 := flip_zero' _ _
    have e1 : fl (s e) p e 1 = p e 1 := flip_one' _ _
    have hT : LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∨
        RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) := by
      rcases (sg_mul (hs e) ho).1 with h2 | h2 <;> rw [h2] at h1
      · exact Or.inr ((term_iff hq).2.2 h1)
      · exact Or.inl ((term_iff hq).1.2 h1)
    have hS : ((globalView col (fl (s e) p) e).image Prod.fst).Nonempty := by
      have : ∃ j, j ≠ e := by
        obtain ⟨i, j, hij⟩ := id hb
        by_cases h : i = e
        · exact ⟨j, fun h' => by rw [h, h'] at hij; exact lt_irrefl _ hij⟩
        · exact ⟨i, h⟩
      obtain ⟨j, hj⟩ := this
      obtain ⟨k, hk, hv, -⟩ := Distinct.exists_sees hq hj
      exact ⟨_, mem_vis.2 ⟨k, hk, hv, rfl⟩⟩
    obtain ⟨hl, hr⟩ := end_far (col := col) (col e).pos hq hS
    rw [st, flip_zero', flip_one']
    unfold rule5By
    rw [ite_eq_left hT]
    generalize endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e) ((globalView col (fl (s e) p) e).image Prod.fst) = x at hl hr ⊢
    rw [ez, e1] at hl hr
    have back : p e 0 = s e * (s e * p e 0) := by linear_combination (-(p e 0)) * ss
    rcases (sg_mul (hs e) ho).1 with h2 | h2 <;> rw [h2] at h1
    · have hnl : ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) := fun h3 => by
        have h3 := (term_iff hq).1.1 h3
        obtain ⟨i, j, hij⟩ := id hb
        have a1 := h1.le i; have a2 := h1.le j; have a3 := h3.le i; have a4 := h3.le j
        have f : ∀ i, fl (s e) p i 0 = s e * p i 0 := fun i => flip_zero' _ _
        rw [f, f] at a1 a2 a3 a4
        rcases hs e with h | h <;> rw [h] at a1 a2 a3 a4 <;> linarith
      have g := hr hnl (hT.resolve_left hnl)
      have c1 : o * (s e * x 0) = x 0 := by rw [← mul_assoc, h2, one_mul]
      have c2 : o * p e 0 = s e * p e 0 := by
        rw [back, ← mul_assoc, h2, one_mul]; linear_combination (-(s e * p e 0)) * ss
      rw [c1, c2]; exact g
    · have g := hl ((term_iff hq).1.2 h1)
      have c1 : o * (s e * x 0) = -x 0 := by rw [← mul_assoc, h2]; ring
      have c2 : o * p e 0 = -(s e * p e 0) := by
        rw [back, ← mul_assoc, h2]; linear_combination (s e * p e 0) * ss
      rw [c1, c2]; intro h3
      have := g (by linarith)
      linarith
  · have : step5 χ n m col σ s p e = p e := ite_eq_right h
    rw [this]; intro _; linarith

theorem run_wide {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} (hr : Run (step5 χ) col σ p) (t : ℕ) (hb : Broad (p t)) :
    Wide (p t) (p (t + 1)) := by
  obtain ⟨s, hs, e⟩ := hr.step t
  rw [e]; exact wide5 (hr.inj t) hb hs

end Far

/-! ## The steep robot -/

section Steep

variable {n : ℕ} {q : Config n} {o : ℝ} {b c' k : Fin n}

/-- **The steep robot.**  The end `b` sees only robots of the circle over itself and `c'`, and `k` is lower than `b` and at least twice as far
away in the columns as in the levels.  Then the first robot `u` on the way from `b` to `k` hangs below `c'` at least twice as deep as it is
away from the column of `c'`. -/
theorem steep (hq : Function.Injective q) (ho : o = 1 ∨ o = -1) (hx : -o * q c' 0 < -o * q b 0) (hA : AllOn q b b c')
    (hk : q k 1 < q b 1) (hf : 2 * (q b 1 - q k 1) ≤ o * q k 0 - o * q b 0) :
    ∃ u, u ≠ b ∧ q k 1 ≤ q u 1 ∧ q u 1 < q b 1 ∧ o * q u 0 < o * q c' 0 ∧ o * q u 0 ≤ o * q k 0 ∧
      2 * (o * q c' 0 - o * q u 0) ≤ q b 1 - q u 1 := by
  have hno : -o = 1 ∨ -o = -1 := neg_side ho
  obtain ⟨u, hu, hv, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hq (i := b) (j := k)
    fun h => by rw [h] at hk; exact lt_irrefl _ hk
  have hu1 : q u 1 < q b 1 := by nlinarith
  have hC := hA.2 u hu hv
  have hu0 := circ_between hno hx hC hu1
  have e2 : o * q u 0 - o * q b 0 = t * (o * q k 0 - o * q b 0) := by linear_combination o * e0
  have hX : 2 * (q b 1 - q u 1) ≤ o * q u 0 - o * q b 0 := by
    rw [e2]
    have := mul_le_mul_of_nonneg_left hf t0.le
    linarith
  refine ⟨u, hu, by nlinarith, hu1, by linarith, ?_, ?_⟩
  · have : 0 ≤ o * q k 0 - o * q b 0 := by linarith
    nlinarith
  · unfold OnCirc midX radius at hC
    rw [div_pow, sq_abs] at hC
    have oo : o * o = 1 := by rcases ho with rfl | rfl <;> norm_num
    have h1 : (q b 1 - q u 1) ^ 2 = (o * q u 0 - o * q b 0) * (o * q c' 0 - o * q u 0) := by
      linear_combination hC - (q u 0 - q b 0) * (q c' 0 - q u 0) * oo
    have h2 : 0 < o * q c' 0 - o * q u 0 := by linarith
    have h3 : 2 * (q b 1 - q u 1) * (o * q c' 0 - o * q u 0) ≤ (q b 1 - q u 1) ^ 2 := by
      rw [h1]; exact mul_le_mul_of_nonneg_right hX h2.le
    have h4 : 0 < q b 1 - q u 1 := by linarith
    by_contra h5
    rw [not_le] at h5
    nlinarith

end Steep

/-! ## Two turns next to each other -/

section Turn

variable {n : ℕ} {p : ℕ → Config n} {σ : RoundSchedule (Fin n)} {o : ℝ} {x r r' T : ℕ}

/-- No round brings a robot above the highest level. -/
theorem top_mono {p q : Config n} {σ : Set (Fin n)} {L : ℝ} (R : Round σ p q) (S : Sharp p q) (hb : Broad p) (h : ∀ i, p i 1 ≤ L)
    (i : Fin n) : q i 1 ≤ L := by
  have ends : ∀ o, o = 1 ∨ o = -1 → Outer o p i → q i 1 ≤ L := fun o ho he => by
    by_cases hov : Over p i
    · by_cases hs : i ∈ σ
      · obtain ⟨-, ⟨j, -, h1⟩, -⟩ := R.climb o i ho hb he hs hov
        rw [h1]; exact h j
      · rw [R.idle i hs]; exact h i
    · exact (S.down o i ho he hov).trans (h i)
  by_cases h1 : Outer 1 p i
  · exact ends 1 (Or.inl rfl) h1
  by_cases h2 : Outer (-1) p i
  · exact ends (-1) (Or.inr rfl) h2
  cases R.mid i h1 h2 with
  | stay h3 => rw [h3]; exact h i
  | short _ h3 _ =>
    rcases h3 with h3 | h3
    · exact h3.trans (h i)
    · obtain ⟨c, -, h4⟩ := h3 1 (Or.inl rfl)
      exact h4.trans (h c)
  | long a b _ _ _ _ _ h3 _ => exact h3.le.trans (h a)

/-- **Two turns next to each other need a steep robot that moved.**  The end of the side `o` goes inside in round `r` with the partner `c`, the
end `b` of the other side in round `r'` with the partner `c'`, and no end goes inside between.  `k` is the robot of the shade.  If `c` and `k`
stand in round `r'` where they stood in round `r`, then a robot `u` that moved in between hangs below `c'`, beyond its column, higher
than `k`, and at least twice as deep as it is away from this column. -/
theorem turn_steep (H : Rounds5 σ p x T) (hW : ∀ s, x ≤ s → s < T → Wide (p s) (p (s + 1))) (ho : o = 1 ∨ o = -1)
    (hx : x ≤ r) (hrr : r < r') (hr' : r' < T)
    (h : DepartsAt o (p r) (p (r + 1))) (h' : DepartsAt (-o) (p r') (p (r' + 1)))
    (hd : ∀ s, r < s → s < r' → ¬ Departure (p s) (p (s + 1))) :
    ∃ e c k b c', Outer o (p r) e ∧ p r c 1 = p r e 1 ∧ AllOn (p r) e e c ∧ p r k 1 < p r c 1 ∧ o * p r c 0 < o * p r k 0 ∧
      (∀ i, p r i 1 < p r e 1 →
        (p r e 1 - p r k 1) * (o * p r e 0 - o * p r i 0) ≤ (p r e 1 - p r i 1) * (o * p r e 0 - o * p r k 0)) ∧ Outer (-o) (p r') b ∧
      p r' c' 1 = p r' b 1 ∧ AllOn (p r') b b c' ∧
      (p r' c ≠ p r c ∨ p r' k ≠ p r k ∨ ∃ u, u ≠ b ∧ p r' u ≠ p r u ∧ p r k 1 ≤ p r' u 1 ∧ p r' u 1 < p r' c' 1 ∧
        o * p r' u 0 < o * p r' c' 0 ∧ 2 * (o * p r' c' 0 - o * p r' u 0) ≤ p r' c' 1 - p r' u 1) := by
  have hno : -o = 1 ∨ -o = -1 := neg_side ho
  have hbr : Broad (p r) := H.broad r hx (by omega)
  obtain ⟨e, c, he, hov, hce, hcx, hxe, hcl, hA⟩ := departs_view H ho hx (by omega) h
  have htop : ∀ i, p r i 1 ≤ p r e 1 := fun i => not_lt.1 fun h => hov ⟨i, h⟩
  obtain ⟨b, hb, hbo⟩ := low_or (H.inj r) hbr (H.level r hx (by omega)) ho (departs_top H ho hx (by omega) h)
  have hbl : p r b 1 < p r e 1 := by obtain ⟨j, hj⟩ := id hbo; exact hj.trans_le (htop j)
  have hcb : c ≠ b := fun h => by rw [h] at hcl; linarith
  obtain ⟨k, hk, hck, hs⟩ := shade (H.inj r) ho he (hcx.trans hxe) hA hbl
  -- the end `b` from round `r` to round `r'`
  have inv : ∀ s, r + 1 ≤ s → s ≤ r' → (∀ i, p s i 1 ≤ p r e 1) ∧ Outer (-o) (p s) b ∧
      2 * (p s b 1 - p r b 1) ≤ -o * p s b 0 - -o * p r b 0 := by
    intro s hs1
    induction s, hs1 using Nat.le_induction with
    | base =>
      intro _
      exact ⟨top_mono (H.round r) (H.sharp r) hbr htop, over_outer (H.round r) hbr hno hb hbo,
        hW r hx (by omega) (-o) b hno hb (over_up (H.round r) hbr hno hb hbo).1⟩
    | succ s hs1 ih =>
      intro hs2
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have hbs : Broad (p s) := H.broad s (by omega) (by omega)
      have hD := hd s (by omega) (by omega)
      have := hW s (by omega) (by omega) (-o) b hno i2 (not_departs hD hno i2)
      exact ⟨top_mono (H.round s) (H.sharp s) hbs i1, (H.round s).outer hbs hD hno i2, by linarith⟩
  obtain ⟨i1, i2, i3⟩ := inv r' (by omega) le_rfl
  obtain ⟨b', c', hb', hov', -, h1, h2, hcl', hA'⟩ := departs_view H hno (by omega) hr' h'
  obtain rfl := outer_unique hb' i2
  refine ⟨e, c, k, b', c', he, hcl, hA, by rw [hcl]; exact hk, hck, hs, i2, hcl', hA', ?_⟩
  by_cases hc : p r' c = p r c
  swap
  · exact Or.inl hc
  by_cases hkk : p r' k = p r k
  swap
  · exact Or.inr (Or.inl hkk)
  refine Or.inr (Or.inr ?_)
  have hbt : p r' b' 1 = p r e 1 := le_antisymm (i1 b') (by
    rw [← hcl, ← hc]; exact not_lt.1 fun h => hov' ⟨c, h⟩)
  have hcc := row_partner (H.inj r') hA' hcb (by rw [hc, hcl, hbt]) (i2.le c)
  rw [hc] at hcc
  have pk : 0 < o * p r e 0 - o * p r k 0 := by
    rcases he k (fun h => by rw [h] at hk; exact lt_irrefl _ hk) with h | ⟨-, h⟩ <;> linarith
  -- `b` was not higher than `k`
  have hkb : p r e 1 - p r k 1 ≤ p r e 1 - p r b' 1 := by
    have g1 := hs b' hbl
    have g2 := hb.le k
    have g3 : (p r e 1 - p r k 1) * (o * p r e 0 - o * p r k 0) ≤ (p r e 1 - p r k 1) * (o * p r e 0 - o * p r b' 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact le_of_mul_le_mul_right (g3.trans g1) pk
  have hf : 2 * (p r' b' 1 - p r' k 1) ≤ o * p r' k 0 - o * p r' b' 0 := by
    have g2 := hb.le k
    rw [hkk, hbt]; rw [hbt] at i3; linarith
  obtain ⟨u, u1, u2, u3, u4, -, u6⟩ := steep (H.inj r') ho (h1.trans h2) hA' (by rw [hkk, hbt]; exact hk) hf
  refine ⟨u, u1, fun hu => ?_, by rw [← hkk]; exact u2, by rw [hcl']; exact u3, u4, by rw [hcl']; exact u6⟩
  rw [hkk] at u2
  rw [hu] at u2 u3 u4
  rw [hbt] at u3
  have g1 := hs u u3
  have g2 : p r e 1 - p r u 1 ≤ p r e 1 - p r k 1 := by linarith
  have g3 := mul_le_mul_of_nonneg_right g2 pk.le
  have g4 : (p r e 1 - p r k 1) * (o * p r e 0 - o * p r k 0) < (p r e 1 - p r k 1) * (o * p r e 0 - o * p r u 0) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  linarith

end Turn

/-! ## The count per epoch, for every step rule -/

section Count

variable {n : ℕ} {p : ℕ → Config n} {σ : RoundSchedule (Fin n)} {o : ℝ} {x y z w T N : ℕ} {t s : ℕ → ℕ}

/-- **The side `o` is slow** from round `x` on and before round `y`: somebody is above its end in each of these rounds. -/
def Slow (p : ℕ → Config n) (o : ℝ) (x y : ℕ) : Prop := ∀ r, x ≤ r → r < y → Low o (p r)

/-- **A turn with its answer** from round `x` on and before round `y`: the end of one side goes inside, then or later a robot moves that is no
end, and later the end of the other side goes inside. -/
def Answer (p : ℕ → Config n) (x y : ℕ) : Prop := ∃ (o : ℝ) (r s r' : ℕ), (o = 1 ∨ o = -1) ∧ x ≤ r ∧ r ≤ s ∧ s < r' ∧ r' < y ∧
  DepartsAt o (p r) (p (r + 1)) ∧ InnerMove (p s) (p (s + 1)) ∧ DepartsAt (-o) (p r') (p (r' + 1))

/-- **A side is slow after its end went inside**: slow from round `x` on and before round `y`, and its end went inside from round `z` on
and before round `x`. -/
def Relapse (p : ℕ → Config n) (z x y : ℕ) : Prop := ∃ (o : ℝ) (r : ℕ), (o = 1 ∨ o = -1) ∧ z ≤ r ∧ r < x ∧
  DepartsAt o (p r) (p (r + 1)) ∧ Slow p o x y

/-- **The restless epochs** among `[t i, s i)`, `1 ≤ i < N`: a turn is answered in this epoch or the next one, or a side is slow in
this epoch after its end went inside. -/
def restless (p : ℕ → Config n) (N : ℕ) (t s : ℕ → ℕ) : Finset ℕ := (Finset.Ico 1 N).filter fun i =>
  (i + 1 < N ∧ Answer p (t i) (s (i + 1))) ∨ Relapse p (t 1) (t i) (s i)

/-- The end of the side `o` is at the top in round `x`, that of the other side in round `y`, and that of the side `o` again in round `z`:
so a turn was answered, and between the two a robot moved that is no end. -/
theorem answer_of_tops (H : Rounds5 σ p w T) (ho : o = 1 ∨ o = -1) (hw : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z < T)
    (h1 : ¬ Low o (p x)) (h2 : ¬ Low (-o) (p y)) (h3 : ¬ Low o (p z)) : Answer p x z := by
  have l2 := low_or (H.inj y) (H.broad y (by omega) (by omega)) (H.level y (by omega) (by omega)) (neg_side ho) h2
  rw [neg_neg] at l2
  have l3 := low_or (H.inj z) (H.broad z (by omega) hz.le) (H.level z (by omega) hz) ho h3
  obtain ⟨r, r1, r2, r3, -⟩ := last_departure (H.mono hw) ho h1 hxy (by omega) l2
  obtain ⟨r', r1', r2', r3', -⟩ := last_departure (H.mono (hw.trans hxy)) (neg_side ho) h2 hyz hz.le l3
  obtain ⟨s, s1, s2, s3⟩ := turn_needs_inner H ho (hw.trans r1) (by omega) (by omega) r3 r3'
  exact ⟨o, r, s, r', ho, r1, s1, s2, r2', r3, s3, r3'⟩

/-- **Two epochs in a row in which no side is slow hold a turn with its answer.** -/
theorem answer_of_quick {a b c d : ℕ} (H : Rounds5 σ p w T) (hw : w ≤ a) (hbc : b ≤ c) (hd : d ≤ T)
    (h1 : ∀ o, o = 1 ∨ o = -1 → ¬ Slow p o a b) (h2 : ∀ o, o = 1 ∨ o = -1 → ¬ Slow p o c d) : Answer p a d := by
  have top : ∀ {o u v}, ¬ Slow p o u v → ∃ r, u ≤ r ∧ r < v ∧ ¬ Low o (p r) := fun h => by
    unfold Slow at h; push Not at h; exact h
  obtain ⟨u, u1, u2, u3⟩ := top (h1 1 (Or.inl rfl))
  obtain ⟨v, v1, v2, v3⟩ := top (h1 (-1) (Or.inr rfl))
  have widen : ∀ {x z}, a ≤ x → z < d → Answer p x z → Answer p a d := fun hx hz ⟨o, r, s, r', h1, h2, h3, h4, h5, h6⟩ =>
    ⟨o, r, s, r', h1, by omega, h3, h4, by omega, h6⟩
  rcases le_total u v with h | h
  · obtain ⟨z, z1, z2, z3⟩ := top (h2 1 (Or.inl rfl))
    exact widen u1 z2 (answer_of_tops H (Or.inl rfl) (by omega) h (by omega) (by omega) u3 v3 z3)
  · obtain ⟨z, z1, z2, z3⟩ := top (h2 (-1) (Or.inr rfl))
    exact widen v1 z2 (answer_of_tops H (Or.inr rfl) (by omega) h (by omega) (by omega) v3 (by rwa [neg_neg]) z3)

/-- **The slow epochs before the first departure of the side** are at most `n`. -/
theorem first_slow (e : Fin n) (hN : 1 ≤ N) (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1))
    (H : Rounds5 σ p (t 1) (t N)) (ho : o = 1 ∨ o = -1) :
    ((Finset.Ico 1 N).filter fun i => Slow p o (t i) (s i) ∧ ∀ r, t 1 ≤ r → r < t i → ¬ DepartsAt o (p r) (p (r + 1))).card ≤ n := by
  have mono : ∀ i, 1 ≤ i → i ≤ N → t 1 ≤ t i := fun i h1 h2 => by
    rcases Nat.lt_or_ge 1 i with h | h
    · exact (hE 1 (by omega)).1.1.trans (in_order hE h h2)
    · rw [show i = 1 by omega]
  obtain ⟨y, y1, y2, y3, y4⟩ := first_top o p (mono N hN le_rfl)
  refine le_trans (Finset.card_le_card fun i hi => ?_) ((inside_le_rise hE H ho y1 y2 y3).trans (rise_le H ho (y1.trans y2)))
  obtain ⟨hi, h1, h2⟩ := Finset.mem_filter.1 hi
  obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
  have hti := mono i hi1 hi2.le
  have hsN := in_order hE hi2 le_rfl
  obtain ⟨r, r1, r2, -⟩ := (hE i hi2).1.2 e
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hi2, hti, ?_⟩
  by_contra hy
  have h3 : ¬ Low o (p y) := y4.resolve_left (by omega)
  rcases Nat.lt_or_ge y (t i) with h4 | h4
  · obtain ⟨u, u1, u2, u3, -⟩ := last_departure (H.mono y1) ho h3 h4.le (by omega) (h1 (t i) le_rfl (by omega))
    exact h2 u (by omega) u2 u3
  · exact h3 (h1 y h4 (by omega))

/-- If of two numbers in a row one is in `A`, then `A` holds nearly half of them. -/
theorem half_count {A : Finset ℕ} (h : ∀ i, 1 ≤ i → i + 1 < N → i ∈ A ∨ i + 1 ∈ A) : N ≤ 2 * A.card + 2 := by
  have h1 : Finset.Ico 1 (N - 1) ⊆ A ∪ A.image fun i => i - 1 := fun i hi => by
    obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hi
    rcases h i h2 (by omega) with h4 | h4
    · exact Finset.mem_union_left _ h4
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i + 1, h4, by omega⟩)
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 : (A.image fun i => i - 1).card ≤ A.card := Finset.card_image_le
  rw [Nat.card_Ico] at h2
  omega

/-- **The epochs before level ends**: at most `4 n + 2`, and two for each restless epoch. -/
theorem epochs_restless (e : Fin n) (hN : 1 ≤ N) (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1))
    (H : Rounds5 σ p (t 1) (t N)) : N ≤ 2 * (restless p N t s).card + (4 * n + 2) := by
  let F : ℝ → Finset ℕ := fun o => (Finset.Ico 1 N).filter fun i =>
    Slow p o (t i) (s i) ∧ ∀ r, t 1 ≤ r → r < t i → ¬ DepartsAt o (p r) (p (r + 1))
  have hF : ∀ o, o = 1 ∨ o = -1 → (F o).card ≤ n := fun o ho => first_slow e hN hE H ho
  have hs : ∀ o, o = 1 ∨ o = -1 → ∀ i, 1 ≤ i → i < N → Slow p o (t i) (s i) → i ∈ restless p N t s ∪ (F 1 ∪ F (-1)) := by
    intro o ho i h1 h2 h3
    by_cases h4 : ∀ r, t 1 ≤ r → r < t i → ¬ DepartsAt o (p r) (p (r + 1))
    · have h5 : i ∈ F o := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, h3, h4⟩
      refine Finset.mem_union_right _ ?_
      rcases ho with rfl | rfl
      · exact Finset.mem_union_left _ h5
      · exact Finset.mem_union_right _ h5
    · push Not at h4
      obtain ⟨r, r1, r2, r3⟩ := h4
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, Or.inr ⟨o, r, ho, r1, r2, r3, h3⟩⟩)
  have key := half_count (N := N) (A := restless p N t s ∪ (F 1 ∪ F (-1))) fun i h1 h2 => by
    by_cases a1 : ∃ o, (o = 1 ∨ o = -1) ∧ Slow p o (t i) (s i)
    · obtain ⟨o, ho, h⟩ := a1
      exact Or.inl (hs o ho i h1 (by omega) h)
    by_cases a2 : ∃ o, (o = 1 ∨ o = -1) ∧ Slow p o (t (i + 1)) (s (i + 1))
    · obtain ⟨o, ho, h⟩ := a2
      exact Or.inr (hs o ho (i + 1) (by omega) h2 h)
    refine Or.inl (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, Or.inl ⟨h2, ?_⟩⟩))
    have hti : t 1 ≤ t i := by
      rcases Nat.lt_or_ge 1 i with h | h
      · exact (hE 1 (by omega)).1.1.trans (in_order hE h (by omega))
      · rw [show i = 1 by omega]
    exact answer_of_quick H hti (hE i (by omega)).2 (in_order hE h2 le_rfl) (fun o ho h => a1 ⟨o, ho, h⟩) fun o ho h => a2 ⟨o, ho, h⟩
  have h1 := Finset.card_union_le (restless p N t s) (F 1 ∪ F (-1))
  have h2 := Finset.card_union_le (F 1) (F (-1))
  have h3 := hF 1 (Or.inl rfl)
  have h4 := hF (-1) (Or.inr rfl)
  omega

end Count

/-! ## The fifth revision -/

section Fifth

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} {χ : Choice}

/-- From the second epoch on the rounds before level ends are as the count needs them. -/
theorem rounds5_of_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (e : Fin n) {N : ℕ} (hN : 1 ≤ N) {t s : ℕ → ℕ}
    (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (p r)) :
    Rounds5 σ p (t 1) (t N) := by
  have h0 := hE 0 hN
  have h01 : s 0 ≤ t 1 := h0.2
  have h1N : t 1 ≤ t N := by
    rcases Nat.lt_or_ge 1 N with h | h
    · exact (hE 1 h).1.1.trans (in_order hE h le_rfl)
    · rw [show N = 1 by omega]
  have hR := run_rounds hχ hr
  have hb := broad_from hr.inj hR (broad_of_epoch hr.inj hR h0.1 (two_robots hr e) fun r h h' => hL r h (by omega)) (u := t N)
    (fun r h h' => hL r (h0.1.1.trans h) h')
  exact ⟨hr.inj, hR, run_sharp hχ hr, fun r h h' => hb r (h01.trans h) h', fun r h h' => hL r ((h0.1.1.trans h01).trans h) h'⟩

/-- **Two turns next to each other need a steep robot that moved**, for runs of the fifth revision and every choice (`turn_steep`). -/
theorem turn5_steep (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) {x r r' T : ℕ} (hb : Broad (p x))
    (hL : ∀ r, x ≤ r → r < T → ¬ Level (p r)) {o : ℝ} (ho : o = 1 ∨ o = -1) (hx : x ≤ r) (hrr : r < r') (hr' : r' < T)
    (h : DepartsAt o (p r) (p (r + 1))) (h' : DepartsAt (-o) (p r') (p (r' + 1)))
    (hd : ∀ s, r < s → s < r' → ¬ Departure (p s) (p (s + 1))) :
    ∃ e c k b c', Outer o (p r) e ∧ p r c 1 = p r e 1 ∧ AllOn (p r) e e c ∧ p r k 1 < p r c 1 ∧ o * p r c 0 < o * p r k 0 ∧
      (∀ i, p r i 1 < p r e 1 →
        (p r e 1 - p r k 1) * (o * p r e 0 - o * p r i 0) ≤ (p r e 1 - p r i 1) * (o * p r e 0 - o * p r k 0)) ∧ Outer (-o) (p r') b ∧
      p r' c' 1 = p r' b 1 ∧ AllOn (p r') b b c' ∧
      (p r' c ≠ p r c ∨ p r' k ≠ p r k ∨ ∃ u, u ≠ b ∧ p r' u ≠ p r u ∧ p r k 1 ≤ p r' u 1 ∧ p r' u 1 < p r' c' 1 ∧
        o * p r' u 0 < o * p r' c' 0 ∧ 2 * (o * p r' c' 0 - o * p r' u 0) ≤ p r' c' 1 - p r' u 1) := by
  have hB := broad_from hr.inj (run_rounds hχ hr) hb hL
  exact turn_steep ⟨hr.inj, run_rounds hχ hr, run_sharp hχ hr, hB, hL⟩ (fun s h1 h2 => run_wide hr s (hB s h1 h2.le)) ho hx hrr hr'
    h h' hd

/-- **What is left of `Lifts5`, per epoch**: before level ends at most `k n` epochs are restless.  A restless epoch holds, together with the next
one, a turn, a move of a robot that is no end, and the answer of the other end; or an end is low all the time in it, after the end of its side
went inside.  STATED ONLY: not proved, and not refuted. -/
def Answers5 (k : ℕ) : Prop := ∀ χ, Chooser χ → ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n))
  (p : ℕ → Config n), Run (step5 χ) col σ p → ∀ (N : ℕ) (t s : ℕ → ℕ),
    (∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) → (∀ r, t 0 ≤ r → r < t N → ¬ Level (p r)) →
      (restless p N t s).card ≤ k * n

/-- **The reduction**: a linear bound on the restless epochs gives `Lifts5`. -/
theorem lifts5_of_answers {k : ℕ} (h : Answers5 k) : Lifts5 (2 * k + 5) := by
  intro χ hχ n m col σ p hr N t s _ hE hL
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨-, -, r, -, -, e, -⟩ := hE 0 hN
  have hE' : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1) := fun i hi => ⟨(hE i hi).1, (hE i hi).2.1⟩
  have h1 := epochs_restless e hN hE' (rounds5_of_epochs hχ hr e hN hE' hL)
  have h2 := h χ hχ n m col σ p hr N t s hE' hL
  have h3 : 2 ≤ n := by
    obtain ⟨i, j, hij⟩ := two_robots hr e
    have := i.isLt; have := j.isLt
    by_contra h
    exact hij (Fin.ext (by omega))
  rw [add_mul, mul_assoc]; omega

/-- **Nothing is lost**: `Lifts5` gives the bound on the restless epochs, since an end moves in every epoch before level ends. -/
theorem answers5_of_lifts {c : ℕ} (h : Lifts5 c) : Answers5 c := by
  intro χ hχ n m col σ p hr N t s hE hL
  rcases (restless p N t s).eq_empty_or_nonempty with h0 | ⟨i0, h0⟩
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨hi0, h0⟩ := Finset.mem_filter.1 h0
  obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi0
  have he : Nonempty (Fin n) := by
    rcases h0 with ⟨-, _, _, _, _, -, -, -, -, -, ⟨e, -⟩, -⟩ | ⟨_, _, -, -, -, ⟨e, -⟩, -⟩ <;> exact ⟨e⟩
  obtain ⟨e⟩ := he
  have H := rounds5_of_epochs hχ hr e (by omega) hE hL
  have mono : ∀ i, 1 ≤ i → i ≤ N → t 1 ≤ t i := fun i h1 h2 => by
    rcases Nat.lt_or_ge 1 i with h | h
    · exact (hE 1 (by omega)).1.1.trans (in_order hE h h2)
    · rw [show i = 1 by omega]
  have ext : ∀ {q : Config n} {o : ℝ} {e : Fin n}, (o = 1 ∨ o = -1) → Outer o q e → Extreme q e := fun {q o e} ho he => by
    rcases ho with rfl | rfl
    · exact Or.inr fun i hi => (he i hi).imp_left fun h => by linarith
    · exact Or.inl fun i hi => (he i hi).imp_left fun h => by linarith
  have h1 := h χ hχ n m col σ p hr (N - 1) (fun i => t (i + 1)) (fun i => s (i + 1)) trivial (fun i hi => by
    have hi' : i + 1 < N := by omega
    have g1 := mono (i + 1) (by omega) hi'.le
    have g2 := in_order hE hi' le_rfl
    have hb := H.broad (t (i + 1)) g1 ((hE _ hi').1.1.trans g2)
    obtain ⟨r, r1, r2, r3⟩ := epoch_climbs hr.inj (run_rounds hχ hr) (hE _ hi').1 hb fun r h1 h2 => H.level r (by omega) (by omega)
    refine ⟨(hE _ hi').1, (hE _ hi').2, r, r1, r2, ?_⟩
    rcases r3 with ⟨o, f, ho, hf, hs, hov⟩ | ⟨o, f, ho, hf, h3⟩
    · refine ⟨f, ext ho hf, fun h4 => ?_⟩
      have := ((run_rounds hχ hr r).climb o f ho (H.broad r (by omega) (by omega)) hf hs hov).1
      rw [h4] at this; exact lt_irrefl _ this
    · exact ⟨f, ext ho hf, fun h4 => by rw [h4] at h3; exact lt_irrefl _ h3⟩)
    (fun r h1 h2 => H.level r h1 (by simpa only [show N - 1 + 1 = N by omega] using h2))
  have h2 : (restless p N t s).card ≤ (Finset.Ico 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
  rw [Nat.card_Ico] at h2
  exact h2.trans h1

/-- **The task is this count**: `Lifts5` holds for some constant exactly if `Answers5` does. -/
theorem lifts5_iff_answers : (∃ c, Lifts5 c) ↔ ∃ k, Answers5 k :=
  ⟨fun ⟨c, h⟩ => ⟨c, answers5_of_lifts h⟩, fun ⟨_, h⟩ => ⟨_, lifts5_of_answers h⟩⟩

end Fifth

end

end MobilityMatters.Survey.Separation.Opaque.FiveTurns
