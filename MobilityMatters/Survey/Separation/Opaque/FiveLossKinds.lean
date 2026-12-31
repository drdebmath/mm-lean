module

public import MobilityMatters.Survey.Separation.Opaque.FiveSideRounds

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: which pairs of kinds give a loss, and a run with a loss

Hub task #7270 (continues #7257, `Opaque/FiveSideRounds.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046),
never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings belong to Lemma 3,
pp. 18-19).  No survey row is booked.

The kinds are those of `FiveSideRoundsKind`: 1 `sinkBy` from the top level of a view with ends on two levels, 2 `sinkBy` from the level of level
ends, 3 `sinkBy` inside the disc, 4 `downBy` onto the semicircle, 5 a shift along the semicircle (`slide5By`, `slide`).  A round is **calm**
(`FiveLossKindsCalm`) if the two ends rest and no other robot makes a `FiveLonelyArc`.

| source | Lean name | status |
|---|---|---|
| a robot below level ends that sees one of them has neither reason 1 nor reason 2, in either frame | `fiveLossKinds_blind` | PROVED for every `n`, hypotheses: `Pair` in this round, the robot is no end and sees an end, sign `1` or `-1` |
| with one other robot `k` below, a move of the five kinds is `sinkBy` over `k` in the same column, or ends on the circle over the ends; it is less than a third of the way to any other column | `fiveLossKinds_move` | PROVED, hypotheses: `Chooser χ`, distinct places, `Pair`, no robots but the ends, the mover and `k` |
| **item (1) for four robots: a calm loss round is the pair of kinds (3, 4) or (3, 5)**: the upper one of two robots in one column makes a short move down, the lower one lands on the semicircle; afterwards they are in two columns | `fiveLossKinds_loss` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` and `FiveLossKindsCalm` in this round, `FiveMixedRoundsLoss`; that (3, 5) occurs is from the search only |
| calm rounds of four robots are not wild | `fiveLossKinds_calm` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` and calm in this round |
| **item (3) for four robots, with "not calm" for "wild"**: losses `≤ 2 *` (rounds that are not calm) `+ 1` | `fiveLossKinds_count` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` with the same ends in all these rounds |
| at most one loss in a stretch of calm rounds | `fiveLossKinds_one` | PROVED, the same hypotheses, all rounds calm |
| **item (2): a run of the program with a loss in a round that is not wild** | `fiveLossKinds_run` | PROVED, hypothesis: every colour is on two robots (`Twice col`); `n = 4`, places given, the chooser is built in the proof |
| the pairs of kinds for five robots or more | no name | OPEN |
| losses in rounds that are neither wild nor calm (an end moves, or a `FiveLonelyArc`) | no name | OPEN; only counted in `fiveLossKinds_count` |
| a bound for five robots or more, or a run in which losses repeat | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as a statement for every choice and every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument for four robots

Let `e`, `f` be the level ends and `j`, `k` the two robots below.  Each of them sees an end, since `k` cannot be on both lines from `j` to the
ends.  So kinds 1 and 2 are out.  Kind 3 needs a robot in sight lower in the same column (nobody flanks, there is only one other robot
below), so both cannot have kind 3.  If both have kind 4 or 5, both end on the semicircle, and a line through two of its points meets
neither end.  So a loss is kind 3 of the upper one with kind 4 or 5 of the lower one, in one column.  Afterwards they are in two columns, and
calm rounds never bring them back into one, since each goes less than a third of the way.

## The run

The ends rest at `(-200, 0)`, `(200, 0)`; robots `2`, `3` are at `(-160, -116)`, `(-160, -119)` and are active in round `0`.  Robot `3` goes to the
semicircle just right of its column.  The line from there to `(200, 0)` passes through the box in which robot `2` chooses, and all but
countably many places of this line are good (`fiveLossKinds_line`).  So a chooser may take one, and robot `2` is then on the line of robot `3`
and the end.  The places are shown to exist, they are not given by numbers.

## The search before the proof

Scratch programs in Python, about 7 CPU-minutes, in the notes of #7270 (not in the repository), in which the free places are samples and
`Free5` is not tested.  Four robots: losses only for the pairs (3, 4), (3, 5), and at most one in a calm stretch.  Five robots: also (3, 3) and (4, 4), at
most one.  Six robots: also (3, 3), (4, 4) and (4, 5), at most two.  This is evidence, no proof; so the pairs excluded here for four robots are
not expected to be excluded for more.

## What is left, as a flat list

1. The pairs of kinds for five robots or more; by the search (3, 3), (4, 4) and (4, 5) are to be expected there.
2. A bound on the losses between two wild rounds for five robots or more, or a run in which losses and gains repeat.
3. For four robots: loss rounds that are not wild in which an end moves or a `FiveLonelyArc` is made.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveLossKinds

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
open MobilityMatters.Survey.Separation.Opaque.FiveLonely
open MobilityMatters.Survey.Separation.Opaque.FiveMixedRounds
open MobilityMatters.Survey.Separation.Opaque.FiveSideRounds

noncomputable section

open Classical

/-! ## Where the five kinds of moves end -/

section Kinds

variable {S : Finset P} {a b z : P} {χ : Choice}

theorem fiveLossKinds_sink_near (hχ : Chooser χ) (h : ∃ q ∈ S, q 0 ≠ z 0) : |sinkBy χ a b z S 0 - z 0| < horiz z S / 3 := by
  have hh := horiz_pos h
  unfold sinkBy
  obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := z) hχ fun w =>
    !₂[z 0 + w.1 * (inward a b z * (horiz z S / 3)), z 1 - w.2 * (min (near z S) (horiz z S) / 3)]
  rw [e]
  exact (FiveDistinct.inward_step (a := a) (b := b) hw.1.1 hw.1.2 (by positivity) le_rfl (by simp)).2.1

theorem fiveLossKinds_lower {X : ℝ} (h1 : a 0 ≤ X) (h2 : X ≤ b 0) : OnCirc a b (lower a b X) := by
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_nonneg (by linarith)]
  have h : (X - midX a b) ^ 2 ≤ radius a b ^ 2 := by
    rw [hr]; unfold midX; nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have := Real.sq_sqrt (sub_nonneg.2 h)
  show (X - midX a b) ^ 2 + (a 1 - √(radius a b ^ 2 - (X - midX a b) ^ 2) - a 1) ^ 2 = radius a b ^ 2
  linear_combination this

/-- A shift along the semicircle ends on it. -/
theorem fiveLossKinds_shift (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hC : OnCirc a b z) (hlt : z 1 < a 1) {X : ℝ}
    (hX : |lower a b X 0 - z 0| < horiz z S / 3) : OnCirc a b (lower a b X) := by
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have ha' := horiz_le ha h1.ne
  have hb' := horiz_le hb h2.ne'
  rw [abs_of_neg (by linarith)] at ha'
  rw [abs_of_pos (by linarith)] at hb'
  have hX : |X - z 0| < horiz z S / 3 := hX
  obtain ⟨h3, h4⟩ := abs_lt.1 hX
  exact fiveLossKinds_lower (by linarith) (by linarith)

end Kinds

/-! ## Kinds 1 and 2: the robot sees neither end -/

section Blind

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {i j k a b : Fin n} {χ : Choice} {o : ℝ} {e f : Fin n}

/-- The outermost robot in sight on the side of an end in sight is this end. -/
theorem fiveLossKinds_end (hab : q a 0 < q b 0)
    (hin : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1 ∧ q a 0 < q j 0 ∧ q j 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b) :
    (SeesOpaque q i a → leftEnd ((globalView col q i).image Prod.fst) = q a) ∧
      (SeesOpaque q i b → rightEnd ((globalView col q i).image Prod.fst) = q b) := by
  constructor
  · intro h
    refine InnerPoint.leftEnd_eq (mem_vis.2 ⟨a, ia.symm, h, rfl⟩) fun y hy hne => ?_
    obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
    by_cases jb : j = b
    · rw [jb]; exact hab
    · exact (hin j (fun h => hne (by rw [h])) jb).2.1
  · intro h
    refine InnerPoint.rightEnd_eq (mem_vis.2 ⟨b, ib.symm, h, rfl⟩) fun y hy hne => ?_
    obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
    by_cases ja : j = a
    · rw [ja]; exact hab
    · exact (hin j ja (fun h => hne (by rw [h]))).2.2

/-- **The first two reasons of a short move down need that the robot sees neither end**, in its frame. -/
theorem fiveLossKinds_high (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hin : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1 ∧ q a 0 < q j 0 ∧ q j 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (hs : SeesOpaque q i a ∨ SeesOpaque q i b)
    (h : (∀ y ∈ (globalView col q i).image Prod.fst, y 1 ≤ q i 1) ∨
      (leftEnd ((globalView col q i).image Prod.fst) 1 = rightEnd ((globalView col q i).image Prod.fst) 1 ∧
        q i 1 = leftEnd ((globalView col q i).image Prod.fst) 1)) : False := by
  obtain ⟨ea, eb⟩ := fiveLossKinds_end (col := col) hab hin ia ib
  have i1 := (hin i ia ib).1
  rcases h with h | ⟨h1, h2⟩
  · rcases hs with hs | hs
    · have := h _ (mem_vis.2 ⟨a, ia.symm, hs, rfl⟩); linarith
    · have := h _ (mem_vis.2 ⟨b, ib.symm, hs, rfl⟩); linarith
  · rcases hs with hs | hs
    · rw [ea hs] at h2; linarith
    · rw [h1, eb hs] at h2; linarith

/-- The two ends in the frame with the sign `s`, by their columns. -/
theorem fiveLossKinds_sides (H : Pair o p e f) {s : ℝ} (hs : s = 1 ∨ s = -1) : ∃ a b : Fin n, ((a = e ∧ b = f) ∨ (a = f ∧ b = e)) ∧
    fl s p a 1 = fl s p b 1 ∧ fl s p a 0 < fl s p b 0 ∧
    ∀ j, j ≠ a → j ≠ b → fl s p j 1 < fl s p a 1 ∧ fl s p a 0 < fl s p j 0 ∧ fl s p j 0 < fl s p b 0 := by
  have G := H.flip hs
  rcases G.ho with h1 | h1
  · refine ⟨f, e, Or.inr ⟨rfl, rfl⟩, G.lev, by have := G.lt; rw [h1] at this; linarith, fun k kf ke => ?_⟩
    have a1 := G.strict ke kf
    rw [h1] at a1
    exact ⟨by rw [G.lev]; exact G.low k ke kf, by linarith [a1.1], by linarith [a1.2]⟩
  · refine ⟨e, f, Or.inl ⟨rfl, rfl⟩, G.lev.symm, by have := G.lt; rw [h1] at this; linarith, fun k ke kf => ?_⟩
    have a1 := G.strict ke kf
    rw [h1] at a1
    exact ⟨G.low k ke kf, by linarith [a1.2], by linarith [a1.1]⟩

/-- **Kinds 1 and 2, for every number of robots**: a robot below level ends that sees one of them has neither of the first two reasons of
`FiveSideRoundsWhy` (the top level of a view with ends on two levels; the level of level ends), in either frame. -/
theorem fiveLossKinds_blind (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) (h : SeesOpaque p j e ∨ SeesOpaque p j f) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    ¬ ((leftEnd ((globalView col (fl s p) j).image Prod.fst) 1 ≠ rightEnd ((globalView col (fl s p) j).image Prod.fst) 1 ∧
        (fl s p j 1 = leftEnd ((globalView col (fl s p) j).image Prod.fst) 1 ∨
          fl s p j 1 = rightEnd ((globalView col (fl s p) j).image Prod.fst) 1) ∧
        ∀ y ∈ (globalView col (fl s p) j).image Prod.fst, y 1 ≤ fl s p j 1) ∨
      (leftEnd ((globalView col (fl s p) j).image Prod.fst) 1 = rightEnd ((globalView col (fl s p) j).image Prod.fst) 1 ∧
        fl s p j 1 = leftEnd ((globalView col (fl s p) j).image Prod.fst) 1)) := by
  intro hc
  obtain ⟨a, b, hE, hl, hab, hin⟩ := fiveLossKinds_sides H hs
  have vs : ∀ k, SeesOpaque (fl s p) j k ↔ SeesOpaque p j k := fun k => sees_flip hs p j k
  have hc' := hc.imp (fun h => h.2.2) id
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fiveLossKinds_high hl hab hin je jf (h.imp (vs _).2 (vs _).2) hc'
  · exact fiveLossKinds_high hl hab hin jf je (h.symm.imp (vs _).2 (vs _).2) hc'

end Blind

/-! ## Two level ends and two robots below -/

section Four

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {i j k a b : Fin n} {χ : Choice} {o : ℝ} {e f : Fin n} {x : P}

/-- With one other robot below, a robot below sees an end. -/
theorem fiveLossKinds_sees (hl : q a 1 = q b 1)
    (hin : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1 ∧ q a 0 < q j 0 ∧ q j 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (hall : ∀ r, r = a ∨ r = b ∨ r = i ∨ r = k) : SeesOpaque q i a ∨ SeesOpaque q i b := by
  obtain ⟨i1, i2, i3⟩ := hin i ia ib
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  rw [fiveLonely_sees] at h1 h2
  push Not at h1 h2
  obtain ⟨l, li, la, u, u0, u1, d0, d1⟩ := h1
  obtain ⟨l', li', lb', u', u0', u1', d0', d1'⟩ := h2
  have w1 := mul_pos u0 (sub_pos.2 i2)
  have w2 := mul_pos u0' (sub_pos.2 i3)
  have w3 := mul_pos (sub_pos.2 u1) (sub_pos.2 i1)
  have w4 := mul_pos (sub_pos.2 u1') (sub_pos.2 i1)
  have lk : l = k := by
    rcases hall l with h | h | h | h
    · exact absurd h la
    · rw [h, ← hl] at d1; linarith
    · exact absurd h li
    · exact h
  have lk' : l' = k := by
    rcases hall l' with h | h | h | h
    · rw [h, ← hl] at d1'; linarith
    · exact absurd h lb'
    · exact absurd h li'
    · exact h
  rw [lk] at d0
  rw [lk'] at d0'
  linarith

/-- **The moves of a robot below level ends with one other robot `k` below**, in its frame: `sinkBy` over `k` in its column, or a move
that ends on the circle over the two ends. -/
theorem fiveLossKinds_frame (hχ : Chooser χ) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hin : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1 ∧ q a 0 < q j 0 ∧ q j 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (hall : ∀ r, r = a ∨ r = b ∨ r = i ∨ r = k)
    (h : FiveSideRoundsKind χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i)
      ((globalView col q i).image Prod.fst) x) :
    |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 ∧
    ((x = sinkBy χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i)
        ((globalView col q i).image Prod.fst) ∧ q k 0 = q i 0 ∧ q k 1 < q i 1) ∨
      ((x = downBy χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i)
          ((globalView col q i).image Prod.fst) ∨
        x = slide5By χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i)
          ((globalView col q i).image Prod.fst) ∨
        x = slide (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i)
          ((globalView col q i).image Prod.fst)) ∧ OnCirc (q a) (q b) x)) := by
  obtain ⟨i1, i2, i3⟩ := hin i ia ib
  have hown := own_not (col := col) (i := i) hq
  have hs := fiveLossKinds_sees hl hin ia ib hall
  have hhigh := fiveLossKinds_high (col := col) hl hab hin ia ib hs
  obtain ⟨ea, eb⟩ := fiveLossKinds_end (col := col) hab hin ia ib
  -- who is in sight and not higher
  have low : ∀ y ∈ (globalView col q i).image Prod.fst, y 1 ≤ q i 1 → y = q k := fun y hy h => by
    obtain ⟨r, r1, -, rfl⟩ := mem_vis.1 hy
    rcases hall r with e | e | e | e
    · rw [e] at h; linarith
    · rw [e, ← hl] at h; linarith
    · exact absurd e r1
    · rw [e]
  have top : ∀ y ∈ (globalView col q i).image Prod.fst, y 1 = q a 1 → (y = q a ∧ SeesOpaque q i a) ∨ (y = q b ∧ SeesOpaque q i b) :=
    fun y hy h => by
      obtain ⟨r, -, r2, rfl⟩ := mem_vis.1 hy
      by_cases ra : r = a
      · rw [ra] at r2 ⊢; exact Or.inl ⟨rfl, r2⟩
      by_cases rb : r = b
      · rw [rb] at r2 ⊢; exact Or.inr ⟨rfl, r2⟩
      have := (hin r ra rb).1; linarith
  obtain ⟨y, hy⟩ : ((globalView col q i).image Prod.fst).Nonempty :=
    hs.elim (fun h => ⟨_, mem_vis.2 ⟨a, ia.symm, h, rfl⟩⟩) fun h => ⟨_, mem_vis.2 ⟨b, ib.symm, h, rfl⟩⟩
  have hL := (left_mem ⟨y, hy⟩).1
  have hR := (right_mem ⟨y, hy⟩).1
  have hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 :=
    hs.elim (fun h => ⟨_, mem_vis.2 ⟨a, ia.symm, h, rfl⟩, i2.ne⟩) fun h => ⟨_, mem_vis.2 ⟨b, ib.symm, h, rfl⟩, i3.ne'⟩
  -- level ends in sight with the robot in their disc are the two ends
  have both : leftEnd ((globalView col q i).image Prod.fst) 1 = rightEnd ((globalView col q i).image Prod.fst) 1 →
      InDisc (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i) →
      leftEnd ((globalView col q i).image Prod.fst) = q a ∧ rightEnd ((globalView col q i).image Prod.fst) = q b := by
    intro h1 h2
    have flat : leftEnd ((globalView col q i).image Prod.fst) = rightEnd ((globalView col q i).image Prod.fst) →
        leftEnd ((globalView col q i).image Prod.fst) 1 = q a 1 → False := fun h3 h4 => by
      rw [← h3] at h2
      unfold InDisc radius at h2
      rw [sub_self, abs_zero, h4] at h2
      nlinarith [sq_nonneg (q i 0 - midX (leftEnd ((globalView col q i).image Prod.fst)) (leftEnd ((globalView col q i).image Prod.fst))),
        mul_pos (sub_pos.2 i1) (sub_pos.2 i1)]
    rcases hs with hs | hs
    · have h3 := ea hs
      refine ⟨h3, ?_⟩
      rcases top _ hR (by rw [← h1, h3]) with h4 | h4
      · exact (flat (h3.trans h4.1.symm) (by rw [h3])).elim
      · exact h4.1
    · have h3 := eb hs
      refine ⟨?_, h3⟩
      rcases top _ hL (by rw [h1, h3, hl]) with h4 | h4
      · exact h4.1
      · exact (flat (h4.1.trans h3.symm) (by rw [h4.1, hl])).elim
  rcases h with ⟨h, -, h1 | h1 | ⟨h1, h2, h3, h4, h5⟩⟩ | ⟨h, h1, h2, h3, h4, h5, -⟩ | ⟨h1, h2, h3, h, h4⟩
  · exact (hhigh (Or.inl h1.2.2)).elim
  · exact (hhigh (Or.inr h1)).elim
  · refine ⟨by rw [h]; exact fiveLossKinds_sink_near hχ hc, Or.inl ⟨h, ?_⟩⟩
    rcases h5 with ⟨y, hy, y0, y1⟩ | ⟨⟨y, hy, y1, y0⟩, y', hy', y1', y0'⟩
    · have := low y hy y1.le
      rw [this] at y0 y1; exact ⟨y0, y1⟩
    · rw [low y hy y1.le] at y0
      rw [low y' hy' y1'.le] at y0'
      linarith
  · obtain ⟨e1, e2⟩ := both h3 h4
    refine ⟨?_, Or.inr ⟨Or.inl h, by rw [e1, e2] at h2; exact h2⟩⟩
    rw [h]; exact down5_near hχ hc (by rw [e1, e2]; exact hab) h4 h5
  · obtain ⟨e1, e2⟩ := both h2 (le_of_eq h1)
    have hab' : leftEnd ((globalView col q i).image Prod.fst) 0 < rightEnd ((globalView col q i).image Prod.fst) 0 := by rw [e1, e2]; exact hab
    have hn : |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 := by
      rcases h with h | h <;> rw [h]
      · exact slide5_near hχ hab' hL hown h1 h3
      · exact (slide_short hab' hL hR hown h1 h3).2.2.1
    refine ⟨hn, Or.inr ⟨Or.inr h, ?_⟩⟩
    rw [← e1, ← e2]
    rcases h with h | h
    · rw [h] at hn ⊢; exact fiveLossKinds_shift hab' hL hR h1 h3 hn
    · rw [h] at hn ⊢; exact fiveLossKinds_shift hab' hL hR h1 h3 hn

/-- The move of `j` to `x` is a `sinkBy` in its own frame. -/
def FiveLossKindsSink (χ : Choice) (col : Fin n → Fin m) (p : Config n) (j : Fin n) (x : P) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ y : P, x 0 = s * y 0 ∧ x 1 = y 1 ∧
    y = sinkBy χ (leftEnd ((globalView col (fl s p) j).image Prod.fst)) (rightEnd ((globalView col (fl s p) j).image Prod.fst))
      (fl s p j) ((globalView col (fl s p) j).image Prod.fst)

/-- The move of `j` to `x` is, in its own frame, a `downBy` (kind 4), or a `slide5By` or `slide` (kind 5). -/
def FiveLossKindsLand (χ : Choice) (col : Fin n → Fin m) (p : Config n) (j : Fin n) (x : P) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ y : P, x 0 = s * y 0 ∧ x 1 = y 1 ∧
    (y = downBy χ (leftEnd ((globalView col (fl s p) j).image Prod.fst)) (rightEnd ((globalView col (fl s p) j).image Prod.fst))
        (fl s p j) ((globalView col (fl s p) j).image Prod.fst) ∨
      y = slide5By χ (leftEnd ((globalView col (fl s p) j).image Prod.fst)) (rightEnd ((globalView col (fl s p) j).image Prod.fst))
        (fl s p j) ((globalView col (fl s p) j).image Prod.fst) ∨
      y = slide (leftEnd ((globalView col (fl s p) j).image Prod.fst)) (rightEnd ((globalView col (fl s p) j).image Prod.fst))
        (fl s p j) ((globalView col (fl s p) j).image Prod.fst))

/-- **The moves of a robot `j` below level ends `e`, `f` with one other robot `k` below**, one of the five kinds: the step is less than a
third of the way to any other column, and it is a `sinkBy` with `k` below `j` in its column, or it ends on the circle over `e`, `f`. -/
theorem fiveLossKinds_move (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f)
    (hall : ∀ r, r = e ∨ r = f ∨ r = j ∨ r = k) (h : FiveSideRoundsMove χ col p j x) :
    (∀ r, p r 0 ≠ p j 0 → |x 0 - p j 0| < |p r 0 - p j 0| / 3) ∧
    ((FiveLossKindsSink χ col p j x ∧ p k 0 = p j 0 ∧ p k 1 < p j 1) ∨ (FiveLossKindsLand χ col p j x ∧ Rim (p e) (p f) x)) := by
  obtain ⟨-, s, hs, y, x0, x1, K⟩ := h
  have hq := fl_inj hs hp
  have k0 : ∀ k, fl s p k 0 = s * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl s p k 1 = p k 1 := fun k => flip_one' _ _
  have ss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have sa : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have sd : ∀ u v : ℝ, |s * u - s * v| = |u - v| := fun u v => by rw [← mul_sub, abs_mul, sa, one_mul]
  have y0 : y 0 = s * x 0 := by rw [x0, ← mul_assoc, ss, one_mul]
  obtain ⟨a, b, hE, hl, hab, hin⟩ := fiveLossKinds_sides H hs
  have hj : j ≠ a ∧ j ≠ b ∧ ∀ r, r = a ∨ r = b ∨ r = j ∨ r = k := by
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨je, jf, hall⟩
    · refine ⟨jf, je, fun r => ?_⟩
      rcases hall r with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  obtain ⟨M1, M2⟩ := fiveLossKinds_frame (col := col) hχ hq hl hab hin hj.1 hj.2.1 hj.2.2 K
  constructor
  · intro r hr
    have h1 := FiveLifts.horiz_all (col := col) hq (i := j) r (by
      rw [k0, k0]; intro h; exact hr (by rcases hs with h' | h' <;> rw [h'] at h <;> linarith))
    rw [y0, k0, sd] at M1
    rw [k0, k0, sd] at h1
    linarith
  · refine M2.imp (fun h => ⟨⟨s, hs, y, x0, x1, h.1⟩, ?_, ?_⟩) fun h => ⟨⟨s, hs, y, x0, x1, h.1⟩, ?_⟩
    · have := h.2.1; rw [k0, k0] at this; rcases hs with h' | h' <;> rw [h'] at this <;> linarith
    · have := h.2.2; rwa [k1, k1] at this
    · have h2 := (onCirc_iff hab).1 h.2
      rw [k0, k0, k1, y0, ← x1] at h2
      have lev := H.lev
      unfold Rim
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with h' | h' <;> rw [h'] at h2
      · linarith
      · linarith
      · rw [← lev]; linarith
      · rw [← lev]; linarith

/-- Two places of a circle and an end of its level diameter are on no line. -/
theorem fiveLossKinds_chord {A B x y : P} (hl : A 1 = B 1) (hx : Rim A B x) (hy : Rim A B y) (hAB : A 0 ≠ B 0) (hxy : x 0 ≠ y 0)
    (xB : x 0 ≠ B 0) (yB : y 0 ≠ B 0) : turn x y B ≠ 0 := by
  intro T
  unfold Rim at hx hy
  unfold turn at T
  have : (B 0 - x 0) * (B 0 - y 0) * ((B 0 - A 0) * (x 0 - y 0)) = 0 := by
    have T' : (B 0 - y 0) * (x 1 - A 1) - (B 0 - x 0) * (y 1 - A 1) = 0 := by rw [hl]; linear_combination T
    linear_combination ((B 0 - y 0) * (x 1 - A 1) + (B 0 - x 0) * (y 1 - A 1)) * T' - (B 0 - y 0) ^ 2 * hx + (B 0 - x 0) ^ 2 * hy
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact xB (by linarith)
    · exact yB (by linarith)
  · rcases mul_eq_zero.1 h with h | h
    · exact hAB (by linarith)
    · exact hxy (by linarith)

theorem fiveLossKinds_rim {A B x : P} (hl : A 1 = B 1) (hx : Rim A B x) : Rim B A x := by
  unfold Rim at hx ⊢; rw [← hl]; linarith

end Four

/-! ## The loss rounds of four robots -/

section Rounds

variable {m : ℕ} {col : Fin 4 → Fin m} {o : ℝ} {e f : Fin 4} {χ : Choice} {σ : RoundSchedule (Fin 4)} {c : ℕ → Config 4} {t T r : ℕ}

/-- **A calm round**: the two ends rest, and nobody below makes a `FiveLonelyArc` (a dive or a long move on a semicircle). -/
def FiveLossKindsCalm {n : ℕ} (c : ℕ → Config n) (e f : Fin n) (r : ℕ) : Prop :=
  c (r + 1) e = c r e ∧ c (r + 1) f = c r f ∧ ∀ j, j ≠ e → j ≠ f → c (r + 1) j ≠ c r j → ¬ FiveLonelyArc (c r) j (c (r + 1) j)

/-- Two robots below are in one column. -/
def FiveLossKindsSame {n : ℕ} (c : ℕ → Config n) (e f : Fin n) (r : ℕ) : Prop :=
  ∃ j k, j ≠ e ∧ j ≠ f ∧ k ≠ e ∧ k ≠ f ∧ j ≠ k ∧ c r j 0 = c r k 0

theorem fiveLossKinds_all {j k : Fin 4} : e ≠ f → j ≠ e → j ≠ f → k ≠ e → k ≠ f → j ≠ k → ∀ r, r = e ∨ r = f ∨ r = j ∨ r = k := by
  revert e f j k; decide

/-- **A calm round of four robots is not wild.** -/
theorem fiveLossKinds_calm (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hC : FiveLossKindsCalm c e f r) :
    ¬ FiveMixedRoundsWild c r := by
  intro hW
  obtain ⟨h1, h2, h3⟩ := hC
  rcases fiveMixedRounds_wild hχ hr H hW with ⟨i, k, l, ik, li, lk, hi, hk, hl⟩ | h | h | ⟨j, je, jf, hj, h⟩
  · have ne : ∀ i, c (r + 1) i ≠ c r i → i ≠ e ∧ i ≠ f := fun i hi => ⟨fun h => hi (h ▸ h1), fun h => hi (h ▸ h2)⟩
    rcases fiveLossKinds_all H.ne.symm (ne i hi).1 (ne i hi).2 (ne k hk).1 (ne k hk).2 ik l with h | h | h | h
    · exact (ne l hl).1 h
    · exact (ne l hl).2 h
    · exact li h
    · exact lk h
  · exact h h1
  · exact h h2
  · exact h3 j je jf hj h

/-- What a robot below does in a calm round. -/
theorem fiveLossKinds_step (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hC : FiveLossKindsCalm c e f r)
    {j k : Fin 4} (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e) (kf : k ≠ f) (hjk : j ≠ k) (hj : c (r + 1) j ≠ c r j) :
    (∀ i, c r i 0 ≠ c r j 0 → |c (r + 1) j 0 - c r j 0| < |c r i 0 - c r j 0| / 3) ∧
    ((FiveLossKindsSink χ col (c r) j (c (r + 1) j) ∧ c r k 0 = c r j 0 ∧ c r k 1 < c r j 1) ∨
      (FiveLossKindsLand χ col (c r) j (c (r + 1) j) ∧ Rim (c r e) (c r f) (c (r + 1) j))) := by
  have M := ((fiveSideRounds_mover hχ hr H hj).resolve_left fun h => h.elim je jf).resolve_left (hC.2.2 j je jf hj)
  exact fiveLossKinds_move hχ (hr.inj r) H je jf (fiveLossKinds_all H.ne.symm je jf ke kf hjk) M

/-- **Calm rounds never bring the two robots below into one column.** -/
theorem fiveLossKinds_columns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hC : FiveLossKindsCalm c e f r)
    {j k : Fin 4} (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e) (kf : k ≠ f) (hjk : j ≠ k) (h : c r j 0 ≠ c r k 0) :
    c (r + 1) j 0 ≠ c (r + 1) k 0 := by
  intro h'
  have d : 0 < |c r k 0 - c r j 0| := abs_pos.2 (sub_ne_zero.2 h.symm)
  have a1 : |c (r + 1) j 0 - c r j 0| < |c r k 0 - c r j 0| / 3 := by
    by_cases hj : c (r + 1) j = c r j
    · rw [hj, sub_self, abs_zero]; positivity
    · exact (fiveLossKinds_step hχ hr H hC je jf ke kf hjk hj).1 k h.symm
  have a2 : |c (r + 1) k 0 - c r k 0| < |c r k 0 - c r j 0| / 3 := by
    by_cases hk : c (r + 1) k = c r k
    · rw [hk, sub_self, abs_zero]; positivity
    · have := (fiveLossKinds_step hχ hr H hC ke kf je jf hjk.symm hk).1 j h
      rwa [abs_sub_comm (c r j 0)] at this
  have a3 := abs_sub_le (c r k 0) (c (r + 1) k 0) (c r j 0)
  rw [abs_sub_comm (c r k 0) (c (r + 1) k 0), ← h'] at a3
  rw [← h'] at a2
  linarith

/-- **Which pairs of kinds give a loss, for four robots**: in a calm loss round the two robots below both move; one of them, `j`, was above the
other one, `k`, in its column and makes a short move down (`sinkBy`, kind 3); `k` goes to the semicircle over the ends (`downBy`, kind 4) or
shifts along it (kind 5).  Afterwards they are in two columns. -/
theorem fiveLossKinds_loss (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hC : FiveLossKindsCalm c e f r)
    (hL : FiveMixedRoundsLoss c r) :
    ∃ j k, j ≠ e ∧ j ≠ f ∧ k ≠ e ∧ k ≠ f ∧ j ≠ k ∧ c r k 0 = c r j 0 ∧ c r k 1 < c r j 1 ∧
      FiveLossKindsSink χ col (c r) j (c (r + 1) j) ∧
      FiveLossKindsLand χ col (c r) k (c (r + 1) k) ∧ Rim (c r e) (c r f) (c (r + 1) k) ∧ c (r + 1) j 0 ≠ c (r + 1) k 0 := by
  obtain ⟨j, k, hjk, hj, hk, -, w, wj, wk, hw⟩ := hL
  have ne : ∀ i, c (r + 1) i ≠ c r i → i ≠ e ∧ i ≠ f := fun i hi => ⟨fun h => hi (h ▸ hC.1), fun h => hi (h ▸ hC.2.1)⟩
  obtain ⟨je, jf⟩ := ne j hj
  obtain ⟨ke, kf⟩ := ne k hk
  have hwE : w = e ∨ w = f := by
    rcases fiveLossKinds_all H.ne.symm je jf ke kf hjk w with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h wj
    · exact absurd h wk
  have rest : c (r + 1) w = c r w := by rcases hwE with h | h <;> rw [h]; exacts [hC.1, hC.2.1]
  rw [rest] at hw
  obtain ⟨a1, a2⟩ := fiveLossKinds_step hχ hr H hC je jf ke kf hjk hj
  obtain ⟨b1, b2⟩ := fiveLossKinds_step hχ hr H hC ke kf je jf hjk.symm hk
  -- both stay strictly between the columns of the ends
  have off : ∀ i, i ≠ e → i ≠ f → (∀ l, c r l 0 ≠ c r i 0 → |c (r + 1) i 0 - c r i 0| < |c r l 0 - c r i 0| / 3) →
      c (r + 1) i 0 ≠ c r e 0 ∧ c (r + 1) i 0 ≠ c r f 0 := by
    intro i ie jf h
    obtain ⟨s1, s2⟩ := H.strict ie jf
    have n1 : c r e 0 ≠ c r i 0 := fun h => by rw [h] at s2; exact lt_irrefl _ s2
    have n2 : c r f 0 ≠ c r i 0 := fun h => by rw [h] at s1; exact lt_irrefl _ s1
    constructor
    · intro h'; have := h e n1; rw [h'] at this; linarith [abs_pos.2 (sub_ne_zero.2 n1)]
    · intro h'; have := h f n2; rw [h'] at this; linarith [abs_pos.2 (sub_ne_zero.2 n2)]
  obtain ⟨u1, u2⟩ := off j je jf a1
  obtain ⟨v1, v2⟩ := off k ke kf b1
  have hef : c r e 0 ≠ c r f 0 := fun h => by have := H.lt; rw [h] at this; exact lt_irrefl _ this
  have col2 : c (r + 1) j 0 ≠ c (r + 1) k 0 := by
    intro h
    unfold turn at hw
    rw [← h, sub_self, zero_mul, zero_sub, neg_eq_zero] at hw
    rcases mul_eq_zero.1 hw with h1 | h1
    · exact hjk (hr.inj (r + 1) (P_ext h (by linarith)))
    · rcases hwE with h2 | h2 <;> rw [h2] at h1
      · exact u1 (by linarith)
      · exact u2 (by linarith)
  rcases a2 with ⟨a2, a3, a4⟩ | ⟨a2, a3⟩ <;> rcases b2 with ⟨b2, b3, b4⟩ | ⟨b2, b3⟩
  · linarith
  · exact ⟨j, k, je, jf, ke, kf, hjk, a3, a4, a2, b2, b3, col2⟩
  · exact ⟨k, j, ke, kf, je, jf, hjk.symm, b3, b4, b2, a2, a3, col2.symm⟩
  · exfalso
    rcases hwE with h | h <;> rw [h] at hw
    · exact fiveLossKinds_chord H.lev (fiveLossKinds_rim H.lev.symm a3) (fiveLossKinds_rim H.lev.symm b3) hef.symm col2 u1 v1 hw
    · exact fiveLossKinds_chord H.lev.symm a3 b3 hef col2 u2 v2 hw

/-- **The losses of four robots are bounded by the rounds that are not calm**: at most two for each of them, and one more; and none is left
once the robots below are in two columns and all rounds are calm. -/
theorem fiveLossKinds_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r < T → Pair o (c r) e f) :
    fiveMixedRoundsCount (FiveMixedRoundsLoss c) t T + (if FiveLossKindsSame c e f T then 1 else 0) ≤
      2 * fiveMixedRoundsCount (fun r => ¬ FiveLossKindsCalm c e f r) t T + (if FiveLossKindsSame c e f t then 1 else 0) := by
  induction T, htT using Nat.le_induction with
  | base => simp [fiveMixedRoundsCount]
  | succ T htT ih =>
    have ih := ih fun r h1 h2 => H r h1 (by omega)
    have HT := H T htT (Nat.lt_succ_self T)
    unfold fiveMixedRoundsCount at ih ⊢
    simp only [Finset.card_filter, Finset.sum_Ico_succ_top htT] at ih ⊢
    by_cases hC : FiveLossKindsCalm c e f T
    · have h1 : FiveLossKindsSame c e f (T + 1) → FiveLossKindsSame c e f T := by
        rintro ⟨j, k, je, jf, ke, kf, hjk, h⟩
        by_contra hN
        exact fiveLossKinds_columns hχ hr HT hC je jf ke kf hjk (fun h' => hN ⟨j, k, je, jf, ke, kf, hjk, h'⟩) h
      have h2 : FiveMixedRoundsLoss c T → FiveLossKindsSame c e f T ∧ ¬ FiveLossKindsSame c e f (T + 1) := by
        intro hL
        obtain ⟨j, k, je, jf, ke, kf, hjk, h, -, -, -, -, h'⟩ := fiveLossKinds_loss hχ hr HT hC hL
        refine ⟨⟨j, k, je, jf, ke, kf, hjk, h.symm⟩, ?_⟩
        rintro ⟨j', k', je', jf', ke', kf', hjk', h2⟩
        rcases fiveLossKinds_all HT.ne.symm je jf ke kf hjk j' with g | g | g | g <;>
          rcases fiveLossKinds_all HT.ne.symm je jf ke kf hjk k' with g' | g' | g' | g' <;>
          first
          | exact je' g
          | exact jf' g
          | exact ke' g'
          | exact kf' g'
          | exact hjk' (g.trans g'.symm)
          | (rw [g, g'] at h2; exact h' h2)
          | (rw [g, g'] at h2; exact h' h2.symm)
      by_cases hL : FiveMixedRoundsLoss c T
      · obtain ⟨h3, h4⟩ := h2 hL
        simp only [hC, hL, h3, h4, not_true_eq_false, ite_true, ite_false] at ih ⊢
        omega
      · by_cases h3 : FiveLossKindsSame c e f (T + 1)
        · simp only [hC, hL, h3, h1 h3, not_true_eq_false, ite_true, ite_false] at ih ⊢
          omega
        · simp only [hC, hL, h3, not_true_eq_false, ite_false] at ih ⊢
          omega
    · simp only [hC, not_false_eq_true, ite_true] at ih ⊢
      split_ifs at ih ⊢ <;> omega

/-- **At most one loss in a stretch of calm rounds**, for four robots. -/
theorem fiveLossKinds_one (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r < T → Pair o (c r) e f)
    (hC : ∀ r, t ≤ r → r < T → FiveLossKindsCalm c e f r) : fiveMixedRoundsCount (FiveMixedRoundsLoss c) t T ≤ 1 := by
  have h := fiveLossKinds_count hχ hr htT H
  have h0 : fiveMixedRoundsCount (fun r => ¬ FiveLossKindsCalm c e f r) t T = 0 := by
    unfold fiveMixedRoundsCount
    simp only [Finset.card_filter]
    refine Finset.sum_eq_zero fun r hr' => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr'
    simp only [hC r h1 h2, not_true_eq_false, ite_false]
  rw [h0] at h
  split_ifs at h <;> omega

end Rounds

/-! ## A run of four robots with a loss in a calm round -/

section Example

/-- **Some place of a line is good** (`Good5`), if the robot is not on the line, no two robots in sight are on it, and it is not level.  The
line is given by a place `(x, y)` and a direction `(a, b)`. -/
theorem fiveLossKinds_line {S : Finset P} {z : P} {x y a b : ℝ} (hb : b ≠ 0) (hz : (z 0 - x) * b - (z 1 - y) * a ≠ 0)
    (hS : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → (q 0 - x) * b - (q 1 - y) * a ≠ 0 ∨ (q' 0 - x) * b - (q' 1 - y) * a ≠ 0)
    (h0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, x + t * a ≠ z 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, Good5 S z !₂[x + t * a, y + t * b] := by
  have cnt : ∀ A B C : ℝ, (A * a + B * b ≠ 0 ∨ A * x + B * y - C ≠ 0) → {t : ℝ | A * (x + t * a) + B * (y + t * b) = C}.Countable := by
    intro A B C h
    by_cases h1 : A * a + B * b = 0
    · refine Set.countable_empty.mono fun t ht => ?_
      have ht : A * (x + t * a) + B * (y + t * b) = C := ht
      exact absurd (by linear_combination ht - t * h1) (h.resolve_left fun h => h h1)
    · refine (quad_countable (a := 0) (b := A * a + B * b) (A * x + B * y - C) (Or.inr h1)).mono fun t ht => ?_
      have ht : A * (x + t * a) + B * (y + t * b) = C := ht
      show 0 * t ^ 2 + (A * a + B * b) * t + (A * x + B * y - C) = 0
      linear_combination ht
  have h1 : (⋃ e ∈ dirSet S z, {t : ℝ | e.2 * (x + t * a) + -e.1 * (y + t * b) = e.2 * z 0 - e.1 * z 1}).Countable := by
    refine (dirSet_countable S z).biUnion fun e he => cnt _ _ _ ?_
    by_contra h
    obtain ⟨g1, g2⟩ := not_or.1 h
    have g1 := not_not.1 g1
    have g2 := not_not.1 g2
    refine he.1 (Prod.ext ?_ ?_)
    · refine (mul_eq_zero.1 (?_ : e.1 * ((z 0 - x) * b - (z 1 - y) * a) = 0)).resolve_right hz
      linear_combination -(z 0 - x) * g1 - a * g2
    · refine (mul_eq_zero.1 (?_ : e.2 * ((z 0 - x) * b - (z 1 - y) * a) = 0)).resolve_right hz
      linear_combination -(z 1 - y) * g1 - b * g2
  have h2 : (⋃ q ∈ (S : Set P), {t : ℝ | 0 * (x + t * a) + 1 * (y + t * b) = q 1}).Countable :=
    S.countable_toSet.biUnion fun q _ => cnt _ _ _ (Or.inl (by rw [zero_mul, zero_add, one_mul]; exact hb))
  have h3 : (⋃ u ∈ {u : P × P | u.1 ∈ S ∧ u.2 ∈ S ∧ u.1 ≠ u.2}, {t : ℝ | -(u.2 1 - u.1 1) * (x + t * a) + (u.2 0 - u.1 0) * (y + t * b) =
      (u.2 0 - u.1 0) * u.1 1 - (u.2 1 - u.1 1) * u.1 0}).Countable := by
    refine Set.Countable.biUnion ?_ fun u hu => cnt _ _ _ ?_
    · exact ((S ×ˢ S).countable_toSet).mono fun u hu => by simpa using (⟨hu.1, hu.2.1⟩ : u.1 ∈ S ∧ u.2 ∈ S)
    · by_contra h
      obtain ⟨g1, g2⟩ := not_or.1 h
      have g1 := not_not.1 g1
      have g2 := not_not.1 g2
      have d : u.2 0 - u.1 0 ≠ 0 ∨ u.2 1 - u.1 1 ≠ 0 := by
        by_contra h
        obtain ⟨h1, h2⟩ := not_or.1 h
        exact hu.2.2 (P_ext (by linarith [not_not.1 h1]) (by linarith [not_not.1 h2]))
      have N : (u.1 0 - x) * b - (u.1 1 - y) * a = 0 := by
        rcases d with d | d
        · refine (mul_eq_zero.1 (?_ : (u.2 0 - u.1 0) * ((u.1 0 - x) * b - (u.1 1 - y) * a) = 0)).resolve_left d
          linear_combination (u.1 0 - x) * g1 + a * g2
        · refine (mul_eq_zero.1 (?_ : (u.2 1 - u.1 1) * ((u.1 0 - x) * b - (u.1 1 - y) * a) = 0)).resolve_left d
          linear_combination (u.1 1 - y) * g1 + b * g2
      rcases hS _ hu.1 _ hu.2.1 hu.2.2 with h | h
      · exact h N
      · exact h (by linear_combination N + g1)
  obtain ⟨t, ht, n1, n'⟩ := exists_off h1 (h2.union h3)
  obtain ⟨n2, n3⟩ := not_or.1 n'
  refine ⟨t, ht, free5_of_dirs (h0 t ht) fun e he h => n1 ?_, fun q hq h => n2 ?_, fun q hq q' hq' hne h => n3 ?_⟩
  · refine Set.mem_biUnion he ?_
    have h : e.2 * (x + t * a - z 0) - e.1 * (y + t * b - z 1) = 0 := h
    show e.2 * (x + t * a) + -e.1 * (y + t * b) = e.2 * z 0 - e.1 * z 1
    linarith
  · refine Set.mem_biUnion (show q ∈ (S : Set P) from hq) ?_
    have h : q 1 = y + t * b := h
    show 0 * (x + t * a) + 1 * (y + t * b) = q 1
    linarith
  · refine Set.mem_biUnion (x := (q, q')) ⟨hq, hq', hne⟩ ?_
    have h : (q' 0 - q 0) * (y + t * b - q 1) - (q' 1 - q 1) * (x + t * a - q 0) = 0 := h
    show -(q' 1 - q 1) * (x + t * a) + (q' 0 - q 0) * (y + t * b) = (q' 0 - q 0) * q 1 - (q' 1 - q 1) * q 0
    linarith

/-- A chooser with given values for two different properties. -/
theorem fiveLossKinds_chooser {A B : ℝ × ℝ → Prop} (h : A ≠ B) {u v : ℝ × ℝ} (hu : Unit2 u) (hv : Unit2 v) (hA : A u) (hB : B v) :
    ∃ χ : Choice, Chooser χ ∧ χ A = u ∧ χ B = v := by
  refine ⟨fun C => if C = A then u else if C = B then v else chooseTwo C, ⟨fun C => ?_, fun C hC => ?_⟩, ite_eq_left rfl, ?_⟩
  · split_ifs
    · exact hu
    · exact hv
    · exact FourLevel.chooser_chooseTwo.unit C
  · split_ifs with h1 h2
    · rw [h1]; exact hA
    · rw [h2]; exact hB
    · exact FourLevel.chooser_chooseTwo.spec C hC
  · dsimp only
    rw [ite_eq_right h.symm, ite_eq_left rfl]

/-- A view with a second robot in the column of the observer, which is not on the circle, is not legal. -/
theorem fiveLossKinds_illegal {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {i r : Fin n} {a b : P} (hq : Function.Injective q)
    (hab : a 0 < b 0) (hr : r ≠ i) (hs : SeesOpaque q i r) (h0 : q r 0 = q i 0) (hC : ¬ OnCirc a b (q i)) :
    ¬ LegalAt a b (q i) (globalView col q i) := by
  intro h
  refine (h.2.2.1 (Program.unit a b (q i)) (Finset.mem_insert_self _ _) (fun h => hC ((unit_onC hab).1 h)) (Program.unit a b (q r)) ?_
    fun h => hr (hq (ThreeDistinct.unit_inj hab h))).1 ?_
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(_, col r), Finset.mem_image.2 ⟨(q r, col r), ?_, rfl⟩, rfl⟩)
    exact Finset.mem_image.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, hs⟩, rfl⟩
  · show (q r 0 - midX a b) / radius a b = (q i 0 - midX a b) / radius a b
    rw [h0]

/-- The start: the ends `0`, `1` at `(-200, 0)`, `(200, 0)`, and below them in one column `2` at `(-160, -116)` and `3` at `(-160, -119)`. -/
def fiveLossKindsStart : Config 4 := ![!₂[-200, 0], !₂[200, 0], !₂[-160, -116], !₂[-160, -119]]

theorem fiveLossKinds_x0 : fiveLossKindsStart 0 0 = -200 := rfl
theorem fiveLossKinds_y0 : fiveLossKindsStart 0 1 = 0 := rfl
theorem fiveLossKinds_x1 : fiveLossKindsStart 1 0 = 200 := rfl
theorem fiveLossKinds_y1 : fiveLossKindsStart 1 1 = 0 := rfl
theorem fiveLossKinds_x2 : fiveLossKindsStart 2 0 = -160 := rfl
theorem fiveLossKinds_y2 : fiveLossKindsStart 2 1 = -116 := rfl
theorem fiveLossKinds_x3 : fiveLossKindsStart 3 0 = -160 := rfl
theorem fiveLossKinds_y3 : fiveLossKindsStart 3 1 = -119 := rfl

attribute [local simp] fiveLossKinds_x0 fiveLossKinds_y0 fiveLossKinds_x1 fiveLossKinds_y1 fiveLossKinds_x2 fiveLossKinds_y2
  fiveLossKinds_x3 fiveLossKinds_y3

theorem fiveLossKinds_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

theorem fiveLossKinds_start_inj : Function.Injective fiveLossKindsStart := by
  intro i k h
  have h0 := congrArg (fun q : P => q 0) h
  have h1 := congrArg (fun q : P => q 1) h
  dsimp only at h0 h1
  rcases fiveLossKinds_cases i with rfl | rfl | rfl | rfl <;> rcases fiveLossKinds_cases k with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; norm_num at h0; done)
    | (exfalso; norm_num at h1)

/-- The two robots below see everybody. -/
theorem fiveLossKinds_start_sees {i r : Fin 4} (hi : i = 2 ∨ i = 3) (hr : r ≠ i) : SeesOpaque fiveLossKindsStart i r := by
  rw [fiveLonely_sees]
  rintro l li lr ⟨b, b0, b1, e0, e1⟩
  rcases hi with rfl | rfl <;> rcases fiveLossKinds_cases r with rfl | rfl | rfl | rfl <;>
    rcases fiveLossKinds_cases l with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hr
    | exact absurd rfl li
    | exact absurd rfl lr
    | (simp only [fiveLossKinds_x0, fiveLossKinds_y0, fiveLossKinds_x1, fiveLossKinds_y1, fiveLossKinds_x2, fiveLossKinds_y2,
        fiveLossKinds_x3, fiveLossKinds_y3] at e0 e1; linarith)

theorem fiveLossKinds_start_pair : Pair 1 fiveLossKindsStart 1 0 where
  ho := Or.inl rfl
  he := fun j hj => by
    rcases fiveLossKinds_cases j with rfl | rfl | rfl | rfl
    · left; norm_num
    · exact absurd rfl hj
    · left; norm_num
    · left; norm_num
  hf := fun j hj => by
    rcases fiveLossKinds_cases j with rfl | rfl | rfl | rfl
    · exact absurd rfl hj
    · left; norm_num
    · left; norm_num
    · left; norm_num
  lt := by norm_num
  lev := rfl
  low := fun j h1 h0 => by
    rcases fiveLossKinds_cases j with rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · exact absurd rfl h1
    · norm_num
    · norm_num

theorem fiveLossKinds_start_mid : midX (fiveLossKindsStart 0) (fiveLossKindsStart 1) = 0 := by unfold midX; norm_num
theorem fiveLossKinds_start_radius : radius (fiveLossKindsStart 0) (fiveLossKindsStart 1) = 200 := by unfold radius; norm_num

variable {m : ℕ} {col : Fin 4 → Fin m} {χ : Choice} {i : Fin 4}

theorem fiveLossKinds_start_mem {y : P} (hi : i = 2 ∨ i = 3) :
    y ∈ (globalView col fiveLossKindsStart i).image Prod.fst ↔ ∃ r, r ≠ i ∧ fiveLossKindsStart r = y := by
  rw [mem_vis]
  exact ⟨fun ⟨r, h1, _, h3⟩ => ⟨r, h1, h3⟩, fun ⟨r, h1, h3⟩ => ⟨r, h1, fiveLossKinds_start_sees hi h1, h3⟩⟩

theorem fiveLossKinds_start_disc (hi : i = 2 ∨ i = 3) :
    InDisc (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart i) ∧
      ¬ OnCirc (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart i) := by
  unfold InDisc OnCirc
  rw [fiveLossKinds_start_mid, fiveLossKinds_start_radius]
  rcases hi with rfl | rfl <;> constructor <;> norm_num

theorem fiveLossKinds_start_horiz (hi : i = 2 ∨ i = 3) :
    horiz (fiveLossKindsStart i) ((globalView col fiveLossKindsStart i).image Prod.fst) = 40 := by
  have h0 : (0 : Fin 4) ≠ i := by rcases hi with rfl | rfl <;> decide
  have x : fiveLossKindsStart i 0 = -160 := by rcases hi with rfl | rfl <;> rfl
  unfold horiz
  rw [InnerPoint.lowOf_eq (e := fiveLossKindsStart 0)]
  · rw [x, fiveLossKinds_x0]; norm_num
  · exact Finset.mem_filter.2 ⟨(fiveLossKinds_start_mem hi).2 ⟨0, h0, rfl⟩, by rw [x, fiveLossKinds_x0]; norm_num⟩
  · intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    obtain ⟨r, -, rfl⟩ := (fiveLossKinds_start_mem hi).1 h1
    rw [x] at h2 ⊢
    rcases fiveLossKinds_cases r with rfl | rfl | rfl | rfl
    · exact le_rfl
    · norm_num
    · exact absurd rfl h2
    · exact absurd rfl h2

theorem fiveLossKinds_start_near :
    near (fiveLossKindsStart 2) ((globalView col fiveLossKindsStart 2).image Prod.fst) = 3 := by
  have h3 := (fiveLossKinds_start_mem (col := col) (Or.inl rfl : (2 : Fin 4) = 2 ∨ (2 : Fin 4) = 3)).2 ⟨3, by decide, rfl⟩
  apply le_antisymm
  · have := FiveDistinct.near_below (z := fiveLossKindsStart 2) h3 rfl (by norm_num)
    norm_num at this; exact this
  · unfold near lowOf
    rw [dite_eq_left ⟨_, h3⟩]
    refine Finset.le_inf' _ _ fun y hy => ?_
    obtain ⟨r, hr, rfl⟩ := (fiveLossKinds_start_mem (Or.inl rfl)).1 hy
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    refine Real.le_sqrt_of_sq_le ?_
    rcases fiveLossKinds_cases r with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact absurd rfl hr
    · norm_num

/-- What the rule does with a robot below in this start. -/
theorem fiveLossKinds_start_rule (hi : i = 2 ∨ i = 3) :
    rule5By χ (fiveLossKindsStart i) (globalView col fiveLossKindsStart i) =
      if (∃ q ∈ (globalView col fiveLossKindsStart i).image Prod.fst, q 0 = fiveLossKindsStart i 0 ∧ q 1 < fiveLossKindsStart i 1) ∨
          Flanked ((globalView col fiveLossKindsStart i).image Prod.fst) (fiveLossKindsStart i) then
        sinkBy χ (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart i) ((globalView col fiveLossKindsStart i).image Prod.fst)
      else downBy χ (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart i)
        ((globalView col fiveLossKindsStart i).image Prod.fst) := by
  have h0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have h1 : i ≠ 1 := by rcases hi with rfl | rfl <;> decide
  have x : fiveLossKindsStart i 0 = -160 := by rcases hi with rfl | rfl <;> rfl
  have y : fiveLossKindsStart i 1 < 0 := by rcases hi with rfl | rfl <;> norm_num
  have hab : fiveLossKindsStart 0 0 < fiveLossKindsStart 1 0 := by norm_num
  have hin : ∀ j, j ≠ 0 → j ≠ 1 → fiveLossKindsStart j 1 < fiveLossKindsStart 0 1 ∧
      fiveLossKindsStart 0 0 < fiveLossKindsStart j 0 ∧ fiveLossKindsStart j 0 < fiveLossKindsStart 1 0 := by
    intro j j0 j1
    rcases fiveLossKinds_cases j with rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · norm_num
    · norm_num
  obtain ⟨ea, eb⟩ := fiveLossKinds_end (col := col) hab hin h0 h1
  have ea := ea (fiveLossKinds_start_sees hi h0.symm)
  have eb := eb (fiveLossKinds_start_sees hi h1.symm)
  obtain ⟨hD, hC⟩ := fiveLossKinds_start_disc hi
  have hT : ¬ (LeftTerm (fiveLossKindsStart i) ((globalView col fiveLossKindsStart i).image Prod.fst) ∨
      RightTerm (fiveLossKindsStart i) ((globalView col fiveLossKindsStart i).image Prod.fst)) := by
    rintro (h | h)
    · have := h _ ((fiveLossKinds_start_mem hi).2 ⟨0, h0.symm, rfl⟩)
      rw [x, fiveLossKinds_x0] at this; norm_num at this
    · have := h _ ((fiveLossKinds_start_mem hi).2 ⟨1, h1.symm, rfl⟩)
      rw [x, fiveLossKinds_x1] at this; norm_num at this
  have c4 : ¬ (fiveLossKindsStart 0 1 < fiveLossKindsStart i 1 ∨
      ∃ z, Above (fiveLossKindsStart 0) (fiveLossKindsStart 1) ((globalView col fiveLossKindsStart i).image Prod.fst) z) := by
    rintro (h | ⟨z, hz, z0, z1, h⟩)
    · rw [fiveLossKinds_y0] at h; linarith
    · obtain ⟨r, -, rfl⟩ := (fiveLossKinds_start_mem hi).1 hz
      have := (hin r (fun h => z0 (by rw [h])) fun h => z1 (by rw [h])).1
      linarith
  have hLeg : ¬ LegalAt (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart i) (globalView col fiveLossKindsStart i) := by
    rcases hi with rfl | rfl
    · exact fiveLossKinds_illegal fiveLossKinds_start_inj hab (r := 3) (by decide) (fiveLossKinds_start_sees (Or.inl rfl) (by decide)) rfl hC
    · exact fiveLossKinds_illegal fiveLossKinds_start_inj hab (r := 2) (by decide) (fiveLossKinds_start_sees (Or.inr rfl) (by decide)) rfl hC
  unfold rule5By
  rw [ite_eq_right hT, ea, eb]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨rfl, hab⟩), ite_eq_right (by rw [fiveLossKinds_y0]; exact y.ne), ite_eq_right c4, ite_eq_right hC]
  unfold looseRule5By
  rw [ite_eq_right (not_not.2 hD), ite_eq_right fun h => hLeg h.2.2]

theorem fiveLossKinds_start_inward (hi : i = 2 ∨ i = 3) :
    inward (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart i) = 1 := by
  unfold inward
  rw [fiveLossKinds_start_mid]
  rcases hi with rfl | rfl <;> exact ite_eq_right (by norm_num)

theorem fiveLossKinds_start_gap : 1 / 10 < min (40 / 3 : ℝ) (gap (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart 3)) := by
  refine lt_min (by norm_num) ?_
  unfold gap
  rw [fiveLossKinds_start_mid, fiveLossKinds_start_radius, fiveLossKinds_x3, fiveLossKinds_y3, fiveLossKinds_y0]
  have : √(((-160 : ℝ) - 0) ^ 2 + (-119 - 0) ^ 2) < 1999 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Robot `2` makes a short move down over robot `3`. -/
theorem fiveLossKinds_start_two : rule5By χ (fiveLossKindsStart 2) (globalView col fiveLossKindsStart 2) =
    (fun w : ℝ × ℝ => (!₂[-160 + w.1 * (40 / 3), -116 - w.2] : P)) (χ fun w =>
      Good5 ((globalView col fiveLossKindsStart 2).image Prod.fst) (fiveLossKindsStart 2) !₂[-160 + w.1 * (40 / 3), -116 - w.2]) := by
  rw [fiveLossKinds_start_rule (Or.inl rfl), ite_eq_left (Or.inl ⟨fiveLossKindsStart 3,
    (fiveLossKinds_start_mem (Or.inl rfl)).2 ⟨3, by decide, rfl⟩, rfl, by norm_num⟩)]
  unfold sinkBy
  have hF : (fun w : ℝ × ℝ => (!₂[fiveLossKindsStart 2 0 + w.1 * (inward (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart 2) *
      (horiz (fiveLossKindsStart 2) ((globalView col fiveLossKindsStart 2).image Prod.fst) / 3)),
      fiveLossKindsStart 2 1 - w.2 * (min (near (fiveLossKindsStart 2) ((globalView col fiveLossKindsStart 2).image Prod.fst))
        (horiz (fiveLossKindsStart 2) ((globalView col fiveLossKindsStart 2).image Prod.fst)) / 3)] : P)) =
      fun w => !₂[-160 + w.1 * (40 / 3), -116 - w.2] := by
    funext w
    rw [fiveLossKinds_start_inward (Or.inl rfl), fiveLossKinds_start_horiz (Or.inl rfl), fiveLossKinds_start_near, fiveLossKinds_x2,
      fiveLossKinds_y2, one_mul, min_eq_left (by norm_num : (3 : ℝ) ≤ 40), div_self (by norm_num : (3 : ℝ) ≠ 0), mul_one]
  rw [hF]
  rfl

/-- Robot `3` goes down onto the semicircle. -/
theorem fiveLossKinds_start_three : rule5By χ (fiveLossKindsStart 3) (globalView col fiveLossKindsStart 3) =
    (fun w : ℝ × ℝ => lower (fiveLossKindsStart 0) (fiveLossKindsStart 1)
      (-160 + w.1 * min (40 / 3) (gap (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart 3)))) (χ fun w =>
      Good5 ((globalView col fiveLossKindsStart 3).image Prod.fst) (fiveLossKindsStart 3) (lower (fiveLossKindsStart 0) (fiveLossKindsStart 1)
        (-160 + w.1 * min (40 / 3) (gap (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart 3))))) := by
  rw [fiveLossKinds_start_rule (Or.inr rfl), ite_eq_right]
  · unfold downBy
    have hF : (fun w : ℝ × ℝ => lower (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart 3 0 +
        w.1 * (inward (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart 3) *
          min (horiz (fiveLossKindsStart 3) ((globalView col fiveLossKindsStart 3).image Prod.fst) / 3)
            (gap (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart 3))))) =
        fun w => lower (fiveLossKindsStart 0) (fiveLossKindsStart 1)
          (-160 + w.1 * min (40 / 3) (gap (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart 3))) := by
      funext w
      rw [fiveLossKinds_start_inward (Or.inr rfl), fiveLossKinds_start_horiz (Or.inr rfl), fiveLossKinds_x3, one_mul]
    rw [hF]
    rfl
  · rintro (⟨y, hy, h1, h2⟩ | ⟨⟨y, hy, h1, h2⟩, -⟩) <;> obtain ⟨r, hr, rfl⟩ := (fiveLossKinds_start_mem (Or.inr rfl)).1 hy <;>
      rcases fiveLossKinds_cases r with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hr
      | (norm_num at h1; done)
      | norm_num at h2

/-- **Two good places on one line with the end `1`**, taken by one chooser. -/
theorem fiveLossKinds_start_places (col : Fin 4 → Fin m) : ∃ χ : Choice, Chooser χ ∧
    rule5By χ (fiveLossKindsStart 2) (globalView col fiveLossKindsStart 2) 1 ≠ fiveLossKindsStart 2 1 ∧
    rule5By χ (fiveLossKindsStart 3) (globalView col fiveLossKindsStart 3) 0 ≠ fiveLossKindsStart 3 0 ∧
    turn (rule5By χ (fiveLossKindsStart 2) (globalView col fiveLossKindsStart 2))
      (rule5By χ (fiveLossKindsStart 3) (globalView col fiveLossKindsStart 3)) (fiveLossKindsStart 1) = 0 := by
  have hg := fiveLossKinds_start_gap
  have e2 := fun χ => fiveLossKinds_start_two (χ := χ) (col := col)
  have e3 := fun χ => fiveLossKinds_start_three (χ := χ) (col := col)
  generalize min (40 / 3 : ℝ) (gap (fiveLossKindsStart 0) (fiveLossKindsStart 1) (fiveLossKindsStart 3)) = g at hg e3
  have g0 : 0 < g := by linarith
  -- the place of robot `3`
  obtain ⟨t, ⟨t0, t1⟩, hG⟩ := exists_good5 (S := (globalView col fiveLossKindsStart 3).image Prod.fst) (z := fiveLossKindsStart 3)
    (bent_lower (a := fiveLossKindsStart 0) (b := fiveLossKindsStart 1) (x := -160) (h := 1 / 10) (by norm_num) fun t ht => by
      rw [fiveLossKinds_start_mid, fiveLossKinds_start_radius]
      nlinarith [ht.1, ht.2]) fun t ht h => by
      have h : -160 + t * (1 / 10) = (-160 : ℝ) := h
      linarith [ht.1]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = √((200 : ℝ) ^ 2 - (-160 + t * (1 / 10) - 0) ^ 2) := ⟨_, rfl⟩
  have Y1 : 120 < Y := by rw [hY, Real.lt_sqrt (by norm_num)]; nlinarith
  have Y2 : Y < 601 / 5 := by rw [hY, Real.sqrt_lt' (by norm_num)]; nlinarith
  have Y0 : 0 < Y := by linarith
  -- the slope of the line to the end `1`
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (360 - t * (1 / 10)) / Y := ⟨_, rfl⟩
  have M : μ * Y = 360 - t * (1 / 10) := by rw [hμ]; field_simp
  have μ1 : 299 / 100 < μ := by rw [hμ, lt_div_iff₀ Y0]; linarith
  have μ2 : μ < 3 := by rw [hμ, div_lt_iff₀ Y0]; linarith
  -- the place of robot `2`
  obtain ⟨u, ⟨u0, u1⟩, hG'⟩ := fiveLossKinds_line (S := (globalView col fiveLossKindsStart 2).image Prod.fst) (z := fiveLossKindsStart 2)
    (x := 200 - 116 * μ) (y := -116) (a := -μ) (b := -1) (by norm_num) (by
      rw [fiveLossKinds_x2, fiveLossKinds_y2]; intro h; linarith) (by
      intro q hq q' hq' hne
      obtain ⟨r, hr, rfl⟩ := (fiveLossKinds_start_mem (Or.inl rfl)).1 hq
      obtain ⟨r', hr', rfl⟩ := (fiveLossKinds_start_mem (Or.inl rfl)).1 hq'
      have key : ∀ r : Fin 4, r ≠ 2 → r ≠ 1 →
          (fiveLossKindsStart r 0 - (200 - 116 * μ)) * -1 - (fiveLossKindsStart r 1 - -116) * -μ ≠ 0 := by
        intro r h2 h1
        rcases fiveLossKinds_cases r with rfl | rfl | rfl | rfl
        · rw [fiveLossKinds_x0, fiveLossKinds_y0]; intro h; linarith
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rw [fiveLossKinds_x3, fiveLossKinds_y3]; intro h; linarith
      by_cases h : r = 1
      · exact Or.inr (key r' hr' fun h' => hne (by rw [h, h']))
      · exact Or.inl (key r hr h)) (by
      intro t ht h
      rw [fiveLossKinds_x2] at h
      nlinarith [ht.1, ht.2])
  -- the chooser
  have a1 : (116 + u) * μ < 360 := by nlinarith
  have a2 : 1040 / 3 < (116 + u) * μ := by nlinarith
  have pl2 : (!₂[-160 + (360 - (116 + u) * μ) * (3 / 40) * (40 / 3), -116 - u] : P) = !₂[200 - 116 * μ + u * -μ, -116 + u * -1] := by
    refine P_ext ?_ ?_
    · show -160 + (360 - (116 + u) * μ) * (3 / 40) * (40 / 3) = 200 - 116 * μ + u * -μ
      ring
    · show -116 - u = -116 + u * -1
      ring
  have pl3 : -160 + t * (1 / 10) / g * g = -160 + t * (1 / 10) := by field_simp
  obtain ⟨χ, hχ, c1, c2⟩ := fiveLossKinds_chooser
    (A := fun w => Good5 ((globalView col fiveLossKindsStart 2).image Prod.fst) (fiveLossKindsStart 2) !₂[-160 + w.1 * (40 / 3), -116 - w.2])
    (B := fun w => Good5 ((globalView col fiveLossKindsStart 3).image Prod.fst) (fiveLossKindsStart 3)
      (lower (fiveLossKindsStart 0) (fiveLossKindsStart 1) (-160 + w.1 * g)))
    (u := ((360 - (116 + u) * μ) * (3 / 40), u)) (v := (t * (1 / 10) / g, 1 / 2)) (by
      intro h
      have h1 := congrFun h ((360 - (116 + u) * μ) * (3 / 40), u)
      have h2 := congrFun h ((360 - (116 + u) * μ) * (3 / 40), 3)
      dsimp only at h1 h2
      rw [← h1, pl2] at h2
      have h3 := (h2.mpr hG').2.1 _ ((fiveLossKinds_start_mem (Or.inl rfl)).2 ⟨3, by decide, rfl⟩)
      refine h3 ?_
      show (-119 : ℝ) = -116 - 3
      norm_num)
    ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, u0, u1⟩
    ⟨⟨by dsimp only; positivity, by dsimp only; rw [div_lt_one g0]; linarith⟩, by norm_num, by norm_num⟩
    (by dsimp only; rw [pl2]; exact hG') (by dsimp only; rw [pl3]; exact hG)
  refine ⟨χ, hχ, ?_⟩
  rw [e2, e3, c1, c2]
  dsimp only
  rw [pl2, pl3]
  refine ⟨?_, ?_, ?_⟩
  · show -116 - u ≠ (-116 : ℝ)
    intro h; linarith
  · show -160 + t * (1 / 10) ≠ (-160 : ℝ)
    intro h; linarith
  · have l1 : lower (fiveLossKindsStart 0) (fiveLossKindsStart 1) (-160 + t * (1 / 10)) 1 = -Y := by
      show fiveLossKindsStart 0 1 - √(radius (fiveLossKindsStart 0) (fiveLossKindsStart 1) ^ 2 -
        (-160 + t * (1 / 10) - midX (fiveLossKindsStart 0) (fiveLossKindsStart 1)) ^ 2) = -Y
      rw [fiveLossKinds_start_mid, fiveLossKinds_start_radius, ← hY, fiveLossKinds_y0]; ring
    unfold turn
    rw [l1, fiveLossKinds_x1, fiveLossKinds_y1]
    show (-160 + t * (1 / 10) - (200 - 116 * μ + u * -μ)) * (0 - (-116 + u * -1)) -
      (-Y - (-116 + u * -1)) * (200 - (200 - 116 * μ + u * -μ)) = 0
    linear_combination (116 + u) * M

/-- **A run of the program with a loss in a round that is not wild**: four robots, any colours with every colour on two robots; the round is
calm.  That the two movers have the kinds 3 and 4 is in `fiveLossKinds_start_two` and `fiveLossKinds_start_three`, not in this statement.  So the bound `1` of `fiveLossKinds_one` is attained. -/
theorem fiveLossKinds_run (htw : Twice col) : ∃ (χ : Choice) (σ : RoundSchedule (Fin 4)) (c : ℕ → Config 4), Chooser χ ∧
    Run (step5 χ) col σ c ∧ c 0 = fiveLossKindsStart ∧ Pair 1 (c 0) 1 0 ∧ FiveLossKindsCalm c 1 0 0 ∧ ¬ FiveMixedRoundsWild c 0 ∧
    FiveMixedRoundsLoss c 0 := by
  obtain ⟨χ, hχ, h2, h3, hT⟩ := fiveLossKinds_start_places col
  let σ : RoundSchedule (Fin 4) := fun t => if t = 0 then {2, 3} else Set.univ
  let c : ℕ → Config 4 := fun t => Nat.rec fiveLossKindsStart (fun t c => step5 χ 4 m col (σ t) (fun _ => 1) c) t
  have s0 : σ 0 = {2, 3} := ite_eq_left rfl
  have s1 : ∀ t, σ (t + 1) = Set.univ := fun t => ite_eq_right (Nat.succ_ne_zero t)
  have hr : Run (step5 χ) col σ c := by
    refine ⟨htw, ⟨fun t => ?_, fun i t => ⟨t + 1, Nat.le_succ t, by rw [s1]; trivial⟩⟩, fun t => ?_,
      fun t => ⟨fun _ => 1, fun _ => Or.inl rfl, rfl⟩⟩
    · cases t with
      | zero => rw [s0]; exact ⟨2, Or.inl rfl⟩
      | succ t => rw [s1]; exact Set.univ_nonempty
    · induction t with
      | zero => exact fiveLossKinds_start_inj
      | succ t ih => exact FiveDistinct.keepsDistinct_step5 hχ 4 m col htw _ _ _ (fun _ => Or.inl rfl) ih
  have go : ∀ i ∈ σ 0, c 1 i = rule5By χ (fiveLossKindsStart i) (globalView col fiveLossKindsStart i) := fun i hi => by
    have h := dest5 (χ := χ) (col := col) (p := fiveLossKindsStart) (s := 1) (Or.inl rfl) i
    rw [fl_one, flip_one_eq] at h
    rw [← h]; exact ite_eq_left hi
  have stay : ∀ i, i ∉ σ 0 → c 1 i = fiveLossKindsStart i := fun i hi => ite_eq_right hi
  have r1 : c 1 1 = fiveLossKindsStart 1 := stay 1 (by rw [s0]; rintro (h | h) <;> exact absurd h (by decide))
  have r0 : c 1 0 = fiveLossKindsStart 0 := stay 0 (by rw [s0]; rintro (h | h) <;> exact absurd h (by decide))
  have g2 := go 2 (by rw [s0]; exact Or.inl rfl)
  have g3 := go 3 (by rw [s0]; exact Or.inr rfl)
  have H : Pair 1 (c 0) 1 0 := fiveLossKinds_start_pair
  have hC : FiveLossKindsCalm c 1 0 0 := by
    refine ⟨r1, r0, fun j j1 j0 _ => ?_⟩
    rintro ⟨a, b, hl, hab, hlt, -, -, h, -⟩
    have hl : fiveLossKindsStart a 1 = fiveLossKindsStart b 1 := hl
    have hab : fiveLossKindsStart a 0 < fiveLossKindsStart b 0 := hab
    have hlt : fiveLossKindsStart j 1 < fiveLossKindsStart a 1 := hlt
    have h : (fiveLossKindsStart j 1 - fiveLossKindsStart a 1) ^ 2 =
      (fiveLossKindsStart j 0 - fiveLossKindsStart a 0) * (fiveLossKindsStart b 0 - fiveLossKindsStart j 0) := h
    rcases fiveLossKinds_cases j with rfl | rfl | rfl | rfl
    · exact j0 rfl
    · exact j1 rfl
    all_goals
      rcases fiveLossKinds_cases a with rfl | rfl | rfl | rfl <;> rcases fiveLossKinds_cases b with rfl | rfl | rfl | rfl <;>
        first
        | (norm_num at hl; done)
        | (norm_num at hab; done)
        | (norm_num at hlt; done)
        | norm_num at h
  refine ⟨χ, σ, c, hχ, hr, rfl, H, hC, fiveLossKinds_calm hχ hr H hC, 2, 3, by decide, ?_, ?_, ⟨?_, Or.inl fun w w2 w3 _ => ?_⟩,
    1, by decide, by decide, ?_⟩
  · intro h
    have h : c 1 2 = fiveLossKindsStart 2 := h
    rw [g2] at h; exact h2 (by rw [h])
  · intro h
    have h : c 1 3 = fiveLossKindsStart 3 := h
    rw [g3] at h; exact h3 (by rw [h])
  · exact fiveLossKinds_start_sees (Or.inl rfl) (by decide)
  · show turn (fiveLossKindsStart 2) (fiveLossKindsStart 3) (fiveLossKindsStart w) ≠ 0
    unfold turn
    rcases fiveLossKinds_cases w with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact absurd rfl w2
    · exact absurd rfl w3
  · show turn (c 1 2) (c 1 3) (c 1 1) = 0
    rw [g2, g3, r1]; exact hT

end Example

end

end MobilityMatters.Survey.Separation.Opaque.FiveLossKinds
