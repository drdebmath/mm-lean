module

public import MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: four robots with `f` alone on top have no endless run

Hub task #7269 (part B of #7258, `Opaque/FiveEndlessRun.lean`; item (1) of #7242, `Opaque/FivePairRounds.lean`), on **our revised program** (fifth
revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the
widenings and the ends that go inside belong to Lemma 3, pp. 18-19).  **For four robots items (1), (2) and (3) of the task are proved: there is no endless
run with `f` alone on top, also if `e` moves.**  This says nothing about the end of a whole run of four robots.  Five robots or more stay OPEN.  No survey row is booked.  `Leaves5` stays OPEN; `Widenings5` is refuted for every `k` by #7859 (see the table).

`f` is on top: all others are strictly lower and strictly further on the side `o` (`FivePairRoundsTop`).  `e` is the outermost robot of the side `o`.
`N` is `fiveInsideMoves`, the number of rounds in which a robot that is no end moves.  Every statement is for every `Chooser χ`.

| source | Lean name | status |
|---|---|---|
| a move from the semicircle to another place of it, or onto it from inside by less than `gap` to the side, leaves the lines to its ends | `fiveCircleMoves_circ`, `fiveCircleMoves_gap` | PROVED, hypotheses: level ends in order, the places below them |
| with nobody between the ends in sight, a long move `.go u` of `act3` has `Target u`, or it stays | `fiveCircleMoves_cmd`, `fiveCircleMoves_go` | PROVED, hypotheses: at least one colour, `others = ∅` in the view |
| item (1), in the frame: a move that starts on the semicircle (shift, long move, dive) leaves the lines to its ends | `fiveCircleMoves_start` | PROVED, hypotheses: `Chooser χ`, at least one colour, only the two level ends in sight, the robot is lower than they are and not at a place in its view |
| the same for every move, also `downBy` | `fiveCircleMoves_frame` | PROVED, the same hypotheses, the robot is lower than the ends |
| **item (1): after its move the robot is off the line through `f` and the robot `k` that hid `f`** | `fiveCircleMoves_off` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `o = 1` or `-1`, `f` on top, `e` the end of the side `o`, a robot that is no end moves |
| then every robot that is no end sees `f` | `fiveCircleMoves_sees` | PROVED, the same hypotheses and `e` rests in this round |
| if they all see `f` and `e` rests, nobody moves | `fiveCircleMoves_rest` | PROVED for every `n`, hypotheses: `Run`, `o`, `f` on top |
| **item (2): `N ≤ 1` while the end of the side `o` rests** | `fiveCircleMoves_asleep` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `o`, `f` on top and the end rests in all these rounds |
| the other end is active in at most `2 n` rounds | `fiveCircleMoves_climbs` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `o`, `f` on top in all these rounds |
| **item (3): `N ≤ 9`, also if `e` moves** | `fiveCircleMoves_bound` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `o`, `f` on top in all these rounds |
| **no endless run with `f` alone on top (`FivePairRoundsEndless`), at most four robots** | `fiveCircleMoves_endless` | PROVED, hypotheses: `Chooser χ`, every colour on two robots, `o`, distinct robots, `n ≤ 4` |
| the next pair comes, and `N ≤ 10` until then | `fiveCircleMoves_pair` | PROVED, hypotheses: `n ≤ 4` and those of `FiveNextPair.fiveNextPair_comes`; that a run with four robots fulfils them is not shown |
| an endless run, or that there is none, for five robots or more | no name | OPEN |
| the other open statements | `Leaves5`, `Wides5`, `Quiet5`, `FlagBack5`, `Lifts5`, `Relays5`, `Answers5` | `FlagBack5` is FALSE (`FiveFlagFive.fiveFlagFive_not`); the others OPEN; not used |
| the bound on the moves of the ends | `RevisedFive.Widenings5` | FALSE (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859, `92a5cb2ad`: for every `k`, `¬ Widenings5 k`, no hypothesis; one constructed `Chooser χ` at `n = 6`, start depending on `K`); not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

By `fiveEndlessRun_mover` the robot `j` that moves and is no end is behind a resting robot `k` on a line from `f`, it sees only `k` and `e`, and these are
level.  Let `X` be the second point of the line `f k` on the semicircle over `k`, `e`.
* From the semicircle, a shift or a long move ends at another point of it.  A line through `k` meets it only once more, so `j` leaves the line `f k`.  A dive
  ends at a place that is good for `insert z S`, so off the line through its old place and `k`.
* From inside, `downBy` goes less than `gap` to the side, and `X` is further away than that (`fiveCircleMoves_far`).  **So `downBy` never lands on `X`.**
  The docstring of `FiveEndlessRun.lean` left this landing possible, and so had at most two moves; there is at most one.

So after each move `j` sees `f`, and so does `k`.  A robot between the ends that sees `f` rests, so nobody moves until `e` does.  Hence between two rounds in
which such a robot moves there is one in which `e` is active, or `e` is active in the first of them; `f` is higher than `e`, so this is a `ClimbRound`, and
there are at most `2 n = 8` of them, since no end goes inside.

For five robots the first step fails: `j` can see a third robot, two robots can move at once (with `f` alone on top not two that are no ends, `FiveManyCircle.fiveManyCircle_one`), and a robot can come to a line of another resting robot.

## The search before the proof

Scratch programs in Python, about 20 CPU-minutes, in the notes of #7269 (not in the repository): the literal rule with exact rationals, and certified
intervals for the ends of long moves.  Free places are samples, `Free5` is not tested and the choice is free in every round, so the adversary has more moves than
the program.  Control: 89 of 90 whole runs with four robots end separated, as #7046 reports, one was cut.  Four robots, 11540 starts: at most one move while `e` rests.
Five robots, 13048 starts: at most three, and no endless run was seen.  This is evidence for five robots, no proof.

## What is left, as a flat list

1. Five robots or more: an endless run, or a proof that there is none.
2. `Leaves5`: how often an end goes inside, over all pairs.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveCircleMoves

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
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveLonely
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun

noncomputable section

open Classical

/-! ## A line through an end of a semicircle -/

section Lines

/-- Two places of a semicircle on one line through its end are one place, in numbers. -/
theorem fiveCircleMoves_two {U V W h h' : ℝ} (hU : 0 < U) (hV : 0 < V) (h1 : h ^ 2 = U * (W - U)) (h2 : h' ^ 2 = V * (W - V))
    (hl : U * h' = h * V) : U = V := by
  have e : U ^ 2 * h' ^ 2 = h ^ 2 * V ^ 2 := by rw [← mul_pow, ← mul_pow, hl]
  rw [h1, h2] at e
  have e' : U * V * W * (U - V) = 0 := by linear_combination e
  by_contra hne
  have hW : W = 0 := by
    rcases mul_eq_zero.1 e' with h | h
    · exact (mul_eq_zero.1 h).resolve_left (mul_pos hU hV).ne'
    · exact absurd (sub_eq_zero.1 h) hne
  rw [hW] at h1; nlinarith [sq_nonneg h, mul_pos hU hU]

/-- **From inside the disc the second place of the semicircle on a line through its end is further to the side than the disc is near**, in
numbers: `U`, `V` are the ways from the end to the side, `R` is the radius. -/
theorem fiveCircleMoves_far {R U V h h' : ℝ} (hU : 0 < U) (hV : 0 < V) (hVR : V ≤ 2 * R) (h2 : h' ^ 2 = V * (2 * R - V))
    (hl : U * h' = h * V) (hg : (U - R) ^ 2 + h ^ 2 < (R - |V - U|) ^ 2) : False := by
  have e : h ^ 2 * V = U ^ 2 * (2 * R - V) := by
    have e1 : (h ^ 2 * V) * V = (U ^ 2 * (2 * R - V)) * V := by
      have : (U * h') ^ 2 = (h * V) ^ 2 := by rw [hl]
      rw [mul_pow, h2] at this; linear_combination -this
    exact mul_right_cancel₀ hV.ne' e1
  have k := mul_lt_mul_of_pos_right hg hV
  have k' : ((U - R) ^ 2 + h ^ 2) * V = (U - R) ^ 2 * V + U ^ 2 * (2 * R - V) := by rw [add_mul, e]
  rw [k'] at k
  rcases le_or_gt U V with hle | hlt
  · rw [abs_of_nonneg (sub_nonneg.2 hle)] at k
    nlinarith [mul_nonneg (sq_nonneg (V - U)) (sub_nonneg.2 hVR)]
  · rw [abs_of_neg (sub_neg.2 hlt)] at k
    have h3 : 0 < U - V := sub_pos.2 hlt
    have h4 : 0 < (U - V) * (2 * R * (U + V) - V * (U - V)) := by
      refine mul_pos h3 ?_
      nlinarith [mul_pos hV hV, mul_nonneg hU.le (sub_nonneg.2 hVR), mul_nonneg hV.le (sub_nonneg.2 hVR)]
    nlinarith

variable {a b z x : P}

/-- A place `x` that is on no line through `z` and an end of the semicircle. -/
def FiveCircleMovesOff (a b z x : P) : Prop := turn a z x ≠ 0 ∧ turn b z x ≠ 0

/-- **A move from the semicircle to another place of it leaves the lines to its ends.** -/
theorem fiveCircleMoves_circ (hl : a 1 = b 1) (hab : a 0 < b 0) (hz : OnCirc a b z) (hz1 : z 1 < a 1) (hx : OnCirc a b x)
    (hx1 : x 1 < a 1) (hne : x ≠ z) : FiveCircleMovesOff a b z x := by
  obtain ⟨z1, z2⟩ := circ_between hab hz hz1
  obtain ⟨x1, x2⟩ := circ_between hab hx hx1
  have ez := (onCirc_iff hab).1 hz
  have ex := (onCirc_iff hab).1 hx
  have fin : x 0 = z 0 → False := fun h => by
    rw [h, ← ez] at ex
    refine hne (P_ext h ?_)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ex with h' | h' <;> linarith
  constructor <;> intro h <;> unfold turn at h
  · have := fiveCircleMoves_two (U := z 0 - a 0) (V := x 0 - a 0) (W := b 0 - a 0) (h := z 1 - a 1) (h' := x 1 - a 1)
      (by linarith) (by linarith) (by rw [ez]; ring) (by rw [ex]; ring) (by linarith)
    exact fin (by linarith)
  · rw [← hl] at h
    have := fiveCircleMoves_two (U := b 0 - z 0) (V := b 0 - x 0) (W := b 0 - a 0) (h := z 1 - a 1) (h' := x 1 - a 1)
      (by linarith) (by linarith) (by rw [ez]; ring) (by rw [ex]; ring) (by linarith)
    exact fin (by linarith)

/-- **A step from inside the disc onto the semicircle that is shorter to the side than `gap` leaves the lines to its ends.** -/
theorem fiveCircleMoves_gap (hl : a 1 = b 1) (hab : a 0 < b 0) (hz : InDisc a b z) (hz1 : z 1 < a 1) (hx : OnCirc a b x)
    (hx1 : x 1 < a 1) (hg : |x 0 - z 0| < gap a b z) : FiveCircleMovesOff a b z x := by
  obtain ⟨x1, x2⟩ := circ_between hab hx hx1
  have ex := (onCirc_iff hab).1 hx
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hneg : 0 < (z 1 - a 1) ^ 2 := by
    have : z 1 - a 1 ≠ 0 := (sub_neg.2 hz1).ne
    positivity
  have hz' : (z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2 ≤ radius a b ^ 2 := hz
  have z1 : a 0 < z 0 ∧ z 0 < b 0 := by
    rw [hr] at hz'; unfold midX at hz'
    constructor <;> by_contra h
    · nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (sub_nonneg.2 hab.le), sq_nonneg (a 0 - z 0)]
    · nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (sub_nonneg.2 hab.le), sq_nonneg (z 0 - b 0)]
  unfold gap at hg
  have hs := Real.sqrt_nonneg ((z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2)
  have hg' : √((z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2) < radius a b - |x 0 - z 0| := by linarith
  rw [Real.sqrt_lt' (by linarith)] at hg'
  rw [hr] at hg'; unfold midX at hg'
  constructor <;> intro h <;> unfold turn at h
  · refine fiveCircleMoves_far (R := (b 0 - a 0) / 2) (U := z 0 - a 0) (V := x 0 - a 0) (h := z 1 - a 1) (h' := x 1 - a 1)
      (by linarith) (by linarith) (by linarith) (by rw [ex]; ring) (by linarith) ?_
    rw [show x 0 - a 0 - (z 0 - a 0) = x 0 - z 0 by ring]
    rw [show z 0 - a 0 - (b 0 - a 0) / 2 = z 0 - (a 0 + b 0) / 2 by ring]; exact hg'
  · rw [← hl] at h
    refine fiveCircleMoves_far (R := (b 0 - a 0) / 2) (U := b 0 - z 0) (V := b 0 - x 0) (h := z 1 - a 1) (h' := x 1 - a 1)
      (by linarith) (by linarith) (by linarith) (by rw [ex]; ring) (by linarith) ?_
    rw [show b 0 - x 0 - (b 0 - z 0) = -(x 0 - z 0) by ring, abs_neg]
    rw [show (b 0 - z 0 - (b 0 - a 0) / 2) ^ 2 = (z 0 - (a 0 + b 0) / 2) ^ 2 by ring]; exact hg'

end Lines

/-! ## The long moves of a robot that sees only the two ends -/

section Protocol

variable {m : ℕ} {E : View m} {g : Prop} {u : ℝ × ℝ}

/-- With nobody between the ends in sight the signal of a leader is a point of the lower semicircle, or the leader stays. -/
theorem fiveCircleMoves_cmd (hm : 0 < m) (hO : E.others = ∅) (two : Prop) : Target (cmd2 E two) ∨ cmd2 E two = E.me := by
  have hR : E.rest = ∅ := by unfold View.rest; rw [hO]; rfl
  have hW : E.onW = ∅ := by unfold View.onW; rw [hR]; rfl
  have hc : ∀ z, E.colAt z = none := fun z => by
    unfold View.colAt; rw [dite_eq_right]; rw [hR]; simp
  have ht : ∀ s i, task2 E s i = 0 := fun s i => by unfold task2; rw [hc]
  have hn : ¬ ∃ i, ∃ s, CanCmd2 E two s i := by
    rintro ⟨i, s, -, -, -, -, h⟩; rw [ht] at h; exact lt_irrefl _ h
  have hs := InnerPoint.ownSide_pm E.me
  unfold cmd2
  by_cases h1 : Keep2 E two
  · rw [ite_eq_left h1]; exact Or.inr rfl
  rw [ite_eq_right h1, dite_eq_right hn]
  split_ifs
  · unfold View.nothing
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl (target_low hm hs _)
    · exact Or.inl (target_low hm hs _)
  · exact Or.inl (target_code hm hs (by unfold View.G; omega))

/-- **With nobody between the ends in sight a long move goes to a point of the lower semicircle**, or it is none. -/
theorem fiveCircleMoves_go (hm : 0 < m) (hO : E.others = ∅) (h : act3 E g = .go u) : Target u ∨ u = E.me := by
  have hA : E.arcs = ∅ := by unfold View.arcs; rw [hO]; rfl
  have hR : E.rest = ∅ := by unfold View.rest; rw [hO]; rfl
  have hW : E.onW = ∅ := by unfold View.onW; rw [hR]; rfl
  have hs := InnerPoint.ownSide_pm E.me
  have hA' : ¬ E.arcs.Nonempty := by rw [hA]; exact Finset.not_nonempty_empty
  have hW' : ¬ E.onW.Nonempty := by rw [hW]; exact Finset.not_nonempty_empty
  have cmd : ∀ two, Act.go (cmd2 E two) = Act.go u → Target u ∨ u = E.me := fun two h => by
    injection h with h; rw [← h]; exact fiveCircleMoves_cmd hm hO two
  unfold act3 at h
  split_ifs at h with c1 c2 c3 c4 c5
  · -- a leader
    unfold lead3 at h
    have n1 : ¬ (E.SameEnds ∧ ¬ E.Quiet (E.code E.me) ∧ E.OthersOK ∧ ∃ o ∈ E.onW, 0 < E.mark (E.idx o.1)) := by
      rintro ⟨-, -, -, o, ho, -⟩; exact hW' ⟨o, ho⟩
    have n2 : ¬ (E.arcs.Nonempty ∧ ¬ E.SameEnds) := fun h' => hA' h'.1
    rw [ite_eq_right n1, ite_eq_right n2] at h
    split_ifs at h with d1
    · unfold leadOne3 at h
      have n3 : ¬ (E.onW.Nonempty ∧ E.Quiet (E.code E.me)) := fun h' => hW' h'.1
      rw [ite_eq_right n3] at h
      injection h with h; rw [← h]
      exact Or.inl (target_code hm hs (by unfold View.G; omega))
    · exact cmd _ h
  · -- no leader
    unfold unled3 goIn3 at h
    split_ifs at h
    exact cmd _ h
  · -- the first grid point
    unfold View.pack at h
    split_ifs at h
    injection h with h; rw [← h]
    have hH : E.half = ∅ := by unfold View.half; rw [hO]; rfl
    unfold View.packPt; rw [hH, Finset.filter_empty, Finset.card_empty]
    exact Or.inl (target_grid hm hs (f := 0 + 1) le_rfl (I_pos hm))

end Protocol

/-! ## One move of a robot that sees only the two ends, on one level and higher than itself -/

section Frame

variable {m : ℕ} {a b z : P} {V : Finset (P × Fin m)} {χ : Choice}

/-- Nobody is between the ends in the chart. -/
theorem fiveCircleMoves_others (hl : a 1 = b 1) (hab : a 0 < b 0) (hS : ∀ q ∈ V.image Prod.fst, q = a ∨ q = b) :
    (chart (viewAt a b z V)).others = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun y hy hc => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨e1, e2⟩ := cp_ends (D := viewAt a b z V) hl hab
  rcases hS v.1 (Finset.mem_image_of_mem _ hv) with h | h
  · refine hc.1 ?_; show bend (unwarp (viewAt a b z V)) (Program.unit a b v.1) = _; rw [h]; exact e1
  · refine hc.2 ?_; show bend (unwarp (viewAt a b z V)) (Program.unit a b v.1) = _; rw [h]; exact e2

/-- **A move that starts on the semicircle** over the two ends leaves the lines to them, if nobody else is in sight: the shift, the long move and
the dive. -/
theorem fiveCircleMoves_start (hm : 0 < m) (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst)
    (hb : b ∈ V.image Prod.fst) (hz : z ∉ V.image Prod.fst) (hS : ∀ q ∈ V.image Prod.fst, q = a ∨ q = b) (hC : OnCirc a b z)
    (hlt : z 1 < a 1) : circleRule5By χ a b z V (V.image Prod.fst) = z ∨
      FiveCircleMovesOff a b z (circleRule5By χ a b z V (V.image Prod.fst)) := by
  have hO := fiveCircleMoves_others (z := z) hl hab hS
  have circ : ∀ x, OnCirc a b x → x 1 < a 1 → x = z ∨ FiveCircleMovesOff a b z x := fun x h1 h2 =>
    or_iff_not_imp_left.2 fun hne => fiveCircleMoves_circ hl hab hC hlt h1 h2 hne
  have sl5 : slide5By χ a b z (V.image Prod.fst) = z ∨ FiveCircleMovesOff a b z (slide5By χ a b z (V.image Prod.fst)) := by
    unfold slide5By aim5
    obtain ⟨⟨w0, w1⟩, -⟩ := hχ.unit fun w => Good5 (V.image Prod.fst) z
      (lower a b (z 0 + away a b z * w.1 * slideStep a b z (V.image Prod.fst)))
    obtain ⟨h1, h2⟩ := FourRise.slide_place hab ha hb hz hC hlt w0 w1
    exact circ _ h1 h2
  unfold circleRule5By
  split_ifs with d1 d2 d3 d4
  · cases h : act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) with
    | stay => exact Or.inl rfl
    | project =>
      show slide a b z (V.image Prod.fst) = z ∨ FiveCircleMovesOff a b z (slide a b z (V.image Prod.fst))
      obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim_eq (S := V.image Prod.fst) (z := z)
        fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z (V.image Prod.fst))
      obtain ⟨h1, h2⟩ := FourRise.slide_place hab ha hb hz hC hlt w0 w1
      unfold slide; rw [e]
      exact circ _ h1 h2
    | jump r =>
      obtain ⟨hL, hU, hr⟩ := act3_jump h
      obtain ⟨r0, r1, r2⟩ := dive_strip hm hab V hL hU
      rw [← hr] at r0 r1 r2
      have hG := (dive_good hm hab ha hb hC hlt r0 r1 r2).1.2.2
      refine Or.inr ⟨?_, ?_⟩
      · exact hG a (Finset.mem_insert_of_mem ha) z (Finset.mem_insert_self _ _) fun e => hz (e ▸ ha)
      · exact hG b (Finset.mem_insert_of_mem hb) z (Finset.mem_insert_self _ _) fun e => hz (e ▸ hb)
    | go u =>
      rcases fiveCircleMoves_go hm hO h with hT | hT
      · obtain ⟨h1, h2, -⟩ := go_spec (D := viewAt a b z V) (z := z) hm (V.image Prod.fst) hab hT
        exact circ _ h1 h2
      · left
        have hR := (radius_pos' hab).ne'
        have e : bend (warp (viewAt a b z V)) u = Program.unit a b z := by rw [hT]; exact bend_back hm _
        show Program.perform a b z (V.image Prod.fst) (.go (bend (warp (viewAt a b z V)) u)) = z
        rw [e]
        refine P_ext ?_ ?_
        · show midX a b + radius a b * ((z 0 - midX a b) / radius a b) = z 0
          rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR]; ring
        · show a 1 + radius a b * ((z 1 - a 1) / radius a b) = z 1
          rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR]; ring
  · exact sl5
  · exact Or.inl rfl
  · exact sl5
  · exact Or.inl rfl

/-- **Every move of a robot that sees only two robots, on one level and higher than itself, on both sides of it, leaves the lines to these two**; for every
choice. -/
theorem fiveCircleMoves_frame (hm : 0 < m) (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst)
    (hb : b ∈ V.image Prod.fst) (hz : z ∉ V.image Prod.fst) (hS : ∀ q ∈ V.image Prod.fst, q = a ∨ q = b)
    (hlt : z 1 < a 1) : midRule5By χ a b z V (V.image Prod.fst) = z ∨
      FiveCircleMovesOff a b z (midRule5By χ a b z V (V.image Prod.fst)) := by
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne]
  split_ifs with c1 c2
  · exact Or.inl rfl
  · exact fiveCircleMoves_start hm hχ hl hab ha hb hz hS c2 hlt
  have hall : ∀ q ∈ V.image Prod.fst, q 1 = a 1 := fun q hq => by
    rcases hS q hq with h | h <;> rw [h]
    exact hl.symm
  unfold looseRule5By
  split_ifs with d1 d2 d3
  · exact Or.inl rfl
  · exfalso
    rcases d3 with ⟨q, hq, -, h⟩ | ⟨⟨q, hq, h, -⟩, -⟩ <;> rw [hall q hq] at h <;> linarith
  · right
    have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ z 0 := by
      by_cases h : a 0 = z 0
      · exact ⟨b, hb, fun h' => by linarith⟩
      · exact ⟨a, ha, h⟩
    obtain ⟨h1, h2⟩ := down_low hχ hc hab d1 c2 hlt
    refine fiveCircleMoves_gap hl hab d1 hlt h1 (h2.trans hlt) ?_
    unfold downBy aim5
    obtain ⟨⟨w0, w1⟩, -⟩ := hχ.unit fun w => Good5 (V.image Prod.fst) z
      (lower a b (z 0 + w.1 * (inward a b z * min (horiz z (V.image Prod.fst) / 3) (gap a b z))))
    have := down_step (horiz_pos hc) (gap_pos hab d1 c2) w0 w1
    show |z 0 + _ - z 0| < _
    rw [add_sub_cancel_left]; exact this
  · exact Or.inl rfl

end Frame

/-! ## Four robots, `f` alone on top: one round -/

section Four

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r : ℕ}

theorem fiveCircleMoves_turn_flip {s : ℝ} (A Z X : P) :
    turn (Program.flip s A) (Program.flip s Z) (Program.flip s X) = s * turn A Z X := by
  unfold turn; simp only [flip_zero', flip_one']; ring

/-- **Four robots, `f` alone on top: after its move the robot that is no end is off the line through `f` and the robot `k` that hid `f`
from it**, for every choice; wherever the move starts, on the circle over `k`, `e` or not. -/
theorem fiveCircleMoves_off (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (ho : o = 1 ∨ o = -1)
    (H : FivePairRoundsTop o (c r) f) (hE : Outer o (c r) e) {j : Fin n} (n1 : ¬ Outer 1 (c r) j) (n2 : ¬ Outer (-1) (c r) j)
    (hj : c (r + 1) j ≠ c r j) :
    ∃ k, k ≠ f ∧ k ≠ e ∧ k ≠ j ∧ j ≠ f ∧ j ≠ e ∧ (∀ i, i = f ∨ i = e ∨ i = j ∨ i = k) ∧ StageInside.Between (c r) f k j ∧
      c (r + 1) k = c r k ∧ turn (c r f) (c r k) (c (r + 1) j) ≠ 0 := by
  obtain ⟨k, kf, ke, kj, hB, krest, hlev, -⟩ := fiveEndlessRun_mover hχ hr hn ho H hE n1 n2 hj
  obtain ⟨s, hs, es⟩ := hr.step r
  have hp := hr.inj r
  have hj' : step5 χ n m col (σ r) s (c r) j ≠ c r j := by rw [← es]; exact hj
  have hm : 0 < m := Fin.pos (col j)
  have jf : j ≠ f := fun h' => by
    have := fivePairRounds_outer H
    rw [← h'] at this
    rcases ho with rfl | rfl
    · exact n2 this
    · exact n1 (by simpa using this)
  have je : j ≠ e := fun h => by
    subst h
    rcases ho with rfl | rfl
    · exact n1 hE
    · exact n2 hE
  have hb := fivePairRounds_blind hp ho H hs n1 n2 jf hj'
  have hfj := H.out j jf
  have hjE := hE.le j
  have ef : e ≠ f := fun h => by rw [h] at hjE; linarith
  have all : ∀ i, i = f ∨ i = e ∨ i = j ∨ i = k := by
    by_contra hno
    push Not at hno
    obtain ⟨i, i1, i2, i3, i4⟩ := hno
    have h5 : ({i, f, e, j, k} : Finset (Fin n)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨i1, i2, i3, i4⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ef.symm, jf.symm, kf.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨je.symm, ke.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact kj.symm), Finset.card_singleton]
    have := Finset.card_le_univ ({i, f, e, j, k} : Finset (Fin n))
    rw [h5, Fintype.card_fin] at this
    omega
  refine ⟨k, kf, ke, kj, jf, je, all, hB, krest, ?_⟩
  -- it is enough to be off the line through `k` and the old place
  suffices ht : turn (c r k) (c r j) (c (r + 1) j) ≠ 0 by
    obtain ⟨t, t0, t1, ek0, ek1⟩ := hB
    intro h
    refine ht ?_
    have h1 : t * turn (c r k) (c r j) (c (r + 1) j) = (1 - t) * turn (c r f) (c r k) (c (r + 1) j) := by
      unfold turn; rw [ek0, ek1]; ring
    rw [h, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left t0.ne'
  rw [es]
  generalize σ r = τ at hj' ⊢
  generalize c r = p at H hE n1 n2 hj' hp hB hb hfj hjE hlev ⊢
  clear es krest hj
  obtain ⟨t, t0, t1, ek0, ek1⟩ := hB
  have hok : o * p k 0 = o * p f 0 + t * (o * p j 0 - o * p f 0) := by rw [ek0]; ring
  have hkj : o * p k 0 < o * p j 0 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 hfj)]
  have hk1 : p j 1 < p k 1 := by
    have h1 := H.low j jf
    have : p k 1 - p j 1 = (1 - t) * (p f 1 - p j 1) := by rw [ek1]; ring
    nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]
  -- `j` sees exactly `k` and `e`
  have sk : SeesOpaque p j k := fiveLonely_sees.2 fun l l1 l2 hM => by
    obtain ⟨b, b0, b1, g0, -⟩ := hM
    have hol : o * p l 0 = o * p j 0 + b * (o * p k 0 - o * p j 0) := by rw [g0]; ring
    rcases all l with h | h | h | h
    · rw [h] at hol
      have := H.out k kf
      nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 hkj)]
    · rw [h] at hol
      nlinarith [mul_pos b0 (sub_pos.2 hkj)]
    · exact l1 h
    · exact l2 h
  have se : SeesOpaque p j e := fiveLonely_sees.2 fun l l1 l2 hM => by
    obtain ⟨b, b0, b1, g0, -⟩ := hM
    have hol : o * p l 0 = o * p j 0 + b * (o * p e 0 - o * p j 0) := by rw [g0]; ring
    have := mul_nonneg b0.le (sub_nonneg.2 hjE)
    rcases all l with h | h | h | h
    · rw [h] at hol; linarith
    · exact l2 h
    · exact l1 h
    · rw [h] at hol; linarith
  have hS : (globalView col (fl (s j) p) j).image Prod.fst = {fl (s j) p k, fl (s j) p e} := by
    ext y
    rw [mem_vis]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, i1, i2, rfl⟩
      rcases all i with h | h | h | h
      · rw [h] at i2; exact absurd ((sees_flip (hs j) p j f).1 i2) hb
      · rw [h]; right; rfl
      · exact absurd h i1
      · rw [h]; left; rfl
    · rintro (rfl | rfl)
      · exact ⟨k, kj, (sees_flip (hs j) p j k).2 sk, rfl⟩
      · exact ⟨e, je.symm, (sees_flip (hs j) p j e).2 se, rfl⟩
  have hσ : j ∈ τ := by by_contra hσ; exact hj' (ite_eq_right hσ)
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have hT := fivePairRounds_mid (col := col) (hs j) hp n1 n2
  have hown := own_not (col := col) (i := j) (fl_inj (hs j) hp)
  have hq0 : ∀ i, fl (s j) p i 0 = s j * p i 0 := fun i => flip_zero' _ _
  have hq1 : ∀ i, fl (s j) p i 1 = p i 1 := fun i => flip_one' _ _
  have mk : fl (s j) p k ∈ (globalView col (fl (s j) p) j).image Prod.fst := by rw [hS]; exact Finset.mem_insert_self _ _
  have me : fl (s j) p e ∈ (globalView col (fl (s j) p) j).image Prod.fst := by
    rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨hAS, hAL⟩ := left_mem ⟨_, mk⟩
  obtain ⟨hBS, hBR⟩ := right_mem ⟨_, mk⟩
  have hA' : leftEnd ((globalView col (fl (s j) p) j).image Prod.fst) = fl (s j) p k ∨
      leftEnd ((globalView col (fl (s j) p) j).image Prod.fst) = fl (s j) p e := by
    have := hAS; rw [hS] at this ⊢; simpa using this
  have hB' : rightEnd ((globalView col (fl (s j) p) j).image Prod.fst) = fl (s j) p k ∨
      rightEnd ((globalView col (fl (s j) p) j).image Prod.fst) = fl (s j) p e := by
    have := hBS; rw [hS] at this ⊢; simpa using this
  have ke0 : fl (s j) p k 0 ≠ fl (s j) p e 0 := by
    rw [hq0, hq0]; intro h
    have : o * (s j * p k 0) = o * (s j * p e 0) := by rw [h]
    rcases hs j with h' | h' <;> rw [h'] at this <;> linarith
  have hAB : leftEnd ((globalView col (fl (s j) p) j).image Prod.fst) 0 < rightEnd ((globalView col (fl (s j) p) j).image Prod.fst) 0 := by
    refine lt_of_le_of_ne (hAL _ hBS) fun h => ke0 ?_
    have a1 := hAL _ mk; have a2 := hAL _ me; have b1 := hBR _ mk; have b2 := hBR _ me
    linarith
  have hpair := fiveEndlessRun_pair hA' hB' fun h => hAB.ne (by rw [h])
  have hall : ∀ q ∈ (globalView col (fl (s j) p) j).image Prod.fst, q = leftEnd ((globalView col (fl (s j) p) j).image Prod.fst) ∨
      q = rightEnd ((globalView col (fl (s j) p) j).image Prod.fst) := fun q hq => by
    rw [hS] at hq
    rcases (by simpa using hq : q = fl (s j) p k ∨ q = fl (s j) p e) with h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, h] <;> simp
  have hl : leftEnd ((globalView col (fl (s j) p) j).image Prod.fst) 1 = rightEnd ((globalView col (fl (s j) p) j).image Prod.fst) 1 := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hq1, hq1, hlev]
  have hz1 : fl (s j) p j 1 < leftEnd ((globalView col (fl (s j) p) j).image Prod.fst) 1 := by
    rcases hpair with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1, hq1, hq1]
    · exact hk1
    · rw [← hlev]; exact hk1
  have F := fiveCircleMoves_frame (z := fl (s j) p j) (V := globalView col (fl (s j) p) j) (χ := χ) hm hχ hl hAB hAS hBS hown hall hz1
  have hrule : rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) =
      midRule5By χ (leftEnd ((globalView col (fl (s j) p) j).image Prod.fst)) (rightEnd ((globalView col (fl (s j) p) j).image Prod.fst))
        (fl (s j) p j) (globalView col (fl (s j) p) j) ((globalView col (fl (s j) p) j).image Prod.fst) := by
    unfold rule5By; exact ite_eq_right hT
  rw [← hrule] at F
  generalize rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) = y at F e1
  rcases F with F | ⟨F1, F2⟩
  · exact absurd (by rw [e1, F]; exact Program.flip_flip (hs j) _) hj'
  · have F3 : turn (fl (s j) p k) (fl (s j) p j) y ≠ 0 := by
      rcases hpair with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [← h1]; exact F1
      · rw [← h2]; exact F2
    have hy : y = Program.flip (s j) (step5 χ n m col τ s p j) := by rw [e1]; exact (Program.flip_flip (hs j) _).symm
    rw [hy] at F3
    intro h
    refine F3 ?_
    show turn (Program.flip (s j) (p k)) (Program.flip (s j) (p j)) (Program.flip (s j) (step5 χ n m col τ s p j)) = 0
    rw [fiveCircleMoves_turn_flip, h, mul_zero]

/-- Every robot that is neither `f` nor the end of the side `o` sees `f`. -/
def FiveCircleMovesCalm (o : ℝ) (p : Config n) (f : Fin n) : Prop := ∀ i, i ≠ f → ¬ Outer o p i → SeesOpaque p i f

/-- **After a round in which a robot that is no end moves and `e` rests, everybody but the ends sees `f`.** -/
theorem fiveCircleMoves_sees (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (ho : o = 1 ∨ o = -1)
    (H : FivePairRoundsTop o (c r) f) (hE : Outer o (c r) e) (he : c (r + 1) e = c r e) (hB : FiveInsideBusy c r) :
    FiveCircleMovesCalm o (c (r + 1)) f := by
  obtain ⟨j, n1, n2, hj⟩ := hB
  obtain ⟨k, kf, ke, kj, jf, je, all, hK, krest, ht⟩ := fiveCircleMoves_off hχ hr hn ho H hE n1 n2 hj
  have hb := fivePairRounds_broad ho H jf
  have hE' : Outer o (c (r + 1)) e :=
    (run_rounds hχ hr r).outer hb (fiveNextPair_quiet hχ hr hb ho (fivePairRounds_outer H) H.low) ho hE
  have hf : c (r + 1) f = c r f := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es]; exact fivePairRounds_stay (hr.inj r) ho H hs jf
  have hfe : o * c (r + 1) f 0 < o * c (r + 1) e 0 := by
    rw [hf, he]
    refine H.out e fun h => ?_
    have h1 := hE.le j
    have h2 := H.out j jf
    rw [h] at h1; linarith
  intro i hi hO
  refine fiveLonely_sees.2 fun l l1 l2 hM => ?_
  obtain ⟨b, b0, b1, g0, g1⟩ := hM
  have hle : l ≠ e := fun h => by
    have h1 := hE'.le i
    rw [h] at g0
    have : o * c (r + 1) e 0 = o * c (r + 1) i 0 + b * (o * c (r + 1) f 0 - o * c (r + 1) i 0) := by rw [g0]; ring
    nlinarith [mul_pos b0 (sub_pos.2 hfe), mul_nonneg (sub_nonneg.2 b1.le) (sub_nonneg.2 h1)]
  have hie : i ≠ e := fun h => hO (h ▸ hE')
  rw [← hf, ← krest] at ht
  rcases all i with h | h | h | h
  · exact hi h
  · exact hie h
  · rcases all l with h' | h' | h' | h'
    · exact l2 h'
    · exact hle h'
    · exact l1 (h'.trans h.symm)
    · rw [h, h'] at g0 g1
      refine ht ?_; unfold turn; rw [g0, g1]; ring
  · rcases all l with h' | h' | h' | h'
    · exact l2 h'
    · exact hle h'
    · rw [h, h'] at g0 g1
      refine ht ?_; unfold turn; rw [g0, g1]; ring
    · exact l1 (h'.trans h.symm)

/-- **If everybody but the ends sees `f` and `e` rests, nobody moves**; for every number of robots. -/
theorem fiveCircleMoves_rest (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (he : ∀ e, Outer o (c r) e → c (r + 1) e = c r e) (hC : FiveCircleMovesCalm o (c r) f) : c (r + 1) = c r := by
  funext i
  by_cases hO : Outer o (c r) i
  · exact he i hO
  obtain ⟨s, hs, es⟩ := hr.step r
  by_cases hf : i = f
  · obtain ⟨j, hj, -⟩ := hr.twice f
    rw [hf, es]; exact fivePairRounds_stay (hr.inj r) ho H hs hj
  by_contra hno
  rw [es] at hno
  have k2 : ¬ Outer (-o) (c r) i := fun h => hf (outer_unique h (fivePairRounds_outer H))
  have k3 : ¬ Outer 1 (c r) i ∧ ¬ Outer (-1) (c r) i := by
    rcases ho with rfl | rfl
    · exact ⟨hO, k2⟩
    · exact ⟨by simpa using k2, hO⟩
  exact fivePairRounds_blind (hr.inj r) ho H hs k3.1 k3.2 hf hno (hC i hf hO)

end Four

/-! ## The count -/

section Count

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t T : ℕ}

/-- **With four robots and `f` alone on top, a robot that is no end moves in at most one round while the end of the side `o` rests**, for every choice and every
schedule. -/
theorem fiveCircleMoves_asleep (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (ho : o = 1 ∨ o = -1) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k < T → FivePairRoundsTop o (c k) f) (he : ∀ k, t ≤ k → k < T → ∀ e, Outer o (c k) e → c (k + 1) e = c k e) :
    fiveInsideMoves c t T ≤ 1 := by
  suffices key : fiveInsideMoves c t T = 0 ∨ (fiveInsideMoves c t T ≤ 1 ∧ FiveCircleMovesCalm o (c T) f) by
    rcases key with h | h
    · rw [h]; exact Nat.zero_le _
    · exact h.1
  unfold fiveInsideMoves
  simp only [Finset.card_filter]
  induction T, htT using Nat.le_induction with
  | base => left; simp
  | succ T hT ih =>
    rw [Finset.sum_Ico_succ_top hT]
    have ih := ih (fun k a b => H k a (by omega)) fun k a b => he k a (by omega)
    have HT := H T hT (by omega)
    have heT := he T hT (by omega)
    rcases ih with ih | ⟨ih, hC⟩
    · rw [ih]
      split_ifs with hB
      · obtain ⟨e, hE⟩ := exists_outer (hr.inj T) f ho
        exact Or.inr ⟨le_rfl, fiveCircleMoves_sees hχ hr hn ho HT hE (heT e hE) hB⟩
      · exact Or.inl rfl
    · have e := fiveCircleMoves_rest hr ho HT heT hC
      have nb : ¬ FiveInsideBusy c T := fun ⟨_, _, _, h⟩ => h (by rw [e])
      rw [ite_eq_right nb]
      exact Or.inr ⟨ih, by rw [e]; exact hC⟩

/-- The end of the side `o` rests in a round that is no `ClimbRound`. -/
theorem fiveCircleMoves_idle (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c t) f)
    (h : ¬ ClimbRound (σ t) (c t)) {e : Fin n} (hE : Outer o (c t) e) : c (t + 1) e = c t e := by
  obtain ⟨j, hj, -⟩ := hr.twice f
  by_cases ef : e = f
  · obtain ⟨s, hs, es⟩ := hr.step t
    rw [ef, es]; exact fivePairRounds_stay (hr.inj t) ho H hs hj
  · exact run_rounds_idle hr t e fun hσ => h ⟨o, e, ho, hE, hσ, f, H.low e ef⟩

/-- **While `f` is alone on top there are at most `2 n` rounds in which the other end is active**, for every choice and every schedule. -/
theorem fiveCircleMoves_climbs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1)
    (H : ∀ k, k < T → FivePairRoundsTop o (c k) f) : ((Finset.Ico 0 T).filter fun k => ClimbRound (σ k) (c k)).card ≤ 2 * n := by
  obtain ⟨j0, hj0, -⟩ := hr.twice f
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  have hd : departures c 0 T = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun k hk => ?_
    have hk := H k (Finset.mem_Ico.1 hk).2
    exact fiveNextPair_quiet hχ hr (fivePairRounds_broad ho hk hj0) ho (fivePairRounds_outer hk) hk.low
  have h1 := losses5_eq (T := T) hχ hr (fivePairRounds_broad ho (H 0 hT) hj0)
  have h2 : leaveCost σ c 0 T = 0 := by unfold leaveCost; rw [hd]; exact Finset.sum_empty
  have h3 := climbs_le (σ := σ) (p := c) (Nat.zero_le T)
  have h4 := pot_le (c T)
  omega

/-- **With four robots and `f` alone on top the robots that are no ends move in at most `2 n + 1` rounds, that is nine**, for every choice and every
schedule, also if the other end moves. -/
theorem fiveCircleMoves_bound (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (ho : o = 1 ∨ o = -1)
    (H : ∀ k, k < T → FivePairRoundsTop o (c k) f) : fiveInsideMoves c 0 T ≤ 9 := by
  have h0 := fiveCircleMoves_climbs hχ hr ho H
  suffices key : fiveInsideMoves c 0 T ≤ ((Finset.Ico 0 T).filter fun k => ClimbRound (σ k) (c k)).card ∨
      (fiveInsideMoves c 0 T ≤ ((Finset.Ico 0 T).filter fun k => ClimbRound (σ k) (c k)).card + 1 ∧ FiveCircleMovesCalm o (c T) f) by
    omega
  clear h0
  unfold fiveInsideMoves
  simp only [Finset.card_filter]
  induction T with
  | zero => left; simp
  | succ T ih =>
    rw [Finset.sum_Ico_succ_top (Nat.zero_le T), Finset.sum_Ico_succ_top (Nat.zero_le T)]
    have ih := ih fun k hk => H k (by omega)
    have HT := H T (by omega)
    by_cases hcl : ClimbRound (σ T) (c T)
    · rw [ite_eq_left hcl]
      left
      rcases ih with ih | ⟨ih, hC⟩
      · split_ifs <;> omega
      · have nb : ¬ FiveInsideBusy c T := by
          rintro ⟨j, n1, n2, hj⟩
          obtain ⟨s, hs, es⟩ := hr.step T
          have jf : j ≠ f := fun h => by
            have := fivePairRounds_outer HT
            rw [← h] at this
            rcases ho with rfl | rfl
            · exact n2 this
            · exact n1 (by simpa using this)
          rw [es] at hj
          refine fivePairRounds_blind (hr.inj T) ho HT hs n1 n2 jf hj (hC j jf fun h => ?_)
          rcases ho with rfl | rfl
          · exact n1 h
          · exact n2 h
        rw [ite_eq_right nb]; omega
    · rw [ite_eq_right hcl]
      have heT : ∀ e, Outer o (c T) e → c (T + 1) e = c T e := fun e => fiveCircleMoves_idle hr ho HT hcl
      rcases ih with ih | ⟨ih, hC⟩
      · split_ifs with hB
        · obtain ⟨e, hE⟩ := exists_outer (hr.inj T) f ho
          exact Or.inr ⟨by omega, fiveCircleMoves_sees hχ hr hn ho HT hE (heT e hE) hB⟩
        · exact Or.inl (by omega)
      · have e := fiveCircleMoves_rest hr ho HT heT hC
        have nb : ¬ FiveInsideBusy c T := fun ⟨_, _, _, h⟩ => h (by rw [e])
        rw [ite_eq_right nb]
        exact Or.inr ⟨by omega, by rw [e]; exact hC⟩

/-- **With at most four robots there is no endless run**, for every choice: item (1) of #7242 for `n = 4`. -/
theorem fiveCircleMoves_endless (hχ : Chooser χ) (tw : Twice col) (ho : o = 1 ∨ o = -1) (hn : n ≤ 4) {p : Config n}
    (hp : Function.Injective p) : ¬ FivePairRoundsEndless χ col o f p := by
  rcases hn.lt_or_eq with h | h
  · exact fivePairRounds_three_endless hχ tw ho (by omega) hp
  · exact (fivePairRounds_bound_iff hχ tw ho hp).1 ⟨9, fun _ _ hr _ _ hT => fiveCircleMoves_bound hχ hr h ho hT⟩

/-- **With at most four robots: after `e` went inside and `f` did not, the next pair comes, and until then robots that are no ends move in at most ten rounds**, for
every choice and every fair schedule.  The number depends neither on the state nor on the choice. -/
theorem fiveCircleMoves_pair (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n ≤ 4) {r : ℕ} {e : Fin n} {A B δ : ℝ} (H : Pair o (c r) e f)
    (he : o * c (r + 1) e 0 < o * c r e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ)
    (hS : FiveBillsState o (c r) e f A B δ) : ∃ v e', FiveNextPairAt o c e f B δ r v e' ∧ fiveInsideMoves c r v ≤ 10 := by
  obtain ⟨v, e', h1, -⟩ := fiveNextPair_comes hχ hr H he hf B0 δ0 hS
  have key : ∀ k, r + 1 ≤ k → k < v → FivePairRoundsTop o (c k) f := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => fivePairRounds_start hχ hr H he hf B0 δ0 hS
    | succ k hk ih => exact fun h => fivePairRounds_next hχ hr H.ho (ih (by omega)) (h1.alone (k + 1) (by omega) h).2
  have hs := fivePairRounds_shift hr (r + 1)
  have hT : ∀ k, k < v - (r + 1) → FivePairRoundsTop o (c (k + (r + 1))) f := fun k hk => key _ (by omega) (by omega)
  have h9 : fiveInsideMoves (fun t => c (t + (r + 1))) 0 (v - (r + 1)) ≤ 9 := by
    rcases hn.lt_or_eq with h | h
    · exact (fivePairRounds_three hs H.ho (by omega) fun k _ hk => hT k hk).le.trans (Nat.zero_le _)
    · exact fiveCircleMoves_bound hχ hs h H.ho hT
  have h2 := fivePairRounds_moves_shift c (r := r) (v := v) (by have := h1.late; omega)
  exact ⟨v, e', h1, by omega⟩

end Count

end

end MobilityMatters.Survey.Separation.Opaque.FiveCircleMoves
