module

public import MobilityMatters.Survey.Separation.Opaque.RevisedFour

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fourth revision: level ends depend on the free choice of the places

Hub task #7040, on **our** revised program (fourth revision, `Opaque/RevisedFour.lean`, #7012), never the algorithm as
printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434).  The task is to prove or refute
`∃ c, Lemma1R revStep4 c`.  **It is neither proved nor refuted**, and by the ruling of the coordinator (24 Dec 2026,
notes of #7040) it is not pursued for the fourth revision.  What is proved is why the library cannot settle it
positively as it stands: the rule takes the place of a short move by `chooseTwo`, which is `Classical.choice`, and the
library knows two facts about it (`chooseTwo_unit`, `chooseTwo_spec`).  For another choice with the same two properties
the statement is false for every constant.

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16, third form | `RevisedThree.Lemma1R` for `revStep4` | OPEN: neither proved nor refuted; not pursued for the fourth revision |
| the two known properties of the choice | `Chooser`, `chooser_chooseTwo` | DEFINED; PROVED for `chooseTwo` |
| the rule of the fourth revision with the choice as a parameter | `rule4By`, `stepBy` | DEFINED |
| with the choice of the library it is the fourth revision | `rule4By_chooseTwo`, `stepBy_chooseTwo` | PROVED |
| one round of the tie scales it by `7 / 6` | `tie_step` | PROVED, hypotheses: a positive unit; the choice takes the half if it will do |
| the tie is a run, for ever | `tie_run` | PROVED, hypothesis: the same choice |
| in the tie there are no unique ends, no level ends, no semicircle with all robots | `tie_not_ends`, `tie_not_level`, `tie_not_under` | PROVED, for every unit |
| `Lemma1R` fails for some choice with the two properties, for every constant | `exists_chooser_not_lemma1R`, `not_forall_chooser` | PROVED, no hypothesis |
| `Lemma1R` fails for the fourth revision itself | `not_lemma1R_revStep4_of` | PROVED (CONDITIONAL: `chooseTwo` takes the half if it will do; this is not known) |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

No survey row is booked.

## The run

Three robots of one colour: `z = (-6, 0)`, `u = (-6, 1)`, `b = (0, 0)`.  All are active in every round; `u` has a mirrored
frame each time.
* `z` is the lower robot of the leftmost column, so it drops outwards, by the height of `u`, to `(-7, 0)`.
* `u` sees the level ends `z` and `b` and is above them, with `z` below it in its column.  So it rises into a new column: by
  a half of a third of `6`, to its own right, which is outwards; and up by a half of a third of `1`.  It comes to `(-7, 7/6)`.
* `b` is on the level of `z` and stays.

This is the start, scaled by `7 / 6` about `b`.  So the leftmost robot is never unique.  The flag is `false`.  The place of
`u` is good in the sense of `RevisedTwo.Good` (`half_good`).  This is the point left open in `Opaque/ThreeLevel.lean`, that
the ends become unique; it has nothing to do with the drops of unique ends, for which `ThreeLevel.level_or_disturbed` and
`RevisedFour.riseRule_revisedFour` hold unchanged.

The run was replayed for 12 rounds on the scratch program of #7012 (1500 bits), which was written separately from this file.

## What this means for a next revision (not proved)

The coordinator has ruled that a fifth revision, a design task of its own, takes up the first two points.

* A robot that rises from the column of an end in sight should go towards the other end, whatever the sign of its frame is.
  Then this tie cannot come back.
* Any lemma on the stages 1 and 2 has to hold for every `Chooser`, or the choice needs a third property.
* BY HAND, NOT PROVED: after that repair the case of unique ends on two levels is still open, as in `Opaque/ThreeLevel.lean`.
  A search for a cycle of three robots that move by turns, with hidden ends, found none
  (`ownscratch/lane5/t7040/design.py`; one run of 300 seconds, floating point; no evidence for either side).
-/

namespace MobilityMatters.Survey.Separation.Opaque.FourLevel

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam globalView_all allOthers)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.RevisedFour

noncomputable section

open Classical

/-! ## The rule with the free choice as a parameter -/

section Rule

/-- A way to choose two numbers with a wanted property. -/
abbrev Choice : Type := (ℝ × ℝ → Prop) → ℝ × ℝ

/-- **All that the library proves about `chooseTwo`** (`chooseTwo_unit`, `chooseTwo_spec`): the numbers are between `0`
and `1`, and they have the wanted property if some such numbers have it. -/
structure Chooser (χ : Choice) : Prop where
  unit : ∀ A : ℝ × ℝ → Prop, Unit2 (χ A)
  spec : ∀ A : ℝ × ℝ → Prop, (∃ w, Unit2 w ∧ A w) → A (χ A)

theorem chooser_chooseTwo : Chooser chooseTwo := ⟨chooseTwo_unit, fun _ h => chooseTwo_spec h⟩

variable (χ : Choice)

/-- `RevisedTwo.aim` with the choice `χ`. -/
def aimBy (S : Finset P) (z : P) (f : ℝ × ℝ → P) : P := f (χ fun w => Good S z (f w))

/-- `RevisedTwo.rise` with the choice `χ`. -/
def riseBy (z : P) (S : Finset P) : P :=
  aimBy χ S z fun w => !₂[col3 z S w.1, z 1 + w.2 * (near z S / 3)]

/-- `RevisedTwo.lift` with the choice `χ`. -/
def liftBy (a b z : P) (S : Finset P) : P :=
  aimBy χ S z fun w => !₂[col3 z S w.1, a 1 + w.2 * (room S (a 1) (radius a b) / 3)]

/-- `RevisedTwo.shift` with the choice `χ`. -/
def shiftBy (a b z : P) (S : Finset P) : P :=
  aimBy χ S z fun w => lower a b (col3 z S (away a b z * w.1))

/-- `RevisedThree.slide` with the choice `χ`. -/
def slideBy (a b z : P) (S : Finset P) : P :=
  aimBy χ S z fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z S)

/-- `RevisedThree.dive` with the choice `χ`. -/
def diveBy (m : ℕ) (a b z : P) (S : Finset P) (r : ℝ) : P :=
  diveAt m a b z (insert z S) r (χ (DiveOK m a b z (insert z S) r))

variable {m : ℕ}

/-- `RevisedThree.perform3` with the choice `χ`. -/
def performBy (D : View m) (a b z : P) (S : Finset P) : Act → P
  | .stay => z
  | .project => slideBy χ a b z S
  | .jump r => diveBy χ m a b z S r
  | .go u => Program.perform a b z S (.go (bend (warp D) u))

/-- `RevisedThree.endDest3` with the choice `χ`. -/
def endDestBy (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) (s : ℝ) : P :=
  if Leaves3 a b z V S s then
    performBy χ (viewAt a b z V) a b z S
      (.go ((chart (viewAt a b z V)).grid s (freeIdx (chart (viewAt a b z V)) s)))
  else z

/-- `RevisedThree.endRule3` with the choice `χ`. -/
def endRuleBy (z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if (∀ q ∈ S, q 0 ≠ z 0) ∧ ∃ q ∈ S, q 1 = z 1 then
    if LeftTerm z S then endDestBy χ z (rightEnd S) z V S (-1) else endDestBy χ (leftEnd S) z z V S 1
  else if (∀ q ∈ S, q 0 ≠ z 0) ∧ ∀ q ∈ S, z 1 ≤ q 1 then z
  else if RightTerm z S then dropR (insert z S) (bottom (insert z S))
  else dropL (insert z S) (bottom (insert z S))

/-- `RevisedTwo.aboveRule` with the choice `χ`. -/
def aboveRuleBy (a b z : P) (S : Finset P) : P :=
  if (∃ q, Loose a b S q) ∨ ∃ q, Above a b S q ∧ q 1 < z 1 then z
  else if (∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1) ∨ Flanked S z then riseBy χ z S
  else shiftBy χ a b z S

/-- `RevisedThree.circleRule3` with the choice `χ`. -/
def circleRuleBy (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if (∀ q, ¬ Above a b S q) ∧ ((∀ q, ¬ Loose a b S q) ∨ (Clean a b S ∧ LegalAt a b z V)) then
    performBy χ (viewAt a b z V) a b z S (act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)))
  else if Blocks a b z S ∨ RatAngle (viewAt a b z V) then slideBy χ a b z S
  else z

/-- `RevisedThree.looseRule3` with the choice `χ`. -/
def looseRuleBy (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if Clean a b S ∧ InDisc a b z ∧ 1 < (viewAt a b z V).k ∧ LegalAt a b z V then z
  else if ∃ q ∈ S, q 0 = z 0 ∧ z 1 < q 1 ∧ q 1 ≤ a 1 then riseBy χ z S
  else liftBy χ a b z S

/-- `RevisedThree.midRule3` with the choice `χ`. -/
def midRuleBy (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if ¬ (a 1 = b 1 ∧ a 0 < b 0) then if z 1 = a 1 ∨ z 1 = b 1 then riseBy χ z S else z
  else if z 1 = a 1 then riseBy χ z S
  else if a 1 < z 1 then aboveRuleBy χ a b z S
  else if OnCirc a b z then circleRuleBy χ a b z V S
  else looseRuleBy χ a b z V S

/-- **The rule of the fourth revision with the choice `χ`**: `RevisedFour.rule4` word by word, with `χ` for
`chooseTwo`. -/
def rule4By (z : P) (V : Finset (P × Fin m)) : P :=
  if Holds z V then z
  else if LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst) then endRuleBy χ z V (V.image Prod.fst)
  else midRuleBy χ (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z V (V.image Prod.fst)

/-- The step of the rule with the choice `χ`. -/
def stepBy : StepRule := fun _ _ => stepOf fun _ => rule4By χ

/-- With the choice of the library, `rule4By` is `rule4`. -/
theorem rule4By_chooseTwo (z : P) (V : Finset (P × Fin m)) : rule4By chooseTwo z V = rule4 z V := by
  have h : ∀ (D : View m) (a b z : P) (S : Finset P) (c : Act), performBy chooseTwo D a b z S c = perform3 D a b z S c := by
    intro D a b z S c; cases c <;> rfl
  unfold rule4By rule4 rule3 endRuleBy endRule3 endDestBy endDest3 midRuleBy midRule3 circleRuleBy circleRule3
  simp only [h]
  rfl

/-- **With the choice of the library this is the step of the fourth revision.** -/
theorem stepBy_chooseTwo : stepBy chooseTwo = revStep4 := by
  have h : (fun m => rule4By (m := m) chooseTwo) = revisedFour := by
    funext m z V; exact rule4By_chooseTwo z V
  funext n m
  show stepOf (fun m => rule4By (m := m) chooseTwo) = stepOf revisedFour
  rw [h]

end Rule

/-! ## Two robots in sight -/

section Pair

theorem lowOf_pair (x y : P) (f : P → ℝ) : lowOf {x, y} f = min (f x) (f y) := by
  have h : ({x, y} : Finset P).Nonempty := ⟨x, by simp⟩
  unfold lowOf
  rw [dite_eq_left h, Finset.inf'_insert (Finset.singleton_nonempty y), Finset.inf'_singleton]

theorem highOf_pair (x y : P) (f : P → ℝ) : highOf {x, y} f = max (f x) (f y) := by
  unfold highOf
  rw [lowOf_pair, min_neg_neg, neg_neg]

theorem lowOf_single (x : P) (f : P → ℝ) : lowOf {x} f = f x := by
  have := lowOf_pair x x f; simpa using this

variable {x y : P}

theorem leftEnd_pair (h : x 0 < y 0) : leftEnd {x, y} = x := by
  have e : ({x, y} : Finset P).filter (fun q => q 0 = x 0) = {x} := by
    rw [Finset.filter_insert, ite_eq_left rfl, Finset.filter_singleton, ite_eq_right h.ne']; rfl
  have e1 : lowOf {x, y} (fun q : P => q 0) = x 0 := by rw [lowOf_pair]; exact min_eq_left h.le
  unfold leftEnd
  rw [e1, e, lowOf_single]
  exact P_ext rfl rfl

theorem rightEnd_pair (h : x 0 < y 0) : rightEnd {x, y} = y := by
  have e : ({x, y} : Finset P).filter (fun q => q 0 = y 0) = {y} := by
    rw [Finset.filter_insert, ite_eq_right h.ne, Finset.filter_singleton, ite_eq_left rfl]
  have e1 : highOf {x, y} (fun q : P => q 0) = y 0 := by rw [highOf_pair]; exact max_eq_right h.le
  unfold rightEnd
  rw [e1, e, lowOf_single]
  exact P_ext rfl rfl

end Pair

/-! ## The tie -/

section Tie

/-- **The start**, with the unit `l`: robots `0` and `1` in one column, `1` above `0`, and robot `2` on the level of `0`. -/
def tie (l : ℝ) : Config 3 := ![!₂[-6 * l, 0], !₂[-6 * l, l], !₂[0, 0]]

/-- Robot `1` has a mirrored frame. -/
def sgn : Fin 3 → ℝ := ![1, -1, 1]

variable {l : ℝ} {m : ℕ} {V : Finset (P × Fin m)} (χ : Choice)

/-- **The lower robot of the column drops outwards**, by the height of the other one. -/
theorem low_drops (hl : 0 < l) (hV : V.image Prod.fst = {!₂[-6 * l, l], !₂[0, 0]}) :
    rule4By χ !₂[-6 * l, 0] V = !₂[-7 * l, 0] := by
  have hL : LeftTerm !₂[-6 * l, 0] ({!₂[-6 * l, l], !₂[0, 0]} : Finset P) := by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · right; simp [hl.le]
    · obtain rfl := Finset.mem_singleton.1 hq; left; simp [hl]
  have hR : ¬ RightTerm !₂[-6 * l, 0] ({!₂[-6 * l, l], !₂[0, 0]} : Finset P) := fun h => by
    have := h !₂[0, 0] (by simp)
    simp at this
    rcases this with h | h <;> linarith
  have hc : ¬ ∀ q ∈ ({!₂[-6 * l, l], !₂[0, 0]} : Finset P), q 0 ≠ (!₂[-6 * l, 0] : P) 0 := fun h =>
    h !₂[-6 * l, l] (by simp) (by simp)
  have hH : ¬ Holds !₂[-6 * l, 0] V := fun h => h.1 (Or.inl (by rw [hV]; exact hL))
  have hb : bottom (insert !₂[-6 * l, 0] {!₂[-6 * l, l], !₂[0, 0]}) = 0 := by
    unfold bottom
    refine le_antisymm ((Distinct.lowOf_le (q := !₂[0, 0]) (by simp) _).trans (by simp)) ?_
    obtain ⟨q, hq, e⟩ := lowOf_mem (S := insert !₂[-6 * l, 0] {!₂[-6 * l, l], !₂[0, 0]})
      ⟨!₂[0, 0], by simp⟩ fun q : P => q 1
    rw [← e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp [hl.le]
  have hh : highOf (insert !₂[-6 * l, 0] {!₂[-6 * l, l], !₂[0, 0]}) (fun q : P => q 1 - q 0) = 7 * l := by
    have h7 : (!₂[-6 * l, l] : P) 1 - (!₂[-6 * l, l] : P) 0 = 7 * l := by simp; ring
    refine le_antisymm ?_ (h7.symm.le.trans
      (Distinct.le_highOf (S := insert !₂[-6 * l, 0] {!₂[-6 * l, l], !₂[0, 0]}) (q := !₂[-6 * l, l]) (by simp)
        fun q : P => q 1 - q 0))
    unfold highOf
    obtain ⟨q, hq, e⟩ := lowOf_mem (S := insert !₂[-6 * l, 0] {!₂[-6 * l, l], !₂[0, 0]})
      ⟨!₂[0, 0], by simp⟩ fun q : P => -(q 1 - q 0)
    rw [← e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp <;> linarith
  unfold rule4By
  rw [ite_eq_right hH, hV, ite_eq_left (Or.inl hL)]
  unfold endRuleBy
  rw [ite_eq_right fun h => hc h.1, ite_eq_right fun h => hc h.1, ite_eq_right hR, hb]
  unfold dropL
  rw [hh]
  exact P_ext (by simp) (by simp)

/-- **The other end stays**: robot `0` is on its level, and robot `1` is above. -/
theorem end_stays (hl : 0 < l) (hV : V.image Prod.fst = {!₂[-6 * l, 0], !₂[-6 * l, l]}) :
    rule4By χ !₂[0, 0] V = !₂[0, 0] := by
  have hR : RightTerm !₂[0, 0] ({!₂[-6 * l, 0], !₂[-6 * l, l]} : Finset P) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> left <;> simp [hl]
  have hL : ¬ LeftTerm !₂[0, 0] ({!₂[-6 * l, 0], !₂[-6 * l, l]} : Finset P) := fun h => by
    have := h !₂[-6 * l, 0] (by simp)
    simp at this
    rcases this with h | h <;> linarith
  have hH : ¬ Holds !₂[0, 0] V := fun h => h.1 (Or.inr (by rw [hV]; exact hR))
  have h1 : (∀ q ∈ ({!₂[-6 * l, 0], !₂[-6 * l, l]} : Finset P), q 0 ≠ (!₂[0, 0] : P) 0) ∧
      ∃ q ∈ ({!₂[-6 * l, 0], !₂[-6 * l, l]} : Finset P), q 1 = (!₂[0, 0] : P) 1 := by
    refine ⟨fun q hq => ?_, !₂[-6 * l, 0], by simp, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [hl.ne']
  have h2 : leftEnd ({!₂[-6 * l, 0], !₂[-6 * l, l]} : Finset P) = !₂[-6 * l, 0] := by
    have e1 : lowOf ({!₂[-6 * l, 0], !₂[-6 * l, l]} : Finset P) (fun q : P => q 0) = -6 * l := by
      rw [lowOf_pair]; simp
    have e : ({!₂[-6 * l, 0], !₂[-6 * l, l]} : Finset P).filter (fun q => q 0 = -6 * l) =
        {!₂[-6 * l, 0], !₂[-6 * l, l]} := Finset.filter_true_of_mem fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp
    unfold leftEnd
    rw [e1, e, lowOf_pair]
    exact P_ext (by simp) (by simp [hl.le])
  unfold rule4By
  rw [ite_eq_right hH, hV, ite_eq_left (Or.inr hR)]
  unfold endRuleBy
  rw [ite_eq_left h1, ite_eq_right hL, h2]
  unfold endDestBy
  refine ite_eq_right fun h => ?_
  have h3 := (h.2.1 !₂[-6 * l, l] (by simp) (fun h => ?_) (fun h => ?_)).1
  · simp at h3; linarith
  · have := congrArg (fun q : P => q 1) h; simp at this; exact hl.ne' this
  · have := congrArg (fun q : P => q 1) h; simp at this; exact hl.ne' this

/-- The places in reach of the upper robot, in its own frame. -/
def reach (l : ℝ) (w : ℝ × ℝ) : P :=
  !₂[col3 !₂[6 * l, l] {!₂[0, 0], !₂[6 * l, 0]} w.1, (!₂[6 * l, l] : P) 1 +
    w.2 * (near !₂[6 * l, l] {!₂[0, 0], !₂[6 * l, 0]} / 3)]

theorem reach_half (hl : 0 < l) : reach l (1 / 2, 1 / 2) = !₂[7 * l, 7 / 6 * l] := by
  have e : ({!₂[0, 0], !₂[6 * l, 0]} : Finset P).filter (fun q => q 0 ≠ (!₂[6 * l, l] : P) 0) = {!₂[0, 0]} := by
    rw [Finset.filter_insert, Finset.filter_singleton]
    simp [hl.ne']
  have h1 : horiz !₂[6 * l, l] {!₂[0, 0], !₂[6 * l, 0]} = 6 * l := by
    unfold horiz
    rw [e, lowOf_single]
    simp [abs_of_pos hl]
  have h2 : near !₂[6 * l, l] {!₂[0, 0], !₂[6 * l, 0]} = l := by
    unfold near
    rw [lowOf_pair]
    have d1 : dist (!₂[6 * l, 0] : P) !₂[6 * l, l] = l := by
      rw [EuclideanSpace.dist_eq]
      simp [Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq hl.le]
    have d2 : l ≤ dist (!₂[0, 0] : P) !₂[6 * l, l] := by
      rw [EuclideanSpace.dist_eq]
      refine Real.le_sqrt_of_sq_le ?_
      simp [Fin.sum_univ_two, Real.dist_eq]
      positivity
    rw [d1]; exact min_eq_right d2
  unfold reach col3
  rw [h1, h2]
  refine P_ext ?_ ?_
  · simp; ring
  · simp; ring

/-- **The place at the half is good**: higher than the robot itself, so on no semicircle under it, and on no line and no
level of the two robots in sight. -/
theorem half_good (hl : 0 < l) : Good {!₂[0, 0], !₂[6 * l, 0]} !₂[6 * l, l] !₂[7 * l, 7 / 6 * l] := by
  refine ⟨fun v hv w hw c d hc hd h1 h2 h3 => ?_, fun q hq => ?_, fun q hq q' hq' hne => ?_⟩
  · have h4 : (!₂[7 * l, 7 / 6 * l] : P) 1 ≤ out !₂[6 * l, l] v c 1 := h3.1.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [out] at h4 <;> nlinarith
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [hl.ne']
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq hq'
    rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact absurd rfl hne
    · simp [turn, hl.ne']
    · simp [turn, hl.ne']
    · exact absurd rfl hne

/-- **The upper robot of the column rises outwards**, if the choice is the half. -/
theorem high_rises (hl : 0 < l) (hV : V.image Prod.fst = {!₂[0, 0], !₂[6 * l, 0]})
    (hχ : ∀ A, A (1 / 2, 1 / 2) → χ A = (1 / 2, 1 / 2)) :
    rule4By χ !₂[6 * l, l] V = !₂[7 * l, 7 / 6 * l] := by
  have h0 : (!₂[0, 0] : P) 0 < (!₂[6 * l, 0] : P) 0 := by simp [hl]
  have ea := leftEnd_pair h0
  have eb := rightEnd_pair h0
  have hT : ¬ (LeftTerm !₂[6 * l, l] ({!₂[0, 0], !₂[6 * l, 0]} : Finset P) ∨
      RightTerm !₂[6 * l, l] ({!₂[0, 0], !₂[6 * l, 0]} : Finset P)) := by
    rintro (h | h)
    · have := h !₂[6 * l, 0] (by simp)
      simp at this; linarith
    · have := h !₂[6 * l, 0] (by simp)
      simp at this; linarith
  have hH : ¬ Holds !₂[6 * l, l] V := fun h => by
    have h3 := h.2.2.1
    rw [hV, ea] at h3
    simp at h3; linarith
  have hE : ∀ q ∈ ({!₂[0, 0], !₂[6 * l, 0]} : Finset P), q ≠ !₂[0, 0] → q ≠ !₂[6 * l, 0] → False := by
    intro q hq h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    exact hq.elim h1 h2
  unfold rule4By
  rw [ite_eq_right hH, hV, ite_eq_right hT, ea, eb]
  unfold midRuleBy
  rw [ite_eq_right (not_not.2 ⟨by simp, h0⟩), ite_eq_right (by simp [hl.ne']), ite_eq_left (by simp [hl])]
  unfold aboveRuleBy
  rw [ite_eq_right, ite_eq_left (Or.inl ⟨!₂[6 * l, 0], by simp, by simp, by simp [hl]⟩)]
  · show reach l (χ fun w => Good {!₂[0, 0], !₂[6 * l, 0]} !₂[6 * l, l] (reach l w)) = _
    rw [hχ _ (by rw [reach_half hl]; exact half_good hl), reach_half hl]
  · rintro (⟨q, hq, h1, h2, -⟩ | ⟨q, ⟨hq, h1, h2, -⟩, -⟩)
    · exact hE q hq h1 h2
    · exact hE q hq h1 h2

/-- The three robots are not on one line, so all are in sight. -/
theorem tie_sees (hl : 0 < l) (i j : Fin 3) (_h : i ≠ j) : SeesOpaque (tie l) i j := by
  intro k hki hkj hk
  obtain ⟨a, b, ha, hb, hab, e⟩ := hk
  have e0 := congrArg (fun q : P => q 0) e
  have e1 := congrArg (fun q : P => q 1) e
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tie] at hki hkj e0 e1 _h <;> nlinarith

theorem tie_injective (hl : 0 < l) : Function.Injective (tie l) := by
  intro i j h
  have h0 := congrArg (fun q : P => q 0) h
  have h1 := congrArg (fun q : P => q 1) h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [tie, hl.ne, hl.ne'] at h0 h1)

/-- **One round scales the start** by `7 / 6` about robot `2`. -/
theorem tie_step (hl : 0 < l) (hχ : ∀ A, A (1 / 2, 1 / 2) → χ A = (1 / 2, 1 / 2)) :
    stepBy χ 3 1 (fun _ => 0) Set.univ sgn (tie l) = tie (7 / 6 * l) := by
  have hv : ∀ i s, ((globalView (fun _ => (0 : Fin 1)) (tie l) i).image fun o => (Program.flip s o.1, o.2)).image Prod.fst =
      (Finset.univ.filter fun j => j ≠ i).image fun j => Program.flip s (tie l j) := by
    intro i s
    rw [globalView_all (tie_sees hl)]
    unfold allOthers
    rw [Finset.image_image]; rfl
  have key : ∀ i, stepBy χ 3 1 (fun _ => 0) Set.univ sgn (tie l) i =
      Program.flip (sgn i) (rule4By χ (Program.flip (sgn i) (tie l i))
        ((globalView (fun _ => (0 : Fin 1)) (tie l) i).image fun o => (Program.flip (sgn i) o.1, o.2))) :=
    fun i => ite_eq_left (Set.mem_univ i)
  have f1 : ∀ q : P, Program.flip 1 q = q := fun q => P_ext (by simp) (by simp)
  have u0 : (Finset.univ.filter fun j : Fin 3 => j ≠ 0) = {1, 2} := by decide
  have u1 : (Finset.univ.filter fun j : Fin 3 => j ≠ 1) = {2, 0} := by decide
  have u2 : (Finset.univ.filter fun j : Fin 3 => j ≠ 2) = {0, 1} := by decide
  funext i
  rw [key]
  fin_cases i
  · show Program.flip 1 (rule4By χ (Program.flip 1 (tie l 0)) _) = _
    rw [f1, f1]
    refine (low_drops χ hl ?_).trans (P_ext (by simp [tie]; ring) (by simp [tie]))
    refine (hv 0 1).trans ?_
    rw [u0, Finset.image_insert, Finset.image_singleton, f1, f1]; rfl
  · show Program.flip (-1) (rule4By χ (Program.flip (-1) (tie l 1)) _) = _
    have g1 : Program.flip (-1) (tie l 1) = !₂[6 * l, l] :=
      P_ext (by simp [tie]) (by simp [tie])
    rw [g1, high_rises χ hl ?_ hχ]
    · exact P_ext (by simp [tie]; ring) (by simp [tie])
    · refine (hv 1 (-1)).trans ?_
      rw [u1, Finset.image_insert, Finset.image_singleton]
      congr 1
      · exact P_ext (by simp [tie]) (by simp [tie])
      · congr 1; exact P_ext (by simp [tie]) (by simp [tie])
  · show Program.flip 1 (rule4By χ (Program.flip 1 (tie l 2)) _) = _
    rw [f1, f1]
    refine (end_stays χ hl ?_).trans (P_ext (by simp [tie]) (by simp [tie]))
    refine (hv 2 1).trans ?_
    rw [u2, Finset.image_insert, Finset.image_singleton, f1, f1]; rfl

/-- **Two robots share the leftmost column**, so there are no unique ends. -/
theorem tie_not_ends (l : ℝ) (a b : Fin 3) : ¬ Ends (tie l) a b := by
  rintro ⟨h, H⟩
  have h0 := H 0; have h1 := H 1; have h2 := H 2
  fin_cases a <;> fin_cases b <;> simp [tie] at h h0 h1 h2

theorem tie_not_level (l : ℝ) : ¬ Level (tie l) := fun ⟨a, b, h, _⟩ => tie_not_ends l a b h

/-- Nor is it ever a configuration with nobody above the diameter; so all robots are never on one semicircle. -/
theorem tie_not_under (l : ℝ) : ¬ Under (tie l) := fun ⟨a, b, h⟩ =>
  tie_not_level l ⟨a, b, ⟨h.left, fun _ ha hb => h.between ha hb⟩, h.level⟩

end Tie

/-! ## The choice, and the result -/

section Result

/-- **The half if it will do**, and the choice of the library otherwise. -/
def halfFirst : Choice := fun A => if A (1 / 2, 1 / 2) then (1 / 2, 1 / 2) else chooseTwo A

theorem halfFirst_half (A : ℝ × ℝ → Prop) (h : A (1 / 2, 1 / 2)) : halfFirst A = (1 / 2, 1 / 2) := ite_eq_left h

theorem chooser_halfFirst : Chooser halfFirst where
  unit A := by
    unfold halfFirst
    split_ifs
    · norm_num [Unit2]
    · exact chooseTwo_unit A
  spec A h := by
    unfold halfFirst
    split_ifs with h1
    · exact h1
    · exact chooseTwo_spec h

variable {χ : Choice}

/-- **The endless tie is a run**, with all robots active in every round and positions that stay distinct. -/
theorem tie_run (hχ : ∀ A, A (1 / 2, 1 / 2) → χ A = (1 / 2, 1 / 2)) :
    Run (stepBy χ) (fun _ : Fin 3 => (0 : Fin 1)) (fun _ => Set.univ) fun t => tie ((7 / 6) ^ t) where
  twice := by unfold Twice; decide
  ssync := ⟨fun _ => Set.univ_nonempty, fun _ t => ⟨t, le_rfl, trivial⟩⟩
  inj t := tie_injective (by positivity)
  step t := ⟨sgn, fun i => by fin_cases i <;> simp [sgn], by
    rw [tie_step χ (by positivity) hχ, pow_succ, mul_comm]⟩

/-- When all robots are active in every round, `k` rounds are `k` epochs. -/
theorem epochs_univ {n : ℕ} : ∀ k t : ℕ, EpochsBetween (fun _ => (Set.univ : Set (Fin n))) k t (t + k)
  | 0, _ => le_rfl
  | k + 1, t => ⟨t + 1, ⟨Nat.le_succ t, fun _ => ⟨t, le_rfl, Nat.lt_succ_self t, trivial⟩⟩, by
      have := epochs_univ (n := n) k (t + 1)
      rwa [show t + 1 + k = t + (k + 1) by omega] at this⟩

/-- **`Lemma1R` is false for every choice that takes the half if it will do**, for every constant. -/
theorem not_lemma1R_of_half (hχ : ∀ A, A (1 / 2, 1 / 2) → χ A = (1 / 2, 1 / 2)) (c : ℕ) :
    ¬ Lemma1R (stepBy χ) c := fun h => by
  obtain ⟨u, -, -, hL, -⟩ := h false 3 1 _ _ _ (tie_run hχ) 0 _ (fun h => by simp at h) (epochs_univ (c * 3) 0)
  exact tie_not_level _ hL

/-- **For the fourth revision itself, CONDITIONAL**: if the choice of the library takes the half whenever it will do, then
`Lemma1R` is false.  The hypothesis cannot be refuted from the two properties of `chooseTwo`, since it is true for
`halfFirst`, which has them too.  And a proof of `Lemma1R revStep4 c` would refute it. -/
theorem not_lemma1R_revStep4_of (h : ∀ A, A (1 / 2, 1 / 2) → chooseTwo A = (1 / 2, 1 / 2)) (c : ℕ) :
    ¬ Lemma1R revStep4 c := by
  rw [← stepBy_chooseTwo]; exact not_lemma1R_of_half h c

/-- **What is known of the free choice does not give `Lemma1R`**: some choice has the two properties that the library
proves for `chooseTwo`, and for the fourth revision with this choice `Lemma1R` is false for every constant. -/
theorem exists_chooser_not_lemma1R : ∃ χ, Chooser χ ∧ ∀ c, ¬ Lemma1R (stepBy χ) c :=
  ⟨halfFirst, chooser_halfFirst, not_lemma1R_of_half halfFirst_half⟩

/-- The same as an obstruction: no constant serves every choice with the two properties. -/
theorem not_forall_chooser : ¬ ∃ c, ∀ χ, Chooser χ → Lemma1R (stepBy χ) c := fun ⟨c, h⟩ =>
  not_lemma1R_of_half halfFirst_half c (h _ chooser_halfFirst)

end Result

end

end MobilityMatters.Survey.Separation.Opaque.FourLevel
