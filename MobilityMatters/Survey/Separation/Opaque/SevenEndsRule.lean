module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree

/-!
# A changed rule for the ends that go out, against the runs of `SixGoalEndsThree`

Design check (separation/v-opaque), a row of [Pyati2026Separation] Theorem 1.  In our program `step5` (the fifth revised form) an end that sees a robot outside the disc goes further out.  `SixGoalEndsThree` proves that this can happen in
any number `K` of epochs in a row, while no end goes in and nobody lands outside.  This file defines a CHANGED rule, `sevenEndsRuleBy`, and proves that it has no such runs: every round in which an end moves then brings a robot
from outside into the disc.  `step5` is not edited.  It is about OUR programs, never about the algorithm as printed.  No survey row is booked, and the correctness of the changed program is NOT proved.

`Chooser χ`: the numbers chosen are in `(0, 1)` and have the wanted property if some such numbers have it.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others strictly lower.  "The disc" is the closed disc over
the segment of the ends.  `Departure`: an end goes inside.  `SixGoalEndsMoveRound`: an end moves.  "Lands outside" (`sevenEndsRuleLand`): a robot between the ends moves, and its new place is outside the disc over the new ends;
`SixGoalEndsExitNoExit`: this happens to nobody in the window.  `SevenEndsRuleFollows χ col σ c u T`: `c` follows the changed program from round `u` to `T - 1`, with any frames.  `Twice col`: every colour on two robots.

## Which part of the rule makes the runs possible (by hand)

An end goes out by `n` times (width + height) of what it sees (`farL`, `farR`).  The disc over two ends at distance `E` holds a robot at column distance `g` from the OTHER end and depth `d` iff `E ≥ g + d² / g`.  In the runs of `SixGoalEndsThree`
robot `5` has `g = Y`, `d = M Y`, so `E ≥ Y + M² Y` is needed, but one move only gives `7 E + 6 M Y`.  So about `log₇ M` moves are needed, and `M` is free.  The left end would end this with one move, but `2` hides `5` from it.
For the same reason no rule helps by which an end goes out by at most a constant (for given `n`) times width + height: with a larger constant, a larger `M` does the same.

## Two changed rules, and the run of `SixGoalEndsThree` replayed by hand

* **"Cover"** (this file).  An end that goes out goes further than in `step5` by `R`, the greatest (depth)² / (column distance from the other end) over the robots in sight.  It uses only the view, and it scales with the unit of length.
  Replay: in round one the right end sees `5`, so `R = M² Y` and it goes from `W` to `7 W + 6 M Y + M² Y`.  Now `5` is in the disc; `2`, `3`, `4` were in it and stay in it.  From then on no end goes out before somebody lands outside.
* **"Wait"** (not in Lean).  An end goes out as in `step5`, but only if it sees nobody strictly inside the disc.  Replay with the schedule of `SixGoalEndsThree`: the right end waits until `2`, `3`, `4` are on the circle and goes out; now these three
  are strictly inside.  The left end is active only in the round right after this, sees one of them and waits, every time.  `2`, `3`, `4` go down again, and the right end goes out again, as long as `5` is outside, that is while `E < Y + M² Y`.
  So this rule has the same growth.

## Status

All names start with `sevenEndsRule` or `SevenEndsRule`.  PROVED means: a complete Lean proof with the axioms `propext`, `Classical.choice`, `Quot.sound` only.

| Statement | Name | Status, hypotheses |
|---|---|---|
| the changed rule, its program and its step | `sevenEndsRuleReach`, `sevenEndsRuleL`, `sevenEndsRuleR`, `sevenEndsRuleEnd`, `sevenEndsRuleBy`, `sevenEndsRuleFn`, `sevenEndsRuleProgram`, `sevenEndsRuleStep` | DEFINED |
| **the starts of `SixGoalEndsThree`, every schedule: rounds in which an end moves ≤ 1 + landings outside** | `sevenEndsRule_starts` | PROVED; `Chooser χ`, `Twice col`, `SixGoalEndsThreeInv M Y k W X`, `c 0` is the start, `SevenEndsRuleFollows` on the window, no `Departure` in it |
| **the same starts, only the right end active in round `0`, any schedule after it: an end moves in round `0` and in no other round, and no end goes in** | `sevenEndsRule_once` | PROVED; `Chooser χ`, `Twice col`, `SixGoalEndsThreeInv M Y k W X`, `c 0` is the start, `σ 0 = {1}`, `0 < T`, `SevenEndsRuleFollows`, nobody lands outside, not all robots on the circle at the times `0 < r < T` |
| **the two programs from the same starts, for one choice: `K` rounds against at most one** | `sevenEndsRule_contrast` | PROVED, no hypothesis; inside, for both programs: no `Departure` and nobody lands outside in the window, and `Twice col` |
| **any number of robots, from any `Pair`: rounds in which an end moves + robots outside at the end ≤ robots outside at the start + landings outside** | `sevenEndsRule_count` | PROVED; `Chooser χ`, `Twice col`, distinct places and a `Pair` at `u`, `u ≤ T`, `SevenEndsRuleFollows`, no `Departure` in the window |
| **six robots, from any `Pair`: at most four such rounds** | `sevenEndsRule_six` | PROVED; as `_count`, and nobody lands outside |
| **with everybody in the disc at `u` the ends rest, and no end goes in** | `sevenEndsRule_quiet` | PROVED; `Chooser χ`, `Twice col`, distinct places and a `Pair` at `u`, `u ≤ T`, `SevenEndsRuleFollows`, nobody lands outside, never all robots on the circle in the window |
| round `0` from the starts: the right end goes out to at least `4 W`, the others rest, everybody is in the disc after it | `sevenEndsRule_first` | PROVED; `Chooser χ`, `Twice col`, signs `1` or `-1`, `SixGoalEndsThreeInv M Y k W X`, only robot `1` active |
| one round: the `Pair` stays, no two robots meet, the others do as in `step5`, and an end that moves brings an outside place into the disc | `sevenEndsRule_round` | PROVED; `Chooser χ`, `Twice col`, distinct places, signs `1` or `-1`, a `Pair`, no `Departure` in the round |
| the count for one round | `sevenEndsRule_pay` | PROVED, as `_round` |
| one round with everybody in the disc: the ends rest | `sevenEndsRule_rest` | PROVED; `Chooser χ`, `Twice col`, distinct places, signs, a `Pair`, everybody in the disc, not all on the circle |
| an end of a `Pair` in one round, against `step5`; the same in its own frame | `sevenEndsRule_end`, `sevenEndsRule_frame` | PROVED; distinct places, a `Pair`; `_end` also signs `1` or `-1` |
| a robot that is no end does what it does in `step5` | `sevenEndsRule_mid` | PROVED; distinct places, signs, the robot is no end |
| the destination of a robot in its mirrored frame | `sevenEndsRule_dest` | PROVED; the sign is `1` or `-1` |
| p. 3, no common unit or origin | `sevenEndsRule_tr`, `sevenEndsRule_equivariant`, `_reachTr`, `_lTr`, `_rTr`, `_endTr` | PROVED; positive unit; the last four for sets that are not empty |
| every admitted run of the program in the model is a run of `sevenEndsRuleStep χ` | `sevenEndsRule_look` | PROVED; the run is admitted |
| a run in the sense of `Stages.Run` satisfies `SevenEndsRuleFollows` | `sevenEndsRule_ofRun` | PROVED; `Run` |
| in the starts only `5` is outside; the right end sees everybody | `sevenEndsRule_five`, `sevenEndsRule_up` | PROVED; `SixGoalEndsThreeNum`; `SixGoalEndsThreeInv` |
| a robot that sees nobody stays; `card * span` is not negative; `Cap` in a mirrored frame; one round of `step5` is the first round of a run; no landings, sum `0` | `_empty`, `_span`, `_capFlip`, `_asRun`, `_noLand` | PROVED; none; a place in the set; sign; `Chooser χ`, `Twice col`, somebody active, distinct places, signs; `SixGoalEndsExitNoExit` |

## Computation, not part of the proof

The scratch program of the rule (1500 bits, random choices and frames, six robots, five kinds of schedule), 11.5 CPU-minutes in all.  Every run ended separated and without a collision, with each of the three rules, and no landing outside was met.
Most rounds with an end going out in one run, for `step5` / "cover" / "wait":
* starts of `SixGoalEndsThree` with `K` from `1` to `12`, about 550 runs for each rule: 12 / 1 / 13 (with "cover" exactly one in every run);
* random `Pair`s with depths from `10⁻⁴` to `10⁵`, about 300 runs each: 10 / 2 / 12;
* random starts, about 500 runs each: 1 / 1 / 2; an end of a `Pair` goes out in only 4 to 9 of these runs, so they say little.

## What is not covered

* **The number of landings outside is not bounded here.**  `_starts` and `_count` count them, `_six`, `_once`, `_quiet` and `_contrast` assume that there are none (as `SixGoalEndsThree` proves for its runs of `step5`).  That nobody lands outside in the
  runs of the changed program from these starts is only seen in the computation.
* What happens after an end goes in: `_starts`, `_count`, `_six` and `_contrast` speak of windows without a `Departure`.  How many of them a run has is OPEN.
* A bound on the epochs until `Goal3`, or that `Goal3` is reached: OPEN for the changed program, from the starts here and from all others.  `_once` and `_quiet` stop when all robots are on the circle.
* The correctness of the changed program: that robots never meet is proved only for a round from a `Pair` without `Departure`; the way to a first `Pair`, the lemmas on semicircle, grid points, sectors and the end phase, and Theorem 1 are not transferred
  from `step5`.  By the definition the two rules differ only for an end in the case `Wide5`; so what is known of `step5` for one round without this case should carry over, but no such transfer is stated.
* `RevisedFive.Widenings5` and `FiveCircleFlagGoal` are statements about `step5`, not about the changed program.  For `step5` they are settled by `SixGoalEndsThree` with six robots: `Widenings5 k` is FALSE for every `k` (`sixGoalEndsThree_widenings`, no hypothesis),
  and there is ONE `χ` with `Chooser χ` for which `FiveCircleFlagGoal χ 6 K` fails for every `K` (`sixGoalEndsThree_goal`, no hypothesis).  So no `K` serves all choices; for other single choices, `chooseTwo` for instance, nothing is refuted.
  Versions of the two statements for the changed program are neither stated nor proved here; whether they hold is OPEN.
* That the rule "wait" fails, and that no rule with moves of a constant times width + height helps: by hand and by computation only, no Lean theorem.
* That `4` in `_six` is best possible.  The growth of the distance of the ends, which is faster than with `step5`.

## Sources

[Pyati2026Separation] Theorem 1 (p. 23), the stages of its proof (pp. 17-23), Lemma 3 (pp. 18-19): that the ends go out and the robots reach the semicircle in `O(n)` epochs; p. 3 for the frames; arXiv 2510.22434.  Both programs and the runs are ours.
Library: `SixGoalEndsThree` (`SixGoalEndsThreeInv`, `_choice`, `_disc`, `_seesOne`, `_round`), `RevisedFive` (`rule5By`, `endRule5`, `Wide5`, `farL`, `farR`, `rule5_tr`), `FiveInside` (`fiveInside_pair`), `FiveBills` (`fiveBills_end`),
`FiveHidden` (`fiveHidden_outSeen`), `FiveDepartureCount` (`fiveDepartureCount_disc`), `FiveNextPair` (`fiveNextPair_isRun`), `SixGoalEndsMove`, `SixGoalEndsExit`.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SevenEndsRule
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
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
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
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Assemble.Plane.Separation

noncomputable section

open Classical

/-! ## The changed rule -/

section Rule

variable {m : ℕ}

/-- **What a circle through the place `x` needs**: the greatest value of (difference of height)² / (difference of column) from `x`, over the places in `S`.  A place in the column of `x` counts `0`. -/
def sevenEndsRuleReach (x : P) (S : Finset P) : ℝ := highOf S fun q => (q 1 - x 1) ^ 2 / |q 0 - x 0|

/-- The new place of the left end, with the right end at `x`: `farL`, and further out by `sevenEndsRuleReach`. -/
def sevenEndsRuleL (x : P) (A S : Finset P) : P := !₂[farL A 0 - sevenEndsRuleReach x S, farL A 1]

/-- The new place of the right end, with the left end at `x`. -/
def sevenEndsRuleR (x : P) (A S : Finset P) : P := !₂[farR A 0 + sevenEndsRuleReach x S, farR A 1]

/-- **The changed rule of a terminal robot**: `endRule5` word by word, but in the case `Wide5` the end goes to `sevenEndsRuleL` or `sevenEndsRuleR`. -/
def sevenEndsRuleEnd (z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if (∀ q ∈ S, q 0 ≠ z 0) ∧ ∀ q ∈ S, q 1 ≤ z 1 then
    if LeftTerm z S then
      if Wide5 z (rightEnd S) S then sevenEndsRuleL (rightEnd S) (insert z S) S else endDest3 z (rightEnd S) z V S (-1)
    else if Wide5 (leftEnd S) z S then sevenEndsRuleR (leftEnd S) (insert z S) S else endDest3 (leftEnd S) z z V S 1
  else if LeftTerm z S then farL (insert z S) else farR (insert z S)

variable (χ : Choice)

/-- **The changed rule**: `rule5By` with `sevenEndsRuleEnd` for the terminal robots. -/
def sevenEndsRuleBy (z : P) (V : Finset (P × Fin m)) : P :=
  if LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst) then sevenEndsRuleEnd z V (V.image Prod.fst)
  else midRule5By χ (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z V (V.image Prod.fst)

/-- A robot that sees nobody stays. -/
theorem sevenEndsRule_empty (z : P) : sevenEndsRuleBy χ z (∅ : Finset (P × Fin m)) = z := by
  have w : ∀ a b : P, ¬ Wide5 a b ∅ := fun a b h => by obtain ⟨-, q, hq, -⟩ := h; simp at hq
  have e := rule5_empty (m := m) χ z
  unfold rule5By endRule5 at e
  unfold sevenEndsRuleBy sevenEndsRuleEnd
  rw [Finset.image_empty] at e ⊢
  simp only [w, ite_false] at e ⊢
  exact e

end Rule

/-! ## The program, and its look at the model -/

section Program

variable {l : ℝ} (hl : 0 < l) (t : P) (χ : Choice)

include hl

theorem sevenEndsRule_reachTr (x : P) {S : Finset P} (hS : S.Nonempty) : sevenEndsRuleReach (tr l t x) (S.image (tr l t)) = l * sevenEndsRuleReach x S := by
  unfold sevenEndsRuleReach
  rw [highOf_image, ← add_zero (l * _)]
  refine highOf_affine hl hS fun q _ => ?_
  rw [tr_one, tr_one, tr_zero, tr_zero, show l * q 0 + t 0 - (l * x 0 + t 0) = l * (q 0 - x 0) by ring, show l * q 1 + t 1 - (l * x 1 + t 1) = l * (q 1 - x 1) by ring, abs_mul, abs_of_pos hl, add_zero]
  rcases eq_or_ne |q 0 - x 0| 0 with h | h
  · rw [h, mul_zero, div_zero, div_zero, mul_zero]
  · field_simp

theorem sevenEndsRule_lTr (x : P) {A S : Finset P} (hA : A.Nonempty) (hS : S.Nonempty) : sevenEndsRuleL (tr l t x) (A.image (tr l t)) (S.image (tr l t)) = tr l t (sevenEndsRuleL x A S) := by
  unfold sevenEndsRuleL
  rw [farL_tr hl t A hA, sevenEndsRule_reachTr hl t x hS]
  refine P_ext ?_ ?_
  · simp; ring
  · simp

theorem sevenEndsRule_rTr (x : P) {A S : Finset P} (hA : A.Nonempty) (hS : S.Nonempty) : sevenEndsRuleR (tr l t x) (A.image (tr l t)) (S.image (tr l t)) = tr l t (sevenEndsRuleR x A S) := by
  unfold sevenEndsRuleR
  rw [farR_tr hl t A hA, sevenEndsRule_reachTr hl t x hS]
  refine P_ext ?_ ?_
  · simp; ring
  · simp

theorem sevenEndsRule_endTr {m : ℕ} (z : P) (V : Finset (P × Fin m)) {S : Finset P} (hS : S.Nonempty) :
    sevenEndsRuleEnd (tr l t z) (V.image (trc l t)) (S.image (tr l t)) = tr l t (sevenEndsRuleEnd z V S) := by
  have hi : insert (tr l t z) (S.image (tr l t)) = (insert z S).image (tr l t) := by rw [Finset.image_insert]
  have hI : (insert z S).Nonempty := Finset.insert_nonempty _ _
  unfold sevenEndsRuleEnd
  simp only [hi, leftEnd_tr hl t S hS, rightEnd_tr hl t S hS, endDest3_tr hl, leftTerm_tr hl, wide5_tr hl, farL_tr hl t _ hI, farR_tr hl t _ hI, sevenEndsRule_lTr hl t _ hI hS, sevenEndsRule_rTr hl t _ hI hS,
    Finset.forall_mem_image, tr_zero, tr_one, ne_eq, aff_eq hl, aff_le hl]
  split_ifs <;> rfl

/-- **Equivariance of the changed rule** under a change of the unit of length and of the origin (p. 3), for every choice. -/
theorem sevenEndsRule_tr {m : ℕ} (z : P) (V : Finset (P × Fin m)) : sevenEndsRuleBy χ (tr l t z) (V.image (trc l t)) = tr l t (sevenEndsRuleBy χ z V) := by
  have hS : (V.image (trc l t)).image Prod.fst = (V.image Prod.fst).image (tr l t) := by
    rw [Finset.image_image, Finset.image_image]; rfl
  rcases V.eq_empty_or_nonempty with rfl | hV
  · rw [Finset.image_empty, sevenEndsRule_empty, sevenEndsRule_empty]
  have hne := hV.image (Prod.fst : P × Fin m → P)
  have e := rule5_tr hl t χ z V
  unfold rule5By at e
  unfold sevenEndsRuleBy
  rw [hS] at e ⊢
  simp only [leftTerm_tr hl, rightTerm_tr hl] at e ⊢
  by_cases h : LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)
  · rw [ite_eq_left h, ite_eq_left h]; exact sevenEndsRule_endTr hl t z V hne
  · rw [ite_eq_right h, ite_eq_right h] at e ⊢; exact e

omit hl

/-- The changed rule with the choice `χ`, for every palette. -/
def sevenEndsRuleFn : RuleFn := fun _ => sevenEndsRuleBy χ

theorem sevenEndsRule_equivariant : Equivariant (sevenEndsRuleFn χ) := fun _ t hl _ z V => sevenEndsRule_tr hl t χ z V

/-- **The changed program with the choice `χ`**: one program for every number of robots and of colours. -/
def sevenEndsRuleProgram : ColouredProgram axes_v_opaque.multiplicity.level := programOf (sevenEndsRuleFn χ)

/-- **The step of the changed program with the choice `χ`.** -/
def sevenEndsRuleStep : StepRule := fun _ _ => stepOf (sevenEndsRuleFn χ)

/-- **The look at the model**: every admitted run of `sevenEndsRuleProgram χ` is a run of `sevenEndsRuleStep χ`. -/
theorem sevenEndsRule_look (w : ColouredWorld) (j0 : Fin w.m) (e : SepRun axes_v_opaque (sevenEndsRuleProgram χ) w j0) (he : Admitted axes_v_opaque w e) :
    ∃ s : ℕ → Fin w.n → ℝ, (∀ t i, s t i = 1 ∨ s t i = -1) ∧ e.pos 0 = w.start ∧ ∀ t, e.pos (t + 1) = sevenEndsRuleStep χ w.n w.m w.col (e.sched t) (s t) (e.pos t) :=
  run_eq_stepOf (sevenEndsRule_equivariant χ) w j0 e he

end Program

/-! ## An end of a `Pair` in one round -/

section End

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f j z : Fin n}

theorem sevenEndsRule_span {A : Finset P} {x : P} (hx : x ∈ A) : 0 ≤ (A.card : ℝ) * span A := by
  have h0 := Distinct.lowOf_le hx fun q : P => q 0
  have h1 := Distinct.le_highOf hx fun q : P => q 0
  have h2 := Distinct.lowOf_le hx fun q : P => q 1
  have h3 := Distinct.le_highOf hx fun q : P => q 1
  unfold span
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

/-- An end of a `Pair` in its frame: it does what it does in `step5` and sees nobody outside the disc; or it sees somebody outside and goes further out than in `step5`, by `sevenEndsRuleReach`. -/
theorem sevenEndsRule_frame (hq : Function.Injective q) (H : Pair o q e f) :
    (sevenEndsRuleBy χ (q e) (globalView col q e) = rule5By χ (q e) (globalView col q e) ∧ ∀ j, j ≠ e → j ≠ f → SeesOpaque q e j → Cap (q e) (q f) (q j)) ∨
      ((∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque q e j ∧ ¬ Cap (q e) (q f) (q j)) ∧ sevenEndsRuleBy χ (q e) (globalView col q e) 1 = rule5By χ (q e) (globalView col q e) 1 ∧
        o * q e 0 ≤ o * rule5By χ (q e) (globalView col q e) 0 ∧
        o * sevenEndsRuleBy χ (q e) (globalView col q e) 0 = o * rule5By χ (q e) (globalView col q e) 0 + sevenEndsRuleReach (q f) ((globalView col q e).image Prod.fst)) := by
  have mf : q f ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨f, H.ne, H.sees, rfl⟩
  have str : ∀ j, j ≠ e → o * q j 0 < o * q e 0 := fun j je => by
    by_cases jf : j = f
    · rw [jf]; exact H.lt
    · exact (H.strict je jf).2
  have hcol : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧ ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
    refine ⟨fun y hy h => ?_, fun y hy => ?_⟩ <;> obtain ⟨j, je, -, rfl⟩ := mem_vis.1 hy
    · have := str j je; rw [h] at this; exact lt_irrefl _ this
    · by_cases jf : j = f
      · rw [jf]; exact H.lev.le
      · exact (H.low j je jf).le
  rcases H.ho with rfl | rfl
  · have lt : q f 0 < q e 0 := by linarith [H.lt]
    have hR : RightTerm (q e) ((globalView col q e).image Prod.fst) := (term_iff hq).2.2 H.he
    have hL : ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst) := fun h => by
      have := ((term_iff hq).1.1 h).le f; linarith
    have hE : leftEnd ((globalView col q e).image Prod.fst) = q f := InnerPoint.leftEnd_eq mf fun y hy hne => by
      obtain ⟨j, je, -, rfl⟩ := mem_vis.1 hy
      linarith [(H.strict je fun h => hne (by rw [h])).1]
    unfold sevenEndsRuleBy rule5By
    rw [ite_eq_left (Or.inr hR), ite_eq_left (Or.inr hR)]
    unfold sevenEndsRuleEnd endRule5
    rw [ite_eq_left hcol, ite_eq_left hcol, ite_eq_right hL, ite_eq_right hL, hE]
    have cap : ∀ j, InDisc (q f) (q e) (q j) ↔ Cap (q e) (q f) (q j) := fun j => by
      rw [inDisc_iff lt, H.lev]; unfold Cap; constructor <;> intro h <;> linarith
    by_cases w : Wide5 (q f) (q e) ((globalView col q e).image Prod.fst)
    · right
      rw [ite_eq_left w, ite_eq_left w]
      obtain ⟨-, y, hy, y1, out⟩ := w
      obtain ⟨j, je, sj, rfl⟩ := mem_vis.1 hy
      have := sevenEndsRule_span (Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst))
      have := Distinct.le_highOf (Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)) fun q : P => q 0
      refine ⟨⟨j, je, fun h => ?_, sj, fun h => out ((cap j).2 h)⟩, by simp [sevenEndsRuleR], ?_, by simp [sevenEndsRuleR]⟩
      · rw [h] at y1; exact lt_irrefl _ y1
      · simp only [farR]; simp only [one_mul]; simp; linarith
    · left
      rw [ite_eq_right w, ite_eq_right w]
      refine ⟨rfl, fun j je jf sj => (cap j).1 (by_contra fun h => w ⟨H.lev, _, mem_vis.2 ⟨j, je, sj, rfl⟩, by rw [H.lev]; exact H.low j je jf, h⟩)⟩
  · have lt : q e 0 < q f 0 := by linarith [H.lt]
    have hL : LeftTerm (q e) ((globalView col q e).image Prod.fst) := (term_iff hq).1.2 H.he
    have hE : rightEnd ((globalView col q e).image Prod.fst) = q f := InnerPoint.rightEnd_eq mf fun y hy hne => by
      obtain ⟨j, je, -, rfl⟩ := mem_vis.1 hy
      linarith [(H.strict je fun h => hne (by rw [h])).1]
    unfold sevenEndsRuleBy rule5By
    rw [ite_eq_left (Or.inl hL), ite_eq_left (Or.inl hL)]
    unfold sevenEndsRuleEnd endRule5
    rw [ite_eq_left hcol, ite_eq_left hcol, ite_eq_left hL, ite_eq_left hL, hE]
    have cap : ∀ j, InDisc (q e) (q f) (q j) ↔ Cap (q e) (q f) (q j) := fun j => inDisc_iff lt
    by_cases w : Wide5 (q e) (q f) ((globalView col q e).image Prod.fst)
    · right
      rw [ite_eq_left w, ite_eq_left w]
      obtain ⟨-, y, hy, y1, out⟩ := w
      obtain ⟨j, je, sj, rfl⟩ := mem_vis.1 hy
      have := sevenEndsRule_span (Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst))
      have := Distinct.lowOf_le (Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)) fun q : P => q 0
      refine ⟨⟨j, je, fun h => ?_, sj, fun h => out ((cap j).2 h)⟩, by simp [sevenEndsRuleL], ?_, by simp [sevenEndsRuleL]; ring⟩
      · rw [h, H.lev] at y1; exact lt_irrefl _ y1
      · simp only [farL]; simp; linarith
    · left
      rw [ite_eq_right w, ite_eq_right w]
      exact ⟨rfl, fun j je jf sj => (cap j).1 (by_contra fun h => w ⟨H.lev.symm, _, mem_vis.2 ⟨j, je, sj, rfl⟩, H.low j je jf, h⟩)⟩

theorem sevenEndsRule_dest {t : ℝ} (ht : t = 1 ∨ t = -1) (i : Fin n) :
    destOf (sevenEndsRuleFn χ) col t p i = Program.flip t (sevenEndsRuleBy χ (fl t p i) (globalView col (fl t p) i)) := by
  unfold destOf sevenEndsRuleFn
  rw [view_flip ht]

/-- A robot that is no end of the configuration does what it does in `step5`. -/
theorem sevenEndsRule_mid (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p z) (n2 : ¬ Outer (-1) p z) :
    sevenEndsRuleStep χ n m col τ s p z = step5 χ n m col τ s p z := by
  by_cases h : z ∈ τ
  · have hT := fivePairRounds_mid (col := col) (hs z) hp n1 n2
    have e1 : sevenEndsRuleStep χ n m col τ s p z = destOf (sevenEndsRuleFn χ) col (s z) p z := ite_eq_left h
    have e2 : step5 χ n m col τ s p z = destOf (revisedFive χ) col (s z) p z := ite_eq_left h
    rw [e1, e2, sevenEndsRule_dest (hs z), dest5 (hs z)]
    unfold sevenEndsRuleBy rule5By
    rw [ite_eq_right hT, ite_eq_right hT]
  · exact (ite_eq_right h).trans (ite_eq_right h).symm

theorem sevenEndsRule_capFlip {t : ℝ} (ht : t = 1 ∨ t = -1) (x y w : P) : Cap (Program.flip t x) (Program.flip t y) (Program.flip t w) ↔ Cap x y w := by
  unfold Cap
  simp only [flip_zero', flip_one']
  have : (t * w 0 - t * x 0) * (t * y 0 - t * w 0) = (w 0 - x 0) * (y 0 - w 0) := by
    rcases ht with rfl | rfl <;> ring
  rw [this]

/-- **An end of a `Pair` in one round of the changed program.**  It does what it does in `step5`, and if it is active it sees nobody outside the disc.  Or it is active, sees somebody outside, and goes at least as far out as in `step5`
and by `R` further, where `R` times the column distance from the other end is at least the square of the depth, for every robot in sight. -/
theorem sevenEndsRule_end (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (sevenEndsRuleStep χ n m col τ s p e = step5 χ n m col τ s p e ∧ (e ∈ τ → ∀ j, j ≠ e → j ≠ f → SeesOpaque p e j → Cap (p e) (p f) (p j))) ∨
      (e ∈ τ ∧ (∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque p e j ∧ ¬ Cap (p e) (p f) (p j)) ∧ sevenEndsRuleStep χ n m col τ s p e 1 = step5 χ n m col τ s p e 1 ∧ o * p e 0 ≤ o * step5 χ n m col τ s p e 0 ∧
        ∃ R, 0 ≤ R ∧ o * sevenEndsRuleStep χ n m col τ s p e 0 = o * step5 χ n m col τ s p e 0 + R ∧
          ∀ j, j ≠ e → j ≠ f → SeesOpaque p e j → (p j 1 - p f 1) ^ 2 ≤ R * |p j 0 - p f 0|) := by
  by_cases hσ : e ∈ τ
  swap
  · exact Or.inl ⟨(ite_eq_right hσ).trans (ite_eq_right hσ).symm, fun h => absurd h hσ⟩
  have e1 : sevenEndsRuleStep χ n m col τ s p e = Program.flip (s e) (sevenEndsRuleBy χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
    rw [← sevenEndsRule_dest (hs e)]; exact ite_eq_left hσ
  have e2 : step5 χ n m col τ s p e = Program.flip (s e) (rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
    rw [← dest5 (hs e)]; exact ite_eq_left hσ
  have v : ∀ k, SeesOpaque (fl (s e) p) e k ↔ SeesOpaque p e k := fun k => sees_flip (hs e) p e k
  have G := H.flip (hs e)
  have hq := fl_inj (hs e) hp
  rw [e1, e2]
  rcases sevenEndsRule_frame (χ := χ) (col := col) hq G with ⟨h, h'⟩ | ⟨⟨j, je, jf, sj, out⟩, h1, h2, h3⟩
  · exact Or.inl ⟨by rw [h], fun _ j je jf sj => (sevenEndsRule_capFlip (hs e) _ _ _).1 (h' j je jf ((v j).2 sj))⟩
  · have mf : fl (s e) p f ∈ (globalView col (fl (s e) p) e).image Prod.fst := mem_vis.2 ⟨f, G.ne, G.sees, rfl⟩
    refine Or.inr ⟨hσ, ⟨j, je, jf, (v j).1 sj, fun h => out ((sevenEndsRule_capFlip (hs e) _ _ _).2 h)⟩, by rw [flip_one', flip_one', h1], ?_, _, ?_, by rw [flip_zero', flip_zero', ← mul_assoc, ← mul_assoc]; exact h3, fun k ke kf sk => ?_⟩
    · have e3 : o * s e * fl (s e) p e 0 = o * p e 0 := by rw [show fl (s e) p e 0 = s e * p e 0 from flip_zero' _ _, ← mul_assoc, (sg_mul (hs e) H.ho).2]
      rw [flip_zero', ← mul_assoc, ← e3]; exact h2
    · have := Distinct.le_highOf mf fun q : P => (q 1 - fl (s e) p f 1) ^ 2 / |q 0 - fl (s e) p f 0|
      simp only [sub_self, abs_zero, div_zero] at this
      exact this
    · have h := Distinct.le_highOf (mem_vis.2 ⟨k, ke, (v k).2 sk, rfl⟩ : fl (s e) p k ∈ (globalView col (fl (s e) p) e).image Prod.fst) fun q : P => (q 1 - fl (s e) p f 1) ^ 2 / |q 0 - fl (s e) p f 0|
      have ab : |fl (s e) p k 0 - fl (s e) p f 0| = |p k 0 - p f 0| := by
        rw [show fl (s e) p k 0 = s e * p k 0 from flip_zero' _ _, show fl (s e) p f 0 = s e * p f 0 from flip_zero' _ _, ← mul_sub, abs_mul]
        rcases hs e with h | h <;> rw [h] <;> simp
      have pos : 0 < |p k 0 - p f 0| := abs_pos.2 fun h0 => by
        have := (H.strict ke kf).1; rw [show p k 0 = p f 0 by linarith] at this; exact lt_irrefl _ this
      simp only at h
      rw [ab, show fl (s e) p k 1 = p k 1 from flip_one' _ _, show fl (s e) p f 1 = p f 1 from flip_one' _ _, div_le_iff₀ pos] at h
      exact h

end End

/-! ## One round from a `Pair` -/

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b e j z : Fin n}

/-- One round of `step5` is the first round of a run. -/
theorem sevenEndsRule_asRun (hχ : Chooser χ) (tw : Twice col) (hτ : τ.Nonempty) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∃ (σ : RoundSchedule (Fin n)) (c : ℕ → Config n), Run (step5 χ) col σ c ∧ c 0 = p ∧ c (0 + 1) = step5 χ n m col τ s p :=
  ⟨_, _, fiveNextPair_isRun hχ tw (fiveNextPair_sched hτ) (s := fun _ => s) (fun _ => hs) hp, rfl, by
    have : fiveNextPairSched τ 0 = τ := ite_eq_left rfl
    show step5 χ n m col (fiveNextPairSched τ 0) s p = _
    rw [this]⟩

/-- **One round of the changed program from a `Pair` in which no end goes in**: the `Pair` stays on its level, the ends go outwards or rest, the others do what they do in `step5`, no two robots meet; and an end that moves
sees a robot that is outside the disc before the round and whose place is in the disc over the ends after it. -/
theorem sevenEndsRule_round (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (hq : q = sevenEndsRuleStep χ n m col τ s p) (D : ¬ Departure p q) :
    Pair (-1) q a b ∧ Function.Injective q ∧ q a 1 = p a 1 ∧ q a 0 ≤ p a 0 ∧ p b 0 ≤ q b 0 ∧ (∀ z ∈ fiveQuietInner a b, q z = step5 χ n m col τ s p z) ∧
      (SixGoalEndsMoveRound p q → ∃ j ∈ fiveQuietInner a b, ¬ InDisc (p a) (p b) (p j) ∧ InDisc (q a) (q b) (p j)) := by
  have H1 := fiveSettledRun_right H
  have da : q a 0 ≤ p a 0 := not_lt.1 fun h => D ⟨-1, a, Or.inr rfl, H.he, by linarith⟩
  have db : p b 0 ≤ q b 0 := not_lt.1 fun h => D ⟨1, b, Or.inl rfl, H1.he, by linarith⟩
  have inner : ∀ z ∈ fiveQuietInner a b, q z = step5 χ n m col τ s p z := fun z hz => by
    obtain ⟨n1, n2⟩ := mid_not_outer H (fiveQuiet_inner.1 hz).1 (fiveQuiet_inner.1 hz).2
    rw [hq]; exact sevenEndsRule_mid hp hs n1 n2
  rcases τ.eq_empty_or_nonempty with h0 | hτ
  · have e : q = p := by rw [hq]; funext i; exact ite_eq_right (by rw [h0]; exact fun h => h)
    rw [e] at inner ⊢
    exact ⟨H, hp, rfl, le_rfl, le_rfl, inner, fun h => by rcases (sixGoalEndsMove_who H).1 h with h | h <;> exact absurd rfl h⟩
  obtain ⟨σ, c, hr, c0, c1⟩ := sevenEndsRule_asRun (s := s) hχ tw hτ hp hs
  have HR : Pair (-1) (c 0) a b := by rw [c0]; exact H
  have HR1 : Pair 1 (c 0) b a := by rw [c0]; exact H1
  have Ea := sevenEndsRule_end (χ := χ) (col := col) (τ := τ) hp H hs
  have Eb := sevenEndsRule_end (χ := χ) (col := col) (τ := τ) hp H1 hs
  rw [← hq] at Ea Eb
  obtain ⟨x, hx⟩ : ∃ x, x = step5 χ n m col τ s p := ⟨_, rfl⟩
  rw [← hx] at Ea Eb inner c1
  have xa : x a 0 ≤ p a 0 ∧ q a 0 ≤ x a 0 ∧ q a 1 = x a 1 := by
    rcases Ea with ⟨h, -⟩ | ⟨-, -, h1, h2, R, R0, h3, -⟩
    · rw [← h]; exact ⟨da, le_rfl, rfl⟩
    · exact ⟨by linarith, by linarith, h1⟩
  have xb : p b 0 ≤ x b 0 ∧ x b 0 ≤ q b 0 ∧ q b 1 = x b 1 := by
    rcases Eb with ⟨h, -⟩ | ⟨-, -, h1, h2, R, R0, h3, -⟩
    · rw [← h]; exact ⟨db, le_rfl, rfl⟩
    · exact ⟨by linarith, by linarith, h1⟩
  obtain ⟨X, lev⟩ := fiveInside_pair hχ hr HR (by rw [c0, c1]; linarith [xa.1]) (by rw [c0, c1]; linarith [xb.1])
  have xi := hr.inj (0 + 1)
  rw [c1] at X xi lev
  rw [c0] at lev
  have Q : Pair (-1) q a b := by
    refine fiveSettledRun_pair (by linarith [fiveQuiet_lt X, xa.2.1, xb.2.1]) (by rw [xb.2.2, xa.2.2, X.lev]) fun j hj => ?_
    obtain ⟨h1, h2⟩ := fiveQuiet_strict X hj
    rw [inner j hj]
    exact ⟨by linarith [xa.2.1], by linarith [xb.2.1], by rw [xa.2.2]; exact fiveQuiet_low X hj⟩
  refine ⟨Q, fun i j hij => ?_, by rw [xa.2.2, lev], da, db, fun z hz => by rw [← hx]; exact inner z hz, fun M => ?_⟩
  · have Q0 := fiveQuiet_lt Q
    have h0 := congrArg (fun x : P => x 0) hij
    simp only at h0
    have ends : ∀ i j, q i 0 = q j 0 → i = a ∨ i = b → i = j := fun i j h0 hi => by
      by_cases hj : j ∈ fiveQuietInner a b
      · obtain ⟨h1, h2⟩ := fiveQuiet_strict Q hj
        rcases hi with rfl | rfl <;> linarith
      · have : j = a ∨ j = b := by by_contra h; push Not at h; exact hj (fiveQuiet_inner.2 h)
        rcases hi with rfl | rfl <;> rcases this with rfl | rfl <;> first | rfl | (exfalso; linarith)
    by_cases hi : i ∈ fiveQuietInner a b
    · by_cases hj : j ∈ fiveQuietInner a b
      · rw [inner i hi, inner j hj] at hij; exact xi hij
      · exact (ends j i h0.symm (by by_contra h; push Not at h; exact hj (fiveQuiet_inner.2 h))).symm
    · exact ends i j h0 (by by_contra h; push Not at h; exact hi (fiveQuiet_inner.2 h))
  · have cap : ∀ j, InDisc (p a) (p b) (p j) ↔ (p j 1 - p a 1) ^ 2 ≤ (p j 0 - p a 0) * (p b 0 - p j 0) := fun j => inDisc_iff (fiveQuiet_lt H)
    have qa1 : q a 1 = p a 1 := by rw [xa.2.2, lev]
    rcases (sixGoalEndsMove_who H).1 M with ne | ne
    · rcases Ea with ⟨h, h'⟩ | ⟨-, ⟨j, ja, jb, sj, out⟩, h1, h2, R, R0, h3, h4⟩
      · exfalso
        rcases fiveBills_end hχ hr HR (by rw [c0, c1]; linarith [xa.1]) with k | ⟨-, k, -⟩
        · rw [c0, c1] at k; exact ne (h.trans k)
        · have w := fiveFarWidth_pos HR
          rw [c0, c1] at k
          rw [c0] at w
          have go : -1 * p a 0 < -1 * step5 χ n m col τ s p a 0 := by rw [← hx]; linarith
          obtain ⟨j, ja, jb, sj, out⟩ := fiveHidden_outSeen hp H hs go
          have hσ : a ∈ τ := by_contra fun k => by rw [show step5 χ n m col τ s p a = p a from ite_eq_right k] at go; exact lt_irrefl _ go
          exact out (h' hσ j ja jb sj)
      · have hj := fiveQuiet_inner.2 ⟨ja, jb⟩
        obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
        have h4 := h4 j ja jb sj
        rw [abs_of_neg (by linarith), H.lev] at h4
        refine ⟨j, hj, fun h => out ((cap j).1 h), (inDisc_iff (fiveQuiet_lt Q)).2 ?_⟩
        rw [qa1]
        calc _ ≤ R * -(p j 0 - p b 0) := h4
          _ ≤ (p j 0 - q a 0) * (q b 0 - p j 0) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    · rcases Eb with ⟨h, h'⟩ | ⟨-, ⟨j, jb, ja, sj, out⟩, h1, h2, R, R0, h3, h4⟩
      · exfalso
        rcases fiveBills_end hχ hr HR1 (by rw [c0, c1]; linarith [xb.1]) with k | ⟨-, k, -⟩
        · rw [c0, c1] at k; exact ne (h.trans k)
        · have w := fiveFarWidth_pos HR1
          rw [c0, c1] at k
          rw [c0] at w
          have go : 1 * p b 0 < 1 * step5 χ n m col τ s p b 0 := by rw [← hx]; linarith
          obtain ⟨j, jb, ja, sj, out⟩ := fiveHidden_outSeen hp H1 hs go
          have hσ : b ∈ τ := by_contra fun k => by rw [show step5 χ n m col τ s p b = p b from ite_eq_right k] at go; exact lt_irrefl _ go
          exact out (h' hσ j jb ja sj)
      · have hj := fiveQuiet_inner.2 ⟨ja, jb⟩
        obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
        have h4 := h4 j jb ja sj
        rw [abs_of_pos (by linarith)] at h4
        refine ⟨j, hj, fun h => out ?_, (inDisc_iff (fiveQuiet_lt Q)).2 ?_⟩
        · have := (cap j).1 h
          unfold Cap; rw [H.lev]; linarith
        rw [qa1]
        calc _ ≤ R * (p j 0 - p a 0) := h4
          _ = (p j 0 - p a 0) * R := mul_comm _ _
          _ ≤ (p j 0 - q a 0) * (q b 0 - p j 0) := mul_le_mul (by linarith) (by linarith) R0 (by linarith)

/-- **With everybody in the disc the ends rest**, unless all robots are on the circle. -/
theorem sevenEndsRule_rest (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (hq : q = sevenEndsRuleStep χ n m col τ s p)
    (all : ∀ z ∈ fiveQuietInner a b, InDisc (p a) (p b) (p z)) (nC : ¬ Circle p) : ¬ Departure p q ∧ ¬ SixGoalEndsMoveRound p q := by
  have H1 := fiveSettledRun_right H
  have D : ¬ Departure p q := fun hd => by
    rcases τ.eq_empty_or_nonempty with h0 | hτ
    · have e : q = p := by rw [hq]; funext i; exact ite_eq_right (by rw [h0]; exact fun h => h)
      rw [e] at hd
      rcases fiveDepartures_who H hd with h | h <;> exact lt_irrefl _ h
    obtain ⟨σ, c, hr, c0, c1⟩ := sevenEndsRule_asRun (s := s) hχ tw hτ hp hs
    refine fiveDepartureCount_disc hχ hr (r := 0) (e := a) (f := b) (o := -1) (by rw [c0]; exact H) (fun j ja jb => (sixGoalEndsMove_cap H.ho _).2 ?_) (by rw [c0]; exact nC) ?_
    · rw [c0]; exact (inDisc_iff (fiveQuiet_lt H)).1 (all j (fiveQuiet_inner.2 ⟨ja, jb⟩))
    rw [c0, c1]
    have Ea := sevenEndsRule_end (χ := χ) (col := col) (τ := τ) hp H hs
    have Eb := sevenEndsRule_end (χ := χ) (col := col) (τ := τ) hp H1 hs
    rw [← hq] at Ea Eb
    rcases fiveDepartures_who H hd with h | h
    · refine ⟨-1, a, Or.inr rfl, H.he, ?_⟩
      rcases Ea with ⟨k, -⟩ | ⟨-, -, -, h2, R, R0, h3, -⟩
      · rw [← k]; exact h
      · linarith
    · refine ⟨1, b, Or.inl rfl, H1.he, ?_⟩
      rcases Eb with ⟨k, -⟩ | ⟨-, -, -, h2, R, R0, h3, -⟩
      · rw [← k]; linarith
      · linarith
  refine ⟨D, fun M => ?_⟩
  obtain ⟨j, hj, out, -⟩ := (sevenEndsRule_round hχ tw hp hs H hq D).2.2.2.2.2.2 M
  exact out (all j hj)

/-- The robots between the ends that are outside the disc. -/
def sevenEndsRuleOut (p : Config n) (a b : Fin n) : Finset (Fin n) := (fiveQuietInner a b).filter fun z => ¬ InDisc (p a) (p b) (p z)

/-- The robots between the ends that move from `p` to `q` and **land outside** the disc over the ends of `q`. -/
def sevenEndsRuleLand (p q : Config n) (a b : Fin n) : Finset (Fin n) := (fiveQuietInner a b).filter fun z => q z ≠ p z ∧ ¬ InDisc (q a) (q b) (q z)

/-- **Every round with an end going out is paid by a robot outside**: the robots outside after the round, and one more if an end has moved, are at most those before it and the landings outside. -/
theorem sevenEndsRule_pay (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (hq : q = sevenEndsRuleStep χ n m col τ s p) (D : ¬ Departure p q) :
    (sevenEndsRuleOut q a b).card + (if SixGoalEndsMoveRound p q then 1 else 0) ≤ (sevenEndsRuleOut p a b).card + (sevenEndsRuleLand p q a b).card := by
  obtain ⟨Q, -, lev, qa, qb, -, mv⟩ := sevenEndsRule_round hχ tw hp hs H hq D
  have sub : ∀ z ∈ sevenEndsRuleOut q a b, z ∈ sevenEndsRuleLand p q a b ∨ (z ∈ sevenEndsRuleOut p a b ∧ q z = p z) := fun z hz => by
    obtain ⟨hz, out⟩ := Finset.mem_filter.1 hz
    by_cases e : q z = p z
    swap
    · exact Or.inl (Finset.mem_filter.2 ⟨hz, e, out⟩)
    refine Or.inr ⟨Finset.mem_filter.2 ⟨hz, fun h => out ?_⟩, e⟩
    obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
    rw [inDisc_iff (fiveQuiet_lt H)] at h
    rw [e, inDisc_iff (fiveQuiet_lt Q), lev]
    exact h.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  split_ifs with M
  · obtain ⟨j, hj, out, inn⟩ := mv M
    have jo : j ∈ sevenEndsRuleOut p a b := Finset.mem_filter.2 ⟨hj, out⟩
    have : sevenEndsRuleOut q a b ⊆ (sevenEndsRuleOut p a b).erase j ∪ sevenEndsRuleLand p q a b := fun z hz => by
      rcases sub z hz with h | ⟨h, e⟩
      · exact Finset.mem_union_right _ h
      · refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun zj => ?_, h⟩)
        rw [zj] at hz e
        exact (Finset.mem_filter.1 hz).2 (by rw [e]; exact inn)
    have h1 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_erase_add_one jo
    omega
  · have : sevenEndsRuleOut q a b ⊆ sevenEndsRuleOut p a b ∪ sevenEndsRuleLand p q a b := fun z hz => by
      rcases sub z hz with h | ⟨h, -⟩
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ h
    exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)

end Round

/-! ## Whole windows -/

section Window

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b : Fin n} {u T : ℕ}

/-- `c` follows the changed program in the rounds from `u` to `T - 1`.  No fairness is asked. -/
def SevenEndsRuleFollows (χ : Choice) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (c : ℕ → Config n) (u T : ℕ) : Prop :=
  ∀ r, u ≤ r → r < T → ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ c (r + 1) = sevenEndsRuleStep χ n m col (σ r) s (c r)

/-- The rounds from `u` to `T - 1` in which an end moves. -/
def sevenEndsRuleBusy (c : ℕ → Config n) (u T : ℕ) : Finset ℕ := (Finset.Ico u T).filter fun r => SixGoalEndsMoveRound (c r) (c (r + 1))

/-- A run of the changed program in the sense of `Stages.Run` follows it in every window. -/
theorem sevenEndsRule_ofRun (hr : Run (sevenEndsRuleStep χ) col σ c) (u T : ℕ) : SevenEndsRuleFollows χ col σ c u T := fun r _ _ => hr.step r

/-- **The count**, for every number of robots, every choice and every schedule: while no end goes in, the rounds in which an end moves are at most the robots outside the disc at the start and the landings outside. -/
theorem sevenEndsRule_count (hχ : Chooser χ) (tw : Twice col) (hi : Function.Injective (c u)) (H : Pair (-1) (c u) a b) (uT : u ≤ T) (F : SevenEndsRuleFollows χ col σ c u T)
    (D : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) :
    Pair (-1) (c T) a b ∧ Function.Injective (c T) ∧ (sevenEndsRuleBusy c u T).card + (sevenEndsRuleOut (c T) a b).card ≤ (sevenEndsRuleOut (c u) a b).card + ∑ r ∈ Finset.Ico u T, (sevenEndsRuleLand (c r) (c (r + 1)) a b).card := by
  induction T, uT using Nat.le_induction with
  | base => exact ⟨H, hi, by simp [sevenEndsRuleBusy]⟩
  | succ T uT ih =>
    obtain ⟨P, I, h⟩ := ih (fun r h1 h2 => F r h1 (by omega)) fun r h1 h2 => D r h1 (by omega)
    obtain ⟨s, hs, e⟩ := F T uT (by omega)
    obtain ⟨Q, J, -⟩ := sevenEndsRule_round hχ tw I hs P e (D T uT (by omega))
    have k := sevenEndsRule_pay hχ tw I hs P e (D T uT (by omega))
    refine ⟨Q, J, ?_⟩
    have b : (sevenEndsRuleBusy c u (T + 1)).card = (sevenEndsRuleBusy c u T).card + if SixGoalEndsMoveRound (c T) (c (T + 1)) then 1 else 0 := by
      unfold sevenEndsRuleBusy
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_Ico_succ_top uT]
    rw [Finset.sum_Ico_succ_top uT, b]
    omega

theorem sevenEndsRule_noLand (L : SixGoalEndsExitNoExit c a b u T) : ∑ r ∈ Finset.Ico u T, (sevenEndsRuleLand (c r) (c (r + 1)) a b).card = 0 :=
  Finset.sum_eq_zero fun r hr => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z hz h => h.2 (L r h1 h2 z hz h.1))

/-- **No runs as in #7859**, for six robots, from every `Pair`, for every choice and schedule: if no end goes in and nobody lands outside, an end moves in at most four rounds. -/
theorem sevenEndsRule_six {col : Fin 6 → Fin m} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} (hχ : Chooser χ) (tw : Twice col) (hi : Function.Injective (c u)) (H : Pair (-1) (c u) a b) (uT : u ≤ T)
    (F : SevenEndsRuleFollows χ col σ c u T) (D : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) (L : SixGoalEndsExitNoExit c a b u T) : (sevenEndsRuleBusy c u T).card ≤ 4 := by
  have h := (sevenEndsRule_count hχ tw hi H uT F D).2.2
  rw [sevenEndsRule_noLand L] at h
  have h1 : (sevenEndsRuleOut (c u) a b).card ≤ (fiveQuietInner a b).card := Finset.card_filter_le _ _
  have h2 : ∀ a b : Fin 6, a ≠ b → (fiveQuietInner a b).card ≤ 4 := by unfold fiveQuietInner; decide
  have := h2 a b H.ne.symm
  omega

/-- **Once everybody is in the disc the ends rest**, for every number of robots, until somebody lands outside or all are on the circle.  Here it is not assumed that no end goes in. -/
theorem sevenEndsRule_quiet (hχ : Chooser χ) (tw : Twice col) (hi : Function.Injective (c u)) (H : Pair (-1) (c u) a b) (all : ∀ z ∈ fiveQuietInner a b, InDisc (c u a) (c u b) (c u z)) (uT : u ≤ T)
    (F : SevenEndsRuleFollows χ col σ c u T) (L : SixGoalEndsExitNoExit c a b u T) (nC : ∀ r, u ≤ r → r < T → ¬ Circle (c r)) :
    (Pair (-1) (c T) a b ∧ Function.Injective (c T) ∧ ∀ z ∈ fiveQuietInner a b, InDisc (c T a) (c T b) (c T z)) ∧ ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1)) ∧ ¬ SixGoalEndsMoveRound (c r) (c (r + 1)) := by
  induction T, uT using Nat.le_induction with
  | base => exact ⟨⟨H, hi, all⟩, fun r h1 h2 => absurd h1 (by omega)⟩
  | succ T uT ih =>
    obtain ⟨⟨P, I, A⟩, h⟩ := ih (fun r h1 h2 => F r h1 (by omega)) (fun r h1 h2 => L r h1 (by omega)) fun r h1 h2 => nC r h1 (by omega)
    obtain ⟨s, hs, e⟩ := F T uT (by omega)
    have R := sevenEndsRule_rest hχ tw I hs P e A (nC T uT (by omega))
    obtain ⟨Q, J, -⟩ := sevenEndsRule_round hχ tw I hs P e R.1
    refine ⟨⟨Q, J, fun z hz => ?_⟩, fun r h1 h2 => ?_⟩
    · by_cases m : c (T + 1) z = c T z
      · have ra : c (T + 1) a = c T a := by_contra fun h => R.2 ((sixGoalEndsMove_who P).2 (Or.inl h))
        have rb : c (T + 1) b = c T b := by_contra fun h => R.2 ((sixGoalEndsMove_who P).2 (Or.inr h))
        rw [m, ra, rb]; exact A z hz
      · exact L T uT (by omega) z hz m
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | rfl
      · exact h r h1 h3
      · exact R

end Window

/-! ## The starts of `SixGoalEndsThree` -/

section Starts

variable {m : ℕ} {χ : Choice} {M Y E X h d W : ℝ} {col : Fin 6 → Fin m} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {T k : ℕ}

theorem sevenEndsRule_five (N : SixGoalEndsThreeNum M Y E X h d) : sevenEndsRuleOut (sixGoalEndsThreeCfg M Y E X h d) 0 1 = {5} := by
  obtain ⟨⟨d2, -⟩, ⟨d3, -⟩, d4, d5⟩ := sixGoalEndsThree_disc N
  ext z
  unfold sevenEndsRuleOut
  rw [Finset.mem_filter, fiveQuiet_inner, Finset.mem_singleton]
  rcases sixGoalEndsMove_six z with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => absurd rfl h.1.1, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd rfl h.1.2, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd d2 h.2, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd d3 h.2, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd d4 h.2, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨⟨by decide, by decide⟩, d5⟩⟩

/-- **The starts of #7859, every schedule**: while no end goes in, the rounds in which an end moves are at most one more than the landings outside. -/
theorem sevenEndsRule_starts (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col σ c 0 T)
    (D : ∀ r, r < T → ¬ Departure (c r) (c (r + 1))) : (sevenEndsRuleBusy c 0 T).card ≤ 1 + ∑ r ∈ Finset.Ico 0 T, (sevenEndsRuleLand (c r) (c (r + 1)) 0 1).card := by
  have h := (sevenEndsRule_count (a := 0) (b := 1) hχ tw (by rw [c0]; exact sixGoalEndsThree_inj I.numA) (by rw [c0]; exact sixGoalEndsThree_pair I.numA) (Nat.zero_le T) F fun r _ => D r).2.2
  have e : (sevenEndsRuleOut (c 0) 0 1).card = 1 := by rw [c0]; unfold sixGoalEndsThreeA; rw [sevenEndsRule_five I.numA]; rfl
  omega

/-- In a start the right end sees everybody. -/
theorem sevenEndsRule_up (I : SixGoalEndsThreeInv M Y k W X) : M * (W - X) < sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X * (W - 1) := by
  have B := I.big
  have N := I.next
  have E1 : 0 < sixGoalEndsThreeW M Y W - 1 := by linarith
  have e := (sixGoalEndsThree_depthThree I.M7 I.X1 I.X2 (by linarith : 4 < sixGoalEndsThreeW M Y W)).2.2
  refine lt_of_mul_lt_mul_right ?_ E1.le
  rw [show sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X * (W - 1) * (sixGoalEndsThreeW M Y W - 1) = sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X * (sixGoalEndsThreeW M Y W - 1) * (W - 1) by ring, e]
  have : 0 < M * ((sixGoalEndsThreeW M Y W - W) * (X - 1)) := mul_pos (by linarith [I.M7]) (mul_pos (by linarith) (by linarith [I.X1]))
  linarith

/-- **The first round of #7859 under the changed rule**: only the right end is active.  It goes out, to a column at least `4 W`; no end goes in; the others rest; and after the round EVERYBODY is in the disc. -/
theorem sevenEndsRule_first {s : Fin 6 → ℝ} (hχ : Chooser χ) (tw : Twice col) (hs : ∀ i, s i = 1 ∨ s i = -1) (I : SixGoalEndsThreeInv M Y k W X) {q : Config 6}
    (hq : q = sevenEndsRuleStep χ 6 m col {1} s (sixGoalEndsThreeA M Y W X)) :
    ¬ Departure (sixGoalEndsThreeA M Y W X) q ∧ (∀ i, i ≠ 1 → q i = sixGoalEndsThreeA M Y W X i) ∧ 4 * W ≤ q 1 0 ∧ SixGoalEndsMoveRound (sixGoalEndsThreeA M Y W X) q ∧ Pair (-1) q 0 1 ∧
      Function.Injective q ∧ ∀ z ∈ fiveQuietInner (0 : Fin 6) 1, InDisc (q 0) (q 1) (q z) := by
  have N := I.numA
  have H := sixGoalEndsThree_pair N
  have hp := sixGoalEndsThree_inj N
  have see := sixGoalEndsThree_seesOne N (sevenEndsRule_up I)
  have five := sevenEndsRule_five N
  have B := I.big
  have ex : sixGoalEndsThreeA M Y W X 1 0 = W ∧ sixGoalEndsThreeA M Y W X 0 0 = 0 :=
    ⟨(sixGoalEndsThree_cfg M Y W X _ _).2.1.1, (sixGoalEndsThree_cfg M Y W X _ _).1.1⟩
  change Pair (-1) (sixGoalEndsThreeA M Y W X) 0 1 at H
  change Function.Injective (sixGoalEndsThreeA M Y W X) at hp
  change ∀ j, j ≠ 1 → SeesOpaque (sixGoalEndsThreeA M Y W X) 1 j at see
  change sevenEndsRuleOut (sixGoalEndsThreeA M Y W X) 0 1 = {5} at five
  generalize sixGoalEndsThreeA M Y W X = p at *
  have H1 := fiveSettledRun_right H
  have rest : ∀ i, i ≠ 1 → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right (by simpa using hi)
  obtain ⟨i5, o5⟩ := Finset.mem_filter.1 (show (5 : Fin 6) ∈ sevenEndsRuleOut p 0 1 by rw [five]; simp)
  have nc : ¬ Cap (p 1) (p 0) (p 5) := fun h => o5 ((inDisc_iff (fiveQuiet_lt H)).2 (by unfold Cap at h; rw [H.lev] at h; linarith))
  have wide : 4 * W ≤ q 1 0 := by
    rcases sevenEndsRule_end (χ := χ) (col := col) (τ := {1}) hp H1 hs with ⟨-, h⟩ | ⟨-, -, -, h2, R, R0, h3, -⟩
    · exact absurd (h rfl 5 (by decide) (by decide) (see 5 (by decide))) nc
    · have st : step5 χ 6 m col {1} s p 1 ≠ p 1 := fun e => nc ((pair_round (χ := χ) (col := col) hp H1 hs (σ := {1}) rfl).1 e 5 (by decide) (by decide) (see 5 (by decide)))
      obtain ⟨σ, c, hr, c0, c1⟩ := sevenEndsRule_asRun (χ := χ) (s := s) hχ tw (Set.singleton_nonempty (1 : Fin 6)) hp hs
      rcases fiveBills_end hχ hr (r := 0) (o := 1) (e := 1) (f := 0) (by rw [c0]; exact H1) (by rw [c0, c1]; exact h2) with k | ⟨-, k, -⟩
      · rw [c0, c1] at k; exact absurd k st
      · rw [c0, c1] at k
        unfold fiveFarWidth at k
        rw [← hq] at h3
        rw [ex.1, ex.2] at k
        linarith
  have D : ¬ Departure p q := fun hd => by
    rcases fiveDepartures_who H hd with h | h
    · rw [rest 0 (by decide)] at h; exact lt_irrefl _ h
    · rw [ex.1] at h; linarith
  have mv : SixGoalEndsMoveRound p q := (sixGoalEndsMove_who H).2 (Or.inr fun h => by rw [h, ex.1] at wide; linarith)
  obtain ⟨Q, J, -⟩ := sevenEndsRule_round hχ tw hp hs H hq D
  have k := sevenEndsRule_pay hχ tw hp hs H hq D
  have l0 : (sevenEndsRuleLand p q 0 1).card = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z hz h => h.1 (rest z (fiveQuiet_inner.1 hz).2))
  rw [ite_eq_left mv, five, l0, Finset.card_singleton] at k
  refine ⟨D, rest, wide, mv, Q, J, fun z hz => by_contra fun h => ?_⟩
  have : z ∈ sevenEndsRuleOut q 0 1 := Finset.mem_filter.2 ⟨hz, h⟩
  have := Finset.card_pos.2 ⟨z, this⟩
  omega

/-- **The starts of #7859 with its first round, and any schedule after it**: the right end goes out in round `0`, and after that no end moves before somebody lands outside or all robots are on the circle.  Here it is not assumed
that no end goes in. -/
theorem sevenEndsRule_once (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (s0 : σ 0 = {1}) (T0 : 0 < T) (F : SevenEndsRuleFollows χ col σ c 0 T)
    (L : SixGoalEndsExitNoExit c 0 1 0 T) (nC : ∀ r, 0 < r → r < T → ¬ Circle (c r)) : sevenEndsRuleBusy c 0 T = {0} ∧ ∀ r, r < T → ¬ Departure (c r) (c (r + 1)) := by
  obtain ⟨s, hs, e⟩ := F 0 le_rfl T0
  rw [c0, s0] at e
  obtain ⟨D, -, -, mv, Q, J, all⟩ := sevenEndsRule_first hχ tw hs I e
  rw [← c0] at D mv
  have h := (sevenEndsRule_quiet hχ tw J Q all (show 0 + 1 ≤ T from T0) (fun r h1 h2 => F r (Nat.zero_le _) h2) (fun r h1 h2 => L r (Nat.zero_le _) h2) fun r h1 h2 => nC r (by omega) h2).2
  refine ⟨?_, fun r hr => ?_⟩
  · ext r
    unfold sevenEndsRuleBusy
    rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩
      by_contra r0
      exact (h r (by omega) h2).2 h3
    · rintro rfl
      exact ⟨⟨le_rfl, T0⟩, mv⟩
  · rcases Nat.eq_zero_or_pos r with rfl | r0
    · exact D
    · exact (h r r0 hr).1

/-- **The same starts, the two programs side by side.**  There is one admitted choice such that for every `K` there is a start from which `step5`, with the schedule of #7859, moves an end in `K` rounds of the first `2 K` with no end
going in and nobody landing outside, while the changed program, with every schedule, moves an end in at most one round of every window with these two properties. -/
theorem sevenEndsRule_contrast : ∃ χ, Chooser χ ∧ ∀ K : ℕ, ∃ p : Config 6, Pair (-1) p 0 1 ∧ ∀ (m : ℕ) (col : Fin 6 → Fin m), Twice col →
    (∃ c : ℕ → Config 6, c 0 = p ∧ Run (step5 χ) col sixGoalEndsThreeSched c ∧ (∀ r, r < 2 * K → ¬ Departure (c r) (c (r + 1))) ∧ SixGoalEndsExitNoExit c 0 1 0 (2 * K) ∧ K ≤ (sevenEndsRuleBusy c 0 (2 * K)).card) ∧
    ∀ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6) (T : ℕ), c 0 = p → SevenEndsRuleFollows χ col σ c 0 T → (∀ r, r < T → ¬ Departure (c r) (c (r + 1))) → SixGoalEndsExitNoExit c 0 1 0 T →
      (sevenEndsRuleBusy c 0 T).card ≤ 1 := by
  obtain ⟨χ, hχ, h⟩ := sixGoalEndsThree_choice
  refine ⟨χ, hχ, fun K => ?_⟩
  obtain ⟨M, Y, W, X, I, R⟩ := h K
  refine ⟨sixGoalEndsThreeA M Y W X, sixGoalEndsThree_pair I.numA, fun m col tw => ⟨?_, fun σ c T c0 F D L => ?_⟩⟩
  swap
  · have := sevenEndsRule_starts hχ tw I c0 F D
    rwa [sevenEndsRule_noLand L] at this
  have hr := fiveNextPair_isRun (col := col) hχ tw sixGoalEndsThree_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) (sixGoalEndsThree_inj I.numA)
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ col sixGoalEndsThreeSched (fun _ _ => 1) (sixGoalEndsThreeA M Y W X) := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsThreeA M Y W X := by rw [hc]; rfl
  have cs : ∀ t, c (t + 1) = step5 χ 6 m col (sixGoalEndsThreeSched t) (fun _ => 1) (c t) := fun t => by rw [hc]; rfl
  have Sh := R m col c c0 fun i _ => ⟨by rw [cs, sixGoalEndsThree_even], by rw [cs (2 * i + 1), sixGoalEndsThree_odd]⟩
  have round : ∀ r, r < 2 * K → ¬ Departure (c r) (c (r + 1)) ∧ ∀ z ∈ fiveQuietInner (0 : Fin 6) 1, c (r + 1) z ≠ c r z → InDisc (c (r + 1) 0) (c (r + 1) 1) (c (r + 1) z) := fun r hK => by
    rcases Nat.even_or_odd' r with ⟨i, rfl | rfl⟩
    · obtain ⟨j, W, X, X', J, -, e, e', -⟩ := Sh i (by omega)
      rw [e, e']
      exact sixGoalEndsThree_round J.numA J.numG (by linarith [J.next, J.big])
    · obtain ⟨j, W, X, X', J, J', -, e, e'⟩ := Sh i (by omega)
      rw [e, e']
      exact sixGoalEndsThree_round J.numG J'.numA le_rfl
  refine ⟨c, c0, by rw [hc]; exact hr, fun r h => (round r h).1, fun r _ h => (round r h).2, ?_⟩
  have sub : (Finset.range K).image (fun i => 2 * i) ⊆ sevenEndsRuleBusy c 0 (2 * K) := fun r h => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    have hi := Finset.mem_range.1 hi
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩, ?_⟩
    obtain ⟨j, W, X, X', J, -, e, e', -⟩ := Sh i hi
    have q := (sixGoalEndsThree_cfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))).2.1.1
    have q' := (sixGoalEndsThree_cfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))).2.1.1
    have lt : c (2 * i) 1 0 < c (2 * i + 1) 1 0 := by
      rw [e, e']; exact (q.trans_lt (by linarith [J.next, J.big])).trans_eq q'.symm
    refine (sixGoalEndsMove_who (by rw [e]; exact sixGoalEndsThree_pair J.numA)).2 (Or.inr fun h => ?_)
    rw [h] at lt; exact lt_irrefl _ lt
  have := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ (fun i j h => by simpa using h), Finset.card_range] at this

end Starts

end

end MobilityMatters.Survey.Separation.Opaque.SevenEndsRule
