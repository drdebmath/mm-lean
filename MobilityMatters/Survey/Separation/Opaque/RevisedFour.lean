module

public import MobilityMatters.Survey.Separation.Opaque.ThreeGrid
public import MobilityMatters.Survey.Separation.Opaque.ThreeInside
public import MobilityMatters.Survey.Separation.Opaque.ThreeLevel
public import MobilityMatters.Survey.Separation.Opaque.ThreeSectors

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the revised program, fourth revision (R21)

Hub task #7012, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434; the journal version was not read).
The third revision, `Opaque/RevisedThree.lean`, fails: `Lemma5R` is false for it (`ThreeSectors.not_lemma5R`, #7000), and
its program does not solve the model (`program3_fails`, here).  This file defines `rule4`, which is `rule3` with one more
wait, proves what carries over, and proves that four remaining statements give Theorem 1 and the survey's row.  It is
**our** revised program, never the algorithm as printed.  **Not proved here: Lemmas 1 to 5 for this program (Lemma 4 and
the return G9 only from hypotheses), Theorem 1, the survey's row.  No survey row is booked.**

| source | Lean name | status |
|---|---|---|
| the marked robot leaves first (R21) | `Hold4`, `Holds`, `rule4` | DEFINED |
| the program and its step | `revisedFour`, `program4`, `revStep4` | DEFINED |
| p. 3, no common unit or origin | `rule4_tr`, `revisedFour_equivariant` | PROVED, hypothesis: the unit is positive |
| the look at the model: a run of the engine is a run of `revStep4` | `run_eq_revStep4` | PROVED, hypothesis: the run is admitted |
| a step of `rule4` is a step of `rule3` with fewer active robots | `step4_eq` | PROVED, hypothesis: signs `1` or `-1` |
| a robot that holds has no legal view, and sees a robot off the semicircle | `Hold4.not_legit`, `Holds.inside` | PROVED, hypothesis: it holds |
| "without collision", p. 23, at the ends of the moves | `keepsDistinct_revStep4` | PROVED for the revised program, no hypothesis besides those inside `KeepsDistinct`; crossings during a move are not treated |
| repair G6, one colour stops on the semicircle | `oneColour_revStep4` | PROVED for the revised program |
| Lemma 6, p. 22, `n` epochs | `lemma6R_revStep4` | PROVED for the revised program: `Lemma6R revStep4 1` |
| in the end phase nobody holds | `phase_not_held`, `phase_step4` | PROVED, hypotheses: `Fix`, `Phase`, signs `1` or `-1` |
| all robots on the semicircle: the two steps are one | `step4_circle` | PROVED, hypotheses: distinct robots, `Circle`, signs `1` or `-1` |
| one colour: the two steps are one | `step4_oneColour` | PROVED, hypotheses: one colour, signs `1` or `-1` |
| what the argument for level ends needs (#6997) | `riseRule_revisedFour` | PROVED |
| the run of #7000 is no run of `revStep4`: the wait occurs in its second round | `stale_dive`, `stale_holds`, `stale_run` | PROVED, for the signs `1` |
| an abstract run with the signs `1` is an admitted run of the engine, for any rule | `compass_round`, `engine_of_run` | PROVED, hypothesis: a fair SSYNC schedule |
| the third revision does not solve the model, in no number of epochs | `program3_fails`, `program3_no_bound` | PROVED, no hypothesis |
| the assembly | `stageProps_of_remaining`, `theorem1_of_remaining`, `row_of_remaining` | PROVED (the implications only), hypothesis: `Remaining4 c` |
| Lemma 1, p. 16 | `Lemma1R revStep4 c` | STATED ONLY |
| Lemmas 2 and 3, pp. 18-19 | `Lemma3R revStep4 c` | STATED ONLY |
| the first semicircle or end phase after an end left is a clean semicircle | `Fresh4` | STATED ONLY, a safety statement |
| stage 3 and the signalling with ends of two colours, for any rule that is `rule3` on full semicircles | `OnCircle3`, `to_grid_run_of`, `leave_run_of`, `grid_run_of` | PROVED, hypothesis: `OnCircle3 St` |
| the hypothesis holds here | `onCircle_revStep4` | PROVED |
| Lemma 4, p. 20, `Lemma4R revStep4 (2 * c + 3)` | `lemma4R_revStep4` | PROVED (CONDITIONAL: `Lemma1R revStep4 c`, `Lemma3R revStep4 c`, `Fresh4`) |
| repair G9, `ReturnG9R revStep4 (2 * c + 10)` | `returnG9R_revStep4` | PROVED (CONDITIONAL: the same three) |
| Lemma 5, p. 21 | `Lemma5R revStep4 c` | STATED ONLY |
| no deadlock in any state | `Waiting revStep4` | STATED ONLY |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The change

**The fault.**  A robot `r` is the only unsorted one, and a marked slot is left over from before.  `r` does not see its own
colour, so its view is that of a true end phase in which `r` is the highest robot that has to go inside.  There it has to
dive.  So with these signals a wrong dive cannot be excluded in every state.  What has to be excluded is that the same mark
is there again afterwards.  In #7000 an unmarked robot leaves its slot after the wrong dive, `r` returns, and the marked
robot is active only when it has to stay.

**R21** (`Hold4`).  A robot of the semicircle on a plain slot stays if the only fault in its view is one robot at a wrong
place off the semicircle and somebody else is marked.  Nothing changes for a marked robot: its view is not legal, so it
leaves its slot (`RevisedThree.slide`).  Then `r` sees a robot off the grid and goes up.
**BY HAND, NOT PROVED:** a wrong dive with everybody in sight ends by the move of a marked robot, and that mark is gone.  New
marks are made only for a quiet leader, in a view in
which all others are sorted.  A robot that blocks another one (`Blocks`) does not wait.

No place is new and no move is added.  The stages before the end phase, the signals, the marks and the dives are those of
`rule3`, word by word.

## The run of the engine

`ThreeSectors.not_lemma5R` is about the abstract runs `Stages.Run`.  By `engine_of_run` its run is also a run of the engine:
the same schedule, the global frame for every robot, admitted.  So `program3` does not solve the instance `staleWorld`.
This says nothing about the printed algorithm.

## What carries over from the accepted files

* **ThreeDistinct** (#6995): `keepsDistinct_revStep3` gives `keepsDistinct_revStep4`.  Its lemmas on the kinds of moves are
  about `rule3`; for `rule4` add the case that the robot stays.
* **ThreeInside** (#7001): all of it, by `phase_step4`; `lemma6R_revStep4` repeats the last argument.
* **ThreeLevel** (#6997): the lemmas for any `RiseRule` hold, by `riseRule_revisedFour`; `hider_was_hidden` names no rule.
* **ThreeWaiting** (#6996): the reading lemmas name no rule.  **`waiting_revStep3` does not carry over word by word**: the
  robot it finds may hold.  By hand: then this robot sees a marked one `x`.  If the view of `x` is not legal, `x` leaves its
  slot.  Otherwise the robot at the wrong place is hidden from `x`, and the robot that hides it is off the semicircle with
  three robots on one line in its view, so it goes up.  NOT PROVED.
* **ThreeSectors** (#7000): the facts on its states are used here; `not_lemma5R` itself is about `rule3` only.
* **RevisedThree** (#6990), by reading: `rule3_circle`, `rule3_left`, `rule3_right`, `loose_moves`, `dead_no_fixed` hold, since a
  robot that holds is on the semicircle, no end, and sees somebody off it.  The chart, the dive and the shift name no rule.
* **ThreeGrid** (#6999): the facts on one round hold, by `step4_circle`.  Its arguments on runs name `revStep3`; they are
  repeated here for every rule with `OnCircle3`, with the same text.
* `RevisedTwo`, `TwoGrid`, `StageGrid`, `Codes`, `Counting`: as listed in `RevisedThree`.

## Tests (scratch programs; no proof, and not exact arithmetic)

The rules of #6990 in Python with 1500 bits; two places count as one if they agree to 250 digits.  The coincidences of the
run of #7000 are exact in Lean (`stale_run`).
* **Fair adversary**: all sets of active robots, both signs, three draws for each free choice in `aim`.  States are merged by
  a combinatorial key, which is not proved to lose nothing.  A livelock is a strongly connected set of states that serves
  every robot.  All 26208 grid starts without a leader for five robots, two colours, ends of one colour (about 53000
  states): none for `rule4`, five for `rule3`.  So the fault occurs with five robots already.  With one draw per
  choice the search finds one livelock of `rule3`, for one naming of the colours, and none for the other naming; this is
  why there are three.
* **Sampled starts** with marks, one or two wrong robots, and up to two leaders with quiet, outdated and wrong codes: six
  robots, 3500 starts, about 112000 states; seven and eight robots, 901 starts, about 66000 states: none for `rule4`.  The same
  search on `rule3` finds 4 in 480 starts and 9 in 141.  In each sampled series the last graph was cut by the time limit.
* **Replays**: the run of #7000 (60 variants) is left in round 2.  The earlier bad starts, 123 runs, all end separated,
  worst 4.8 epochs per robot.
* **One round, directed**: 14597 states with coincidences and hidden robots, no collision and no state in which nobody moves.
  Aimed at the new wait: 28020 states, 2380 with a robot that holds, 316 of these with a hidden robot, none stuck.  Without
  the condition that somebody is marked the same search finds 30 stuck states in 5617.
* **Stage statements** on 5209 runs with at most seven robots: no failure.
* **`Fresh4`, with hidden true ends.**  The adversary chooses the free place of every short move: heir and code places over
  every level pair of places (hidden robots, places of the same round, places to which the ends drop next), lines that hide a
  robot from an end, levels of robots out of sight.  Every choice is checked against `Good`.  From semicircles with a robot
  on a heir place: 55993 runs, 4 to 8 robots, 2445 of them with a short move while a true end was hidden from the mover.
  14345 times a heir or code place was in reach; `Good` excluded it every time; no violation.  States made for this case (a
  true end at rest behind a robot, a heir place in reach; any start, not after a semicircle): 13804 runs, no violation.
  **Controls**: without `Free` 1105 violations in 4626 runs from semicircles; with a `Free` that forgets the ends behind a
  robot 2966 in 9488 runs from the made states, but none in 3137 runs from semicircles.
* **`Fresh4` is not a property of one round.**  In made states with eight robots a true end hidden from `x` drops, in the same
  round in which `x` rises, to a level above `x`, and `x` comes to a heir place: 420 violations in 2195 runs of `rule4`.  These
  states do not refute `Fresh4`: none was reached from a semicircle.  A proof has to exclude them by an invariant.
* **Epochs from `Grid3` and `SameExt3` to the goal of `Lemma5R`.**  Largest numbers found, over the complete merged graph of
  each start (a) and over directed runs that are cut and continued (b); a wrong dive is a dive before the goal:

  | robots | epochs (a) | wrong dives (a) | starts (a) | epochs (b) |
  |---|---|---|---|---|
  | 5 | 13 | 2 | 2138 | 11 |
  | 6 | 17 | 3 | 1207 | 14 |
  | 7 | 17 | 4 | 171 | 15 |
  | 8 | 14 | 5 | 60 | 17 |

  The largest number of wrong dives is `n - 3`, the number of the other robots between the ends, so no growth above linear
  shows.  For seven and eight robots few starts were done: seven were cut at the limit of states, for ten more the epochs
  were not computed, and some of the graphs have one draw per choice.  The epochs there are lower bounds only.  Control: the same graphs for `rule3`, six robots, are unbounded for
  19 of 565 starts; the directed runs (b) miss this fault, so (b) alone is weak evidence.
* **Not done**: exact arithmetic; a proof that the merging key loses nothing; `Fresh4` for more than eight robots.

## What remains to be proved

A flat list; the assembly uses 1 to 4.  `Lemma4R` and `ReturnG9R` are no tasks any more: they rest on 1, 2 and 3.
1. `Lemma1R revStep4 c`.  With `level_or_disturbed` for `riseRule_revisedFour`; open as for #6997.
2. `Lemma3R revStep4 c`.  New: a wait ends within one epoch.
3. `Fresh4`.  Without it 1 and 2 do not give `Lemma4R` and `ReturnG9R`: their goals for the flag `false` allow a robot on a heir
   place, a wrong code or `Last3` again after an end left (#6999).  By hand: a robot that is hidden from the mover is behind a
   robot in sight, so `Free` covers all ends at rest.  What is left is an end that moves in the same round or later.  Needed is
   an invariant of the runs that start on a semicircle: no robot moves to a place lower than the level to which an end that
   does not see it drops.
4. `Lemma5R revStep4 c`.  By hand: a wrong dive destroys a mark; a leader that is not quiet sends marked robots to plain slots
   before it becomes quiet (R7), so only a leader that is quiet at the start can read an outdated mark.  To be settled first:
   a linear bound for all wrong dives together; the tests suggest `n - 3`.
5. `Waiting revStep4`.  Not used by the assembly.
-/

namespace MobilityMatters.Survey.Separation.Opaque.RevisedFour

open MobilityMatters.Common (Execution)
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl flip_fst flip_snd Diam unitOf mem_pos)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (pl pl_world frame apart_iff bend_onC waiting_revStep3)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside
open MobilityMatters.Survey.Separation.Opaque.ThreeLevel (RiseRule riseRule_revisedThree ruleStep)
open MobilityMatters.Survey.Separation.Opaque.TwoLevel (mem_view end_of_view)
open MobilityMatters.Survey.Separation.Opaque.ThreeSectors (lcol lcol_twice base base_inj acts sched sched_ssync trace cycle)

noncomputable section

/-! ## The rule: one more wait (R21) -/

section Rule

open Classical

variable {m : ℕ}

/-- **The marked robot leaves first** (R21).  `E` is the view in the chart and `g` general position.  The only fault in
sight is one robot at a wrong place that is not on the semicircle; there is no leader, the ends have one colour, all
others on the semicircle are sorted, one of them is marked, and the observer is on a plain slot, so not marked. -/
def Hold4 (E : View m) (g : Prop) : Prop :=
  1 < E.k ∧ g ∧ E.GridOK ∧ E.SameEnds ∧ E.MeW ∧ E.Plain (E.idx E.me) ∧ E.arcs = ∅ ∧ (∀ o ∈ E.onW, E.Sorted o) ∧
    (∃ o ∈ E.onW, 0 < E.mark (E.idx o.1)) ∧ ∃ o, E.inner = {o} ∧ ¬ E.Settled o

/-- **The robot at `z` holds**: it is on the semicircle over the level ends in sight, blocks nobody, and its view is one
of `Hold4`. -/
def Holds (z : P) (V : Finset (P × Fin m)) : Prop :=
  ¬ (LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)) ∧
    (leftEnd (V.image Prod.fst) 1 = rightEnd (V.image Prod.fst) 1 ∧
      leftEnd (V.image Prod.fst) 0 < rightEnd (V.image Prod.fst) 0) ∧
    z 1 < leftEnd (V.image Prod.fst) 1 ∧ OnCirc (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z ∧
    ¬ Blocks (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z (V.image Prod.fst) ∧
    Hold4 (chart (viewAt (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z V))
      (Apart3 (viewAt (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z V))

/-- **The rule of the fourth revision**: the rule of the third one, and a robot that holds stays. -/
def rule4 (z : P) (V : Finset (P × Fin m)) : P := if Holds z V then z else rule3 z V

/-- A robot that holds has no legal view.  So no move of a legal view is taken away: no dive, no signal, no mark. -/
theorem Hold4.not_legit {E : View m} {g : Prop} (h : Hold4 E g) : ¬ Legit3 E g := fun hL => by
  obtain ⟨-, -, -, -, -, -, -, -, -, o, ho, hn⟩ := h
  exact hn (hL.1.2.2.2 o (by rw [ho]; exact Finset.mem_singleton_self o))

/-- A robot that holds sees a robot that is not on the semicircle. -/
theorem Holds.inside {z : P} {V : Finset (P × Fin m)} (h : Holds z V) :
    ∃ q ∈ V.image Prod.fst, ¬ OnCirc (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) q := by
  obtain ⟨-, ⟨-, hlt⟩, -, -, -, -, -, -, -, -, -, -, -, -, o, ho, -⟩ := h
  have h1 : o ∈ (chart (viewAt (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z V)).inner := by
    rw [ho]; exact Finset.mem_singleton_self o
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h1
  have hm : 0 < m := Fin.pos o.2
  have h4 := (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).1
  obtain ⟨o1, h5, rfl⟩ := Finset.mem_image.1 h4
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h5
  refine ⟨x.1, Finset.mem_image_of_mem _ hx, fun hC => h3 ?_⟩
  have h6 := (unit_onC hlt).2 hC
  show OnC (bend _ (Program.unit _ _ x.1))
  by_cases h7 : (Program.unit (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) x.1).2 < 0
  · exact (bend_low hm h6 h7).1
  · unfold bend; rw [ite_eq_right fun h => h7 h.2]; exact h6

variable {l : ℝ} (hl : 0 < l) (t : P)

include hl in
theorem holds_tr (z : P) (V : Finset (P × Fin m)) : Holds (tr l t z) (V.image (trc l t)) ↔ Holds z V := by
  have hS : (V.image (trc l t)).image Prod.fst = (V.image Prod.fst).image (tr l t) := by
    rw [Finset.image_image, Finset.image_image]; rfl
  unfold Holds
  simp only [hS]
  by_cases hV : V = ∅
  · subst hV
    refine iff_of_false (fun h => h.1 (Or.inl fun q hq => ?_)) fun h => h.1 (Or.inl fun q hq => ?_) <;> simp at hq
  have hne : (V.image Prod.fst).Nonempty := (Finset.nonempty_iff_ne_empty.2 hV).image _
  simp only [leftTerm_tr hl, rightTerm_tr hl, leftEnd_tr hl t _ hne, rightEnd_tr hl t _ hne, onCirc_tr hl,
    blocks_tr hl, viewAt_tr hl, tr_zero, tr_one, aff_eq hl, aff_lt hl]

include hl in
/-- **Equivariance of the rule** under a change of the unit of length and of the origin (p. 3). -/
theorem rule4_tr (z : P) (V : Finset (P × Fin m)) : rule4 (tr l t z) (V.image (trc l t)) = tr l t (rule4 z V) := by
  unfold rule4
  rw [rule3_tr hl, if_congr (holds_tr hl t z V) rfl rfl]
  split_ifs <;> rfl

end Rule

/-! ## The program, and its look at the model -/

section Bridge

/-- The rule of the fourth revision, for every palette. -/
def revisedFour : RuleFn := fun _ => rule4

theorem revisedFour_equivariant : Equivariant revisedFour := fun _ t hl _ z V => rule4_tr hl t z V

/-- **The revised program, fourth revision**: one program for every number of robots and of colours. -/
def program4 : ColouredProgram axes_v_opaque.multiplicity.level := programOf revisedFour

/-- **The step of the fourth revision.** -/
def revStep4 : StepRule := fun _ _ => stepOf revisedFour

/-- **The look at the model**: every admitted run of `program4` is a run of `revStep4`. -/
theorem run_eq_revStep4 (w : ColouredWorld) (j0 : Fin w.m) (e : SepRun axes_v_opaque program4 w j0)
    (he : Admitted axes_v_opaque w e) :
    ∃ s : ℕ → Fin w.n → ℝ, (∀ t i, s t i = 1 ∨ s t i = -1) ∧ e.pos 0 = w.start ∧
      ∀ t, e.pos (t + 1) = revStep4 w.n w.m w.col (e.sched t) (s t) (e.pos t) :=
  run_eq_stepOf revisedFour_equivariant w j0 e he

end Bridge

/-! ## A step of the fourth revision is a step of the third one with fewer active robots -/

section Compare

open Classical

variable {n m : ℕ} {col : Fin n → Fin m} {p : Config n} {a b : Fin n}

/-- Robot `i` holds in a frame of sign `s`. -/
def Held (col : Fin n → Fin m) (s : ℝ) (p : Config n) (i : Fin n) : Prop :=
  Holds (Program.flip s (p i)) (seenBy col s p i)

theorem dest4_eq {s : ℝ} (hs : s = 1 ∨ s = -1) (i : Fin n) :
    destOf revisedFour col s p i = if Held col s p i then p i else destOf revisedThree col s p i := by
  show Program.flip s (if Holds (Program.flip s (p i)) (seenBy col s p i) then _ else _) = _
  unfold Held
  split_ifs
  · exact Program.flip_flip hs _
  · rfl

/-- **One step of `rule4` is a step of `rule3`** in which the robots that hold are not active. -/
theorem step4_eq (σ : Set (Fin n)) {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    revStep4 n m col σ s p = revStep3 n m col {i | i ∈ σ ∧ ¬ Held col (s i) p i} s p := by
  funext i
  show stepOf revisedFour col σ s p i = stepOf revisedThree col {i | i ∈ σ ∧ ¬ Held col (s i) p i} s p i
  have hA : i ∈ {i | i ∈ σ ∧ ¬ Held col (s i) p i} ↔ i ∈ σ ∧ ¬ Held col (s i) p i := Iff.rfl
  unfold stepOf
  by_cases h : i ∈ σ
  · by_cases h' : Held col (s i) p i
    · rw [ite_eq_left h, dest4_eq (hs i), ite_eq_left h', ite_eq_right fun h1 => (hA.1 h1).2 h']
    · rw [ite_eq_left h, dest4_eq (hs i), ite_eq_right h', ite_eq_left (hA.2 ⟨h, h'⟩)]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h (hA.1 h1).1]

/-- If nobody holds, the two steps are one. -/
theorem step4_free (h : ∀ i s, (s = 1 ∨ s = -1) → ¬ Held col s p i) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : revStep4 n m col σ s p = revStep3 n m col σ s p := by
  rw [step4_eq σ hs]
  congr 1
  ext i; exact ⟨fun h' => h'.1, fun h' => ⟨h', h i _ (hs i)⟩⟩

/-- **"Without collision"** (p. 23), at the ends of the moves, for the fourth revision: distinct positions stay
distinct, under every set of active robots.  From `keepsDistinct_revStep3` (#6995). -/
theorem keepsDistinct_revStep4 : KeepsDistinct revStep4 := by
  intro n m col htw σ s p hs hp
  rw [step4_eq σ hs]
  exact keepsDistinct_revStep3 n m col htw _ s p hs hp

/-- A configuration at rest under the third revision is at rest under the fourth one. -/
theorem done4 (h : Done revStep3 n m col p) : Done revStep4 n m col p :=
  ⟨h.1, fun σ s hs => by rw [step4_eq σ hs]; exact h.2 _ s hs⟩

/-- **Repair G6 for the fourth revision**: one colour stops on the semicircle. -/
theorem oneColour_revStep4 : OneColour revStep4 := fun n m col p h1 h2 h3 h4 =>
  done4 (oneColour_revStep3 n m col p h1 h2 h3 h4)

/-- **With one colour nobody ever holds**: the two programs have the same runs. -/
theorem step4_oneColour (hc : ∀ i j, col i = col j) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : revStep4 n m col σ s p = revStep3 n m col σ s p := by
  refine step4_free (fun i s _ h => ?_) σ hs
  have hk := h.2.2.2.2.2.1
  rw [chart_k] at hk
  refine absurd hk (not_lt.2 (Finset.card_le_one.2 fun x hx y hy => ?_))
  have key : ∀ x ∈ (viewAt (leftEnd ((seenBy col s p i).image Prod.fst)) (rightEnd ((seenBy col s p i).image Prod.fst))
      (Program.flip s (p i)) (seenBy col s p i)).seen.image Prod.snd, x = col i := fun x hx => by
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨o1, h1, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨o2, h2, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h2
    exact hc j i
  rw [key x hx, key y hy]

/-- What everybody sees who sees all, in a frame of sign `s`. -/
theorem seenBy_all (hsee : ∀ i j, i ≠ j → SeesOpaque p i j) (s : ℝ) (i : Fin n) :
    seenBy col s p i = InnerPoint.allOthers (fun j => Program.flip s (p j)) col i :=
  InnerPoint.globalView_all hsee i s

/-- A diameter robot never holds. -/
theorem end_not_holds {q : Config n} (H : Diam q a b) {i : Fin n} (hi : i = a ∨ i = b) :
    ¬ Holds (q i) (InnerPoint.allOthers q col i) := fun h => by
  refine h.1 ?_
  rcases hi with rfl | rfl
  · refine Or.inl fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
    refine Or.inl ?_
    by_cases e : j = b
    · rw [e]; exact H.left
    · exact (H.between hj e).1
  · refine Or.inr fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
    refine Or.inl ?_
    by_cases e : j = a
    · rw [e]; exact H.left
    · exact (H.between e hj).2

/-- **On a full semicircle the two rules are one**: whatever is proved about one round of `rule3` from a
configuration with all robots on the semicircle holds for `rule4`. -/
theorem step4_circle (hp : Function.Injective p) (hC : Circle p) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : revStep4 n m col σ s p = revStep3 n m col σ s p := by
  refine step4_free (fun i s hs h => ?_) σ hs
  have hsee : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j hij => hC.sees hp hij
  obtain ⟨a, b, H, hC⟩ := hC
  have key : ∀ (q : Config n) (a b : Fin n), Diam q a b → (∀ j, OnC (unitOf q a b j)) →
      ¬ Holds (q i) (InnerPoint.allOthers q col i) := by
    intro q a b H hC h
    by_cases ha : i = a
    · exact end_not_holds H (Or.inl ha) h
    by_cases hb : i = b
    · exact end_not_holds H (Or.inr hb) h
    obtain ⟨x, hx, hn⟩ := h.inside
    obtain ⟨j, -, rfl⟩ := mem_pos.1 hx
    rw [(InnerPoint.ends H ha hb).1, (InnerPoint.ends H ha hb).2] at hn
    exact hn ((unit_onC H.left).1 (hC j))
  unfold Held at h
  rw [seenBy_all hsee] at h
  rcases hs with rfl | rfl
  · refine key (fun j => Program.flip 1 (p j)) a b ?_ (fun j => ?_) h
    · simpa only [Distinct.flip_id] using H
    · simpa only [Distinct.flip_id] using hC j
  · refine key (fun j => Program.flip (-1) (p j)) b a (InnerPoint.diam_mirror H) (fun j => ?_) h
    rw [InnerPoint.unitOf_mirror H j]
    have := hC j
    unfold OnC InnerPoint.refl at *
    simp only; linarith

/-- **The rule keeps the three properties** on which the argument for level ends rests (`ThreeLevel.RiseRule`, #6997),
so `ThreeLevel.level_or_disturbed` and `level_of_calm` hold for `rule4`. -/
theorem riseRule_revisedFour : RiseRule revisedFour where
  ends := by
    intro n m col p e s o hs ho hE
    have hn : ¬ Held col s p e := fun h => h.1 (by
      rcases hs with rfl | rfl <;> rcases ho with rfl | rfl
      · refine Or.inr fun x hx => ?_
        obtain ⟨j, hj, -, rfl⟩ := mem_view.1 hx
        have := hE j hj; left; rw [flip_fst, flip_fst]; linarith
      · refine Or.inl fun x hx => ?_
        obtain ⟨j, hj, -, rfl⟩ := mem_view.1 hx
        have := hE j hj; left; rw [flip_fst, flip_fst]; linarith
      · refine Or.inl fun x hx => ?_
        obtain ⟨j, hj, -, rfl⟩ := mem_view.1 hx
        have := hE j hj; left; rw [flip_fst, flip_fst]; linarith
      · refine Or.inr fun x hx => ?_
        obtain ⟨j, hj, -, rfl⟩ := mem_view.1 hx
        have := hE j hj; left; rw [flip_fst, flip_fst]; linarith)
    rw [dest4_eq hs, ite_eq_right hn]
    exact riseRule_revisedThree.ends col hs ho hE
  onLevel := by
    intro n m col p a b e i s o hp hs H ha hb ho hE hi hv hl
    have hn : ¬ Held col s p i := fun h => by
      obtain ⟨-, ⟨h1, -⟩, h2, -⟩ := h
      obtain ⟨h3, h4⟩ := end_of_view (col := col) hs ho hE hi hv
      rcases (TwoLevel.sign_mul hs ho).1 with h | h
      · rw [h1, h3 h, flip_snd, flip_snd] at h2; linarith
      · rw [h4 h, flip_snd, flip_snd] at h2; linarith
    rw [dest4_eq hs, ite_eq_right hn]
    exact riseRule_revisedThree.onLevel col hp hs H ha hb ho hE hi hv hl
  between := by
    intro n m col p a b i s hp hs H hl ha hb hva hvb
    rw [dest4_eq hs]
    split_ifs with h
    · exact Or.inl rfl
    · exact riseRule_revisedThree.between col hp hs H hl ha hb hva hvb

end Compare

/-! ## Lemma 6 for the fourth revision -/

section Inside

open Classical

variable {n m : ℕ} {R : View m} {col : Fin n → Fin m} {a b : Fin n} {p : Config n}

/-- **In the end phase nobody holds**: every view is legal. -/
theorem phase_not_held (F : Fix R col a b) (I : Phase R col a b p) {s : ℝ} (hs : s = 1 ∨ s = -1) (i : Fin n) :
    ¬ Held col s p i := fun h => by
  obtain ⟨a', b', hf, H', hun, hch⟩ := frame (col := col) F.hm I.diam I.inj hs
  unfold Held at h
  rw [seenBy_all I.sees] at h
  by_cases ha : i = a'
  · exact end_not_holds H' (Or.inl ha) h
  by_cases hb : i = b'
  · exact end_not_holds H' (Or.inr hb) h
  have hi : i ∈ body a b := by
    rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact mem_body.2 ⟨ha, hb⟩
    · exact mem_body.2 ⟨hb, ha⟩
  obtain ⟨-, -, -, -, -, h⟩ := h
  rw [(InnerPoint.ends H' ha hb).1, (InnerPoint.ends H' ha hb).2,
    viewAt_all (fun j => Program.flip s (p j)) a' b' i, hch i, propext (apart_iff hs I.diam I.inj hun i)] at h
  exact h.not_legit (I.legit F hs hi)

/-- In the end phase the two steps are one. -/
theorem phase_step4 (F : Fix R col a b) (I : Phase R col a b p) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : revStep4 n m col σ s p = revStep3 n m col σ s p :=
  step4_free (fun i _ hs => phase_not_held F I hs i) σ hs

/-- **Lemma 6 for the fourth revision** (p. 22), with the constant `1`: the argument of `ThreeInside.lemma6R_one`
(#7001), since in the end phase the two steps are one. -/
theorem lemma6R_revStep4 : Lemma6R revStep4 1 := by
  refine leadsTo_of_potential fun n m col σ p hr t ⟨h2, hL⟩ => ?_
  obtain ⟨a, b, R, F, I0⟩ := last_phase hr.twice h2 (hr.inj t) hL
  have one : ∀ r, Phase R col a b (p r) → ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      p (r + 1) = revStep3 n m col (σ r) s (p r) := fun r I => by
    obtain ⟨s, hs, e⟩ := hr.step r
    exact ⟨s, hs, by rw [e, phase_step4 F I _ hs]⟩
  have I : ∀ r, t ≤ r → Phase R col a b (p r) := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact I0
    | succ r _ ih => obtain ⟨s, hs, e⟩ := one r ih; rw [e]; exact (ih.step F (σ r) hs).1
  have mono : ∀ r u, t ≤ r → r ≤ u → onCount m a b (p u) ≤ onCount m a b (p r) := fun r u h h' => by
    induction u, h' using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih =>
      obtain ⟨s, hs, e⟩ := one u (I u (h.trans hu))
      rw [e]; exact ((I u (h.trans hu)).step F (σ u) hs).2.1.trans ih
  refine ⟨fun r => onCount m a b (p r), by rw [one_mul]; exact onCount_lt a b _, fun s u hts hu hnd => ?_⟩
  obtain ⟨i, hi⟩ := waiting_revStep3 n m col (p s) hr.twice (hr.inj s) fun h => hnd s le_rfl hu.1 (done4 h)
  obtain ⟨r, hsr, hru, hir⟩ := hu.2 i
  show onCount m a b (p u) < onCount m a b (p s)
  by_cases e : p r = p s
  · obtain ⟨f, hf, h⟩ := one r (I r (hts.trans hsr))
    refine (mono (r + 1) u (by omega) hru).trans_lt (lt_of_lt_of_le ?_ (mono s r hts hsr))
    rw [h]
    refine ((I r (hts.trans hsr)).step F (σ r) hf).2.2 fun h' => hi (σ r) f hf hir ?_
    rw [← e]; exact congrFun h' i
  · refine (mono r u (hts.trans hsr) hru.le).trans_lt ?_
    clear hir hru
    induction r, hsr using Nat.le_induction with
    | base => exact absurd rfl e
    | succ r hsr ih =>
      obtain ⟨f, hf, h⟩ := one r (I r (hts.trans hsr))
      have K := (I r (hts.trans hsr)).step F (σ r) hf
      by_cases e' : p r = p s
      · rw [h, ← e']
        exact K.2.2 fun h' => e (by rw [h, h', e'])
      · exact (mono r (r + 1) (hts.trans hsr) (Nat.le_succ r)).trans_lt (ih e')

end Inside

/-! ## The run of #7000 under the fourth revision -/

section Stale

open Classical
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Ap world_k slot_num sect_num w_others number_top)
open MobilityMatters.Survey.Separation.Opaque.ThreeSectors
open MobilityMatters.Survey.Separation.Opaque.TwoLanding (L0 R0 l00 l01 r00 r01 mid_LR rad_LR onCirc_LR)

/-- After the wrong dive the configuration is in general position. -/
theorem stale_dive : ∃ u, In u ∧ Function.Injective (place u (gp (-1) 1)) ∧
    (∀ i j, i ≠ j → SeesOpaque (place u (gp (-1) 1)) i j) ∧ Ap (place u (gp (-1) 1)) 0 1 ∧
    revStep3 6 2 lcol (acts 0) (fun _ => 1) (base 1) = place u (gp (-1) 1) := by
  have hf : (1 : ℕ) = 1 ∨ (1 : ℕ) = 13 := Or.inl rfl
  have ha : L0 ∈ (InnerPoint.allOthers (base 1) lcol 2).image Prod.fst := mem_S (p := base 1) 0 (by decide)
  have hb : R0 ∈ (InnerPoint.allOthers (base 1) lcol 2).image Prod.fst := mem_S (p := base 1) 1 (by decide)
  obtain ⟨c1, c2, -⟩ := gp_spec (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (f := 1) le_rfl (by norm_num)
  obtain ⟨gd, d0, d1, d2, d3⟩ := dive_facts ha hb
  obtain ⟨k1, k2⟩ := dive_column (m := 2) (by norm_num) ends_lt ha hb ((onCirc_LR _).2 c1) (by rw [l01]; exact c2) (1 / 2)
  have hu : In (dive 2 L0 R0 (gp 1 1) ((InnerPoint.allOthers (base 1) lcol 2).image Prod.fst) (1 / 2)) := ⟨d0, d1, d2, d3⟩
  -- the state after round 1 is this one
  obtain ⟨u', -, hsee, e⟩ := round1
  have hd := base_dives
  have e2 : u' = dive 2 L0 R0 (gp 1 1) ((InnerPoint.allOthers (base 1) lcol 2).image Prod.fst) (1 / 2) := by
    have h := congrFun e 2
    have h1 : revStep3 6 2 lcol (acts 0) (fun _ => 1) (base 1) 2 = rule3 (base 1 2) (InnerPoint.allOthers (base 1) lcol 2) := by
      show stepOf revisedThree lcol (acts 0) (fun _ => 1) (base 1) 2 = _
      unfold stepOf
      rw [ite_eq_left (show (2 : Fin 6) ∈ acts 0 from (by decide : (2 : Fin 6) ≠ 5))]
      exact dest_all (p := base 1) (base_arcs hf).sees 2
    rw [h1, hd] at h
    exact h.symm
  rw [e2] at hsee e
  have hp : Function.Injective (place (dive 2 L0 R0 (gp 1 1) ((InnerPoint.allOthers (base 1) lcol 2).image Prod.fst) (1 / 2))
      (gp (-1) 1)) := by rw [← e]; exact step_inj (base_inj hf) _
  generalize dive 2 L0 R0 (gp 1 1) ((InnerPoint.allOthers (base 1) lcol 2).image Prod.fst) (1 / 2) = u at *
  refine ⟨u, hu, hp, hsee, (ap_iff (in_diam hu gp_lf)).2 fun x y hx hyx => ?_, e⟩
  have hx2 : x = 2 := by
    by_contra h
    refine hx ?_
    show OnCirc L0 R0 _
    rw [onCirc_LR]
    have h5 : place u (gp (-1) 1) x = place (gp 1 1) (gp (-1) 1) x := place_two (gp 1 1) u (gp (-1) 1) h
    rw [h5]; exact (base_arcs hf).on x
  subst hx2
  have mem : ∀ j : Fin 6, j ≠ 2 → place u (gp (-1) 1) j ∈ (InnerPoint.allOthers (base 1) lcol 2).image Prod.fst :=
    fun j hj => mem_pos.2 ⟨j, hj, (place_two (gp 1 1) u (gp (-1) 1) hj).symm⟩
  constructor
  · show place u (gp (-1) 1) y 0 ≠ u 0
    have hm := mem y hyx
    generalize place u (gp (-1) 1) y = q at hm
    intro h
    by_cases h0 : q 0 = gp 1 1 0
    · exact k1 (by rw [← h, h0])
    · have h1 := horiz_le (z := gp 1 1) (Finset.mem_insert_of_mem (b := gp 1 1) hm) h0
      have h2 : 0 < |q 0 - gp 1 1 0| := abs_pos.2 (sub_ne_zero.2 h0)
      rw [← h] at k2; linarith
  · intro y' h1 h2 h
    refine gd.2.2 _ (mem y hyx) _ (mem y' h1) (fun h' => h2 (hp h')) ?_
    change turn u _ _ = 0 at h
    unfold turn at h ⊢; linarith

/-- **After the wrong dive robot `3` holds**, and so do the conditions of `Hold4`. -/
theorem stale_holds {u : P} (hu : In u) (hp : Function.Injective (place u (gp (-1) 1)))
    (hA : Ap (place u (gp (-1) 1)) 0 1) :
    Holds (place u (gp (-1) 1) 3) (InnerPoint.allOthers (place u (gp (-1) 1)) lcol 3) := by
  have hf : (1 : ℕ) = 1 ∨ (1 : ℕ) = 13 := Or.inl rfl
  have hs : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have H := in_diam hu gp_lf
  have U := pl_world (m := 2) (col := lcol) (by norm_num) H hp lcol_twice
  have h3 : (3 : Fin 6) ∈ body (0 : Fin 6) 1 := mem_b.2 (by decide)
  have hw : ∀ j : Fin 6, j ≠ 2 → pl 2 (place u (gp (-1) 1)) 0 1 j = wp (gp 1 1) (gp (-1) 1) j := fun j hj =>
    congrArg (cp R62 L0 R0) (place_two (gp 1 1) u (gp (-1) 1) hj)
  have h2 : ¬ OnC (pl 2 (place u (gp (-1) 1)) 0 1 2) := fun h => hu.off (gp (-1) 1) ((bend_onC (by norm_num)
    ((unit_neg H.left).2 (H.below 2 (by decide) (by decide)).1)).1 h)
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · rcases h _ (mem_S 0 (by decide)) with h | h <;> linarith [(H.between (i := 3) (by decide) (by decide)).1, h, (h : _)]
    · rcases h _ (mem_S 1 (by decide)) with h | h <;> linarith [(H.between (i := 3) (by decide) (by decide)).2, h, (h : _)]
  rw [(InnerPoint.ends H (by decide) (by decide)).1, (InnerPoint.ends H (by decide) (by decide)).2]
  refine ⟨⟨H.level, H.left⟩, (H.below 3 (by decide) (by decide)).1, (onCirc_LR _).2 gp_lf.n, ?_, ?_⟩
  · rintro ⟨x, hx, hd, -⟩
    obtain ⟨j, -, rfl⟩ := mem_pos.1 hx.1
    exact hd (disc_all H j)
  have hAp : Apart3 (Revised.viewIn (place u (gp (-1) 1)) 0 1 lcol 3) = Ap (place u (gp (-1) 1)) 0 1 := by
    have := apart_iff (col := lcol) (a' := 0) (b' := 1) hs H hp (fun j => by
      simp only [Distinct.flip_id]; exact (refl_one _).symm) 3
    simp only [Distinct.flip_id] at this
    exact propext this
  rw [viewAt_all, chart_rv (by norm_num) H hp, hAp]
  have en : (rv (pl 2 (place u (gp (-1) 1)) 0 1) lcol 1 3).n = 6 := InnerPoint.viewIn_n U hs 3
  have ek : (rv (pl 2 (place u (gp (-1) 1)) 0 1) lcol 1 3).k = 2 := (world_k U 1 3).trans lcol_card
  have hn : (rv (pl 2 (place u (gp (-1) 1)) 0 1) lcol 1 3).n = (Rb 1).n := en.trans (rv6_n (base_arcs hf) 2).symm
  have hk : (rv (pl 2 (place u (gp (-1) 1)) 0 1) lcol 1 3).k = (Rb 1).k := ek.trans (rv6_k (base_arcs hf) 2).symm
  have hrk : ∀ c, (rv (pl 2 (place u (gp (-1) 1)) 0 1) lcol 1 3).rank c = (Rb 1).rank c := fun c =>
    (Codes.rank_eq U rfl hs (by decide) (by decide) c).trans (rb_rank hf c).symm
  have hse : (rv (pl 2 (place u (gp (-1) 1)) 0 1) lcol 1 3).SameEnds :=
    (Codes.sameEnds_iff U hs (by decide) (by decide)).2 rfl
  have hot : ∀ o, o ∈ (rv (pl 2 (place u (gp (-1) 1)) 0 1) lcol 1 3).others ↔
      ∃ j ∈ body (0 : Fin 6) 1, j ≠ 3 ∧ o = (pl 2 (place u (gp (-1) 1)) 0 1 j, lcol j) := fun o => by
    refine (w_others U hs).trans ?_
    simp only [refl_one]
  have hme : (rv (pl 2 (place u (gp (-1) 1)) 0 1) lcol 1 3).me = wp (gp 1 1) (gp (-1) 1) 3 :=
    (refl_one _).trans (hw 3 (by decide))
  generalize rv (pl 2 (place u (gp (-1) 1)) 0 1) lcol 1 3 = E at *
  have arc : ∀ j ∈ body (0 : Fin 6) 1, ¬ E.Arc (pl 2 (place u (gp (-1) 1)) 0 1 j) := fun j hj h => by
    by_cases e : j = 2
    · rw [e] at h; exact h2 h.1
    · rw [hw j e, arc_num hn] at h; exact rb_arc hf hj h
  have hon : ∀ o ∈ E.onW, ∃ j ∈ body (0 : Fin 6) 1, j ≠ 3 ∧ j ≠ 2 ∧ o = (wp (gp 1 1) (gp (-1) 1) j, lcol j) := fun o ho => by
    obtain ⟨ho, hC⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, j3, rfl⟩ := (hot o).1 (Finset.mem_filter.1 ho).1
    have e : j ≠ 2 := fun e => h2 (by rw [e] at hC; exact hC)
    exact ⟨j, hj, j3, e, by rw [hw j e]⟩
  have hidx : ∀ j ∈ body (0 : Fin 6) 1, E.idx (wp (gp 1 1) (gp (-1) 1) j) = ix 1 j := fun j hj => by
    rw [idx_num hn]; exact rb_idx hf hj
  have harcs : E.arcs = ∅ := Finset.eq_empty_of_forall_notMem fun o ho => by
    obtain ⟨ho, h⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, -, rfl⟩ := (hot o).1 ho
    exact arc j hj h
  have hmeA : ¬ E.Arc E.me := by rw [hme, arc_num hn]; exact rb_arc hf h3
  have hmeI : E.idx E.me = 1 := by rw [hme]; exact hidx 3 h3
  refine ⟨by rw [ek]; norm_num, hA, ⟨Or.inr ⟨hmeA, Or.inl (by rw [harcs]; simp)⟩, fun o ho => ?_, fun _ _ => by rw [hmeI]; norm_num⟩,
    hse, ⟨?_, hmeA⟩, ?_, harcs, fun o ho => ?_, ?_, ?_⟩
  · obtain ⟨j, hj, -, -, rfl⟩ := hon o ho
    show 0 < E.idx _
    rw [hidx j hj]; exact (ix_range hf hj).2.1
  · rw [hme]; exact (base_arcs hf).semi.onC 3
  · rw [hmeI]; unfold View.Plain View.off; rw [numI en, en]; norm_num
  · obtain ⟨j, hj, j3, j2, rfl⟩ := hon o ho
    have := rb_sorted hf (i := j) ((mem_b.1 hj).resolve_left j2)
    unfold View.Sorted at this ⊢
    simp only at this ⊢
    rwa [idx_num hn, slot_num hn hk, sect_num hn, hrk]
  · refine ⟨(pl 2 (place u (gp (-1) 1)) 0 1 5, lcol 5), Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨(hot _).2 ⟨5, mem_b.2 (by decide), by decide, rfl⟩, arc 5 (mem_b.2 (by decide))⟩, ?_⟩, ?_⟩
    · show OnC (pl 2 _ 0 1 5)
      rw [hw 5 (by decide)]; exact (base_arcs hf).semi.onC 5
    · show 0 < E.mark (E.idx (pl 2 _ 0 1 5))
      rw [hw 5 (by decide), hidx 5 (mem_b.2 (by decide))]
      show 0 < E.mark 8
      unfold View.mark View.off; rw [numI en, en, ek]; norm_num
  · refine ⟨(pl 2 (place u (gp (-1) 1)) 0 1 2, lcol 2), ?_, fun h => ?_⟩
    · ext o
      rw [Finset.mem_singleton]
      constructor
      · intro ho
        obtain ⟨ho, hC⟩ := Finset.mem_filter.1 ho
        obtain ⟨j, hj, -, rfl⟩ := (hot o).1 (Finset.mem_filter.1 ho).1
        by_cases e : j = 2
        · rw [e]
        · refine absurd ?_ hC
          show OnC (pl 2 _ 0 1 j)
          rw [hw j e]; exact (base_arcs hf).semi.onC j
      · rintro rfl
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(hot _).2 ⟨2, mem_b.2 (by decide), by decide, rfl⟩,
          arc 2 (mem_b.2 (by decide))⟩, h2⟩
    · have h1 := h.1
      simp only at h1
      rw [hrk, rb_rank hf, ek] at h1
      have h5 : Codes.number lcol (lcol 0) (lcol 2) = 2 := (number_top (col := lcol) 0).trans lcol_card
      omega

/-- **The run of #7000 is no run of the fourth revision.**  Its first round is the same: robot `2` dives to the wrong
semicircle.  In the second round robot `3` was active alone and left its slot; now it stays. -/
theorem stale_run : ∃ q : Config 6, q ≠ base 1 ∧ revStep3 6 2 lcol (acts 0) (fun _ => 1) (base 1) = q ∧
    revStep4 6 2 lcol (acts 0) (fun _ => 1) (base 1) = q ∧ revStep3 6 2 lcol (acts 1) (fun _ => 1) q ≠ q ∧
    revStep4 6 2 lcol (acts 1) (fun _ => 1) q = q := by
  obtain ⟨u, hu, hp, hsee, hA, e⟩ := stale_dive
  have hf : (1 : ℕ) = 1 ∨ (1 : ℕ) = 13 := Or.inl rfl
  have h1 : ∀ i : Fin 6, (fun _ : Fin 6 => (1 : ℝ)) i = 1 ∨ (fun _ : Fin 6 => (1 : ℝ)) i = -1 := fun _ => Or.inl rfl
  refine ⟨_, fun h => ?_, e, ?_, ?_, ?_⟩
  · have h2 := congrFun h 2
    have h3 : u = gp 1 1 := h2
    have h4 := (gp_spec (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (f := 1) le_rfl (by norm_num)).1
    rw [← h3, hu.n] at h4; norm_num at h4
  · rw [step4_circle (base_inj hf) ⟨0, 1, (base_arcs hf).diam, (base_arcs hf).onC⟩ _ h1]; exact e
  · obtain ⟨v, -, hv, -, -, h2⟩ := round2 hu hp hsee
    rw [h2]
    intro h
    have h3 : v = gp (-1) 1 := congrFun h 3
    rw [h3] at hv; exact lt_irrefl _ hv
  · funext i
    show stepOf revisedFour lcol (acts 1) (fun _ => 1) _ i = _
    unfold stepOf
    by_cases h : i ∈ acts 1
    · have h3 : i = 3 := h
      subst h3
      rw [ite_eq_left h, dest4_eq (Or.inl rfl), ite_eq_left]
      unfold Held
      rw [seenBy_all hsee]
      simp only [Distinct.flip_id]
      exact stale_holds hu hp hA
    · rw [ite_eq_right h]

end Stale

/-! ## Stage 3 and the return, for every rule that is `rule3` on full semicircles

`ThreeGrid` (#6999) proves these statements for `revStep3`.  Its lemmas on one round are used as they are; the arguments on
runs are repeated here for any such rule, so that a later revision need not repeat them. -/

section Stage3

open Classical
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (side_pm)
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (NoH PTwo0 One PHeir two_round one_round val_round2 none_round
  below_heir heirPt_num stale Opened Sil)
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid

/-- **On a full semicircle a step of the rule is a step of the third revision.** -/
def OnCircle3 (St : StepRule) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n), Function.Injective p → Circle p →
    (∀ i, s i = 1 ∨ s i = -1) → St n m col σ s p = revStep3 n m col σ s p

theorem onCircle_revStep4 : OnCircle3 revStep4 := fun _ _ _ σ _ _ hp hC hs => step4_circle hp hC σ hs

variable {St : StepRule} {n m : ℕ} {col : Fin n → Fin m} {a b j : Fin n} {e : ℝ} {τ : RoundSchedule (Fin n)}
  {c : ℕ → Config n} {t T u : ℕ}

theorem OnCircle3.step (hS : OnCircle3 St) (hr : Run St col τ c) {r : ℕ} (h : Ring (c r) a b) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ c (r + 1) = revStep3 n m col (τ r) s (c r) := by
  obtain ⟨s, hs, e⟩ := hr.step r
  exact ⟨s, hs, by rw [e, hS n m col (τ r) s (c r) (hr.inj r) h.circle hs]⟩

/-- **From the semicircle to the grid points, nobody on a heir place** (`ThreeGrid.to_grid_run3`). -/
theorem to_grid_run_of (hS : OnCircle3 St) (hr : Run St col τ c) (h2 : TwoColours col) (h : Ring (c t) a b)
    (hN : NoH (numV n m) (unitOf (hat m (c t) a b) a b) a b) (hT : EpochsBetween τ (2 * n) t T) :
    ∃ u, t ≤ u ∧ u ≤ T ∧ Ring (c u) a b ∧ NoH (numV n m) (unitOf (hat m (c u) a b) a b) a b ∧
      (Sil (numV n m) (unitOf (hat m (c t) a b) a b) a b → Sil (numV n m) (unitOf (hat m (c u) a b) a b) a b) ∧
      Grid3 col (c u) := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hI := I_gt hn hm
  let I : ℕ → Prop := fun r => Ring (c r) a b ∧ NoH (numV n m) (unitOf (hat m (c r) a b) a b) a b ∧
    (Sil (numV n m) (unitOf (hat m (c t) a b) a b) a b → Sil (numV n m) (unitOf (hat m (c r) a b) a b) a b)
  let L : ℕ → ℕ := fun r => late (body a b) (gh n m) (halfOf (hat m (c r) a b) a b) (heightOf (hat m (c r) a b) a b)
  let Z : ℕ → ℕ := fun r => stale (numV n m) (unitOf (hat m (c r) a b) a b) a b
  have hstep : ∀ r, I r → ¬ Grid3 col (c r) → I (r + 1) ∧ L (r + 1) ≤ L r ∧ Z (r + 1) ≤ Z r ∧
      (PStep (body a b) (gh n m) (τ r) (halfOf (hat m (c r) a b) a b) (heightOf (hat m (c r) a b) a b)
        (halfOf (hat m (c (r + 1)) a b) a b) (heightOf (hat m (c (r + 1)) a b) a b) ∨ Z (r + 1) < Z r) := by
    rintro r ⟨h3, h4, h5⟩ hG
    obtain ⟨s, hs, e⟩ := hS.step hr h3
    obtain ⟨h6, h7, h8, h9, h10, h11⟩ := pack_next3 hr.twice h2 hs (hr.inj r) h3 h4 hG e
    exact ⟨⟨h6, h7, fun h => h8 (h5 h)⟩, h9, h10, h11⟩
  have hmain := reach (I := I) (B := fun r => Grid3 col (c r)) (Φ := fun r => L r + Z r) (σ := τ)
    (fun r h3 h4 => (hstep r h3 h4).1) (fun s u hu hall => ?_) (2 * n) t T ⟨h, hN, fun h => h⟩ ?_ hT
  · obtain ⟨u, h3, h4, h5⟩ := hmain
    obtain ⟨u, ⟨h3, h4, h5⟩, hmin⟩ : ∃ u, (t ≤ u ∧ u ≤ T ∧ Grid3 col (c u)) ∧
        ∀ r, t ≤ r → r < u → ¬ Grid3 col (c r) := by
      have hex : ∃ u, t ≤ u ∧ u ≤ T ∧ Grid3 col (c u) := ⟨u, h3, h4, h5⟩
      refine ⟨Nat.find hex, Nat.find_spec hex, fun r h6 h7 h8 => Nat.find_min hex h7
        ⟨h6, h7.le.trans (Nat.find_spec hex).2.1, h8⟩⟩
    have hall : ∀ d, t + d ≤ u → I (t + d) := by
      intro d
      induction d with
      | zero => intro _; exact ⟨h, hN, fun h => h⟩
      | succ d ih => intro h6; exact (hstep _ (ih (by omega)) (hmin _ (by omega) (by omega))).1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨h6, h7, h8⟩ := hall d le_rfl
    exact ⟨_, h3, h4, h6, h7, h8, h5⟩
  · -- one epoch
    have hmono : ∀ x y, s ≤ x → x ≤ y → y ≤ u → L y ≤ L x ∧ Z y ≤ Z x := by
      intro x y h3 h4
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h4
      clear h4
      induction d with
      | zero => intro _; exact ⟨le_rfl, le_rfl⟩
      | succ d ih =>
        intro h5
        have h6 := hall (x + d) (by omega) (by omega)
        have h7 := hstep _ h6.1 h6.2
        have h8 := ih (by omega)
        exact ⟨h7.2.1.trans h8.1, h7.2.2.1.trans h8.2⟩
    have hend := hmono s u le_rfl hu.1 le_rfl
    by_cases hall' : ∀ r, s ≤ r → r < u → PStep (body a b) (gh n m) (τ r) (halfOf (hat m (c r) a b) a b)
        (heightOf (hat m (c r) a b) a b) (halfOf (hat m (c (r + 1)) a b) a b)
        (heightOf (hat m (c (r + 1)) a b) a b)
    · have h3 : L u < L s := by
        refine late_epoch (S := fun r => halfOf (hat m (c r) a b) a b)
          (y := fun r => heightOf (hat m (c r) a b) a b)
          (fun r r' h h' => grid_lt hm 1 1 h (h'.trans hI.le)) (fun r h => ?_) hu
          (fun r h1 h3 => semi_of (hat_world (hall r h1 h3).1.1 (hr.inj r) hr.twice)) hall' ?_
        · have := grid_lt (D := numV n m) hm 1 1 (h.trans_lt hI) le_rfl
          rwa [grid_bottom hm] at this
        · by_contra h
          have h1 := hall s le_rfl hu.1
          refine h1.2 ((grid3_hat h1.1.1 (hr.inj s) hr.twice).2
            (grid_of_atT (hat_ring hm h1.1.1) (hat_inj hm h1.1.1 (hr.inj s)) hr.twice fun i hi => ?_))
          by_contra h3
          exact h ⟨i, hi, h3⟩
      show L u + Z u < L s + Z s
      omega
    · push Not at hall'
      obtain ⟨r, h3, h4, h5⟩ := hall'
      have h6 := hall r h3 h4.le
      have h7 := (hstep r h6.1 h6.2).2.2.2.resolve_left h5
      have h8 := (hmono s r le_rfl h3 h4.le).2
      have h9 := (hmono (r + 1) u (by omega) h4 le_rfl).2
      show L u + Z u < L s + Z s
      omega
  · have h1 : body a b ⊂ Finset.univ := (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
      ⟨a, Finset.mem_univ _, fun h => (mem_body.1 h).1 rfl⟩
    have h3 := Finset.card_lt_card h1
    rw [Finset.card_univ, Fintype.card_fin] at h3
    have h4 : L t ≤ (body a b).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h5 : Z t ≤ (body a b).card := Finset.card_le_card (Finset.filter_subset _ _)
    show L t + Z t < 2 * n
    omega

/-- **One epoch after a robot is on a heir place, an end is inside** (`ThreeGrid.leave_run3`). -/
theorem leave_run_of (hS : OnCircle3 St) (hr : Run St col τ c) (h2 : TwoColours col) (h : Ring (c t) a b)
    (he : e = 1 ∨ e = -1) (hja : j ≠ a) (hjb : j ≠ b)
    (hj : unitOf (hat m (c t) a b) a b j = heirPt (numV n m) e) (hu : RoundEpoch τ t u) :
    ∃ r, t ≤ r ∧ r + 1 ≤ u ∧ c r = c t ∧ Left3 m (c t) (c (r + 1)) col a b j e := by
  have h1 := crit (X := fun r => t ≤ r ∧ c r = c t)
    (Y := fun r => ∃ r', r = r' + 1 ∧ t ≤ r' ∧ c r' = c t ∧ Left3 m (c t) (c r) col a b j e)
    (endI a b e) (fun r h3 => ?_) ⟨le_rfl, rfl⟩ hu
  · obtain ⟨r, -, h3, r', rfl, h4, h5, h6⟩ := h1
    exact ⟨r', h4, h3, h5, h6⟩
  · obtain ⟨s, hs, h4⟩ := hS.step hr (by rw [h3.2]; exact h)
    rw [h3.2] at h4
    rcases leave_round3 hr.twice h2 hs (hr.inj t) h he hja hjb hj h4 with h5 | h5
    · exact Or.inl ⟨r, rfl, h3.1, h3.2, h5⟩
    · exact Or.inr ⟨h5.1, h3.1.trans (Nat.le_succ r), h5.2⟩

/-- **From the grid points with ends of two colours an end goes inside** (`ThreeGrid.grid_run3`). -/
theorem grid_run_of {X : Prop} (hS : OnCircle3 St) (hr : Run St col τ c) (h : Ring (c t) a b) (hab : col a ≠ col b)
    (hgw : GW (numV n m) (unitOf (hat m (c t) a b) a b) a b) (hX : X → Honest col (hat m (c t) a b))
    (hT : EpochsBetween τ 4 t T) : ∃ r, t ≤ r ∧ r + 1 ≤ T ∧ Ring (c r) a b ∧
      ¬ NoH (numV n m) (unitOf (hat m (c r) a b) a b) a b ∧ Opened (c (r + 1)) ∧
      (X → SameExt3 col (c (r + 1)) ∧ OneCircle (c (r + 1))) := by
  have hm : 0 < m := (col a).pos
  have H := hat_world (m := m) h (hr.inj t) hr.twice
  have hD := (hat_ring hm h).diam
  obtain ⟨u1, hu1, u2, hu2, u3, hu3, u4, hu4, hT'⟩ := hT
  have hT' : u4 ≤ T := hT'
  set w := fun r => unitOf (hat m (c r) a b) a b with hw
  let V : ℕ → Prop := fun r => Ring (c r) a b ∧ ∃ l i, PVal (numV n m) (w r) col a b l i
  let O : ℕ → Prop := fun r => Ring (c r) a b ∧ ∃ l, One X (numV n m) (w r) col a b l
  let Y : ℕ → Prop := fun r => Ring (c r) a b ∧ ∃ i e, PHeir X (numV n m) (w r) col a b i e
  have s3 : ∀ s u, RoundEpoch τ s u → V s → ∃ r, s ≤ r ∧ r ≤ u ∧ Y r := by
    rintro s u hu ⟨h1, l, i, h2⟩
    refine crit (X := fun r => Ring (c r) a b ∧ PVal (numV n m) (w r) col a b l i) i
      (fun r h3 => ?_) ⟨h1, h2⟩ hu
    obtain ⟨s', hs', e⟩ := hS.step hr h3.1
    have hh := hat_ring hm h3.1
    have h4 := val_round2 (X := X) (σ := τ r) hr.twice hab hs' (hat_inj hm h3.1 (hr.inj r)) hh h3.2 rfl
    by_cases hA : i ∈ τ r
    · obtain ⟨h5, h6⟩ := h4.1 hA
      obtain ⟨h7, h8⟩ := two_bridge hr.twice hab hs' (hr.inj r) h3.1 h3.2.gw e h5
      rw [← h8] at h6
      exact Or.inl ⟨h7, i, h6⟩
    · refine Or.inr ⟨hA, ?_⟩
      have h5 := h4.2 hA
      obtain ⟨h7, h8⟩ := two_bridge hr.twice hab hs' (hr.inj r) h3.1 h3.2.gw e (by rw [h5]; exact hh)
      refine ⟨h7, ?_⟩
      simp only [hw, h8, h5]; exact h3.2
  have s2 : ∀ s u, RoundEpoch τ s u → O s → ∃ r, s ≤ r ∧ r ≤ u ∧ (Y r ∨ V r) := by
    rintro s u hu ⟨h1, l, h2⟩
    refine crit (Y := fun r => Y r ∨ V r)
      (X := fun r => Ring (c r) a b ∧ One X (numV n m) (w r) col a b l) l (fun r h3 => ?_) ⟨h1, h2⟩ hu
    obtain ⟨s', hs', e⟩ := hS.step hr h3.1
    obtain ⟨h4, h5⟩ := one_round (σ := τ r) hr.twice hab hs' (hat_inj hm h3.1 (hr.inj r)) (hat_ring hm h3.1) h3.2 rfl
    obtain ⟨h7, h8⟩ := two_bridge hr.twice hab hs' (hr.inj r) h3.1 h3.2.gw e h4
    rcases h5 with h5 | ⟨h5, h6⟩
    · rw [← h8] at h5
      exact Or.inl (Or.inl ⟨h7, h5⟩)
    · by_cases hA : l ∈ τ r
      · have h9 := h5 hA
        rw [← h8] at h9
        exact Or.inl (Or.inr ⟨h7, l, h9⟩)
      · refine Or.inr ⟨hA, h7, ?_⟩
        have h9 := h6 hA
        simp only [hw, h8, h9]; exact h3.2
  have s1 : ∃ r, t ≤ r ∧ r ≤ u1 ∧ (O r ∨ V r) := by
    by_cases h1 : ∃ l, l ≠ a ∧ l ≠ b ∧ (numV n m).Arc (w t l)
    · obtain ⟨l, hla, hlb, hlA⟩ := h1
      by_cases h2 : ∃ l', l' ≠ a ∧ l' ≠ b ∧ (numV n m).Arc (w t l') ∧ l ≠ l'
      · obtain ⟨l', hla', hlb', hlA', hne⟩ := h2
        have two : ∀ x y, PTwo0 (numV n m) (w t) col a b x y →
            (X → Hon (numV n m) (w t) col a b y) → ∃ r, t ≤ r ∧ r ≤ u1 ∧ (O r ∨ V r) := by
          intro x y h3 h3'
          refine crit (Y := fun r => O r ∨ V r)
            (X := fun r => Ring (c r) a b ∧ PTwo0 (numV n m) (w r) col a b x y ∧
              (X → Hon (numV n m) (w r) col a b y)) x (fun r h4 => ?_) ⟨h, h3, h3'⟩ hu1
          obtain ⟨s', hs', e⟩ := hS.step hr h4.1
          have h5 := two_round (σ := τ r) hr.twice hab hs' (hat_inj hm h4.1 (hr.inj r)) (hat_ring hm h4.1)
            h4.2.1 h4.2.2 rfl
          obtain ⟨h7, h8⟩ := two_bridge hr.twice hab hs' (hr.inj r) h4.1 h4.2.1.gw e h5.1
          rw [← h8] at h5
          by_cases hA : x ∈ τ r
          · exact Or.inl (Or.inl ⟨h7, y, h5.2.1 hA⟩)
          · exact Or.inr ⟨hA, h7, h5.2.2 hA⟩
        have hpr := hgw.1 l l' hla hlb hla' hlb' hne hlA hlA'
        have hs1 : side (w t l) = 1 ∨ side (w t l) = -1 := by
          refine side_pm fun h0 => ?_
          rw [side_zero.2 h0] at hpr; norm_num at hpr
        have hs2 : side (w t l') = -side (w t l) := by
          have hpr : side (w t l) * side (w t l') = -1 := hpr
          rcases hs1 with h | h <;> rw [h] at hpr ⊢ <;> linarith
        have hne' : col (endI a b (side (w t l))) ≠ col (endI a b (-side (w t l))) := by
          unfold endI
          rcases hs1 with h | h <;> rw [h] <;> norm_num
          · exact Ne.symm hab
          · exact hab
        by_cases h3 : SmallS col a b (side (w t l))
        · refine two l' l ⟨hgw, hla', hlb', hla, hlb, hne.symm, hlA', hlA, ?_, h3⟩
            fun x => hX x a b hD hab l hla hlb hlA
          rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]; exact lt_asymm h3
        · refine two l l' ⟨hgw, hla, hlb, hla', hlb', hne, hlA, hlA', h3, ?_⟩
            fun x => hX x a b hD hab l' hla' hlb' hlA'
          rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]
          exact lt_of_le_of_ne (not_lt.1 h3) hne'.symm
      · refine ⟨t, le_rfl, hu1.1, Or.inl ⟨h, l, hgw, ⟨hla, hlb, hlA, fun j h3 h4 h5 => ?_⟩,
          fun x => hX x a b hD hab l hla hlb hlA⟩⟩
        by_contra h6
        exact h2 ⟨j, h3, h4, h5, Ne.symm h6⟩
    · have hno : ∀ j, j ≠ a → j ≠ b → ¬ (numV n m).Arc (w t j) := fun j h2 h3 h4 => h1 ⟨j, h2, h3, h4⟩
      have hside : ∀ j, j ≠ a → j ≠ b → side (w t j) = 1 ∨ side (w t j) = -1 := fun j h2 h3 =>
        side_of_idx (H.onC j) (idx_pos_of hgw h2 h3 (hno j h2 h3))
      obtain ⟨x, -, hxa, hxb, -⟩ := exists_endCol H hab a
      obtain ⟨l0, hl0, hmin⟩ := Finset.exists_min_image (body a b) (fun j => (w t j).2)
        ⟨x, mem_body.2 ⟨hxa, hxb⟩⟩
      obtain ⟨hla, hlb⟩ := mem_body.1 hl0
      have hel : ∃ l, Elect (w t) col a b l := by
        by_cases h2 : SmallS col a b (side (w t l0))
        · exact ⟨l0, hla, hlb, fun j h3 h4 => hmin j (mem_body.2 ⟨h3, h4⟩), fun _ _ _ _ _ => h2⟩
        by_cases h3 : ∃ l1, l1 ≠ a ∧ l1 ≠ b ∧ l1 ≠ l0 ∧ (w t l1).2 = (w t l0).2
        · obtain ⟨l1, h4, h5, h6, h7⟩ := h3
          refine ⟨l1, h4, h5, fun j h8 h9 => by rw [h7]; exact hmin j (mem_body.2 ⟨h8, h9⟩),
            fun _ _ _ _ _ => ?_⟩
          have h8 : side (w t l1) ≠ side (w t l0) := fun h' =>
            h6 (H.inj (place_eq (H.onC l1) (H.onC l0) h' h7))
          unfold SmallS endI at h2 ⊢
          rcases hside l0 hla hlb with h | h <;> rcases hside l1 h4 h5 with h' | h' <;>
            rw [h, h'] at h8 <;> rw [h] at h2 <;> rw [h'] <;>
            first | exact absurd rfl h8 | norm_num at h2 ⊢
          · exact lt_of_le_of_ne h2 hab
          · exact lt_of_le_of_ne h2 (Ne.symm hab)
        · exact ⟨l0, hla, hlb, fun j h4 h5 => hmin j (mem_body.2 ⟨h4, h5⟩),
            fun j h4 h5 h6 h7 => absurd ⟨j, h4, h5, h6, h7⟩ h3⟩
      obtain ⟨l, hel⟩ := hel
      refine crit (Y := fun r => O r ∨ V r)
        (X := fun r => Ring (c r) a b ∧ PNone (numV n m) (w r) col a b l) l (fun r h4 => ?_)
        ⟨h, hgw, hno, hel⟩ hu1
      obtain ⟨s', hs', e⟩ := hS.step hr h4.1
      have h5 := none_round (σ := τ r) hr.twice hab hs' (hat_inj hm h4.1 (hr.inj r)) (hat_ring hm h4.1) h4.2 rfl
      obtain ⟨h7, h8⟩ := two_bridge hr.twice hab hs' (hr.inj r) h4.1 h4.2.gw e h5.1
      rw [← h8] at h5
      by_cases hA : l ∈ τ r
      · exact Or.inl (Or.inr ⟨h7, l, h5.2.1 hA⟩)
      · exact Or.inr ⟨hA, h7, h5.2.2 hA⟩
  have ext : ∀ {s s' u : ℕ}, s ≤ s' → RoundEpoch τ s' u → RoundEpoch τ s u := fun h1 h2 =>
    ⟨h1.trans h2.1, fun i => by
      obtain ⟨r, h3, h4, h5⟩ := h2.2 i
      exact ⟨r, h1.trans h3, h4, h5⟩⟩
  have hu12 := hu2.1
  have hu23 := hu3.1
  have hu34 := hu4.1
  -- a robot is on a heir place after three epochs
  have hY : ∃ r, t ≤ r ∧ r ≤ u3 ∧ Y r := by
    obtain ⟨r1, h1, h2, h3⟩ := s1
    have he2 := ext h2 hu2
    rcases h3 with h3 | h3
    · obtain ⟨r2, h4, h5, h6 | h6⟩ := s2 r1 u2 he2 h3
      · exact ⟨r2, h1.trans h4, by omega, h6⟩
      · obtain ⟨r3, h7, h8, h9⟩ := s3 r2 u3 (ext h5 hu3) h6
        exact ⟨r3, by omega, by omega, h9⟩
    · obtain ⟨r2, h4, h5, h6⟩ := s3 r1 u2 he2 h3
      exact ⟨r2, h1.trans h4, by omega, h6⟩
  obtain ⟨r, h1, h2, h3, i, e, h4⟩ := hY
  obtain ⟨r', h5, h6, h7, h8, h9⟩ := leave_run_of hS hr ⟨a, b, hab⟩ h3 h4.pm h4.ia h4.ib h4.place (ext h2 hu4)
  refine ⟨r', by omega, by omega, by rw [h7]; exact h3, ?_, h8, fun x => h9
    (fun k h9 h10 h11 => below_heir hm e (h4.oth k h9 h10 h11)) (h4.cl x)⟩
  rw [h7]
  exact fun hN => hN i h4.ia h4.ib e h4.pm h4.place

/-- **Lemma 4, nobody on a heir place**: two epochs per robot. -/
theorem to_grid_noHeir_of (hS : OnCircle3 St) : LeadsTo St 2
    (fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir3 m p)
    (fun _ m col p => Grid3 col p ∧ NoHeir3 m p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  obtain ⟨u, h3, h4, h5, h6, -, h7⟩ := to_grid_run_of hS hr h2 h ((noHeir3_iff hm h).1 hN) hT
  exact ⟨u, h3, h4, h7, (noHeir3_iff hm h5).2 h6⟩

/-- The same without codes at the start: no code appears. -/
theorem to_grid_silent_of (hS : OnCircle3 St) : LeadsTo St 2
    (fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir3 m p ∧ Silent3 m p)
    (fun _ m col p => TwoColours col ∧ Grid3 col p ∧ Silent3 m p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN, hSil⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  obtain ⟨u, h3, h4, h5, -, h6, h7⟩ := to_grid_run_of hS hr h2 h ((noHeir3_iff hm h).1 hN) hT
  refine ⟨u, h3, h4, h2, h7, fun a' b' h8 => ?_⟩
  obtain ⟨rfl, rfl⟩ := diam_unique h5.diam h8
  exact h6 (hSil _ _ hD)

/-- **Lemma 4 with the flag** (`f = true`). -/
theorem lemma4_flag_of (hS : OnCircle3 St) : LeadsTo St 2
    (fun _ _ col p => TwoColours col ∧ Circle p ∧ Flag3 true col p)
    (fun _ _ col p => Grid3 col p ∧ Flag3 true col p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hF⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  obtain ⟨h8, hN⟩ := hF rfl
  obtain ⟨u, h3, h4, h5, h6, -, h7⟩ := to_grid_run_of hS hr h2 h ((noHeir3_iff hm h).1 hN) hT
  exact ⟨u, h3, h4, h7, fun _ => ⟨(sameExt_iff h5.diam).2 ((sameExt_iff hD).1 h8),
    (noHeir3_iff hm h5).2 h6⟩⟩

/-- **A robot on a heir place**: within one epoch an end goes inside. -/
theorem heir_leaves_of (hS : OnCircle3 St) : LeadsTo St 1
    (fun _ m col p => TwoColours col ∧ Circle p ∧ ¬ NoHeir3 m p)
    (fun _ _ col p => TwoColours col ∧ Opened p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  rw [noHeir3_iff hm h] at hN
  unfold NoH at hN
  push Not at hN
  obtain ⟨j, hja, hjb, e, he, hj⟩ := hN
  obtain ⟨u, hu, hu'⟩ := hT.mono (show 1 ≤ 1 * n by have := a.pos; omega)
  have hu' : u ≤ T := hu'
  obtain ⟨r, h3, h4, -, h5, -⟩ := leave_run_of hS hr h2 h he hja hjb hj hu
  exact ⟨r + 1, by omega, h4.trans hu', h2, h5⟩

/-- **The return of G9 from the grid points without a misleading leader.** -/
theorem returnG9_honest_of (hS : OnCircle3 St) : LeadsTo St 4
    (fun _ _ col p => TwoColours col ∧ Grid3 col p ∧ Honest3 col p)
    (fun _ _ col p => SameExt3 col p ∧ OneCircle p) := by
  rintro n m col σ p hr t T ⟨-, hG, hH⟩ hT
  obtain ⟨a, b, hD, hC, -⟩ := id hG
  have h : Ring (p t) a b := ⟨hD, hC⟩
  have hgw := (grid3_iff h (hr.inj t) hr.twice).1 hG
  by_cases hab : col a = col b
  · exact ⟨t, le_rfl, hT.le, gw_sameExt3 h hgw hab⟩
  obtain ⟨r, h3, h4, -, -, -, h5⟩ := grid_run_of (X := True) hS hr h hab hgw (fun _ => hH a b hD)
    (hT.mono (show 4 ≤ 4 * n by have := a.pos; omega))
  exact ⟨r + 1, by omega, h4, h5 trivial⟩

/-- **Back to a semicircle after an end left**, from `Lemma1R`, `Lemma3R` and `Fresh3` for the rule. -/
theorem rebuild_of {c n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n}
    (h1 : Lemma1R St c) (h3 : Lemma3R St c) (hF : Fresh3 St) (hr : Run St col σ p)
    (h2 : TwoColours col) {t v T : ℕ} (hC : Circle (p t)) (hN : ¬ NoHeir3 m (p t)) (hO : ¬ Circle (p (t + 1)))
    (hv : t + 1 ≤ v) (hT : EpochsBetween σ ((c + c) * n) v T) :
    ∃ u, t + 1 ≤ u ∧ u ≤ T ∧ Circle (p u) ∧ NoHeir3 m (p u) ∧ Silent3 m (p u) := by
  have h4 : LeadsTo St (c + c) (fun _ _ col p => Start3 false col p)
      (fun _ _ col p => False ∨ ((Circle p ∧ Flag3 false col p) ∨ (TwoColours col ∧ Last3 col p))) :=
    ((h1 false).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h).trans_or
      ((h3 false).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h)
  obtain ⟨u, h5, h6, h7⟩ := h4 n m col σ p hr (t + 1) T (fun h => by cases h) (epochsBetween_start hv hT)
  have hex : ∃ u, t < u ∧ u ≤ T ∧ (Circle (p u) ∨ Last3 col (p u)) := by
    refine ⟨u, h5, h6, ?_⟩
    rcases h7 with h | h | h
    · exact h.elim
    · exact Or.inl h.1
    · exact Or.inr h.2
  obtain ⟨h8, h9, h10⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h8, h9, hF n m col σ p hr h2 t _ h8 hC hN hO (fun w h11 h12 => ?_) h10⟩
  have h13 := Nat.find_min hex h12
  exact not_or.1 fun h => h13 ⟨h11, h12.le.trans h9, h⟩

/-- **`Lemma4R` from `Lemma1R`, `Lemma3R` and `Fresh3`**, for every rule that is `rule3` on full semicircles. -/
theorem lemma4R_circle {c : ℕ} (hS : OnCircle3 St) (h1 : Lemma1R St c) (h3 : Lemma3R St c) (hF : Fresh3 St) :
    Lemma4R St (2 * c + 3) := by
  intro f
  cases f with
  | true => exact (lemma4_flag_of hS).mono (by omega)
  | false =>
    have e0 : LeadsTo St 2 (fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir3 m p)
        (fun _ _ col p => Grid3 col p ∧ Flag3 false col p) :=
      (to_grid_noHeir_of hS).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => ⟨h.1, fun h => (by cases h)⟩
    have e1 : LeadsTo St (1 + (c + c)) (fun _ m col p => TwoColours col ∧ Circle p ∧ ¬ NoHeir3 m p)
        (fun _ m col p => (Grid3 col p ∧ Flag3 false col p) ∨
          (TwoColours col ∧ Circle p ∧ NoHeir3 m p)) := by
      rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN⟩ hT
      have hm : 0 < m := (col a).pos
      have h : Ring (p t) a b := ⟨hD, hC⟩
      have hN' := hN
      rw [noHeir3_iff hm h] at hN'
      unfold NoH at hN'
      push Not at hN'
      obtain ⟨j, hja, hjb, e, he, hj⟩ := hN'
      rw [Nat.add_mul] at hT
      obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
      obtain ⟨u, hu, hu'⟩ := hT1.mono (show 1 ≤ 1 * n by have := a.pos; omega)
      have hu' : u ≤ v := hu'
      obtain ⟨r, h5, h6, h7, h8, -⟩ := leave_run_of hS hr h2 h he hja hjb hj hu
      obtain ⟨w, h9, h10, h11, h12, -⟩ := rebuild_of h1 h3 hF hr h2 (by rw [h7]; exact h.circle)
        (by rw [h7]; exact hN) h8.2 (h6.trans hu') hT2
      exact ⟨w, by omega, h10, Or.inr ⟨h2, h11, h12⟩⟩
    have e2 := (e1.trans_or (e0.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h)).imp
      (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim id id
    refine ((e2.mono (show 1 + (c + c) + 2 ≤ 2 * c + 3 by omega)).or (e0.mono (by omega))).imp
      (fun n m col p h => ?_) fun _ _ _ _ h => h
    by_cases h1 : NoHeir3 m p
    · exact Or.inr ⟨h.1, h.2.1, h1⟩
    · exact Or.inl ⟨h.1, h.2.1, h1⟩

/-- **`ReturnG9R` from the same three statements.** -/
theorem returnG9R_circle {c : ℕ} (hS : OnCircle3 St) (h1 : Lemma1R St c) (h3 : Lemma3R St c) (hF : Fresh3 St) :
    ReturnG9R St (2 * c + 10) := by
  have e1 : LeadsTo St (4 + (c + c)) (fun _ _ col p => TwoColours col ∧ Grid3 col p)
      (fun _ m col p => (SameExt3 col p ∧ OneCircle p) ∨
        (TwoColours col ∧ Circle p ∧ NoHeir3 m p ∧ Silent3 m p)) := by
    rintro n m col σ p hr t T ⟨h2, hG⟩ hT
    obtain ⟨a, b, hD, hC, -⟩ := id hG
    have hm : 0 < m := (col a).pos
    have h : Ring (p t) a b := ⟨hD, hC⟩
    have hgw := (grid3_iff h (hr.inj t) hr.twice).1 hG
    by_cases hab : col a = col b
    · exact ⟨t, le_rfl, hT.le, Or.inl (gw_sameExt3 h hgw hab)⟩
    rw [Nat.add_mul] at hT
    obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
    obtain ⟨r, h4, h5, h6, h7, h8, -⟩ := grid_run_of (X := False) hS hr h hab hgw (fun h => h.elim)
      (hT1.mono (show 4 ≤ 4 * n by have := a.pos; omega))
    obtain ⟨w, h9, h10, h11⟩ := rebuild_of h1 h3 hF hr h2 h6.circle
      (fun h' => h7 ((noHeir3_iff hm h6).1 h')) h8.2 h5 hT2
    exact ⟨w, by omega, h10, Or.inr ⟨h2, h11⟩⟩
  have e2 : LeadsTo St 4 (fun _ m col p => TwoColours col ∧ Grid3 col p ∧ Silent3 m p)
      (fun _ _ col p => (SameExt3 col p ∧ OneCircle p) ∨ (SameExt3 col p ∧ OneCircle p)) :=
    (returnG9_honest_of hS).imp (fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.honest (by
      obtain ⟨a, b, hD, hC, -⟩ := h.2.1; exact ⟨a, b, hD, hC⟩)⟩) fun _ _ _ _ h => Or.inl h
  exact (((e1.trans_or ((to_grid_silent_of hS).imp (fun _ _ _ _ h => h)
    fun _ _ _ _ h => Or.inr h)).trans_or e2).mono (by omega)).imp (fun _ _ _ _ h => h)
      fun _ _ _ _ h => h.elim id id

/-- **The safety obligation of the fourth revision** (`ThreeGrid.Fresh3` for `revStep4`): after an end left the semicircle
because of a robot on a heir place, the first later configuration on a semicircle or in the end phase is on a semicircle, with
nobody on a heir place and without codes.  It says nothing about time.  NOT PROVED. -/
def Fresh4 : Prop := Fresh3 revStep4

/-- **`Lemma4R` for the fourth revision, CONDITIONAL.** -/
theorem lemma4R_revStep4 {c : ℕ} (h1 : Lemma1R revStep4 c) (h3 : Lemma3R revStep4 c) (hF : Fresh4) :
    Lemma4R revStep4 (2 * c + 3) := lemma4R_circle onCircle_revStep4 h1 h3 hF

/-- **`ReturnG9R` for the fourth revision, CONDITIONAL.** -/
theorem returnG9R_revStep4 {c : ℕ} (h1 : Lemma1R revStep4 c) (h3 : Lemma3R revStep4 c) (hF : Fresh4) :
    ReturnG9R revStep4 (2 * c + 10) := returnG9R_circle onCircle_revStep4 h1 h3 hF

end Stage3

/-! ## What remains, and the assembly -/

section Assembly

variable {c : ℕ}

/-- **The statements that are left for the fourth revision**, with one constant.  They are proved nowhere here.
`Lemma4R` and `ReturnG9R` follow from the first three (`lemma4R_revStep4`, `returnG9R_revStep4`).  `Waiting revStep4` is a
further task, but no part of this list, since the assembly does not use it. -/
structure Remaining4 (c : ℕ) : Prop where
  lemma1 : Lemma1R revStep4 c
  lemma3 : Lemma3R revStep4 c
  fresh : Fresh4
  lemma5 : Lemma5R revStep4 c

/-- The remaining statements, with those that are proved here, give all stage statements. -/
theorem stageProps_of_remaining (h : Remaining4 c) : StageProps3 revStep4 (2 * c + 10) where
  distinct := keepsDistinct_revStep4
  oneColour := oneColour_revStep4
  lemma1 f := (h.lemma1 f).mono (by omega)
  lemma3 f := (h.lemma3 f).mono (by omega)
  lemma4 f := (lemma4R_revStep4 h.lemma1 h.lemma3 h.fresh f).mono (by omega)
  returnG9 := returnG9R_revStep4 h.lemma1 h.lemma3 h.fresh
  lemma5 := h.lemma5.mono (by omega)
  lemma6 := lemma6R_revStep4.mono (by omega)

/-- **The assembly**: the remaining statements give `Theorem1`, with `11 (2 c + 10) n` epochs. -/
theorem theorem1_of_remaining (h : Remaining4 c) : Theorem1 :=
  theorem1_of_rule revisedFour_equivariant (11 * (2 * c + 10)) fun w σ s p hσ hs h0 hp T hT =>
    holdsFrom_of_stages3 (stageProps_of_remaining h) w σ s p hσ hs h0 hp T hT

/-- **The assembly, down to the waiting row of the survey.**  The hypothesis is proved nowhere; the row stays open. -/
theorem row_of_remaining (h : Remaining4 c) :
    Claims.separation.obligation_Pyati2026Separation_v_opaque_0 model_v_opaque model_v_opaque_assumptions :=
  row_iff_theorem1.2 (theorem1_of_remaining h)

end Assembly

/-! ## Every abstract run with the signs `1` is a run of the engine -/

section Engine

open Classical

/-- The run of a program under the schedule `σ`, with the global frame for every robot in every round. -/
def runOf (π : ColouredProgram axes_v_opaque.multiplicity.level) (w : ColouredWorld) (j0 : Fin w.m)
    (σ : RoundSchedule (Fin w.n)) : SepRun axes_v_opaque π w j0 where
  conf t := Nat.rec (startConf axes_v_opaque w)
    (fun t c => Common.step (colouredSystem axes_v_opaque w.n w.m) (progAlg axes_v_opaque π w.n w.m j0)
      (σ t) (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv w.n) c) t
  sched := σ
  adv _ := (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv w.n)
  step_eq _ := rfl

theorem runOf_admitted (π : ColouredProgram axes_v_opaque.multiplicity.level) (w : ColouredWorld) (j0 : Fin w.m)
    {σ : RoundSchedule (Fin w.n)} (hσ : IsSSync σ) : Admitted axes_v_opaque w (runOf π w j0 σ) := by
  refine ⟨rfl, hσ, fun t i => ?_⟩
  show (compassFrame).similarity ∈ Common.Plane.oneAxisFrames
  rw [mem_oneAxisFrames_similarity]
  simp [compassFrame]

variable {n m : ℕ}

/-- One round of the engine with the global frame for everybody is the abstract step with the signs `1`. -/
theorem compass_round (R : RuleFn) (j0 : Fin m) (σ : Set (Fin n)) (p : Config n) (col : Fin n → Fin m) :
    Common.step (colouredSystem axes_v_opaque n m) (progAlg axes_v_opaque (programOf R) n m j0) σ
      (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv n) (fun i => ((p i, col i), col i)) =
        fun i => ((stepOf R col σ (fun _ => 1) p i, col i), col i) := by
  have hd : ∀ i, compassFrame.toGlobal (R m (compassFrame.toLocal (p i))
      ((globalView col p i).image fun o => (compassFrame.toLocal o.1, o.2))) = destOf R col 1 p i := fun i => by
    unfold destOf
    simp only [compassFrame_toLocal, compassFrame_toGlobal, Distinct.flip_id]
  funext i
  by_cases hi : i ∈ σ
  · refine Prod.ext (Prod.ext ?_ ?_) ?_
    · refine (Common.step_active_position _ _ _ _ _ hi).trans ?_
      have h1 : stepOf R col σ (fun _ => 1) p i = destOf R col 1 p i := ite_eq_left hi
      refine Eq.trans ?_ h1.symm
      rw [← hd i, ← engine_view]
      rfl
    · exact Common.step_active_light _ _ _ _ _ hi
    · exact Common.step_active _ _ _ _ _ hi
  · refine (Common.step_inactive _ _ _ _ _ hi).trans ?_
    have h1 : stepOf R col σ (fun _ => 1) p i = p i := ite_eq_right hi
    rw [h1]; rfl

theorem runOf_conf (R : RuleFn) (w : ColouredWorld) (j0 : Fin w.m) (σ : RoundSchedule (Fin w.n)) {q : ℕ → Config w.n}
    (h0 : q 0 = w.start) (hq : ∀ t, q (t + 1) = stepOf R w.col (σ t) (fun _ => 1) (q t)) (t : ℕ) :
    (runOf (programOf R) w j0 σ).conf t = fun i => ((q t i, w.col i), w.col i) := by
  induction t with
  | zero => rw [h0]; rfl
  | succ t ih =>
    rw [hq t]
    exact (congrArg (Common.step (colouredSystem axes_v_opaque w.n w.m) (progAlg axes_v_opaque (programOf R) w.n w.m j0)
      (σ t) (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv w.n)) ih).trans (compass_round R j0 (σ t) (q t) w.col)

/-- **The converse of `run_eq_stepOf` for the signs `1`**: every abstract run in which all frames have the sign `1` is
the run of an admitted execution of the engine with the same schedule. -/
theorem engine_of_run (R : RuleFn) (w : ColouredWorld) (j0 : Fin w.m) {σ : RoundSchedule (Fin w.n)} (hσ : IsSSync σ)
    {q : ℕ → Config w.n} (h0 : q 0 = w.start) (hq : ∀ t, q (t + 1) = stepOf R w.col (σ t) (fun _ => 1) (q t)) :
    ∃ e : SepRun axes_v_opaque (programOf R) w j0, Admitted axes_v_opaque w e ∧ e.sched = σ ∧ e.pos = q := by
  refine ⟨runOf (programOf R) w j0 σ, runOf_admitted _ w j0 hσ, rfl, ?_⟩
  funext t i
  show ((runOf (programOf R) w j0 σ).conf t i).1.1 = _
  rw [runOf_conf R w j0 σ h0 hq t]

/-! ### The third revision does not solve the model -/

/-- The start of #7000 as an instance of the model: six robots, two colours. -/
def staleWorld : ColouredWorld := ⟨6, 2, lcol, base 1⟩

theorem staleWorld_wellFormed : staleWorld.WellFormed :=
  ⟨by show 0 < 6; norm_num, base_inj (Or.inl rfl), lcol_twice⟩

/-- The run of #7000 comes back to its start every five rounds, and leaves it every time. -/
theorem trace_moves : ∃ q : Config 6, q ≠ base 1 ∧ ∀ k, trace (5 * k) = base 1 ∧ trace (5 * k + 1) = q := by
  obtain ⟨q1, q2, q3, q4, e1, e2, e3, e4, e5, hne, -⟩ := cycle
  have st : ∀ t r, t % 5 = r → trace (t + 1) = revStep3 6 2 lcol (acts r) (fun _ => 1) (trace t) := fun t r h => by
    show revStep3 6 2 lcol (acts (t % 5)) _ _ = _
    rw [h]
  have back : ∀ k, trace (5 * k) = base 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : trace (5 * k + 1) = q1 := by rw [st _ 0 (by omega), ih, e1]
      have h2 : trace (5 * k + 2) = q2 := by rw [st (5 * k + 1) 1 (by omega), h1, e2]
      have h3 : trace (5 * k + 3) = q3 := by rw [st (5 * k + 2) 2 (by omega), h2, e3]
      have h4 : trace (5 * k + 4) = q4 := by rw [st (5 * k + 3) 3 (by omega), h3, e4]
      rw [show 5 * (k + 1) = 5 * k + 4 + 1 by ring, st _ 4 (by omega), h4, e5]
  exact ⟨q1, hne, fun k => ⟨back k, by rw [st _ 0 (by omega), back k, e1]⟩⟩

/-- **The third revision does not solve the model**: the run of #7000 is a run of the engine, admitted, with the same
schedule and the global frame for every robot, and it never comes to rest. -/
theorem program3_fails : ¬ model_v_opaque.Solves program3 ⟨staleWorld, staleWorld_wellFormed⟩ := by
  intro h
  obtain ⟨e, he, -, hpos⟩ := engine_of_run revisedThree staleWorld
    (SepWorld.junk ⟨staleWorld, staleWorld_wellFormed⟩) (σ := sched) sched_ssync (q := trace) rfl fun _ => rfl
  have hg : GoalOpaque lcol e.pos := h e he
  rw [hpos] at hg
  obtain ⟨T, hT, -⟩ := hg
  obtain ⟨q, hq, hk⟩ := trace_moves
  exact hq (((hk T).2.symm.trans (hT _ (by omega))).trans ((hT _ (by omega)).symm.trans (hk T).1))

/-- So no number of epochs is a bound for the third revision on all instances. -/
theorem program3_no_bound : ¬ ∃ C : ℕ, ∀ w : model_v_opaque.World,
    TimeBound axes_v_opaque opaqueGoal program3 w.1 w.junk (C * w.1.n) := fun ⟨_, h⟩ =>
  program3_fails (solves_of_timeBound (h ⟨staleWorld, staleWorld_wellFormed⟩))

end Engine

end

end MobilityMatters.Survey.Separation.Opaque.RevisedFour
