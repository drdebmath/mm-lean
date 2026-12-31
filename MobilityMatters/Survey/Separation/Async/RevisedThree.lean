module

public import MobilityMatters.Survey.Separation.Async.OrderTwo
public import MobilityMatters.Survey.Separation.Shared.OldrunStateCommon
public import MobilityMatters.Survey.Separation.Shared.ProgramLook
public import MobilityMatters.Assemble.Plane.EventCycles

@[expose] public section

/-!
# Third revision of the program for `separation/async`: the two middle robots lead, no target of rule C moves

Hub task 6925.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program here is our own (repaired) program, never
the printed one**, and P2 to P7 are statements of ours about it.  No survey row is booked.

## Why a third revision

P2 and P3 are false for the second revision (`not_P2_order`, `not_P2_collision`, `not_P3_columns` in
`Async/OrderTwoMain.lean`, task 6901; `not_SkewRow` in `Async/SkewRowRefuted.lean`, task 6916).  A leader is
there an end robot (even `n`, as on p. 187).  When it moves sideways, the extreme abscissae change, and with
them every place to which rule C sends a robot; so rule C can leave an outdated sideways target.

## What changes

* **C0, a deviation from p. 187.**  For even `n` the leaders are the two **middle** robots, on the columns
  `-1/2` and `1/2`; for odd `n` the leader is the median, as before.  So once the columns are distinct the end
  robots have no sideways move, the spacing `α` and the line `x = c` are fixed, and a leader moves sideways only
  inside its own cell, `(1/6, 1]` or `[-1, -1/6)` (`fcol_even`).
* **C1.**  The grid rules are read in *folded* abscissae (`fold`): the middle columns become the bases of `Base`.
  So `Base`, `Wide`, `Signals`, `SignalStep` and `Serving` are used unchanged.
* **C2.**  One calling colour at a time (`Lone`), the lowest first (`LowerOff`); no call before the leaders and the
  other followers are in place (`Settled`).
* **C3.**  Followers stay while a leader is off its base column.  They obey signals downwards only.
* **C4.**  A break is not taken back while the followers have different heights (`Breaks`, `BreakAt`): out to
  `2/5`, up, then out to exactly `1/2`.
* Rules A (`Spread`), B (`Rise`), C (`Line`) and `Four` are unchanged.

## Status

| source | Lean | status |
|---|---|---|
| p. 187, the program, third revision (ours) | `Step`, `worldDest`, `program` | DEFINED |
| equivariance (p. 184, one common axis) | `step_map`, `worldDest_map`, `program_frame` | PROVED |
| the *Look* in the model | `program_look` | PROVED |
| exactly one destination in every case | `step_existsUnique`, `step_unique`, `worldDest_spec` | PROVED |
| `α` and `c` of a frame are unique | `frame_unique` | PROVED |
| a destination of the grid rules is in the robot's own cell | `gridStep_cell`, `worldDest_cell` | PROVED |
| the frame invariant orders all places and targets | `Framed.lanes` | PROVED |
| p. 187, distinct columns at some time within `n` epochs | `exists_distinct_columns` | PROVED |
| p. 188, P4: signals are read rightly, also with followers in transit | `p4_transit : P4_transit` | PROVED |
| P2-a, order of places and targets before the frame | `P2_early` | STATED ONLY |
| P2-b, the phase invariant of the frame is kept | `P2_frame` | STATED ONLY |
| P2-c, the frame is entered without outdated targets | `P2_enter` | STATED ONLY |
| P2-d, one colour | `P2_oneColour` | STATED ONLY |
| P2, order | `P2_order` by `lanes_of`, `order_of` | PROVED (CONDITIONAL: P2-a, P2-b) |
| P2, collisions | `P2_collision` by `collision_of` | PROVED (CONDITIONAL: P2-a, P2-b, P2-d) |
| P3 | `P3_columns` by `columns_of` | PROVED (CONDITIONAL: P2-a, P2-b) |
| P5-a, P5-b | `P5_frame`, `P5_settle` | STATED ONLY |
| P5 (task 6875) | `P5_grid` by `grid_of` | PROVED (CONDITIONAL: P3, P5-a, P5-b) |
| P6 (task 6874) | `P6_small` | STATED ONLY |
| P7-a, P7-b | `P7_oneColour`, `P7_service` | STATED ONLY |
| P7 (task 6876) | `P7_main` by `main_of` | PROVED (CONDITIONAL: P5, P6, P7-a, P7-b) |
| Theorem 2, p. 189, as an existence statement | `theorem2_of_parts` | PROVED (CONDITIONAL: the eight open statements in it) |

**P3 and the minimum move.**  The constant of `P3_columns` is chosen before `δ`: it does not depend on the
minimum move.  `columns_of` gives `C = 1`.

**P4** assumes, besides `Serving`, that no leader is outside its base.  It has one exception: if all followers
stand on `Ξ` and have one colour, they are already sorted, and a leader may go to the `Ξ` of that reading.

## The proof tasks

`P2_early`, `P2_frame`, `P2_oneColour`, `P5_frame`, `P5_settle`, `P6_small`, `P7_oneColour`, `P7_service`: these
eight give Theorem 2 and freedom from collisions (`theorem2_of_parts`).  `P2_enter` is a ninth statement, a step
for the proof of `P5_frame`; the assembly does not use it.  Of `P2_frame`, the case of the grid rules is
`worldDest_cell`; rule C on the row after a break, rule B and the stop points on a segment remain.

## The pending targets of each phase

| phase | targets that can be pending | why they stay valid |
|---|---|---|
| shared column | rule A: sideways, at most `1/5` of the way to the next column | no row and no frame meanwhile |
| distinct columns, no row yet | vertical; a rest of rule A | the rest ends inside its gap |
| row, not equidistant | the robot's place of rule C | the end robots have no target, so the place is constant |
| frame | follower: vertical; leader: inside its cell | `gridStep_cell`; `α`, `c` constant |
| row after a break | base or column of the robot | it is in the same cell |

The claim in the first line is proved for the frame of the second revision (`Pre.not_row`, `Pre.not_frame` in
`Async/OrderTwo.lean`).  For the frame here there is only an argument by hand: the robot that moved and the robot
that it left would have to be the two leaders, but each of them has its nearest old column on its own side.
Rows with vertical moves still pending do occur; they are harmless, since no target of rule C changes.

## What carries over from the second revision

* `p4_transit` and `exists_distinct_columns`: yes, proved here for the new program.
* `Loose.apart` and `looseAt` of `Async/FrameTwo.lean`: expected before the first frame, since the rules there are
  the same (`worldDest_early`); not transferred here.
* `frame_succ` and `frame_since`: no.  They describe the frame phase of the second revision; `P2_frame` replaces them.

## Tests: evidence, not a proof

A C++ search on integers of size `10⁻¹²` with tolerance `2·10⁻⁸`, so **not exact arithmetic**.  Values treated as
equal differ by at most `6·10⁻¹²`.  The closest pair treated as different was `2.04·10⁻⁸` apart, just above the
tolerance, in one run.

* Search over all schedules (every *Look*, moves ended, seen or stopped at the heights of other robots, both
  rights), one half or both halves of the team acting, `n = 5, …, 8`, two or three colours, for targets out of order,
  meetings, stuck states, wrong final states and fair cycles: about `1.3·10⁹` states, nothing found.  **Many state
  spaces were cut off** at 20000 to 250000 states, for instance 1447 of 1593 starts with `n = 7` and three colours.
* The refuting runs of tasks 6871, 6887, 6916 and 6901: the starts in folded units have complete state spaces
  without a failure; the same places read in the plane were cut off at 250000 states, without a failure.
* About `10⁶` random adversarial walks, `n = 5, …, 8`: all end separated, after at most 63 epochs.
* The search does find failures of altered rules: a leader that ignores `Legit`, followers that return in an
  illegitimate reading, a break without the exception for followers of one height, and a break inwards (767
  targets out of order in 9400 starts with a leader outside its base).
* The grid rules were written a second time in Python from the Lean text: no difference from the C++ on 240000
  views.
* **Not tested**: starts with a shared column followed by the new frame; `n ≤ 4` (rules unchanged).
* The rules were changed after each failure that the same search found, so the clean result is partly on inputs on
  which the rules were tuned.

**The second revision also has a fair livelock** (same search, floating point, not in Lean): `n = 5`, colours
`0, 0, 1, 0, 1`, followers at the heights `-5/2, -3/2, -3/2, -5/2`, the median at `-0.2697`.  On its way out it is
stopped at a signal point that nobody obeys, goes back, and repeats this for ever.  So its P5 and P7 look false too.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

variable {m : ℕ}

/-! ## The folded abscissa: for even `n` the two middle robots are the leaders -/

/-- The folded abscissa.  For odd `n` nothing changes.  For even `n` the middle columns `-1/2`, `1/2` go to
the bases `-half n`, `half n` of `Base`, and the columns of each half are counted from the outside. -/
def fold (n : ℕ) (u : ℝ) : ℝ :=
  if Odd n then u
  else if |u| ≤ 1 then u + Real.sign u * (n / 2 - 1)
  else if |u| < n / 2 then Real.sign u * (n / 2) - u
  else u + Real.sign u

/-- The way back from the folded abscissa. -/
def unfold (n : ℕ) (v : ℝ) : ℝ :=
  if Odd n then v
  else if |v| ≤ n / 2 - 1 then Real.sign v * (n / 2) - v
  else v - Real.sign v * (n / 2 - 1)

theorem fold_neg (n : ℕ) (u : ℝ) : fold n (-u) = -fold n u := by
  unfold fold
  rw [abs_neg, Real.sign_neg]
  split_ifs <;> ring

theorem unfold_neg (n : ℕ) (v : ℝ) : unfold n (-v) = -unfold n v := by
  unfold Three.unfold
  rw [abs_neg, Real.sign_neg]
  split_ifs <;> ring

theorem fold_odd {n : ℕ} (h : Odd n) (u : ℝ) : fold n u = u := by unfold fold; rw [ite_eq_left h]

theorem unfold_odd {n : ℕ} (h : Odd n) (v : ℝ) : unfold n v = v := by
  unfold Three.unfold; rw [ite_eq_left h]

theorem wide_half {h v : ℝ} (h0 : 0 < h) :
    Wide v h ↔ -(1 / 3) < v - h ∧ v - h ≤ 1 / 2 := by
  unfold Wide; rw [ite_eq_right h0.ne', Real.sign_of_pos h0, one_mul]

theorem wide_neg_half {h v : ℝ} (h0 : 0 < h) :
    Wide v (-h) ↔ v + h < 1 / 3 ∧ -(1 / 2) ≤ v + h := by
  unfold Wide
  rw [ite_eq_right (neg_ne_zero.2 h0.ne'), Real.sign_of_neg (neg_lt_zero.2 h0)]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- **The cells in the plane for even `n`.**  Index `0` is the left middle robot with the cell
`[-1, -1/6)`, index `n - 1` the right one with the cell `(1/6, 1]`; every other robot has one column. -/
theorem fcol_even {n i : ℕ} (hn : 5 ≤ n) (ho : ¬ Odd n) (hi : i < n) {u : ℝ}
    (h : FCol n i (fold n u)) :
    (i = 0 ∧ -1 ≤ u ∧ u < -(1 / 6)) ∨ (i + 1 = n ∧ 1 / 6 < u ∧ u ≤ 1) ∨
      (0 < i ∧ 2 * i < n ∧ u = -(i : ℝ) - 1 / 2) ∨
      (n ≤ 2 * i ∧ i + 1 < n ∧ u = (n : ℝ) - i - 1 / 2) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hi1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have h0 : 0 < half n := by rw [hh]; linarith
  have par : (i : ℝ) - half n ≠ 0 := by
    intro e
    rw [hh] at e
    refine ho ⟨i, ?_⟩
    have : (n : ℝ) = ((2 * i + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have last : ¬ Base n ((i : ℝ) - half n) → 0 < i ∧ i + 1 < n := by
    intro hb
    rw [base_even ho] at hb
    push Not at hb
    constructor
    · refine Nat.pos_of_ne_zero fun e => hb.2 ?_
      rw [e]; push_cast; ring
    · refine lt_of_le_of_ne hi fun e => hb.1 ?_
      have : (i : ℝ) + 1 = n := by exact_mod_cast e
      rw [hh]; linarith
  unfold fold at h
  rw [ite_eq_right ho] at h
  rcases lt_trichotomy u 0 with hu | hu | hu
  · rw [Real.sign_of_neg hu, abs_of_neg hu] at h
    rcases h with ⟨hb, h⟩ | ⟨hb, h⟩
    · rcases (base_even ho).1 hb with e | e
      · rw [e, wide_half h0, hh] at h
        split_ifs at h with h1 h2 <;> linarith [h.1, h.2]
      · have hi' : i = 0 := by
          have : (i : ℝ) = 0 := by linarith
          exact_mod_cast this
        rw [e, wide_neg_half h0, hh] at h
        split_ifs at h with h1 h2
        · exact .inl ⟨hi', by linarith, by linarith [h.1]⟩
        · linarith [h.1, h.2]
        · linarith [h.1, h.2]
    · obtain ⟨p, q⟩ := last hb
      have p' : (1 : ℝ) ≤ i := by exact_mod_cast p
      have q' : (i : ℝ) + 2 ≤ n := by exact_mod_cast q
      rw [hh] at h
      split_ifs at h with h1 h2
      · linarith
      · refine .inr (.inr (.inl ⟨p, ?_, by linarith⟩))
        have : (2 * i : ℝ) < n := by linarith
        exact_mod_cast this
      · linarith
  · exfalso
    rw [hu, Real.sign_zero, abs_zero, ite_eq_left zero_le_one, zero_mul, add_zero] at h
    rcases h with ⟨hb, h⟩ | ⟨-, h⟩
    · rcases (base_even ho).1 hb with e | e
      · rw [e, wide_half h0, hh] at h; linarith [h.1]
      · rw [e, wide_neg_half h0, hh] at h; linarith [h.1]
    · exact par h.symm
  · rw [Real.sign_of_pos hu, abs_of_pos hu] at h
    rcases h with ⟨hb, h⟩ | ⟨hb, h⟩
    · rcases (base_even ho).1 hb with e | e
      · have hi' : i + 1 = n := by
          have : (i : ℝ) + 1 = n := by rw [hh] at e; linarith
          exact_mod_cast this
        rw [e, wide_half h0, hh] at h
        split_ifs at h with h1 h2
        · exact .inr (.inl ⟨hi', by linarith [h.1], h1⟩)
        · linarith [h.1, h.2]
        · linarith [h.1, h.2]
      · rw [e, wide_neg_half h0, hh] at h
        split_ifs at h with h1 h2 <;> linarith [h.1, h.2]
    · obtain ⟨p, q⟩ := last hb
      have p' : (1 : ℝ) ≤ i := by exact_mod_cast p
      have q' : (i : ℝ) + 2 ≤ n := by exact_mod_cast q
      rw [hh] at h
      split_ifs at h with h1 h2
      · linarith
      · refine .inr (.inr (.inr ⟨?_, q, by linarith⟩))
        have : (n : ℝ) < 2 * i + 1 := by linarith
        have : n < 2 * i + 1 := by exact_mod_cast this
        omega
      · linarith

/-- In a cell the way back is right: a robot that stays, stays. -/
theorem unfold_fold {n i : ℕ} (hn : 5 ≤ n) (hi : i < n) {u : ℝ} (h : FCol n i (fold n u)) :
    unfold n (fold n u) = u := by
  by_cases ho : Odd n
  · rw [fold_odd ho, unfold_odd ho]
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have key : (u ≠ 0 ∧ |u| ≤ 1) ∨ (1 < |u| ∧ |u| < n / 2) := by
    rcases fcol_even hn ho hi h with ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩
    · exact .inl ⟨by linarith, abs_le.2 ⟨a, by linarith⟩⟩
    · exact .inl ⟨by linarith, abs_le.2 ⟨by linarith, b⟩⟩
    · have a' : (1 : ℝ) ≤ i := by exact_mod_cast a
      have b' : 2 * (i : ℝ) + 1 ≤ n := by exact_mod_cast b
      have hne : (2 * i + 1 : ℕ) ≠ n := fun e' => ho ⟨i, e'.symm⟩
      have b2 : 2 * (i : ℝ) + 2 ≤ n := by exact_mod_cast (show 2 * i + 2 ≤ n by omega)
      right; rw [e, abs_of_neg (by linarith)]; constructor <;> linarith
    · have a' : (n : ℝ) ≤ 2 * i := by exact_mod_cast a
      have b' : (i : ℝ) + 2 ≤ n := by exact_mod_cast b
      right; rw [e, abs_of_pos (by linarith)]; constructor <;> linarith
  unfold Three.unfold fold
  rw [ite_eq_right ho, ite_eq_right ho]
  rcases key with ⟨h0, h1⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1]
    rcases lt_or_gt_of_ne h0 with hu | hu
    · rw [Real.sign_of_neg hu, abs_of_neg (by linarith), ite_eq_right (by linarith),
        Real.sign_of_neg (by linarith)]
      ring
    · rw [Real.sign_of_pos hu, abs_of_pos (by linarith), ite_eq_right (by linarith),
        Real.sign_of_pos (by linarith)]
      ring
  · rw [ite_eq_right (not_le.2 h1), ite_eq_left h2]
    rcases lt_trichotomy u 0 with hu | hu | hu
    · rw [abs_of_neg hu] at h1 h2
      rw [Real.sign_of_neg hu, abs_of_neg (by linarith), ite_eq_left (by linarith),
        Real.sign_of_neg (by linarith)]
      ring
    · rw [hu, abs_zero] at h1; linarith
    · rw [abs_of_pos hu] at h1 h2
      rw [Real.sign_of_pos hu, abs_of_pos (by linarith), ite_eq_left (by linarith),
        Real.sign_of_pos (by linarith)]
      ring

/-- A destination in a cell is reached exactly. -/
theorem fold_unfold {n i : ℕ} (hn : 5 ≤ n) (hi : i < n) {v : ℝ} (h : FCol n i v) :
    fold n (unfold n v) = v := by
  by_cases ho : Odd n
  · rw [unfold_odd ho, fold_odd ho]
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have h0 : 0 < half n := by rw [hh]; linarith
  have key : (|v| ≤ n / 2 ∧ (n : ℝ) / 2 - 1 < |v|) ∨ (0 < |v| ∧ |v| < (n : ℝ) / 2 - 1) := by
    rcases h with ⟨hb, h⟩ | ⟨hb, h⟩
    · left
      rcases (base_even ho).1 hb with e | e
      · rw [e, wide_half h0, hh] at h
        rw [abs_of_pos (by linarith [h.1])]; constructor <;> linarith [h.1, h.2]
      · rw [e, wide_neg_half h0, hh] at h
        rw [abs_of_neg (by linarith [h.1])]; constructor <;> linarith [h.1, h.2]
    · right
      rw [base_even ho] at hb
      push Not at hb
      have p : 0 < i := Nat.pos_of_ne_zero fun e => hb.2 (by rw [e]; push_cast; ring)
      have q : i + 1 < n := lt_of_le_of_ne hi fun e => hb.1 (by
        have : (i : ℝ) + 1 = n := by exact_mod_cast e
        rw [hh]; linarith)
      have p' : (1 : ℝ) ≤ i := by exact_mod_cast p
      have q' : (i : ℝ) + 2 ≤ n := by exact_mod_cast q
      rw [h, hh]
      refine ⟨abs_pos.2 fun e => ho ⟨i, ?_⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      have : (n : ℝ) = ((2 * i + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  unfold Three.unfold fold
  rw [ite_eq_right ho, ite_eq_right ho]
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_right (not_le.2 h2)]
    rcases lt_or_ge v 0 with hv | hv
    · rw [abs_of_neg hv] at h1 h2
      rw [Real.sign_of_neg hv, abs_of_neg (by linarith), ite_eq_left (by linarith),
        Real.sign_of_neg (by linarith)]
      ring
    · rw [abs_of_nonneg hv] at h1 h2
      rw [Real.sign_of_pos (by linarith), abs_of_pos (by linarith), ite_eq_left (by linarith),
        Real.sign_of_pos (by linarith)]
      ring
  · rw [ite_eq_left h2.le]
    rcases lt_or_ge v 0 with hv | hv
    · rw [abs_of_neg hv] at h1 h2
      rw [Real.sign_of_neg hv, abs_of_neg (by linarith), ite_eq_right (by linarith),
        ite_eq_left (by linarith), Real.sign_of_neg (by linarith)]
      ring
    · rw [abs_of_nonneg hv] at h1 h2
      rw [Real.sign_of_pos h1, abs_of_pos (by linarith), ite_eq_right (by linarith),
        ite_eq_left (by linarith), Real.sign_of_pos (by linarith)]
      ring

/-- **The cells are disjoint and in a fixed order in the plane.**  If one robot of cell `i` is left of one
robot of another cell `j`, then every point of cell `i` is left of every point of cell `j`. -/
theorem cell_lt {n i j : ℕ} (hn : 5 ≤ n) (hi : i < n) (hj : j < n) (hij : i ≠ j) {u v u' v' : ℝ}
    (h1 : FCol n i (fold n u)) (h2 : FCol n i (fold n v)) (h3 : FCol n j (fold n u'))
    (h4 : FCol n j (fold n v')) (hu : u < u') : v < v' := by
  by_cases ho : Odd n
  · rw [fold_odd ho] at h1 h2 h3 h4
    rcases lt_or_gt_of_ne hij with h | h
    · exact h2.lt hn h4 h
    · exact absurd (h3.lt hn h1 h) (not_lt.2 hu.le)
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have k1 := fcol_even hn ho hi h1
  have k2 := fcol_even hn ho hi h2
  have k3 := fcol_even hn ho hj h3
  have k4 := fcol_even hn ho hj h4
  clear h1 h2 h3 h4
  have ci : (0 < i → (1 : ℝ) ≤ i) ∧ (n ≤ 2 * i → (n : ℝ) ≤ 2 * i) ∧ (i + 1 < n → (i : ℝ) + 2 ≤ n) :=
    ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  have cj : (0 < j → (1 : ℝ) ≤ j) ∧ (n ≤ 2 * j → (n : ℝ) ≤ 2 * j) ∧ (j + 1 < n → (j : ℝ) + 2 ≤ n) :=
    ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  rcases k1 with ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ <;>
    rcases k2 with ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ | ⟨b, b1, b2⟩ <;> first | omega | skip
  all_goals
    rcases k3 with ⟨d, d1, d2⟩ | ⟨d, d1, d2⟩ | ⟨d, d1, d2⟩ | ⟨d, d1, d2⟩ <;>
      rcases k4 with ⟨e, e1, e2⟩ | ⟨e, e1, e2⟩ | ⟨e, e1, e2⟩ | ⟨e, e1, e2⟩ <;> first | omega | skip
  all_goals first
    | linarith
    | linarith [ci.1 a]
    | linarith [cj.1 d]
    | linarith [ci.1 a, cj.1 d]
    | linarith [ci.2.2 a1]
    | linarith [cj.2.2 d1]

/-! ## The rules in grid units (folded abscissae) -/

/-- The base of the half of `u`. -/
def home (n : ℕ) (u : ℝ) : ℝ := if Odd n then 0 else Real.sign u * half n

/-- A leader that is `1/3` or more outside its base is read as a leader on its base column. -/
def snap (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if Wide p.1 (home n p.1) ∧ ¬ Near p.1 (home n p.1) then (home n p.1, p.2) else p

/-- The view in which every leader is near its base.  Only the conditions on followers, signals and
readings use it; the conditions on the place of a leader use the true view. -/
def tidy (n : ℕ) (Q : GridView m) : GridView m := Q.image (Prod.map (snap n) id)

/-- The followers that are off their rows have one colour (so there is one calling colour). -/
def Lone (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) : Prop :=
  ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → Foll n q'.1.1 → off K Ξ q ≠ 0 → off K Ξ q' ≠ 0 → q.2 = q'.2

/-- The pattern of the final phase with one calling colour. -/
def OnePattern (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) : Prop :=
  Pattern n K Q Ξ ∧ Lone n K Q Ξ

/-- The reading `Ξ` of the final phase: legitimate patterns first, then the highest. -/
def Reading (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) : Prop :=
  OnePattern n K Q Ξ ∧
  (Legit n K Q Ξ ∨ ∀ Ξ', OnePattern n K Q Ξ' → ¬ Legit n K Q Ξ') ∧
  ∀ Ξ', OnePattern n K Q Ξ' → (Legit n K Q Ξ → Legit n K Q Ξ') → Ξ' ≤ Ξ

/-- A leader of a colour before `c` is not on the row of its colour. -/
def LowerOff (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) (c : Fin m) : Prop :=
  ∃ b, Base n b ∧ ∃ l ∈ Q, Near l.1.1 b ∧ l.2 < c ∧ l.1.2 ≠ row Ξ (rk K l.2)

/-- The leaders stand on their base columns, at `Ξ` or on a row, and the followers of the other colours are
exactly on their rows. -/
def Settled (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) (c : Fin m) : Prop :=
  (∀ b, Base n b → ∀ l ∈ Q, Near l.1.1 b →
    l.1.1 = b ∧ (l.1.2 = Ξ ∨ ∃ k, 1 ≤ k ∧ k ≤ K.card ∧ l.1.2 = row Ξ k)) ∧
  ∀ q ∈ Q, Foll n q.1.1 → q.2 ≠ c → Right K Ξ q

/-- What the follower at `(u, 0)` does when it takes `c` for its own colour and reads `Ξ`.  `Q` contains
the robot itself with the colour `c`. -/
def Reply (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (c : Fin m) (Ξ : ℝ) (t : ℝ × ℝ) :
    Prop :=
  Sel (¬ Odd n ∧ ¬ Legit n K Q Ξ) (t = (u, 0))
    (Sel ((∃ b, Needs n K Q Ξ u c b) ∧ ¬ LowerOff n K Q Ξ c)
      (Sel (Settled n K Q Ξ c)
        (Sel (∃ b, Needs n K Q Ξ u c b ∧ Own b u) (t = (u, row Ξ (rk K c) - 1 / 4))
          (t = (u, row Ξ (rk K c) + 1 / 4)))
        (t = (u, 0)))
      (t = (u, row Ξ (rk K c))))

/-- The move of a follower at `(u, 0)`: obey a signal downwards; stay while a leader is off its base
column; otherwise the final phase. -/
def FollowerStep (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (∃ t', Obey n K (tidy n Q) u t')
    (Sel (∃ t', Two.Heed n K (tidy n Q) u t') (Two.Heed n K (tidy n Q) u t) (t = (u, 0)))
    (Sel (Two.Away n Q) (t = (u, 0))
      (Sel (∃ c ∈ K, ∃ Ξ, Reading n K (insert ((u, 0), c) (tidy n Q)) Ξ)
        (∃ c ∈ K, ∃ Ξ, Reading n K (insert ((u, 0), c) (tidy n Q)) Ξ ∧
          Reply n K (insert ((u, 0), c) (tidy n Q)) u c Ξ t)
        (t = (u, 0))))

/-- The leader at abscissa `u` is outside its base `b`: on the outer side of an end base, or at least
`1/3` from the middle base. -/
def Outside (b u : ℝ) : Prop := if b = 0 then 1 / 3 ≤ |u| else 0 < Real.sign b * (u - b)

/-- `l` is the other leader and it is outside its base. -/
def OutAt (n : ℕ) (b : ℝ) (l : (ℝ × ℝ) × Fin m) : Prop :=
  ∃ b', Base n b' ∧ b' ≠ b ∧ Wide l.1.1 b' ∧ Outside b' l.1.1

/-- All followers have one height. -/
def Level (n : ℕ) (Q : GridView m) : Prop :=
  ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → Foll n q'.1.1 → q.1.2 = q'.1.2

/-- A break has begun: a leader is outside and the followers are not on one height. -/
def Breaks (n : ℕ) (Q : GridView m) (b u : ℝ) : Prop :=
  ¬ Level n (tidy n Q) ∧ (Outside b u ∨ ∃ l ∈ Q, OutAt n b l)

/-- `v` is the greatest height of a follower. -/
def Top (n : ℕ) (Q : GridView m) (v : ℝ) : Prop :=
  (∃ q ∈ Q, Foll n q.1.1 ∧ q.1.2 = v) ∧ ∀ q ∈ Q, Foll n q.1.1 → q.1.2 ≤ v

/-- The break, for followers of greatest height `v`: out to `2/5`; up to `1` above the followers and to the
height of the other leader; then out to exactly `1/2`. -/
def BreakAt (σ : ℝ) (n : ℕ) (Q : GridView m) (b u v : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (Outside b u ∧ v + 1 ≤ 0 ∧ ∀ l ∈ Q, Other n b l → OutAt n b l ∧ l.1.2 = 0)
    (t = (b + outward σ b u / 2, 0))
    (Sel (¬ (Outside b u ∧ |u - b| = 2 / 5)) (t = (b + outward σ b u * (2 / 5), 0))
      (Sel (∃ l ∈ Q, OutAt n b l ∧ v + 1 ≤ l.1.2 ∧ 0 < l.1.2)
        (∃ l ∈ Q, (OutAt n b l ∧ v + 1 ≤ l.1.2 ∧ 0 < l.1.2) ∧ t = (u, l.1.2))
        (Sel (0 < v + 1) (t = (u, v + 1)) (t = (u, 0)))))

/-- The rule BREAK. -/
def BreakMove (σ : ℝ) (n : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) : Prop :=
  ∃ v, Top n (tidy n Q) v ∧ BreakAt σ n Q b u v t

/-- The other leader shows a signal that its follower still obeys. -/
def OtherLive (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b Ξ : ℝ) : Prop :=
  ∃ b', Base n b' ∧ b' ≠ b ∧ ∃ l ∈ Q, Near l.1.1 b' ∧ Two.Live n K Q b' l.1 Ξ

/-- The leader at `(u, 0)` can serve under the `Ξ` of the other leader's signal. -/
def Join (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) : Prop :=
  OtherLive n K Q b Ξ ∧ SideOK n K Q b (u, 0) Ξ

/-- No follower has the colour of the other leader, so the leader itself waits on `Ξ`. -/
def Absent (n : ℕ) (Q : GridView m) (b : ℝ) : Prop :=
  ∃ b', Base n b' ∧ b' ≠ b ∧ ∃ l ∈ Q, Near l.1.1 b' ∧ ∀ q ∈ Q, Foll n q.1.1 → q.2 ≠ l.2

/-- The leader in the final phase: to the base column and `Ξ`; then to the row from which it is called. -/
def CallStep (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (u ≠ b ∨ Absent n Q b) (t = (b, Ξ))
    (Sel (∃! k, Called n K Q b Ξ k) (∃ k, Called n K Q b Ξ k ∧ t = (b, row Ξ k))
      (Sel (0 ≠ Ξ ∧ ∀ k, 1 ≤ k → k ≤ K.card → 0 ≠ row Ξ k) (t = (b, Ξ)) (t = (u, 0))))

/-- The followers are in the signalling phase with `Ξ`, and one is not on its row yet. -/
def Servable (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) : Prop :=
  (∀ q ∈ Q, Foll n q.1.1 → Good K Ξ q) ∧ ∃ q ∈ Q, Foll n q.1.1 ∧ ¬ Right K Ξ q

/-- Both leaders are in place for the service under `Ξ`. -/
def Ready (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) : Prop :=
  SideOK n K (tidy n Q) b (u, 0) Ξ ∧
    ∀ b', Base n b' → b' ≠ b → ∀ l ∈ Q, Wide l.1.1 b' → SideOK n K (tidy n Q) b' l.1 Ξ

/-- The move of a leader at `(u, 0)` with base `b`. -/
def LeaderStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    Prop :=
  Sel (∃ Ξ, Two.Live n K (tidy n Q) b (u, 0) Ξ) (t = (u, 0))
    (Sel (Breaks n Q b u) (BreakMove σ n Q b u t)
      (Sel (∃ Ξ, OtherLive n K (tidy n Q) b Ξ)
        (Sel (∃ Ξ, Join n K (tidy n Q) b u Ξ)
          (∃ Ξ, Join n K (tidy n Q) b u Ξ ∧ SignalStep σ n K (tidy n Q) b u Ξ t) (t = (u, 0)))
        (Sel (∃ Ξ, Reading n K (tidy n Q) Ξ ∧ Legit n K (tidy n Q) Ξ)
          (∃ Ξ, (Reading n K (tidy n Q) Ξ ∧ Legit n K (tidy n Q) Ξ) ∧ CallStep n K (tidy n Q) b u Ξ t)
          (Sel ((¬ ∃ Ξ, Reading n K (tidy n Q) Ξ) ∧ ∃ Ξ, Servable n K (tidy n Q) Ξ)
            (∃ Ξ, Servable n K (tidy n Q) Ξ ∧
              Sel (Ready n K Q b u Ξ) (SignalStep σ n K (tidy n Q) b u Ξ t) (t = (b, Ξ)))
            (BreakMove σ n Q b u t)))))

/-- The move in a frame, in folded grid units, of the robot at `(u, 0)`. -/
def GridStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (Inner n u) (FollowerStep n K Q u t) (∃ b, Base n b ∧ Wide u b ∧ LeaderStep σ n K Q b u t)

/-! ## The rules in the plane -/

/-- The abscissae form a frame of spacing `α` about the line of symmetry `x = c`. -/
def IsFrame (n : ℕ) (α c : ℝ) (S : Finset P) : Prop :=
  0 < α ∧ ∀ i < n, ∃ p ∈ S, FCol n i (fold n ((p 0 - c) / α))

/-- The break is complete: every leader is exactly `α/2` outside its base, and nobody is higher. -/
def Broken (n : ℕ) (α c : ℝ) (S : Finset P) : Prop :=
  ∀ p ∈ S, ∀ b, Base n b → Wide (fold n ((p 0 - c) / α)) b →
    |fold n ((p 0 - c) / α) - b| = 1 / 2 ∧ ∀ q ∈ S, q 1 ≤ p 1

/-- The case of the grid rules: a frame whose break is not complete. -/
def InFrame (n : ℕ) (α c : ℝ) (S : Finset P) : Prop := IsFrame n α c S ∧ ¬ Broken n α c S

/-- Folded grid units: spacing `α`, line of symmetry `x = c`, heights from `h`. -/
def spot (n : ℕ) (α c h : ℝ) (p : P) : ℝ × ℝ := (fold n ((p 0 - c) / α), (p 1 - h) / α)

/-- The other robots in folded grid units. -/
def view (n : ℕ) (α c h : ℝ) (O : Seen m) : GridView m := O.image (Prod.map (spot n α c h) id)

/-- The move of a robot in a frame. -/
def OnFrame (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  ∃ α c, InFrame (O.card + 1) α c (pos own O) ∧
    ∃ z, GridStep σ (O.card + 1) (pal O) (view (O.card + 1) α c (own 1) O)
      (spot (O.card + 1) α c (own 1) own).1 z ∧ unit α c (own 1) t = (unfold (O.card + 1) z.1, z.2)

/-- **The third revision of the program**, as a relation between what a robot sees and its destination `t`. -/
def Step (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  Sel ((pal O).card ≤ 1 ∧ (AllRow own O ∨ AllCol own O)) (t = own)
    (Sel (Shared own O) (Spread σ own O t)
      (Sel ((pal O).card ≤ 1) (Rise own O t)
        (Sel (O.card = 3) (Four own O t)
          (Sel (AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O)) (Line own O t)
            (Sel (∃ α c, InFrame (O.card + 1) α c (pos own O)) (OnFrame σ own O t)
              (Rise own O t))))))

/-- The destination: the one that the rules give, or the own position if they do not give exactly one. -/
def worldDest (σ : ℝ) (own : P) (O : Seen m) : P := only own (Step σ own O)

/-- **SEPARATELINES with corrections, third revision** (our own program), for `separation/async`. -/
def program : ColouredProgram PlaneMultiplicity.none.level where
  dest _ v := worldDest 1 v.own v.others

/-- Before the first grid the rules are the rules of `Async/Program.lean`. -/
theorem step_early {σ : ℝ} {own : P} {O : Seen m}
    (h : Shared own O ∨ (pal O).card ≤ 1 ∨ O.card = 3 ∨
      (AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O))) (t : P) :
    Step σ own O t ↔ Async.Step σ own O t := by
  unfold Step Async.Step
  refine sel_congr Iff.rfl Iff.rfl ?_
  by_cases h2 : Shared own O
  · simp only [Sel, h2, true_and, not_true, false_and]
  by_cases h3 : (pal O).card ≤ 1
  · simp only [Sel, h3, true_and, not_true, false_and]
  by_cases h4 : O.card = 3
  · simp only [Sel, h4, true_and, not_true, false_and]
  have h5 := ((h.resolve_left h2).resolve_left h3).resolve_left h4
  refine sel_congr Iff.rfl Iff.rfl (sel_congr Iff.rfl Iff.rfl (sel_congr Iff.rfl Iff.rfl ?_))
  constructor <;> rintro (h' | h')
  · exact .inl h'
  · exact absurd h5 h'.1
  · exact .inl h'
  · exact absurd h5 h'.1

/-- Before the first grid the destination is the one of `Async/Program.lean`. -/
theorem worldDest_early {σ : ℝ} {own : P} {O : Seen m}
    (h : Shared own O ∨ (pal O).card ≤ 1 ∨ O.card = 3 ∨
      (AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O))) :
    worldDest σ own O = Async.worldDest σ own O :=
  congrArg (only own) (funext fun t => propext (step_early h t))

/-! ## P1, the reflection in grid units -/

theorem home_neg (n : ℕ) (u : ℝ) : home n (-u) = -home n u := by
  unfold home; rw [Real.sign_neg]; split_ifs <;> ring

theorem snap_mir (n : ℕ) (p : ℝ × ℝ) : snap n (mir p) = mir (snap n p) := by
  unfold snap
  simp only [mir_fst, mir_snd, home_neg, wide_neg, near_neg]
  split_ifs <;> rfl

theorem tidy_mir (n : ℕ) (Q : GridView m) : tidy n (mirV Q) = mirV (tidy n Q) := by
  unfold tidy mirV
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun q _ => Prod.ext (snap_mir n q.1) rfl

theorem onePattern_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) :
    OnePattern n K (mirV Q) Ξ ↔ OnePattern n K Q Ξ := by
  unfold OnePattern Lone
  simp only [pattern_mir, all_mirV, mir_fst, foll_neg, off_mir]

theorem reading_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) :
    Reading n K (mirV Q) Ξ ↔ Reading n K Q Ξ := by
  unfold Reading; simp only [onePattern_mir, legit_mir]

theorem lowerOff_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) (c : Fin m) :
    LowerOff n K (mirV Q) Ξ c ↔ LowerOff n K Q Ξ c := by
  unfold LowerOff
  rw [ex_neg]
  simp only [ex_mirV, mir_fst, mir_snd, base_neg, near_neg]

theorem settled_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) (c : Fin m) :
    Settled n K (mirV Q) Ξ c ↔ Settled n K Q Ξ c := by
  unfold Settled
  rw [all_neg]
  simp only [all_mirV, mir_fst, mir_snd, base_neg, near_neg, foll_neg, right_mir, neg_inj]

theorem reply_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (c : Fin m) (Ξ : ℝ)
    (t : ℝ × ℝ) : Reply n K (mirV Q) (-u) c Ξ (mir t) ↔ Reply n K Q u c Ξ t := by
  have e1 : (∃ b, Needs n K (mirV Q) Ξ (-u) c b) ↔ ∃ b, Needs n K Q Ξ u c b := by
    rw [ex_neg]; simp only [needs_mir]
  have e2 : (∃ b, Needs n K (mirV Q) Ξ (-u) c b ∧ Own b (-u)) ↔ ∃ b, Needs n K Q Ξ u c b ∧ Own b u := by
    rw [ex_neg]; simp only [needs_mir, own_neg]
  unfold Reply
  rw [e1, e2]
  simp only [legit_mir, lowerOff_mir, settled_mir, mk_neg, mir_inj]

theorem followerStep_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    FollowerStep n K (mirV Q) (-u) (mir t) ↔ FollowerStep n K Q u t := by
  have e : mir t = (-u, 0) ↔ t = (u, 0) := by rw [mk_neg, mir_inj]
  unfold FollowerStep
  rw [tidy_mir]
  refine sel_congr ?_ (sel_congr ?_ (Two.heed_mir ..) e) (sel_congr (Two.away_mir ..) e
    (sel_congr ?_ ?_ e))
  · rw [ex_mir]; simp only [obey_mir]
  · rw [ex_mir]; simp only [Two.heed_mir]
  · simp only [insert_mirV, reading_mir]
  · simp only [insert_mirV, reading_mir, reply_mir]

theorem outside_neg (b u : ℝ) : Outside (-b) (-u) ↔ Outside b u := by
  have h : -Real.sign b * (-u - -b) = Real.sign b * (u - b) := by ring
  unfold Outside
  simp only [neg_eq_zero, Real.sign_neg, abs_neg, h]

theorem outAt_mir (n : ℕ) (b : ℝ) (l : (ℝ × ℝ) × Fin m) :
    OutAt n (-b) (mir l.1, l.2) ↔ OutAt n b l := by
  unfold OutAt
  rw [ex_neg]
  simp only [mir_fst, base_neg, wide_neg, outside_neg, ne_eq, neg_inj]

theorem level_mir (n : ℕ) (Q : GridView m) : Level n (mirV Q) ↔ Level n Q := by
  unfold Level; simp only [all_mirV, mir_fst, mir_snd, foll_neg]

theorem top_mir (n : ℕ) (Q : GridView m) (v : ℝ) : Top n (mirV Q) v ↔ Top n Q v := by
  unfold Top; simp only [all_mirV, ex_mirV, mir_fst, mir_snd, foll_neg]

theorem breaks_mir (n : ℕ) (Q : GridView m) (b u : ℝ) :
    Breaks n (mirV Q) (-b) (-u) ↔ Breaks n Q b u := by
  unfold Breaks; simp only [tidy_mir, level_mir, ex_mirV, outside_neg, outAt_mir]

theorem breakMove_mir (σ : ℝ) (n : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    BreakMove σ n (mirV Q) (-b) (-u) (mir t) ↔ BreakMove (-σ) n Q b u t := by
  have h1 : -b + outward σ (-b) (-u) / 2 = -(b + outward (-σ) b u / 2) := by
    rw [outward_neg]; ring
  have h2 : -b + outward σ (-b) (-u) * (2 / 5) = -(b + outward (-σ) b u * (2 / 5)) := by
    rw [outward_neg]; ring
  unfold BreakMove BreakAt
  rw [h1, h2]
  simp only [tidy_mir, top_mir, ex_mirV, all_mirV, other_mir, outAt_mir, outside_neg, mir_snd,
    mk_neg, mir_inj, abs_neg_sub_neg']

theorem otherLive_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b Ξ : ℝ) :
    OtherLive n K (mirV Q) (-b) Ξ ↔ OtherLive n K Q b Ξ := by
  unfold OtherLive
  rw [ex_neg]
  simp only [ex_mirV, mir_fst, base_neg, near_neg, Two.live_mir, ne_eq, neg_inj]

theorem join_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) :
    Join n K (mirV Q) (-b) (-u) Ξ ↔ Join n K Q b u Ξ := by
  unfold Join; rw [otherLive_mir, mk_neg, sideOK_mir]

theorem absent_mir (n : ℕ) (Q : GridView m) (b : ℝ) : Absent n (mirV Q) (-b) ↔ Absent n Q b := by
  unfold Absent
  rw [ex_neg]
  simp only [ex_mirV, all_mirV, mir_fst, base_neg, near_neg, foll_neg, ne_eq, neg_inj]

theorem callStep_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) (t : ℝ × ℝ) :
    CallStep n K (mirV Q) (-b) (-u) Ξ (mir t) ↔ CallStep n K Q b u Ξ t := by
  unfold CallStep
  simp only [absent_mir, called_mir, mk_neg, mir_inj, ne_eq, neg_inj]

theorem servable_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) :
    Servable n K (mirV Q) Ξ ↔ Servable n K Q Ξ := by
  unfold Servable; simp only [all_mirV, ex_mirV, mir_fst, foll_neg, good_mir, right_mir]

theorem ready_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) :
    Ready n K (mirV Q) (-b) (-u) Ξ ↔ Ready n K Q b u Ξ := by
  unfold Ready
  rw [tidy_mir, mk_neg, sideOK_mir, all_neg]
  simp only [all_mirV, mir_fst, base_neg, wide_neg, sideOK_mir, ne_eq, neg_inj]

theorem leaderStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ)
    (t : ℝ × ℝ) :
    LeaderStep σ n K (mirV Q) (-b) (-u) (mir t) ↔ LeaderStep (-σ) n K Q b u t := by
  unfold LeaderStep
  simp only [tidy_mir, breaks_mir, breakMove_mir, otherLive_mir, join_mir, reading_mir, legit_mir,
    callStep_mir, servable_mir, ready_mir, signalStep_mir]
  simp only [mk_neg, Two.live_mir, mir_inj]

/-- **P1 in grid units**: the rules commute with the reflection, which exchanges the sides. -/
theorem gridStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    GridStep σ n K (mirV Q) (-u) (mir t) ↔ GridStep (-σ) n K Q u t := by
  unfold GridStep
  refine sel_congr (inner_neg ..) (followerStep_mir ..) ?_
  rw [ex_neg]
  simp only [base_neg, wide_neg, leaderStep_mir]

/-! ## P1, the changes of coordinates with a common vertical axis -/

theorem fcol_neg (n i : ℕ) (v : ℝ) :
    FCol n i (-v) ↔ Sel (Base n (-((i : ℝ) - half n))) (Wide v (-((i : ℝ) - half n)))
      (v = -((i : ℝ) - half n)) := by
  unfold FCol
  refine sel_congr (base_neg ..).symm ?_ neg_eq_iff_eq_neg
  rw [← wide_neg, neg_neg]

section axis

variable (g : AxisMap)

theorem isFrame_map (n : ℕ) (α c : ℝ) (own : P) (O : Seen m) :
    IsFrame n (g.s * α) (g.a + g.ε * g.s * c) (pos (g.f own) (g.map O)) ↔
      IsFrame n α c (pos own O) := by
  unfold IsFrame
  rw [mul_pos_iff_of_pos_left g.hs]
  refine and_congr Iff.rfl ?_
  simp only [g.ex_pos, g.x_unit]
  rcases g.hε with h | h <;> rw [h]
  · simp only [one_mul]
  · simp only [neg_one_mul, fold_neg, fcol_neg]
    exact AxisMap.all_column (p := fun d => ∃ q ∈ pos own O, Sel (Base n d)
      (Wide (fold n ((q 0 - c) / α)) d) (fold n ((q 0 - c) / α) = d)) n

theorem broken_map (n : ℕ) (α c : ℝ) (own : P) (O : Seen m) :
    Broken n (g.s * α) (g.a + g.ε * g.s * c) (pos (g.f own) (g.map O)) ↔
      Broken n α c (pos own O) := by
  unfold Broken
  simp only [g.all_pos, g.x_unit, g.y_le]
  refine forall₂_congr fun p _ => ?_
  rcases g.hε with h | h <;> rw [h]
  · simp only [one_mul]
  · rw [all_neg]
    simp only [neg_one_mul, fold_neg, base_neg, wide_neg, abs_neg_sub_neg']

theorem inFrame_map (n : ℕ) (α c : ℝ) (own : P) (O : Seen m) :
    InFrame n (g.s * α) (g.a + g.ε * g.s * c) (pos (g.f own) (g.map O)) ↔
      InFrame n α c (pos own O) :=
  and_congr (isFrame_map ..) (not_congr (broken_map ..))

theorem onFrame_map (σ : ℝ) (own : P) (O : Seen m) (t : P) :
    OnFrame σ (g.f own) (g.map O) (g.f t) ↔ OnFrame (σ * g.ε) own O t := by
  unfold OnFrame
  rw [g.card_map, g.pal_map, g.ex_spacing]
  refine exists_congr fun α => ?_
  rw [g.ex_line]
  refine exists_congr fun c => and_congr (inFrame_map ..) ?_
  generalize O.card + 1 = n
  have ht : unit (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.f t) =
      (g.ε * (unit α c (own 1) t).1, (unit α c (own 1) t).2) :=
    Prod.ext (g.x_unit α c t) (g.y_unit α t own)
  rw [ht]
  rcases g.hε with h | h
  · have hu : ∀ p, spot n (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.f p) =
        spot n α c (own 1) p := fun p =>
      Prod.ext (by show fold n _ = fold n _; rw [g.x_unit, h, one_mul]) (g.y_unit α p own)
    have hv : view n (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.map O) =
        view n α c (own 1) O := by
      unfold view AxisMap.map
      rw [Finset.image_image]
      exact Finset.image_congr fun q _ => Prod.ext (hu q.1) rfl
    rw [hu, hv, h, one_mul, mul_one]
  · have hu : ∀ p, spot n (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.f p) =
        mir (spot n α c (own 1) p) := fun p =>
      Prod.ext (by show fold n _ = -fold n _; rw [g.x_unit, h, neg_one_mul, fold_neg])
        (g.y_unit α p own)
    have hv : view n (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.map O) =
        mirV (view n α c (own 1) O) := by
      unfold view AxisMap.map mirV
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun q _ => Prod.ext (hu q.1) rfl
    rw [hu, hv, ex_mir]
    refine exists_congr fun z => and_congr ?_ ?_
    · rw [mir_fst, gridStep_mir, h, mul_neg_one]
    · rw [h, mir_fst, mir_snd, unfold_neg, neg_one_mul, Prod.ext_iff, Prod.ext_iff]
      simp only [neg_inj]

/-- **P1, the relation**: the rules commute with every change of coordinates that keeps the vertical axis;
a reflection only exchanges the preferred sides `σ`. -/
theorem step_map (σ : ℝ) (own : P) (O : Seen m) (t : P) :
    Step σ (g.f own) (g.map O) (g.f t) ↔ Step (σ * g.ε) own O t := by
  unfold Step
  rw [g.card_map, g.pal_map]
  refine sel_congr (and_congr Iff.rfl (or_congr (g.allRow_map ..) (g.allCol_map ..)))
    g.inj.eq_iff
    (sel_congr (g.shared_map ..) (g.spread_map ..) (sel_congr Iff.rfl (g.rise_map ..)
      (sel_congr Iff.rfl (g.four_map ..) (sel_congr (and_congr (g.allRow_map ..) (not_congr ?_))
        (g.line_map ..) (sel_congr ?_ (onFrame_map ..) (g.rise_map ..))))))
  · rw [g.ex_spacing]
    refine exists_congr fun α => ?_
    rw [g.ex_line]
    exact exists_congr fun c => g.equi_map ..
  · rw [g.ex_spacing]
    refine exists_congr fun α => ?_
    rw [g.ex_line]
    exact exists_congr fun c => inFrame_map ..

theorem worldDest_map (σ : ℝ) (own : P) (O : Seen m) :
    worldDest σ (g.f own) (g.map O) = g.f (worldDest (σ * g.ε) own O) := by
  by_cases h : ∃! t, Step (σ * g.ε) own O t
  · obtain ⟨t, ht, hu⟩ := h
    rw [show worldDest (σ * g.ε) own O = t from only_eq ht hu]
    refine only_eq ((step_map ..).2 ht) fun t' ht' => ?_
    obtain ⟨z, rfl⟩ := g.surj t'
    rw [hu z ((step_map ..).1 ht')]
  · have h' : ¬ ∃! t, Step σ (g.f own) (g.map O) t := by
      rintro ⟨t', ht', hu⟩
      obtain ⟨z, rfl⟩ := g.surj t'
      exact h ⟨z, (step_map ..).1 ht', fun y hy => g.inj (hu _ ((step_map ..).2 hy))⟩
    rw [worldDest, worldDest, only, only, dite_eq_right h, dite_eq_right h']

end axis

/-- **P1 for one frame**: the destination that the program computes in a one-axis frame `F` is,
in the plane, `worldDest` of the true positions; only the robot's own right is left of the frame. -/
theorem program_frame (F : Frame) (hF : F.similarity ∈ Common.Plane.oneAxisFrames) (own : P)
    (O : Seen m) :
    F.toGlobal (worldDest 1 (F.toLocal own) (O.image (Prod.map F.toLocal id))) =
      worldDest (F.R 0 0) own O := by
  exact MobilityMatters.Survey.Separation.Shared.program_frame_of_map worldDest F own O
    (worldDest_map (AxisMap.ofFrame F hF) (m := m) 1 own O)

/-- **P1 in the model** `modelAt δ`: under every frame of the axes, the computed destination of
robot `i` is `worldDest` of the configuration of its *Look*. -/
theorem program_look (δ : ℝ) {n : ℕ} (adv : PlaneAdv n) (cfg : Fin n → P × Fin m) (i : Fin n)
    (hF : FramesOk (framesValue (axesAt δ).frames) adv) :
    (adv.frames i).toGlobal (program.dest m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i))) =
      worldDest ((adv.frames i).R 0 0) (cfg i).1 (othersOf cfg i) := by
  exact MobilityMatters.Survey.Separation.Shared.program_look_of_dest worldDest δ adv cfg i
    (othersOf cfg i) rfl
    (program_frame (adv.frames i) (hF i) (cfg i).1 (othersOf cfg i))

/-! ## What a robot sees of a frame -/

/-- What the rules need to know of the other robots `Q` of a frame, seen by the robot at `u`. -/
structure Facts (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) : Prop where
  n5 : 5 ≤ n
  col : ∀ q ∈ Q, ∃ i < n, FCol n i q.1.1
  colu : ∃ i < n, FCol n i u
  inj : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ i, FCol n i q.1.1 → FCol n i q'.1.1 → q = q'
  full : ∀ i < n, FCol n i u ∨ ∃ q ∈ Q, FCol n i q.1.1
  colour : ∀ q ∈ Q, q.2 ∈ K

theorem home_of_wide {n : ℕ} (hn : 5 ≤ n) {u b : ℝ} (hb : Base n b) (hw : Wide u b) :
    home n u = b := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < half n := by unfold half; linarith
  have h1 : 2 ≤ half n := by unfold half; linarith
  unfold home
  by_cases ho : Odd n
  · rw [ite_eq_left ho, (base_odd ho).1 hb]
  · rw [ite_eq_right ho]
    rcases (base_even ho).1 hb with rfl | rfl
    · rw [wide_half h0] at hw
      rw [Real.sign_of_pos (by linarith [hw.1]), one_mul]
    · rw [wide_neg_half h0] at hw
      rw [Real.sign_of_neg (by linarith [hw.1]), neg_one_mul]

/-- A robot that is moved by `snap` stands at a base. -/
theorem home_base {n : ℕ} {u : ℝ} (h : ¬ Near u (home n u)) : Base n (home n u) := by
  unfold home at h ⊢
  by_cases ho : Odd n
  · rw [ite_eq_left ho]; exact (base_odd ho).2 rfl
  · rw [ite_eq_right ho] at h ⊢
    rw [base_even ho]
    rcases lt_trichotomy u 0 with hu | hu | hu
    · rw [Real.sign_of_neg hu]; right; ring
    · exfalso; apply h
      rw [hu, Real.sign_zero, zero_mul]; unfold Near; norm_num
    · rw [Real.sign_of_pos hu]; left; ring

/-- If all leaders are near their bases, `tidy` changes nothing. -/
theorem tidy_eq {n : ℕ} {Q : GridView m}
    (h : ∀ q ∈ Q, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b) : tidy n Q = Q := by
  unfold tidy
  rw [Finset.image_congr (g := id) fun q hq => ?_, Finset.image_id]
  refine Prod.ext ?_ rfl
  show snap n q.1 = q.1
  unfold snap
  exact ite_eq_right fun ⟨h1, h2⟩ => h2 (h q hq _ (home_base h2) h1)

theorem snap_col {n i : ℕ} (hn : 5 ≤ n) {p : ℝ × ℝ} (h : FCol n i p.1) :
    Col n i (snap n p).1 := by
  unfold snap
  rcases h with ⟨hb, hw⟩ | ⟨hb, e⟩
  · rw [home_of_wide hn hb hw]
    split_ifs with hs
    · exact .inl ⟨hb, by unfold Near; rw [sub_self, abs_zero]; norm_num⟩
    · exact .inl ⟨hb, not_not.1 fun hx => hs ⟨hw, hx⟩⟩
  · split_ifs with hs
    · exact (inner_of_fcol hn hb (.inr ⟨hb, e⟩) _ (home_base hs.2) hs.1).elim
    · exact .inr ⟨hb, e⟩

theorem fcol_of_snap {n i : ℕ} {p : ℝ × ℝ} (hn : 5 ≤ n) (hp : ∃ j < n, FCol n j p.1)
    (h : Col n i (snap n p).1) : FCol n i p.1 := by
  obtain ⟨j, -, hj⟩ := hp
  rwa [(snap_col hn hj).index h.near] at hj

namespace Facts

variable {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b : ℝ}

/-- The tidied view is a view of a grid, so the lemmas of `Async/Order.lean` apply to it. -/
theorem grid (h : Facts n K Q u) {u' : ℝ} (hu : ∀ i, FCol n i u → Col n i u') :
    GridFacts n K (tidy n Q) u' := by
  refine ⟨h.n5, ?_, ?_, ?_, fun i hi => ?_⟩
  · intro q hq
    obtain ⟨q₀, h₀, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨i, hi, hc⟩ := h.col q₀ h₀
    exact ⟨i, hi, snap_col h.n5 hc⟩
  · obtain ⟨i, hi, hc⟩ := h.colu
    exact ⟨i, hi, hu i hc⟩
  · intro q hq q' hq' i hc hc'
    obtain ⟨q₀, h₀, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨q₁, h₁, rfl⟩ := Finset.mem_image.1 hq'
    rw [h.inj q₀ h₀ q₁ h₁ i (fcol_of_snap h.n5 (h.col q₀ h₀) hc)
      (fcol_of_snap h.n5 (h.col q₁ h₁) hc')]
  · rcases h.full i hi with hc | ⟨q, hq, hc⟩
    · exact .inl (hu i hc)
    · exact .inr ⟨_, Finset.mem_image_of_mem _ hq, snap_col h.n5 hc⟩

theorem gridFoll (h : Facts n K Q u) (hu : Inner n u) : GridFacts n K (tidy n Q) u :=
  h.grid fun i hc => by
    rcases hc with ⟨hb, hw⟩ | hc
    · exact absurd hw (hu _ hb)
    · exact .inr hc

theorem gridLead (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b) : GridFacts n K (tidy n Q) b :=
  h.grid fun i hc => by
    obtain ⟨j, -, rfl, hj⟩ := fcol_of_wide h.n5 hb hw
    rw [hc.index h.n5 hj]
    exact .inl ⟨hb, by unfold Near; rw [sub_self, abs_zero]; norm_num⟩

theorem tidy_colour (h : Facts n K Q u) {q : (ℝ × ℝ) × Fin m} (hq : q ∈ tidy n Q) : q.2 ∈ K := by
  obtain ⟨q₀, h₀, rfl⟩ := Finset.mem_image.1 hq
  exact h.colour q₀ h₀

/-- There is at most one other leader. -/
theorem other_unique (h : Facts n K Q u) (hb : Base n b) {l l' : (ℝ × ℝ) × Fin m}
    (hl : l ∈ Q) (hl' : l' ∈ Q) (h1 : OutAt n b l) (h2 : OutAt n b l') : l = l' := by
  obtain ⟨a, ha, hab, hw, -⟩ := h1
  obtain ⟨a', ha', hab', hw', -⟩ := h2
  obtain rfl := base_third hb ha ha' hab hab'
  obtain ⟨j, -, rfl, hc⟩ := fcol_of_wide h.n5 ha hw
  exact h.inj l hl l' hl' j hc (.inl ⟨ha, hw'⟩)

end Facts

/-! ## Exactly one destination per case, in grid units -/

section unique

variable {σ : ℝ} {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b : ℝ}

theorem reading_unique {Ξ Ξ' : ℝ} (h : Reading n K Q Ξ) (h' : Reading n K Q Ξ') : Ξ = Ξ' := by
  obtain ⟨p, l, x⟩ := h
  obtain ⟨p', l', x'⟩ := h'
  have hl : Legit n K Q Ξ ↔ Legit n K Q Ξ' := by
    constructor
    · intro g; rcases l' with l' | l'
      · exact l'
      · exact absurd g (l' Ξ p)
    · intro g; rcases l with l | l
      · exact l
      · exact absurd g (l Ξ' p')
  exact le_antisymm (x' Ξ p hl.2) (x Ξ' p' hl.1)

/-- **A follower has one reading**, whatever colour it takes for its own. -/
theorem reading_colour (h : GridFacts n K Q u) (hu : Foll n u) {c c' : Fin m} (hc : c ∈ K)
    (hc' : c' ∈ K) {Ξ Ξ' : ℝ} (hF : Reading n K (insert ((u, 0), c) Q) Ξ)
    (hF' : Reading n K (insert ((u, 0), c') Q) Ξ') : c = c' ∧ Ξ = Ξ' := by
  obtain ⟨j, hj, hjf⟩ := h.other_follower
  have key : ∀ {c c' : Fin m} {Ξ Ξ' : ℝ}, Reading n K (insert ((u, 0), c) Q) Ξ →
      Reading n K (insert ((u, 0), c') Q) Ξ' → ¬ rk K c < rk K c' := by
    intro c c' Ξ Ξ' hF hF' hlt
    have hlt' : (rk K c : ℝ) + 1 ≤ rk K c' := by exact_mod_cast hlt
    have hall := hF.1.1.2.1
    have hall' := hF'.1.1.2.1
    have s1 := abs_le.1 (hall _ (Finset.mem_insert_self _ _) hu).1
    have s2 := abs_le.1 (hall' _ (Finset.mem_insert_self _ _) hu).1
    have hfar : ∀ q ∈ Q, Foll n q.1.1 → Right K Ξ q → False := by
      intro q hq hqf hr
      have r2 := abs_le.1 (hall' q (Finset.mem_insert_of_mem hq) hqf).1
      unfold Right at hr
      unfold off row at s1 s2 r2
      unfold row at hr
      simp only at s1 s2
      linarith [s1.1, s1.2, s2.1, s2.2, r2.1, r2.2]
    obtain ⟨q, hq, hqf, hr⟩ := hF.1.1.1
    rcases Finset.mem_insert.1 hq with rfl | hq
    · have r1 := abs_le.1 (hall j (Finset.mem_insert_of_mem hj) hjf).1
      have r2 := abs_le.1 (hall' j (Finset.mem_insert_of_mem hj) hjf).1
      unfold Right row at hr
      unfold off row at s2 r1 r2
      simp only at hr s2
      linarith [s2.1, s2.2, r1.1, r1.2, r2.1, r2.2]
    · exact hfar q hq hqf hr
  have hcc : c = c' := rk_inj hc hc' (le_antisymm (not_lt.1 (key hF' hF)) (not_lt.1 (key hF hF')))
  subst hcc
  exact ⟨rfl, reading_unique hF hF'⟩

theorem reply_unique {c : Fin m} {Ξ : ℝ} : AtMostOne (Reply n K Q u c Ξ) :=
  sel_unique (fun _ => eq_unique) fun _ => sel_unique (fun _ => sel_unique
    (fun _ => sel_unique (fun _ => eq_unique) fun _ => eq_unique) fun _ => eq_unique)
    fun _ => eq_unique

theorem reply_exists (c : Fin m) (Ξ : ℝ) : ∃ t, Reply n K Q u c Ξ t :=
  sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists (fun _ => sel_exists
    (fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩)
    fun _ => ⟨_, rfl⟩

theorem followerStep_unique (h : Facts n K Q u) (hu : Inner n u) :
    AtMostOne (FollowerStep n K Q u) := by
  have hg := h.gridFoll hu
  refine sel_unique (fun _ => sel_unique (fun _ _ _ h1 h2 => obey_unique hg h1.obey h2.obey)
    fun _ => eq_unique) fun _ => sel_unique (fun _ => eq_unique) fun _ =>
      sel_unique ?_ fun _ => eq_unique
  rintro - t t' ⟨c, hc, Ξ, h1, h2⟩ ⟨c', hc', Ξ', h1', h2'⟩
  obtain ⟨rfl, rfl⟩ := reading_colour hg hu.foll hc hc' h1 h1'
  exact reply_unique t t' h2 h2'

/-- **A follower has a destination in every case**: there is no robot that only waits by default. -/
theorem followerStep_exists : ∃ t, FollowerStep n K Q u t := by
  refine sel_exists (fun _ => sel_exists id fun _ => ⟨_, rfl⟩) fun _ =>
    sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists ?_ fun _ => ⟨_, rfl⟩
  rintro ⟨c, hc, Ξ, h⟩
  obtain ⟨t, ht⟩ := reply_exists (n := n) (K := K) (u := u) (Q := insert ((u, 0), c) (tidy n Q)) c Ξ
  exact ⟨t, c, hc, Ξ, h, ht⟩

/-- The `Ξ` under which a leader can serve is unique. -/
theorem sideOK_one (h : GridFacts n K Q b) (hb : Base n b) {Ξ Ξ' : ℝ}
    (hs : SideOK n K Q b (u, 0) Ξ) (hs' : SideOK n K Q b (u, 0) Ξ') : Ξ = Ξ' := by
  obtain ⟨a0, a1⟩ := sideOK_height hs
  obtain ⟨b0, b1⟩ := sideOK_height hs'
  simp only at a0 a1 b0 b1
  obtain ⟨q, hq, hf, ho⟩ := h.served hb (by unfold Near; rw [sub_self, abs_zero]; norm_num)
  have k0 : (0 : ℝ) ≤ rk K q.2 := Nat.cast_nonneg _
  rcases hs.1 q hq hf ho with e | e <;> rcases hs'.1 q hq hf ho with e' | e'
  · rw [← e, ← e']
  · unfold Right row at e'; linarith
  · unfold Right row at e; linarith
  · unfold Right row at e e'; linarith

/-- The `Ξ` of the signalling phase is unique. -/
theorem servable_unique {Ξ Ξ' : ℝ} (hs : Servable n K Q Ξ) (hs' : Servable n K Q Ξ') : Ξ = Ξ' := by
  have key : ∀ {Ξ Ξ' : ℝ}, Servable n K Q Ξ → Servable n K Q Ξ' → ¬ Ξ < Ξ' := by
    rintro Ξ Ξ' h ⟨h', q, hq, hf, hr⟩ hlt
    have e := (h' q hq hf).resolve_right hr
    have k0 : (0 : ℝ) ≤ rk K q.2 := Nat.cast_nonneg _
    rcases h.1 q hq hf with e' | e'
    · linarith
    · unfold Right row at e'; linarith
  exact le_antisymm (not_lt.1 (key hs' hs)) (not_lt.1 (key hs hs'))

/-- The rule SIGNAL gives at most one destination, wherever the leader is. -/
theorem signalStep_unique (hσ : σ = 1 ∨ σ = -1) {Ξ : ℝ} (h : GridFacts n K Q b) (hb : Base n b) :
    AtMostOne (SignalStep σ n K Q b u Ξ) := by
  refine sel_unique (fun _ => sel_unique (fun _ t t' => ?_) fun _ => eq_unique)
    (fun _ => sel_unique (fun _ t t' => ?_) fun _ => eq_unique)
  · rintro ⟨q, hq, hd, hf, rfl⟩ ⟨q', hq', hd', hf', rfl⟩
    rw [h.abs_unique hq hq' (before_eq hσ (hf q' hq' hd') (hf' q hq hd))]
  · rintro ⟨q, hq, hd, ⟨s, hs, e1, e2⟩, rfl⟩ ⟨q', hq', hd', ⟨s', hs', e1', e2'⟩, rfl⟩
    have hne : ∀ q : (ℝ × ℝ) × Fin m, Todo n K b Ξ q → q.1.1 ≠ b := fun q hd e =>
      hd.1 b hb (by unfold Near; rw [e]; norm_num)
    have c1 := sig_circle (n := n) (κ := K.card) (Ξ := Ξ) (k := rk K q.2) (hne q hd)
    have c2 := sig_circle (n := n) (κ := K.card) (Ξ := Ξ) (k := rk K q'.2) (hne q' hd')
    unfold sigOf at e1 e2 e1' e2' ⊢
    generalize sig n K.card b Ξ q.1.1 (rk K q.2) = p at *
    generalize sig n K.card b Ξ q'.1.1 (rk K q'.2) = p' at *
    have a1 : (u - b) ^ 2 + (0 - Ξ) ^ 2 = s ^ 2 / 9 := by
      rw [e1, e2]; linear_combination s ^ 2 * c1
    have a2 : (u - b) ^ 2 + (0 - Ξ) ^ 2 = s' ^ 2 / 9 := by
      rw [e1', e2']; linear_combination s' ^ 2 * c2
    have hss : s = s' := by
      have : s ^ 2 = s' ^ 2 := by linarith
      exact (sq_eq_sq₀ hs.le hs'.le).1 this
    subst hss
    rw [e1] at e1'
    rw [e2] at e2'
    have f1 := mul_left_cancel₀ hs.ne' e1'
    have f2 := mul_left_cancel₀ hs.ne' e2'
    exact Prod.ext (by linarith) (by linarith)

theorem signalStep_exists (Ξ : ℝ) : ∃ t, SignalStep σ n K Q b u Ξ t := by
  refine sel_exists (fun _ => sel_exists ?_ fun _ => ⟨_, rfl⟩)
    fun _ => sel_exists ?_ fun _ => ⟨_, rfl⟩
  · rintro ⟨q, hq, hd⟩
    obtain ⟨a, ha, hf⟩ := exists_first (Q.filter (Todo n K b Ξ))
      ⟨q, Finset.mem_filter.2 ⟨hq, hd⟩⟩ (Before σ b)
      (fun a b' => lex_total (fun x => |x - b|) (fun x => σ * x) a.1.1 b'.1.1)
      (fun a b' c => lex_trans (fun x => |x - b|) (fun x => σ * x) a.1.1 b'.1.1 c.1.1)
    rw [Finset.mem_filter] at ha
    exact ⟨_, a, ha.1, ha.2, fun q' hq' hd' => hf q' (Finset.mem_filter.2 ⟨hq', hd'⟩), rfl⟩
  · rintro ⟨q, hq, hd, hr⟩
    exact ⟨_, q, hq, hd, hr, rfl⟩

theorem breakMove_unique (h : Facts n K Q u) (hb : Base n b) : AtMostOne (BreakMove σ n Q b u) := by
  rintro t t' ⟨v, ⟨⟨q, hq, hf, e⟩, hv⟩, h1⟩ ⟨v', ⟨⟨q', hq', hf', e'⟩, hv'⟩, h2⟩
  obtain rfl : v = v' := le_antisymm (e ▸ hv' q hq hf) (e' ▸ hv q' hq' hf')
  have key : AtMostOne (BreakAt σ n Q b u v) := by
    refine sel_unique (fun _ => eq_unique) fun _ => sel_unique (fun _ => eq_unique) fun _ =>
      sel_unique ?_ fun _ => sel_unique (fun _ => eq_unique) fun _ => eq_unique
    rintro - t t' ⟨l, hl, ho, rfl⟩ ⟨l', hl', ho', rfl⟩
    rw [h.other_unique hb hl hl' ho.1 ho'.1]
  exact key t t' h1 h2

theorem breakMove_exists (h : GridFacts n K (tidy n Q) b) : ∃ t, BreakMove σ n Q b u t := by
  obtain ⟨q, hq, hf⟩ := h.other_follower
  obtain ⟨a, ha, hm⟩ := ((tidy n Q).filter fun q => Foll n q.1.1).exists_max_image (fun q => q.1.2)
    ⟨q, Finset.mem_filter.2 ⟨hq, hf⟩⟩
  rw [Finset.mem_filter] at ha
  obtain ⟨t, ht⟩ : ∃ t, BreakAt σ n Q b u a.1.2 t := by
    refine sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ =>
      sel_exists ?_ fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩
    rintro ⟨l, hl, ho⟩
    exact ⟨_, l, hl, ho, rfl⟩
  exact ⟨t, _, ⟨⟨a, ha.1, ha.2, rfl⟩, fun q' hq' hf' => hm q' (Finset.mem_filter.2 ⟨hq', hf'⟩)⟩, ht⟩

theorem callStep_unique {Ξ : ℝ} : AtMostOne (CallStep n K Q b u Ξ) := by
  refine sel_unique (fun _ => eq_unique) fun _ => sel_unique ?_ fun _ =>
    sel_unique (fun _ => eq_unique) fun _ => eq_unique
  rintro hk t t' ⟨k, h1, rfl⟩ ⟨k', h1', rfl⟩
  rw [hk.unique h1 h1']

theorem callStep_exists (Ξ : ℝ) : ∃ t, CallStep n K Q b u Ξ t := by
  refine sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists ?_ fun _ =>
    sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩
  rintro ⟨k, hk, -⟩
  exact ⟨_, k, hk, rfl⟩

theorem leaderStep_unique (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) (hb : Base n b)
    (hw : Wide u b) : AtMostOne (LeaderStep σ n K Q b u) := by
  have hg := h.gridLead hb hw
  refine sel_unique (fun _ => eq_unique) fun _ => sel_unique (fun _ => breakMove_unique h hb) fun _ =>
    sel_unique (fun _ => sel_unique ?_ fun _ => eq_unique) fun _ => sel_unique ?_ fun _ =>
      sel_unique ?_ fun _ => breakMove_unique h hb
  · rintro - t t' ⟨Ξ, h1, h2⟩ ⟨Ξ', h1', h2'⟩
    obtain rfl := sideOK_one hg hb h1.2 h1'.2
    exact signalStep_unique hσ hg hb _ _ h2 h2'
  · rintro - t t' ⟨Ξ, h1, h2⟩ ⟨Ξ', h1', h2'⟩
    obtain rfl := reading_unique h1.1 h1'.1
    exact callStep_unique _ _ h2 h2'
  · rintro - t t' ⟨Ξ, h1, h2⟩ ⟨Ξ', h1', h2'⟩
    obtain rfl := servable_unique h1 h1'
    exact sel_unique (fun _ => signalStep_unique hσ hg hb) (fun _ => eq_unique) t t' h2 h2'

theorem leaderStep_exists (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b) :
    ∃ t, LeaderStep σ n K Q b u t := by
  have hg := h.gridLead hb hw
  refine sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists (fun _ => breakMove_exists hg) fun _ =>
    sel_exists (fun _ => sel_exists ?_ fun _ => ⟨_, rfl⟩) fun _ => sel_exists ?_ fun _ =>
      sel_exists ?_ fun _ => breakMove_exists hg
  · rintro ⟨Ξ, h1⟩
    obtain ⟨t, ht⟩ := signalStep_exists (σ := σ) (n := n) (K := K) (Q := tidy n Q) (b := b) (u := u) Ξ
    exact ⟨t, Ξ, h1, ht⟩
  · rintro ⟨Ξ, h1⟩
    obtain ⟨t, ht⟩ := callStep_exists (n := n) (K := K) (Q := tidy n Q) (b := b) (u := u) Ξ
    exact ⟨t, Ξ, h1, ht⟩
  · rintro ⟨-, Ξ, h1⟩
    obtain ⟨t, ht⟩ := sel_exists (A := Ready n K Q b u Ξ)
      (X := SignalStep σ n K (tidy n Q) b u Ξ) (Y := fun t => t = (b, Ξ))
      (fun _ => signalStep_exists Ξ) fun _ => ⟨_, rfl⟩
    exact ⟨t, Ξ, h1, ht⟩

/-- **The grid rules give exactly one destination.** -/
theorem gridStep_existsUnique (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) :
    ∃! t, GridStep σ n K Q u t := by
  have huniq : AtMostOne (GridStep σ n K Q u) := by
    refine sel_unique (fun hu => followerStep_unique h hu) (fun _ t t' => ?_)
    rintro ⟨b, hb, hw, h1⟩ ⟨b', hb', hw', h2⟩
    obtain rfl := wide_unique h.n5 hb hb' hw hw'
    exact leaderStep_unique hσ h hb hw _ _ h1 h2
  have hex : ∃ t, GridStep σ n K Q u t := by
    refine sel_exists (fun _ => followerStep_exists) fun hu => ?_
    unfold Inner at hu
    push Not at hu
    obtain ⟨b, hb, hw⟩ := hu
    obtain ⟨t, ht⟩ := leaderStep_exists (σ := σ) h hb hw
    exact ⟨t, b, hb, hw, ht⟩
  obtain ⟨t, ht⟩ := hex
  exact ⟨t, ht, fun t' ht' => huniq _ _ ht' ht⟩

/-! ### Every move stays in the cell of the robot -/

/-- A follower of a frame moves only vertically. -/
theorem followerStep_vertical {t : ℝ × ℝ} (h : FollowerStep n K Q u t) : t.1 = u := by
  rcases h with ⟨-, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, c, -, Ξ, -, h⟩ | ⟨-, rfl⟩⟩⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h; rfl
  · rfl
  · rfl
  · rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩⟩ <;> rfl
  · rfl

/-- A signal point is less than `1/3` from the base column. -/
theorem sig_near (hb : Base n b) {q : (ℝ × ℝ) × Fin m} {Ξ : ℝ} (hq : OnCol n q.1.1)
    (hc : q.2 ∈ K) (hd : Todo n K b Ξ q) : Near (sigOf n K b Ξ q).1 b := by
  obtain ⟨i, s, hi, hin, hs, e⟩ := col_offset hb hq hd.2.1 hd.1
  obtain ⟨p, p'⟩ := theta_mem hi hin (rk_pos hc) (rk_le K q.2)
  have hsin := Real.sin_pos_of_pos_of_lt_pi p (by linarith [Real.pi_pos])
  have hsq := Real.sin_sq_add_cos_sq (theta n K.card i (rk K q.2))
  have hcos : |Real.cos (theta n K.card i (rk K q.2))| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith
  have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  unfold Near sigOf
  rw [e, sig_eval n K.card b Ξ _ hi hs]
  show |b + s * (Real.cos (theta n K.card i (rk K q.2)) / 3) - b| < 1 / 3
  rw [add_sub_cancel_left, abs_mul, hs', one_mul, abs_div, show |(3 : ℝ)| = 3 by norm_num]
  linarith

theorem wide_out (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Wide (b + outward σ b u * x) b := by
  unfold Wide outward
  by_cases hb : b = 0
  · rw [ite_eq_left hb, ite_eq_left hb, hb, zero_add, abs_mul, abs_of_nonneg h0]
    have : |if u = 0 then σ else Real.sign u| ≤ 1 := by
      split_ifs
      · rcases hσ with rfl | rfl <;> norm_num
      · rcases Real.sign_apply_eq u with e | e | e <;> rw [e] <;> norm_num
    nlinarith
  · rw [ite_eq_right hb, ite_eq_right hb, add_sub_cancel_left, ← mul_assoc]
    rcases sign_cases hb with e | e <;> rw [e] <;> constructor <;> linarith

/-- **A leader's destination is in its own cell**, whatever rule applies. -/
theorem leaderStep_cell (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b)
    {t : ℝ × ℝ} (ht : LeaderStep σ n K Q b u t) : Wide t.1 b := by
  have hg := h.gridLead hb hw
  have hz : Wide b b := wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)
  have brk : ∀ {t : ℝ × ℝ}, BreakMove σ n Q b u t → Wide t.1 b := by
    rintro t ⟨v, -, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, l, -, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩⟩⟩
    · show Wide (b + outward σ b u / 2) b
      rw [div_eq_mul_inv]
      exact wide_out hσ (by norm_num) (by norm_num)
    · exact wide_out hσ (by norm_num) (by norm_num)
    all_goals exact hw
  have sg : ∀ {Ξ : ℝ} {t : ℝ × ℝ}, SignalStep σ n K (tidy n Q) b u Ξ t → Wide t.1 b := by
    have key : ∀ {Ξ : ℝ}, ∀ q ∈ tidy n Q, Todo n K b Ξ q → Wide (sigOf n K b Ξ q).1 b := by
      intro Ξ q hq hd
      obtain ⟨i, hi, hc⟩ := hg.col q hq
      exact wide_of_near (sig_near hb ⟨i, hi, (hc.foll hd.1).1⟩ (h.tidy_colour hq) hd)
    rintro Ξ t (⟨-, ⟨-, q, hq, hd, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, q, hq, hd, -, rfl⟩ | ⟨-, rfl⟩⟩)
    · exact key q hq hd
    · exact hw
    · exact key q hq hd
    · exact hz
  rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, ⟨-, Ξ, -, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, Ξ, -, ht⟩ |
    ⟨-, ⟨-, Ξ, -, ⟨-, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, ht⟩⟩⟩⟩⟩
  · exact hw
  · exact brk ht
  · exact sg ht
  · exact hw
  · rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, k, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩
    · exact hz
    · exact hz
    · exact hz
    · exact hw
  · exact sg ht
  · exact hz
  · exact brk ht

/-- **Every destination of the grid rules is in the cell of the robot** (in folded units). -/
theorem gridStep_cell (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) {i : ℕ} (hi : FCol n i u) {t : ℝ × ℝ}
    (ht : GridStep σ n K Q u t) : FCol n i t.1 := by
  rcases ht with ⟨-, ht⟩ | ⟨-, b, hb, hw, ht⟩
  · rwa [followerStep_vertical ht]
  · obtain ⟨j, -, rfl, hj⟩ := fcol_of_wide h.n5 hb hw
    rw [hi.index h.n5 hj]
    exact .inl ⟨hb, leaderStep_cell hσ h hb hw ht⟩

end unique

/-! ## One destination per case, in the plane -/

section plane

variable {own : P} {c₀ : Fin m} {O : Seen m}

/-- The robots of a frame by the index of their cell. -/
theorem frame_index {S : Finset P} (h5 : 5 ≤ S.card) {α c : ℝ} (hg : IsFrame S.card α c S) :
    ∃ f : Fin S.card → P, (∀ i, f i ∈ S) ∧ (∀ p ∈ S, ∃ i, f i = p) ∧
      ∀ i : Fin S.card, FCol S.card i (fold S.card ((f i 0 - c) / α)) := by
  have h' : ∀ i : Fin S.card, ∃ p ∈ S, FCol S.card i (fold S.card ((p 0 - c) / α)) :=
    fun i => hg.2 i i.isLt
  choose f hf hc using h'
  have hinj : Function.Injective f := fun i j e => by
    have h1 := hc i
    rw [e] at h1
    exact Fin.ext (h1.index h5 (hc j))
  have himg : Finset.univ.image f = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp; exact hf i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨f, hf, fun p hp => ?_, hc⟩
  rw [← himg] at hp
  obtain ⟨i, -, e⟩ := Finset.mem_image.1 hp
  exact ⟨i, e⟩

/-- For even `n` the end robots stand exactly on the end columns: they fix `α` and `c`. -/
theorem frame_ends {S : Finset P} (h5 : 5 ≤ S.card) (ho : ¬ Odd S.card) {α c : ℝ}
    (hg : IsFrame S.card α c S) :
    (∃ p ∈ S, p 0 = c + α * half S.card) ∧ (∃ p ∈ S, p 0 = c - α * half S.card) ∧
      ∀ p ∈ S, c - α * half S.card ≤ p 0 ∧ p 0 ≤ c + α * half S.card := by
  obtain ⟨f, hf, hfs, hc⟩ := frame_index h5 hg
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
  have hkr : (S.card : ℝ) = k + k := by exact_mod_cast hk
  have hr : (5 : ℝ) ≤ S.card := by exact_mod_cast h5
  have hh : half S.card = ((S.card : ℝ) - 1) / 2 := rfl
  have hα := hg.1
  refine ⟨⟨f ⟨k, by omega⟩, hf _, ?_⟩, ⟨f ⟨k - 1, by omega⟩, hf _, ?_⟩, fun p hp => ?_⟩
  · rcases fcol_even h5 ho (by omega) (hc ⟨k, by omega⟩) with
      ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨-, -, e⟩
    · simp only at a; omega
    · simp only at a; omega
    · simp only at a; omega
    · rw [div_eq_iff hα.ne'] at e
      simp only at e
      rw [hh]; linear_combination e + (α / 2) * hkr
  · rcases fcol_even h5 ho (by omega) (hc ⟨k - 1, by omega⟩) with
      ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, -, e⟩ | ⟨a, -⟩
    · simp only at a; omega
    · simp only at a; omega
    · rw [div_eq_iff hα.ne'] at e
      simp only at e
      rw [Nat.cast_sub (by omega)] at e
      push_cast at e
      rw [hh]; linear_combination e + (α / 2) * hkr
    · simp only at a; omega
  · obtain ⟨i, rfl⟩ := hfs p hp
    have key : -half S.card ≤ (f i 0 - c) / α ∧ (f i 0 - c) / α ≤ half S.card := by
      have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      rw [hh]
      rcases fcol_even h5 ho i.isLt (hc i) with
        ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩
      · constructor <;> linarith
      · constructor <;> linarith
      · have b2 : 2 * ((i : ℕ) : ℝ) + 2 ≤ S.card := by exact_mod_cast (show 2 * (i : ℕ) + 2 ≤ S.card by omega)
        rw [e]; constructor <;> linarith
      · have a' : (S.card : ℝ) ≤ 2 * (i : ℕ) := by exact_mod_cast a
        have b' : ((i : ℕ) : ℝ) + 2 ≤ S.card := by exact_mod_cast b
        rw [e]; constructor <;> linarith
    rw [le_div_iff₀ hα, div_le_iff₀ hα] at key
    constructor <;> linarith [key.1, key.2]

/-- The spacing and the line of symmetry of a frame of at least five robots are unique. -/
theorem frame_unique {S : Finset P} (h5 : 5 ≤ S.card) {α c α' c' : ℝ}
    (hg : IsFrame S.card α c S) (hg' : IsFrame S.card α' c' S) : α = α' ∧ c = c' := by
  by_cases ho : Odd S.card
  · refine Revised.frame_unique h5 ⟨hg.1, fun i hi => ?_⟩ ⟨hg'.1, fun i hi => ?_⟩
    · obtain ⟨p, hp, h⟩ := hg.2 i hi
      rw [fold_odd ho] at h; exact ⟨p, hp, h⟩
    · obtain ⟨p, hp, h⟩ := hg'.2 i hi
      rw [fold_odd ho] at h; exact ⟨p, hp, h⟩
  · obtain ⟨⟨p, hp, e1⟩, ⟨q, hq, e2⟩, hb⟩ := frame_ends h5 ho hg
    obtain ⟨⟨p', hp', e1'⟩, ⟨q', hq', e2'⟩, hb'⟩ := frame_ends h5 ho hg'
    have a1 := (hb' p hp).2
    have a2 := (hb p' hp').2
    have a3 := (hb' q hq).1
    have a4 := (hb q' hq').1
    have hh : 0 < half S.card := by
      have : (5 : ℝ) ≤ S.card := by exact_mod_cast h5
      unfold half; linarith
    have hs : α * half S.card = α' * half S.card := by linarith
    have hα := mul_right_cancel₀ hh.ne' hs
    exact ⟨hα, by linarith⟩

/-- What the robot sees of a frame, in folded grid units. -/
theorem facts (h : Scene own c₀ O) (h5 : 5 ≤ O.card + 1) {α c : ℝ}
    (hg : IsFrame (O.card + 1) α c (pos own O)) :
    Facts (O.card + 1) (pal O) (view (O.card + 1) α c (own 1) O)
      (spot (O.card + 1) α c (own 1) own).1 := by
  have hg0 := hg
  have h50 := h5
  rw [← h.card_pos] at hg h5
  obtain ⟨f, hf, hfs, hc⟩ := frame_index h5 hg
  have hcard : ∀ (i : ℕ) (v : ℝ), FCol (pos own O).card i (fold (pos own O).card v) →
      FCol (O.card + 1) i (fold (O.card + 1) v) := fun i v hv => by rwa [h.card_pos] at hv
  have hx : ∀ p ∈ pos own O, ∃ i : Fin (pos own O).card, f i = p ∧
      FCol (O.card + 1) i (fold (O.card + 1) ((p 0 - c) / α)) := by
    intro p hp
    obtain ⟨i, rfl⟩ := hfs p hp
    exact ⟨i, rfl, hcard _ _ (hc i)⟩
  have hlt : ∀ i : Fin (pos own O).card, (i : ℕ) < O.card + 1 := fun i =>
    i.isLt.trans_eq h.card_pos
  refine ⟨h50, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨i, -, hi⟩ := hx z.1 (mem_pos hz)
    exact ⟨i, hlt i, hi⟩
  · obtain ⟨i, -, hi⟩ := hx own own_mem
    exact ⟨i, hlt i, hi⟩
  · intro q hq q' hq' i hi hi'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hq'
    obtain ⟨j, e, hj⟩ := hx z.1 (mem_pos hz)
    obtain ⟨j', e', hj'⟩ := hx z'.1 (mem_pos hz')
    have a1 := FCol.index h50 hi hj
    have a2 := FCol.index h50 hi' hj'
    have : j = j' := Fin.ext (a1.symm.trans a2)
    rw [h.inj z hz z' hz' (by rw [← e, ← e', this])]
  · intro i hi
    obtain ⟨p, hp, hpc⟩ := hg0.2 i hi
    rcases of_mem_pos hp with rfl | ⟨q, hq, rfl⟩
    · exact .inl hpc
    · exact .inr ⟨(spot (O.card + 1) α c (own 1) q.1, q.2), Finset.mem_image_of_mem _ hq, hpc⟩
  · intro q hq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_image_of_mem _ hz

/-- **One destination per case, always.**  In every configuration of distinct positions of a world of the
model the third revision gives exactly one destination. -/
theorem step_existsUnique {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) :
    ∃! t, Step σ own O t := by
  have sel : ∀ {A : Prop} {X Y : P → Prop}, (A → ∃! t, X t) → (¬ A → ∃! t, Y t) →
      ∃! t, Sel A (X t) (Y t) := by
    intro A X Y hx hy
    by_cases a : A
    · simpa [Sel, a] using hx a
    · simpa [Sel, a] using hy a
  refine sel (fun _ => existsUnique_eq) fun _ => sel (fun _ => spread_existsUnique hσ h) fun h2 =>
    sel (fun _ => rise_existsUnique) fun h3 => sel (fun h4 => four_existsUnique h h3 h4) fun h4 =>
      sel (fun _ => line_existsUnique h h2) fun _ => sel ?_ fun _ => rise_existsUnique
  rintro ⟨α, c, hg⟩
  have hn : 5 ≤ O.card + 1 := by have := h.three_le h3; omega
  obtain ⟨z, hz, hu⟩ := gridStep_existsUnique hσ (facts h hn hg.1)
  obtain ⟨t, ht⟩ := unit_surj (c := c) (v := own 1) hg.1.1 (unfold (O.card + 1) z.1, z.2)
  refine ⟨t, ⟨α, c, hg, z, hz, ht⟩, ?_⟩
  rintro t' ⟨α', c', hg', z', hz', ht'⟩
  have hg1 := hg.1
  have hg2 := hg'.1
  rw [← h.card_pos] at hg1 hg2 hn
  obtain ⟨rfl, rfl⟩ := frame_unique hn hg1 hg2
  obtain rfl := hu z' hz'
  exact unit_inj hg.1.1 (ht'.trans ht.symm)

/-- **At most one destination.** -/
theorem step_unique {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) {t t' : P}
    (ht : Step σ own O t) (ht' : Step σ own O t') : t = t' :=
  (step_existsUnique hσ h).unique ht ht'

/-- `worldDest` is always the destination of the rules, never a default. -/
theorem worldDest_spec {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) :
    Step σ own O (worldDest σ own O) := by
  obtain ⟨t, ht, hu⟩ := step_existsUnique hσ h
  rwa [show worldDest σ own O = t from only_eq ht hu]

/-- **In a frame the destination is in the cell of the robot**, in the plane. -/
theorem worldDest_cell {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) (h3 : 5 ≤ O.card + 1)
    {α c : ℝ} (hg : IsFrame (O.card + 1) α c (pos own O)) (ht : OnFrame σ own O (worldDest σ own O))
    {i : ℕ} (hin : i < O.card + 1) (hi : FCol (O.card + 1) i (fold (O.card + 1) ((own 0 - c) / α))) :
    FCol (O.card + 1) i (fold (O.card + 1) ((worldDest σ own O 0 - c) / α)) := by
  obtain ⟨α', c', hg', z, hz, e⟩ := ht
  have hg1 := hg
  have hg2 := hg'.1
  rw [← h.card_pos] at hg1 hg2
  obtain ⟨rfl, rfl⟩ := frame_unique (by rwa [h.card_pos]) hg1 hg2
  have hc := gridStep_cell hσ (facts h h3 hg) hi hz
  have e0 : (worldDest σ own O 0 - c) / α = unfold (O.card + 1) z.1 := congrArg Prod.fst e
  rw [e0, fold_unfold h3 hin hc]
  exact hc

end plane

/-! ## P4 carries over -/

section transit

variable {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b Ξ : ℝ} {c : Fin m}

/-- **P4 for the third revision** (p. 188).  At every moment of the signalling phase (`Serving`, with the
leaders on the inner sides of their bases) a *Look* of a follower of colour `c` gives its own position or its
right row.  A *Look* of a leader gives a point of its closed lower half disc, unless all followers have one
colour and stand on `Ξ`; then the followers are read as already sorted. -/
def P4_transit : Prop := ∀ (m n : ℕ) (σ : ℝ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ)
  (c : Fin m) (Ξ : ℝ) (t : ℝ × ℝ), ((u, 0), c) ∉ Q → Serving n K (insert ((u, 0), c) Q) Ξ →
  (∀ l ∈ insert (((u, 0) : ℝ × ℝ), c) Q, ∀ b, Base n b → Near l.1.1 b → ¬ Outside b l.1.1) →
  GridStep σ n K Q u t →
    (Foll n u → t = (u, 0) ∨ t = (u, row Ξ (rk K c))) ∧
    ∀ b, Base n b → Near u b →
      ((∀ q ∈ Q, Foll n q.1.1 → q.1.2 = Ξ) ∧
        ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → Foll n q'.1.1 → q.2 = q'.2) ∨
      (t.2 ≤ Ξ ∧ |t.1 - b| ^ 2 + (t.2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2)

/-- A signal point is strictly below `Ξ`. -/
theorem sig_below {κ k : ℕ} {v : ℝ} (hb : Base n b) (hv : OnCol n v) (ho : Own b v)
    (hf : Foll n v) (h1 : 1 ≤ k) (h2 : k ≤ κ) : (sig n κ b Ξ v k).2 < Ξ := by
  obtain ⟨i, s, hi, hin, hs, rfl⟩ := col_offset hb hv ho hf
  obtain ⟨p, q⟩ := theta_mem hi hin h1 h2
  have hsin := Real.sin_pos_of_pos_of_lt_pi p (by linarith [Real.pi_pos])
  rw [sig_eval n κ b Ξ k hi hs]
  show Ξ - Real.sin (theta n κ i k) / 3 < Ξ
  linarith

theorem p4_follower (h : Serving n K (insert ((u, 0), c) Q) Ξ) (hT : tidy n Q = Q)
    (htight : Tight n (pts Q u)) (hf : Foll n u) {t : ℝ × ℝ} (ht : FollowerStep n K Q u t) :
    t = (u, 0) ∨ t = (u, row Ξ (rk K c)) := by
  have hself := Finset.mem_insert_self (((u, 0) : ℝ × ℝ), c) Q
  have hin : ∀ q ∈ Q, q ∈ insert (((u, 0) : ℝ × ℝ), c) Q := fun q hq => Finset.mem_insert_of_mem hq
  unfold FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨ho, ⟨-, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨ha, ⟨-, c', hc', Ξ', hR, hS⟩ | ⟨-, rfl⟩⟩⟩
  · exact h.follower_dest hf (.inr ⟨not_not.2 htight, .inl ⟨ho, ht.obey⟩⟩)
  · exact .inl rfl
  · exact .inl rfl
  · -- all leaders are exactly on their base columns, so nobody is in transit
    have hgood : ∀ q ∈ insert (((u, 0) : ℝ × ℝ), c) Q, Foll n q.1.1 → Good K Ξ q := by
      intro q hq hqf
      by_contra hg
      obtain ⟨b, hb, ho, l, hl, hln, hs, -⟩ := h.transit hq hqf hg
      have hlQ : l ∈ Q := (Finset.mem_insert.1 hl).resolve_left fun e =>
        hf b hb (by rw [e] at hln; exact hln)
      have hlb : l.1.1 = b := by
        by_contra hne
        exact ha ⟨b, hb, l, hlQ, wide_of_near hln, hne⟩
      have e1 := (h.disc l hl b hb hln).2.2 hlb
      have e2 := sig_below (Ξ := Ξ) hb (h.onCol hq hqf) ho hqf hs.2.1 hs.2.2.1
      rw [← hs.1, e1] at e2
      exact lt_irrefl _ e2
    rcases hgood _ hself hf with h0 | h0
    · -- the robot waits on `Ξ`
      left
      have h0' : (0 : ℝ) = Ξ := h0
      have hgood' : ∀ q ∈ insert (((u, 0) : ℝ × ℝ), c') Q, Foll n q.1.1 → Good K 0 q := by
        intro q hq hqf
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact .inl rfl
        · rw [h0']; exact hgood q (hin q hq) hqf
      have hr : row Ξ' (rk K c') = 0 := by
        rcases pattern_of_good hgood' hR.1.1 with ⟨-, h'⟩ | ⟨r, h1, h'⟩
        · have h1 := h' _ (Finset.mem_insert_self _ _) hf
          have : (0 : ℝ) ≤ rk K c' := Nat.cast_nonneg _
          unfold Right row at h1
          simp only at h1
          linarith
        · rw [(h' _ (Finset.mem_insert_self _ _) hf).2]; exact h1.symm
      have hno : ¬ ∃ b, Needs n K (insert ((u, 0), c') Q) Ξ' u c' b := by
        rintro ⟨b, hb, -, l, hl, h1, -, h2⟩
        apply h2
        rw [hr]
        rcases Finset.mem_insert.1 hl with rfl | hl
        · rfl
        · rw [h0']
          exact (h.disc l (hin l hl) b hb (by unfold Near; rw [h1]; norm_num)).2.2 h1
      rcases hS with ⟨-, rfl⟩ | ⟨-, ⟨⟨hx, -⟩, -⟩ | ⟨-, rfl⟩⟩
      · rfl
      · exact absurd hx hno
      · rw [hr]
    · -- the robot is on its row: every reading contradicts the follower that is not served yet
      exfalso
      have hQ : ∀ q ∈ Q, Foll n q.1.1 → Good K Ξ q := fun q hq => hgood q (hin q hq)
      obtain ⟨j, hj⟩ : ∃ b, Base n b := by
        by_cases hn : Odd n
        · exact ⟨0, (base_odd hn).2 rfl⟩
        · exact ⟨half n, (base_even hn).2 (.inl rfl)⟩
      obtain ⟨r, hr, hrf, -, hne⟩ := h.served_ne hj u
      have hrQ := (Finset.mem_insert.1 hr).resolve_left fun e => hne (by rw [e])
      have hall := (served_reading hQ ⟨r, hrQ, hrf⟩ hf h0 hR.1.1).2.2
      obtain ⟨q, hq, hqf, hq'⟩ := h.todo
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hq' h0
      · exact hq' (hall q hq hqf)
  · exact .inl rfl

theorem p4_leader {σ : ℝ} (h : Serving n K (insert ((u, 0), c) Q) Ξ) (hT : tidy n Q = Q)
    (hout : ∀ l ∈ insert (((u, 0) : ℝ × ℝ), c) Q, ∀ b, Base n b → Near l.1.1 b → ¬ Outside b l.1.1)
    (hb : Base n b) (hu : Near u b) {t : ℝ × ℝ} (ht : LeaderStep σ n K Q b u t) :
    ((∀ q ∈ Q, Foll n q.1.1 → q.1.2 = Ξ) ∧
        ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → Foll n q'.1.1 → q.2 = q'.2) ∨
      (t.2 ≤ Ξ ∧ |t.1 - b| ^ 2 + (t.2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2) := by
  have hself := Finset.mem_insert_self (((u, 0) : ℝ × ℝ), c) Q
  have hin : ∀ q ∈ Q, q ∈ insert (((u, 0) : ℝ × ℝ), c) Q := fun q hq => Finset.mem_insert_of_mem hq
  obtain ⟨d1, d2, d3⟩ : 0 ≤ Ξ ∧ |u - b| ^ 2 + (0 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧ (u = b → 0 = Ξ) :=
    h.disc _ hself b hb hu
  have foQ : ∀ q ∈ insert (((u, 0) : ℝ × ℝ), c) Q, Foll n q.1.1 → q ∈ Q := fun q hq hf =>
    (Finset.mem_insert.1 hq).resolve_left fun e => hf b hb (by rw [e]; exact hu)
  have hstay : ((u, 0) : ℝ × ℝ).2 ≤ Ξ ∧
      |((u, 0) : ℝ × ℝ).1 - b| ^ 2 + (((u, 0) : ℝ × ℝ).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := ⟨d1, d2⟩
  have hbase : ((b, Ξ) : ℝ × ℝ).2 ≤ Ξ ∧
      |((b, Ξ) : ℝ × ℝ).1 - b| ^ 2 + (((b, Ξ) : ℝ × ℝ).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 :=
    ⟨le_rfl, by simp only [sub_self, abs_zero]; norm_num⟩
  -- a follower in transit has a live signal of its leader
  have act : ∀ q ∈ Q, Foll n q.1.1 → ¬ Good K Ξ q → ∃ b', Base n b' ∧ Own b' q.1.1 ∧
      ∃ l ∈ insert (((u, 0) : ℝ × ℝ), c) Q, Near l.1.1 b' ∧ Two.Live n K Q b' l.1 Ξ := by
    intro q hq hqf hg
    obtain ⟨g1, g2, b', hb', l, hl, hln, hs⟩ := (h.place q (hin q hq) hqf).resolve_left hg
    exact ⟨b', hb', hs.2.2.2.1, l, hl, hln, q, hq, _, ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, fun r hr => hs.2.2.2.2.2 r (hin r hr)⟩, g1, g2.le⟩
  have sigd : ∀ {t : ℝ × ℝ}, SignalStep σ n K Q b u Ξ t →
      t.2 ≤ Ξ ∧ |t.1 - b| ^ 2 + (t.2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := by
    have hsig : ∀ q ∈ Q, Todo n K b Ξ q → (sigOf n K b Ξ q).2 ≤ Ξ ∧
        |(sigOf n K b Ξ q).1 - b| ^ 2 + ((sigOf n K b Ξ q).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 :=
      fun q hq ht => sig_disc hb (h.onCol (hin q hq) ht.1) ht.2.1 ht.1
        (rk_pos (h.mem_colour (hin q hq))) (rk_le K _)
    rintro t (⟨-, ⟨-, q, hq, hqt, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, q, hq, hqt, -, rfl⟩ | ⟨-, rfl⟩⟩)
    · exact hsig q hq hqt
    · exact hstay
    · exact hsig q hq hqt
    · exact hbase
  unfold LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, rfl⟩ | ⟨hl0, ⟨⟨-, hB⟩, -⟩ | ⟨-, ht⟩⟩
  · exact .inr hstay
  · exfalso
    rcases hB with hB | ⟨l, hl, b', hb', -, hw, hB⟩
    · exact hout _ hself b hb hu hB
    · exact hout l (hin l hl) b' hb' (h.near_of_wide hb' (hin l hl) hw) hB
  have served : ∀ q ∈ Q, Foll n q.1.1 → Own b q.1.1 → Good K Ξ q := by
    intro q hq hqf ho
    by_contra hg
    obtain ⟨b', hb', ho', l, hl, hln, hact⟩ := act q hq hqf hg
    obtain rfl := own_unique hb hb' (h.onCol (hin q hq) hqf) ho ho'
    obtain rfl := h.leader_unique hb hl hself hln hu
    exact hl0 ⟨Ξ, hact⟩
  rcases ht with ⟨-, ⟨-, Ξ₁, hJ, ht⟩ | ⟨-, rfl⟩⟩ | ⟨hno, ht⟩
  · obtain ⟨r, hr, hrf, hro, -⟩ := h.served_ne hb 0
    obtain rfl : Ξ = Ξ₁ := sideOK_unique (foQ r hr hrf) (h.mem_colour hr) hrf hro
      ⟨served, d1, d2, d3⟩ hJ.2
    exact .inr (sigd ht)
  · exact .inr hstay
  -- now all followers are good
  have good : ∀ q ∈ Q, Foll n q.1.1 → Good K Ξ q := by
    intro q hq hqf
    by_contra hg
    obtain ⟨b', hb', ho', l, hl, hln, hact⟩ := act q hq hqf hg
    by_cases hbb : b' = b
    · subst hbb; exact hg (served q hq hqf ho')
    · refine hno ⟨Ξ, b', hb', hbb, l, (Finset.mem_insert.1 hl).resolve_left fun e => hbb ?_, hln, hact⟩
      refine wide_unique h.n5 hb' hb (wide_of_near hln) ?_
      rw [e]; exact wide_of_near hu
  have todo : ∃ q ∈ Q, Foll n q.1.1 ∧ ¬ Right K Ξ q := by
    obtain ⟨q, hq, hqf, hr⟩ := h.todo
    exact ⟨q, foQ q hq hqf, hqf, hr⟩
  have hsv : Servable n K Q Ξ := ⟨good, todo⟩
  -- a pattern can only be read if all followers stand on `Ξ` and have one colour
  have flat : ∀ Ξ', OnePattern n K Q Ξ' → ∃ r : ℕ, Ξ = row Ξ' r ∧
      ∀ q ∈ Q, Foll n q.1.1 → q.1.2 = Ξ ∧ rk K q.2 = r := by
    intro Ξ' hP
    refine (pattern_of_good good hP.1).resolve_left ?_
    rintro ⟨-, hall⟩
    obtain ⟨q, hq, hqf, hr⟩ := todo
    exact hr (hall q hq hqf)
  have alt : (∃ Ξ', Reading n K Q Ξ') → (∀ q ∈ Q, Foll n q.1.1 → q.1.2 = Ξ) ∧
      ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → Foll n q'.1.1 → q.2 = q'.2 := by
    rintro ⟨Ξ', hR⟩
    obtain ⟨r, -, hr⟩ := flat Ξ' hR.1
    exact ⟨fun q hq hqf => (hr q hq hqf).1, fun q hq q' hq' hf hf' =>
      rk_inj (h.mem_colour (hin q hq)) (h.mem_colour (hin q' hq'))
        ((hr q hq hf).2.trans (hr q' hq' hf').2.symm)⟩
  rcases ht with ⟨⟨Ξ', hR, -⟩, -⟩ | ⟨-, ⟨-, Ξ₂, hs₂, ht⟩ | ⟨hn, -⟩⟩
  · exact .inl (alt ⟨Ξ', hR⟩)
  · obtain rfl := servable_unique hsv hs₂
    rcases ht with ⟨-, ht⟩ | ⟨-, rfl⟩
    · exact .inr (sigd ht)
    · exact .inr hbase
  · by_cases hR : ∃ Ξ', Reading n K Q Ξ'
    · exact .inl (alt hR)
    · exact absurd ⟨hR, Ξ, hsv⟩ hn

/-- P4 carries over through the folded abscissae. -/
theorem p4_transit : P4_transit := by
  intro m n σ K Q u c Ξ t _ h hout ht
  have hself := Finset.mem_insert_self (((u, 0) : ℝ × ℝ), c) Q
  have near : ∀ q ∈ insert (((u, 0) : ℝ × ℝ), c) Q, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b :=
    fun q hq b hb hw => h.near_of_wide hb hq hw
  have hT : tidy n Q = Q := tidy_eq fun q hq => near q (Finset.mem_insert_of_mem hq)
  have tight : Tight n (pts Q u) := by
    intro p hp b' hb' hw
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact near _ hself b' hb' hw
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact near q (Finset.mem_insert_of_mem hq) b' hb' hw
  refine ⟨fun hf => ?_, fun b hb hu => ?_⟩
  · rcases ht with ⟨-, ht⟩ | ⟨-, b, hb, hw, -⟩
    · exact p4_follower h hT tight hf ht
    · exact (hf b hb (near _ hself b hb hw)).elim
  · rcases ht with ⟨hi, -⟩ | ⟨-, b', hb', hw, ht⟩
    · exact (hi b hb (wide_of_near hu)).elim
    obtain rfl := wide_unique h.n5 hb hb' (wide_of_near hu) hw
    exact p4_leader h hT hout hb hu ht

end transit

/-! ## Distinct columns within `n` epochs

The text of `Async/OrderTwo.lean` (task 6901) for the new program: rule A is unchanged. -/

section transfer

variable {n m : ℕ}

/-- The two programs compute the same in a *Look* in which two robots share an abscissa. -/
theorem dest_same {δ : ℝ} {adv : PlaneAdv n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {cfg : Fin n → P × Fin m} (hp : Function.Injective fun j => (cfg j).1)
    (hs : ∃ i j, i ≠ j ∧ (cfg i).1 0 = (cfg j).1 0) (i : Fin n) :
    program.dest m (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)) =
      Async.program.dest m
        (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)) := by
  have h1 := program_look δ adv cfg i hF
  have h2 := Async.program_look δ adv cfg i hF
  have hpos : ∀ k, (cfg k).1 ∈ pos (cfg i).1 (othersOf cfg i) := by
    intro k
    unfold pos
    by_cases hk : k = i
    · rw [hk]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨cfg k, Columns.mem_othersOf.2 ⟨k, hk, rfl⟩, rfl⟩)
  have hsh : Shared (cfg i).1 (othersOf cfg i) := by
    obtain ⟨a, b, hab, h⟩ := hs
    exact ⟨_, hpos a, _, hpos b, fun h' => hab (hp h'), h⟩
  rw [worldDest_early (.inl hsh), ← h2] at h1
  have := congrArg (adv.frames i).toLocal h1
  rwa [Frame.toLocal_toGlobal, Frame.toLocal_toGlobal] at this

variable {δ : ℝ} {w : SepWorld}

/-- The run of the old program with the same events and choices. -/
def oldRun (r : SepERun (axesAt δ) program w.1 w.junk) :
    SepERun (axesAt δ) Async.program w.1 w.junk := ⟨r.c₀, r.ev, r.adv⟩

theorem oldRun_kind (r : SepERun (axesAt δ) program w.1 w.junk) :
    ∀ t i, SameKind ((r.state t).phase i) (((oldRun r).state t).phase i)
  | 0, _ => trivial
  | t + 1, i => sameKind_run (oldRun_kind r t) (r.adv t) (r.ev t) i

theorem oldRun_looks (r : SepERun (axesAt δ) program w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Looks t i) : (oldRun r).Looks t i := by
  refine ⟨h.1, ?_⟩
  have := oldRun_kind r t i
  rw [h.2] at this
  cases h' : ((oldRun r).state t).phase i with
  | idle => rfl
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => rw [h'] at this; exact this.elim

theorem oldRun_completes (r : SepERun (axesAt δ) program w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Completes t i) : (oldRun r).Completes t i := by
  refine ⟨h.1, ?_⟩
  obtain ⟨y, hy⟩ := h.2
  have := oldRun_kind r t i
  rw [hy] at this
  cases h' : ((oldRun r).state t).phase i with
  | idle => rw [h'] at this; exact this.elim
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => exact ⟨y, rfl⟩

theorem oldRun_admitted {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) : EAdmitted (axesAt δ) w.1 (oldRun r) :=
  ⟨hr.1, fun i T => by
    obtain ⟨t, ht, h⟩ := hr.2.1 i T
    exact ⟨t, ht, oldRun_completes r h⟩, hr.2.2⟩

theorem oldRun_epochs {r : SepERun (axesAt δ) program w.1 w.junk} {T : ℕ} :
    ∀ {k s : ℕ}, r.EpochsBetween k s T → (oldRun r).EpochsBetween k s T
  | 0, _, h => h
  | _ + 1, _, ⟨u, hu, h⟩ => ⟨u, ⟨hu.1, fun i => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hu.2 i
      exact ⟨a, b, h1, h2, h3, oldRun_looks r h4, oldRun_completes r h5⟩⟩, oldRun_epochs h⟩
/-- As long as two robots share an abscissa, the two runs are in the same state. -/
theorem oldRun_state (hδ : 0 < δ) {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) :
    ∀ t, (∀ s < t, ∃ i j, i ≠ j ∧ r.posAt s i 0 = r.posAt s j 0) →
      (oldRun r).state t = r.state t ∧ ∀ i a cf, (r.state t).phase i = .looked a cf →
        FramesOk (framesValue (axesAt δ).frames) a ∧ (Function.Injective fun j => (cf j).1) ∧
          SharedIn fun j => (cf j).1
  := Shared.oldRunOf_state hδ hr h2 dest_same
/-- **P3 without "for ever"** (p. 187, repaired rule A), for the third revision: with at least two
colours, at some time within the first `n` epochs the abscissae are pairwise distinct. -/
theorem exists_distinct_columns (hδ : 0 < δ) {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hE : r.EpochsBetween w.1.n 0 T) : ∃ t ≤ T, Function.Injective (fun i => r.posAt t i 0) := by
  by_contra hcon
  have hT : ∀ t ≤ T, ∃ i j, i ≠ j ∧ r.posAt t i 0 = r.posAt t j 0 := by
    intro t ht
    by_contra hs
    refine hcon ⟨t, ht, fun i j hij => ?_⟩
    by_contra hne
    exact hs ⟨i, j, hne, hij⟩
  obtain ⟨t, ht, hi⟩ := Columns.exists_distinct_columns hδ (oldRun_admitted hr) h2 (oldRun_epochs hE)
  obtain ⟨i, j, hij, h⟩ := hT t ht
  refine hij (hi ?_)
  show Columns.placeOf ((oldRun r).state t) i 0 = Columns.placeOf ((oldRun r).state t) j 0
  rw [(oldRun_state hδ hr h2 t fun s hs => hT s (by omega)).1]
  exact h
end transfer

/-! ## The invariants and the statements for the follow-up tasks

A name with `P` is a proposition about the third revision.  All of them are STATED ONLY except P4. -/

section runs

variable {δ : ℝ} {w : SepWorld}

/-- The target of robot `i` at time `t`, for the third revision: also for a robot that has only looked. -/
def aimAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) (i : Fin w.1.n) : P :=
  Two.aimBy program (r.state t) i

/-- **The order of places and targets.**  Every robot, with its place and its target, is left of every robot
that stands right of it. -/
def Lanes {n : ℕ} (p g : Fin n → P) : Prop :=
  ∀ i j, p i 0 < p j 0 → max (p i 0) (g i 0) < min (p j 0) (g j 0)

/-- **The phase invariant of the frame.**  Every robot has one cell of the frame with spacing `α` and line of
symmetry `x = c`, and its place **and its target** are in this cell.  So an end robot and every other
follower have no sideways move left, and a leader has one only inside its own cell. -/
def Framed {n : ℕ} (α c : ℝ) (p g : Fin n → P) : Prop :=
  0 < α ∧ ∃ e : Fin n ≃ Fin n, ∀ i, FCol n (e i) (fold n ((p i 0 - c) / α)) ∧
    FCol n (e i) (fold n ((g i 0 - c) / α))

/-- The frame invariant gives the order of places and targets. -/
theorem Framed.lanes {n : ℕ} (hn : 5 ≤ n) {α c : ℝ} {p g : Fin n → P} (h : Framed α c p g) :
    Lanes p g := by
  obtain ⟨hα, e, he⟩ := h
  intro i j hij
  have hne : (e i : ℕ) ≠ e j := fun h' => by
    have : i = j := e.injective (Fin.ext h')
    rw [this] at hij; exact lt_irrefl _ hij
  have key : ∀ {x y : ℝ}, FCol n (e i) (fold n ((x - c) / α)) → FCol n (e j) (fold n ((y - c) / α)) →
      x < y := by
    intro x y hx hy
    have h0 : (p i 0 - c) / α < (p j 0 - c) / α := by
      rw [div_lt_div_iff_of_pos_right hα]; linarith
    have := cell_lt hn (e i).isLt (e j).isLt hne (he i).1 hx (he j).1 hy h0
    rw [div_lt_div_iff_of_pos_right hα] at this
    linarith
  exact max_lt (lt_min (key (he i).1 (he j).1) (key (he i).1 (he j).2))
    (lt_min (key (he i).2 (he j).1) (key (he i).2 (he j).2))

/-- **Task P2-a, before the frame**, STATED ONLY.  With distinct abscissae the order of places and targets
holds as long as the frame invariant has not been reached (and always for one colour and for `n ≤ 4`). -/
def P2_early : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) →
  (5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ s ≤ t, ∀ α c, ¬ Framed α c (r.posAt s) (aimAt r s)) → Lanes (r.posAt t) (aimAt r t)

/-- **Task P2-b, the frame stays**, STATED ONLY.  From the moment the frame invariant holds it holds for
ever, with the same `α` and `c`, also through a break and the row that follows it. -/
def P2_frame : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c s, Framed α c (r.posAt s) (aimAt r s) →
    ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t)

/-- **Task P2-c, the frame is entered with all targets in their cells**, STATED ONLY.  No outdated sideways
target is pending when the places become a frame.  P2 does not need it; P5 does. -/
def P2_enter : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t, IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) →
    Framed α c (r.posAt t) (aimAt r t)

/-- **Task P2-d, one colour**, STATED ONLY: robots of one colour never meet. -/
def P2_oneColour : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  (∀ i j, w.1.col i = w.1.col j) → ∀ t, Function.Injective (r.posAt t)

/-- The order of places and targets at every time with distinct abscissae.  It follows from P2-a and P2-b
(`lanes_of`). -/
def P2_lanes : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) → Lanes (r.posAt t) (aimAt r t)

/-- P2, first part: distinct abscissae keep their order for ever. -/
def P2_order : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) → ∀ t' ≥ t, ∀ i j,
    r.posAt t i 0 < r.posAt t j 0 → r.posAt t' i 0 < r.posAt t' j 0

/-- P2, second part: no two robots ever meet. -/
def P2_collision : Prop := CollisionFree program

/-- P3: distinct abscissae after `C n` epochs, and for ever.  `C` is chosen before `δ`: **it does not depend
on the minimum move** (the assembly gives `C = 1`). -/
def P3_columns : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ T, r.EpochsBetween (C * w.1.n) 0 T →
    ∀ t ≥ T, Function.Injective (fun i => r.posAt t i 0)

/-- The abscissae form the grid of the third revision: a frame in which every leader is less than `α/3` from
its base.  For even `n` the leaders are the two middle robots. -/
def IsGrid (n : ℕ) (α c : ℝ) (S : Finset P) : Prop :=
  0 < α ∧ ∀ i < n, ∃ p ∈ S, Col n i (fold n ((p 0 - c) / α))

/-- **Task P5-a**, STATED ONLY: from distinct columns to a frame that stays. -/
def P5_frame : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ s, (∀ t ≥ s, Function.Injective (fun i => r.posAt t i 0)) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    ∃ α c, ∀ t ≥ T, IsFrame w.1.n α c (Finset.univ.image (r.posAt t))

/-- **Task P5-b**, STATED ONLY: from a frame that stays to a grid that stays (no fair livelock, and the last
break ends). -/
def P5_settle : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ s α c,
  (∀ t ≥ s, IsFrame w.1.n α c (Finset.univ.image (r.posAt t))) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    ∀ t ≥ T, IsGrid w.1.n α c (Finset.univ.image (r.posAt t))

/-- P5 (task 6875): from any start to a grid that stays. -/
def P5_grid : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T →
    ∃ α c, ∀ t ≥ T, IsGrid w.1.n α c (Finset.univ.image (r.posAt t))

/-- P6 (task 6874), STATED ONLY: teams of at most four robots. -/
def P6_small : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n ≤ 4 →
  ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-- **Task P7-a**, STATED ONLY: at least five robots of one colour. -/
def P7_oneColour : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, 5 ≤ w.1.n →
  (∀ i j, w.1.col i = w.1.col j) →
  ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-- **Task P7-b, service and final phase**, STATED ONLY: on a grid that stays, the colours are separated and
nobody moves any more after `C` times `epochs` further epochs. -/
def P7_service : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ s α c,
  (∀ t ≥ s, IsGrid w.1.n α c (Finset.univ.image (r.posAt t))) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → asyncGoal.holdsFrom w.1.col r.posAt T

/-- P7 (task 6876): the third revision separates every world in the time of Theorem 2. -/
def P7_main : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld,
  (modelAt δ).Solves program w ∧
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-! ## The assembly: PROVED from the statements above -/

/-- P2-a and P2-b give the order of places and targets at every time. -/
theorem lanes_of (ha : P2_early) (hb : P2_frame) : P2_lanes := by
  intro δ hδ w r hr t hinj
  by_cases h : 5 ≤ w.1.n ∧ (∃ i j, w.1.col i ≠ w.1.col j) ∧
      ∃ s ≤ t, ∃ α c, Framed α c (r.posAt s) (aimAt r s)
  · obtain ⟨hn, h2, s, hs, α, c, hF⟩ := h
    exact (hb δ hδ w r hr hn h2 α c s hF t hs).lanes hn
  · exact ha δ hδ w r hr t hinj fun hn h2 s hs α c hF => h ⟨hn, h2, s, hs, α, c, hF⟩

variable {r : SepERun (axesAt δ) program w.1 w.junk}

theorem coloured_at (hr : EAdmitted (axesAt δ) w.1 r) : ∀ t, Columns.Coloured w.1.col (r.state t)
  | 0 => fun i => by
    show (r.c₀ i).1.2 = _ ∧ (r.c₀ i).2 = _
    rw [hr.1]; exact ⟨rfl, rfl⟩
  | t + 1 => (Two.run_casesBy program w.junk (r.state t) (coloured_at hr t) (r.adv t) (r.ev t)
      (r.state (t + 1)) rfl).1

/-- One event keeps the order if places and targets are in order. -/
theorem order_succ (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (h : Lanes (r.posAt t) (aimAt r t))
    {i j : Fin w.1.n} (hij : r.posAt t i 0 < r.posAt t j 0) :
    r.posAt (t + 1) i 0 < r.posAt (t + 1) j 0 := by
  have hcase := (Two.run_casesBy program w.junk (r.state t) (coloured_at hr t) (r.adv t) (r.ev t)
    (r.state (t + 1)) rfl).2
  change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
      r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧ _) at hcase
  rcases hcase with ⟨hp, -⟩ | ⟨k, q, hq, hp, -⟩ | ⟨k, -, hp, -⟩
  · rwa [hp]
  · have hq0 : min (r.posAt t k 0) (aimAt r t k 0) ≤ q 0 ∧ q 0 ≤ max (r.posAt t k 0) (aimAt r t k 0) := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
      have e : (a • r.posAt t k + b • aimAt r t k) 0 = a * r.posAt t k 0 + b * aimAt r t k 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [e]
      have m1 := min_le_left (r.posAt t k 0) (aimAt r t k 0)
      have m2 := min_le_right (r.posAt t k 0) (aimAt r t k 0)
      have m3 := le_max_left (r.posAt t k 0) (aimAt r t k 0)
      have m4 := le_max_right (r.posAt t k 0) (aimAt r t k 0)
      obtain rfl : a = 1 - b := by linarith
      constructor <;> nlinarith
    have hl := h i j hij
    rw [hp]
    by_cases hik : i = k
    · subst hik
      have hji : j ≠ i := fun e => by rw [e] at hij; exact lt_irrefl _ hij
      rw [Function.update_self, Function.update_of_ne hji]
      exact (hq0.2.trans_lt hl).trans_le (min_le_left _ _)
    · rw [Function.update_of_ne hik]
      by_cases hjk : j = k
      · subst hjk
        rw [Function.update_self]
        exact ((le_max_left _ _).trans_lt hl).trans_le hq0.1
      · rwa [Function.update_of_ne hjk]
  · rwa [hp]

/-- **P2, the order, from the order of places and targets.** -/
theorem order_of (h : P2_lanes) : P2_order := by
  intro δ hδ w r hr t hinj
  have key : ∀ d, Function.Injective (fun i => r.posAt (t + d) i 0) ∧
      ∀ i j, r.posAt t i 0 < r.posAt t j 0 → r.posAt (t + d) i 0 < r.posAt (t + d) j 0 := by
    intro d
    induction d with
    | zero => exact ⟨hinj, fun _ _ h => h⟩
    | succ d ih =>
      have hl := h δ hδ w r hr (t + d) ih.1
      have ho : ∀ i j, r.posAt t i 0 < r.posAt t j 0 →
          r.posAt (t + (d + 1)) i 0 < r.posAt (t + (d + 1)) j 0 :=
        fun i j hij => order_succ hr hl (ih.2 i j hij)
      refine ⟨fun i j e => ?_, ho⟩
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (hinj h) : r.posAt t i 0 ≠ r.posAt t j 0) with h' | h'
      · exact (ho i j h').ne e
      · exact (ho j i h').ne' e
  intro t' ht' i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht'
  exact (key d).2 i j hij

/-- P2, the order, in the form used below: distinct abscissae stay distinct. -/
theorem distinct_after (h : P2_order) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) {t t' : ℕ}
    (hinj : Function.Injective (fun i => r.posAt t i 0)) (ht : t ≤ t') :
    Function.Injective (fun i => r.posAt t' i 0) := by
  intro i j e
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hinj h) : r.posAt t i 0 ≠ r.posAt t j 0) with h' | h'
  · exact (h δ hδ w r hr t hinj t' ht i j h').ne e
  · exact (h δ hδ w r hr t hinj t' ht j i h').ne' e

/-- As long as two robots share an abscissa, nobody meets (rule A only). -/
theorem injective_of_shared (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hT : ∀ s ≤ t, ∃ i j, i ≠ j ∧ r.posAt s i 0 = r.posAt s j 0) :
    Function.Injective (r.posAt t) := by
  have hsame : ∀ s ≤ t, (oldRun r).state s = r.state s := fun s hs =>
    (oldRun_state hδ hr h2 s fun u hu => hT u (by omega)).1
  have hI := Columns.invAt_until hδ (oldRun_admitted hr) h2 (T := t) (fun s hs => by
    obtain ⟨i, j, hij, h⟩ := hT s hs
    refine ⟨i, j, hij, ?_⟩
    show Columns.placeOf ((oldRun r).state s) i 0 = Columns.placeOf ((oldRun r).state s) j 0
    rw [hsame s hs]; exact h) t le_rfl
  have h := hI.1.injective w.2.2.1
  have e : (oldRun r).posAt t = r.posAt t := by
    funext i
    show (((oldRun r).state t).conf i).1.1 = _
    rw [hsame t le_rfl]; rfl
  rwa [e] at h

/-- **P2, no collision, from the order and the case of one colour.** -/
theorem collision_of (h : P2_order) (h1 : P2_oneColour) : P2_collision := by
  intro δ hδ w r hr t
  by_cases h2 : ∃ i j, w.1.col i ≠ w.1.col j
  swap
  · push Not at h2
    exact h1 δ hδ w r hr h2 t
  by_cases hs : ∃ s ≤ t, Function.Injective (fun i => r.posAt s i 0)
  · obtain ⟨s, hs, hinj⟩ := hs
    exact fun i j e => distinct_after h hδ hr hinj hs (congrArg (fun p : P => p 0) e)
  · refine injective_of_shared hδ hr h2 fun s hs' => ?_
    by_contra hx
    refine hs ⟨s, hs', fun i j hij => ?_⟩
    by_contra hne
    exact hx ⟨i, j, hne, hij⟩

/-- **P3 from P2, with `C = 1`, for every minimum move.** -/
theorem columns_of (h : P2_order) : P3_columns := by
  refine ⟨1, fun δ hδ w r hr h2 T hE t ht => ?_⟩
  rw [one_mul] at hE
  obtain ⟨t0, ht0, hinj⟩ := exists_distinct_columns hδ hr h2 hE
  exact distinct_after h hδ hr hinj (by omega)

/-! ### Epochs -/

theorem epochs_add : ∀ (a : ℕ) {b s T : ℕ}, r.EpochsBetween (a + b) s T →
    ∃ u, r.EpochsBetween a s u ∧ r.EpochsBetween b u T
  | 0, b, s, T, h => ⟨s, le_refl s, by rwa [Nat.zero_add] at h⟩
  | a + 1, b, s, T, h => by
    rw [Nat.add_right_comm] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨u, h1, h2⟩ := epochs_add a h
    exact ⟨u, ⟨v, hv, h1⟩, h2⟩

theorem epochs_le : ∀ {a s T : ℕ}, r.EpochsBetween a s T → s ≤ T
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨_, hv, h⟩ => hv.1.trans (epochs_le h)

theorem epochs_later : ∀ {a s T T' : ℕ}, r.EpochsBetween a s T → T ≤ T' → r.EpochsBetween a s T'
  | 0, _, _, _, h, h' => le_trans h h'
  | _ + 1, _, _, _, ⟨v, hv, h⟩, h' => ⟨v, hv, epochs_later h h'⟩

theorem epochs_fewer {a a' s T : ℕ} (h : r.EpochsBetween a s T) (ha : a' ≤ a) :
    r.EpochsBetween a' s T := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨u, h1, h2⟩ := epochs_add a' h
  exact epochs_later h1 (epochs_le h2)

/-- A fair run has any number of epochs. -/
theorem epochs_exist (hf : r.Fair) : ∀ a s, ∃ T, r.EpochsBetween a s T
  | 0, s => ⟨s, le_refl s⟩
  | a + 1, s => by
    choose x y hx hxy hl hc using fun i => r.cycle_of_fair hf i s
    obtain ⟨T, hT⟩ := epochs_exist hf a (s + Finset.univ.sup fun i => y i + 1)
    refine ⟨T, _, ⟨Nat.le_add_right _ _, fun i => ⟨x i, y i, hx i, hxy i, ?_, hl i, hc i⟩⟩, hT⟩
    have : y i + 1 ≤ Finset.univ.sup fun i => y i + 1 :=
      Finset.le_sup (f := fun i => y i + 1) (Finset.mem_univ i)
    omega

/-- The bound of Theorem 2 is at least `n`, since two robots of a world are at different points. -/
theorem n_le_epochs (hδ : 0 < δ) (w : SepWorld) : w.1.n ≤ epochs δ w.1 := by
  unfold epochs
  refine Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => ?_)
  obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.1 h0
  rw [Nat.ceil_eq_zero, div_nonpos_iff] at h1 h2
  have a1 : height w.1 ≤ 0 := by rcases h1 with h | h <;> linarith [h.1, h.2]
  have a2 : width w.1 ≤ 0 := by rcases h2 with h | h <;> linarith [h.1, h.2]
  obtain ⟨j, hj, -⟩ := w.2.2.2 ⟨0, w.2.1⟩
  have key : ∀ k : Fin 2, (⨆ i, w.1.start i k) - (⨅ i, w.1.start i k) ≤ 0 →
      w.1.start j k = w.1.start ⟨0, w.2.1⟩ k := by
    intro k hk
    have b1 : ∀ i, w.1.start i k ≤ ⨆ i, w.1.start i k := fun i =>
      le_ciSup (Set.finite_range fun i => w.1.start i k).bddAbove i
    have b2 : ∀ i, (⨅ i, w.1.start i k) ≤ w.1.start i k := fun i =>
      ciInf_le (Set.finite_range fun i => w.1.start i k).bddBelow i
    linarith [b1 j, b2 j, b1 ⟨0, w.2.1⟩, b2 ⟨0, w.2.1⟩]
  exact hj (w.2.2.1 (AxisMap.ext_P (key 0 a2) (key 1 a1)))

/-- **P5 from P3, P5-a and P5-b** (the statement for task 6875). -/
theorem grid_of (h3 : P3_columns) (ha : P5_frame) (hb : P5_settle) : P5_grid := by
  obtain ⟨C₁, h3⟩ := h3
  obtain ⟨C₂, ha⟩ := ha
  obtain ⟨C₃, hb⟩ := hb
  refine ⟨C₁ + (C₂ + C₃), fun δ hδ w hn h2 r hr T hE => ?_⟩
  rw [add_mul, add_mul] at hE
  obtain ⟨s₁, e₁, hE⟩ := epochs_add _ hE
  obtain ⟨s₂, e₂, e₃⟩ := epochs_add _ hE
  have hd := h3 δ hδ w r hr h2 s₁ (epochs_fewer e₁ (Nat.mul_le_mul_left _ (n_le_epochs hδ w)))
  obtain ⟨α, c, hF⟩ := ha δ hδ w hn h2 r hr s₁ hd s₂ e₂
  exact ⟨α, c, hb δ hδ w hn h2 r hr s₂ α c hF T e₃⟩

/-- A time bound gives a solution, since an admitted run is fair. -/
theorem solves_of_time {b : ℕ} (h : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk b) :
    (modelAt δ).Solves program w := by
  intro r hr
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 b 0
  obtain ⟨a, ha, h1, h2⟩ := h r hr T hT
  exact ⟨a, ha, T, h1, h2⟩

/-- **P7 from P5, P6, P7-a and P7-b** (the statement for task 6876). -/
theorem main_of (h5 : P5_grid) (h6 : P6_small) (ha : P7_oneColour) (hb : P7_service) : P7_main := by
  obtain ⟨C₁, h5⟩ := h5
  obtain ⟨C₂, h6⟩ := h6
  obtain ⟨C₃, ha⟩ := ha
  obtain ⟨C₄, hb⟩ := hb
  refine ⟨C₂ + C₃ + (C₁ + C₄), fun δ hδ w => ?_⟩
  have key : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk
      ((C₂ + C₃ + (C₁ + C₄)) * epochs δ w.1) := by
    intro r hr T hE
    rcases Nat.lt_or_ge 4 w.1.n with hn | hn
    · by_cases h2 : ∃ i j, w.1.col i ≠ w.1.col j
      · have hE' := epochs_fewer hE (a' := C₁ * epochs δ w.1 + C₄ * epochs δ w.1) (by
          rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
        obtain ⟨s, e₁, e₂⟩ := epochs_add _ hE'
        obtain ⟨α, c, hG⟩ := h5 δ hδ w hn h2 r hr s e₁
        exact hb δ hδ w hn h2 r hr s α c hG T e₂
      · push Not at h2
        exact ha δ hδ w hn h2 r hr T (epochs_fewer hE (Nat.mul_le_mul_right _ (by omega)))
    · exact h6 δ hδ w hn r hr T (epochs_fewer hE (Nat.mul_le_mul_right _ (by omega)))
  exact ⟨solves_of_time key, key⟩

/-- **The lead back**: P7 for the third revision gives Theorem 2 (p. 189) as an existence statement. -/
theorem theorem2_of_P7 (h : P7_main) : Theorem2 := by
  obtain ⟨C, h⟩ := h
  refine ⟨program, C, fun δ hδ w => ⟨(h δ hδ w).1, ?_⟩⟩
  have := (h δ hδ w).2
  rwa [epochs, ← mul_assoc] at this

/-- **The whole plan**: the open statements together give Theorem 2 (p. 189) and freedom from collisions. -/
theorem theorem2_of_parts (h2a : P2_early) (h2b : P2_frame) (h2d : P2_oneColour) (h5a : P5_frame)
    (h5b : P5_settle) (h6 : P6_small) (h7a : P7_oneColour) (h7b : P7_service) :
    Theorem2 ∧ CollisionFree program :=
  have ho := order_of (lanes_of h2a h2b)
  ⟨theorem2_of_P7 (main_of (grid_of (columns_of ho) h5a h5b) h6 h7a h7b), collision_of ho h2d⟩

end runs

end

end MobilityMatters.Survey.Separation.Async.Revised.Three
