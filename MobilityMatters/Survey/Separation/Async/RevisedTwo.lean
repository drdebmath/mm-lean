module

public import MobilityMatters.Survey.Separation.Async.Revised
public import MobilityMatters.Survey.Separation.Shared.ProgramLook
public import MobilityMatters.Survey.Separation.Async.DecodeTransit

@[expose] public section

/-!
# A second revision of the program for `separation/async`: no move of a leader is pending when the row is formed (design)

Hub task 6900.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored
Robots", Sections II to IV, pp. 184-189.  This is **the revised program** (second revision), never the
algorithm as printed; the label of all results is "Theorem 2 for SEPARATELINES with corrections".  For the
program of `Async/Revised.lean` (task 6886), P2 and P3 are false (`Async/RevisedOrder.lean`, task 6887).
This file changes its grid rules and keeps the rest.  **It does not prove that the new program keeps the
order, avoids collisions or separates the colours**: these are statements for later tasks.  All names are in
the namespace `Async.Revised.Two`; `IsFrame`, `Broken`, `InFrame`, `Tight`, `Crowd`, `High`, `Serving` and
`epochs` are those of `Async/Revised.lean`.

| source | Lean name | status |
|---|---|---|
| the program, all cases | `Step`, `worldDest`, `program` | DEFINED |
| P1: the rules commute with every map that keeps the vertical axis | `step_map`, `worldDest_map` | PROVED (CONDITIONAL: none beyond an `AxisMap`) |
| P1 for one frame of the axes (p. 185), and for the *Look* of `modelAt δ` | `program_frame`, `program_look` | PROVED (CONDITIONAL: the frame is a one-axis frame; `FramesOk`) |
| exactly one destination per case; none only for a follower to which no rule applies | `step_existsUnique_or_waits`, `step_unique`, `worldDest_spec` | PROVED (CONDITIONAL: `σ = ±1`; `Scene`, a view of distinct positions in a world of the model) |
| before the first grid the destination is that of `Async/Program.lean` | `step_early`, `worldDest_early` | PROVED (CONDITIONAL: a shared column, one colour, four robots, or an unfinished row) |
| in a frame a follower stays in its column, a leader at most `α/2` from its base | `followerStep_vertical`, `leaderStep_cell` | PROVED (CONDITIONAL: the destination is by the rule; for the leader `σ = ±1` and `Wide u b`) |
| one *Look* sends a follower up by at most `α/2` (ours) | `followerStep_low` | PROVED (CONDITIONAL: `Foll n u`) |
| a leader at `α/2`, high, stays (ours) | `upStep_stays` | PROVED (CONDITIONAL: by `UpStep`; the other leader is not at `α/2` and higher) |
| P4: the signals (p. 188) are read rightly, with followers in transit | `P4_transit`, `p4_transit` | PROVED (for every view with `Serving`; that the reachable views satisfy it is not shown) |
| no other move is pending on an unfinished row (ours) | `P2_row` | FALSE as stated (`not_P2_row` in `OrderTwo.lean`; its corrected form `P2_row_aim` too, `not_P2_row_aim` in `SkewRowRefuted.lean`) |
| at a complete break no leader has a move left; what a leader at `α/2` can rely on (ours) | `P2_break`, `P2_high` | FALSE as stated (`not_P2_break`, `not_P2_high`: `Columns.aimOf` reads the first program); the versions `P2_break_aim`, `P2_high_aim` are open |
| P2: the x-order is kept; no collision (ours, not in Theorem 2) | `P2_order`, `P2_collision` | REFUTED (`not_P2_order`, `not_P2_collision`; `OrderTwoMain.lean`, task 6901) |
| P3: distinct columns (p. 187) after `C n` epochs and for ever | `P3_columns` | REFUTED (`not_P3_columns`; `OrderTwoMain.lean`, task 6901) |
| P5, P6, P7 | `P5_grid`, `P6_small`, `P7_main` | STATED ONLY |
| P7 gives Theorem 2 (p. 189) and the survey row | `theorem2_of_P7`, `row_of_P7` | PROVED (CONDITIONAL: `P7_main`, which is open); no row is booked |

**What carries over.**  `p4_transit` (task 6893) does; it is proved here from the lemmas of
`Async/DecodeTransit.lean`.  `exists_distinct_columns` (task 6887) is not proved again here.  Its proof
compares the run with a run of `Async/Program.lean` and uses of the program only `worldDest_early` and
`program_look`; both are proved here for the new program, so the same text should serve.

## What changes

| case | #6886 | now | Lean |
|---|---|---|---|
| leader at `α/2` | goes back when a follower is less than `α/2` below it | at least `α/2` above all followers it stays; it goes back only if the other leader is at `α/2` too, and higher | `UpStep` 1 |
| other leader at `α/2` and high | - | come to its height, up or down, in the base column, then go out | `UpStep` 2, `Gone` |
| way out | `α/2` above all followers | `α` above all followers | `UpStep` 3, `Higher` |
| last signal of a follower | also while a leader is off its base | only while all leaders are exactly on their base columns, and never to less than `α/2` below a high leader | `Away`, `Capped` |
| signal | obeyed up or down | obeyed only downwards, from `Ξ` or below; a leader with another signal goes to its base column | `Heed`, `Live` |
| leader off its base at the height of two followers | half of the way back and `α/4` down | to its base column at its height, while the other leader waits | `LeaderStep`, `OtherSkew` |
| last phase, leader without a call | waits at any height | goes to `Ξ` if it is neither on `Ξ` nor on a row, so that `Capped` stops no last signal for ever | `LastStep` |

## Pending targets in each phase: the plan for P2, REFUTED at point 5

Point 5 below is false (`not_skewRow` in `Async/SkewRowRefuted.lean`), and with it P2 and P3 for this program
(`Async/OrderTwoMain.lean`).  The plan is kept as the record of the second revision.

A frame occurs first at time 0 or on a finished row, with nobody on a move that matters.  Heights are in units `α`.

1. **Follower, any grid phase.**  Its target is vertical and at most `1/2` above its present place
   (`followerStep_low`; on the way up the distance only shrinks, on the way down the target is lower).
2. **Leader on its way out from height `y`.**  At its *Look* all followers were at most at `y - 1`, so by 1 all
   their targets are at most `y - 1/2`; or the other leader was at `1/2` and high, and 3 holds for it.
   Later targets are at most `y - 1/2` too: signals go down, and `Capped` bounds the last signals.
3. **Leader at exactly `1/2`** (`P2_high`).  No other rule ends there, so it came by 2, or it is there since
   time 0, when nobody has a move left and followers do not move (`Tight` fails).  It has a move left only if
   (a) the other leader was at `1/2` and higher; that one stays until this one has left; or (b) it was not
   high; then it is there since time 0, and the follower that is too high waits until it has left.
4. **Complete break** (`P2_break`).  Both leaders are at `1/2` at one height `Y`.  Case (a) needs two heights and
   case (b) a high follower, so no leader has a move left.  By 3 all targets of followers are at most `Y - 1/2`,
   so each follower ends its old move before it rises to `Y`.
5. **Unfinished row** (`P2_row`).  By 4 nobody has another move left when it is formed.  It must also not
   arise inside a frame with a leader off its base.  On its way out a leader is above all followers by 2.
   Near a signal point or on the way back it could be at the height of all followers only if every
   follower it serves came to this height; signals are obeyed one at a time on each side, last signals wait
   (`Away`), and if the followers were at this height from the start, the other leader waits (`OtherSkew`).
   This last point is the least worked out part of the plan.

## Tests (evidence, not proof)

A Python version (`ownscratch/lane5/t6900`: `rev2.py`; the Lean text is a transcription by hand), floating point.
* *Known runs.*  With the activations of `cex.py` (task 6887) the leaders first go up to `1` above the
  followers, and no break is completed.  17790 runs with one follower frozen over up to 60 cycles, from the
  start of `Async/Order.lean` and changed copies of it (`cexfam4.py`): order kept, `P2_row` never violated.
* *Directed search* (`bfs.py`).  From a start in the frame phase, breadth first over all schedules: each *Look*
  (both rights for odd `n`), each move finished, seen or stopped at the heights of the others, up to 12000
  states.  It tests 1, 2, 3, `P2_high`, `P2_break` and `P2_row` in every state.  6027 starts, `n = 5, …, 8`,
  8.3 million states, no violation; 607 starts reached the limit.  The same search finds a complete break
  with a leader's move pending in 9 of 1644 starts for the rules of #6886.  Random schedules (`ds.py`):
  59344 runs, no violation.
* *Runs to the end* (`sim4.py`), `n = 2, …, 8`: 25047 runs, all separated, no frozen run, `P2_row` and the
  order tested after every move; in 9460 of them one robot at a time is frozen with a pending move until the
  others are quiet.  The epochs were at most 4 times `n (⌈h/δ⌉ + ⌈w/δ⌉)`.
* *P4*: 212002 random views.
* *Single candidates of the task.*  Only "a leader at `α/2` waits": breach in 3 of 567 starts, since a follower
  can bring the leader below the margin.  Only "no last signal while a leader is off its base": breach in 2 of
  715, since the last signal can be pending before the leaders leave.  All changes without the first: breach in 4 of 1150
  starts; without the margin `α`: point 2 fails in 10.  **Without any one of the other changes the search found
  no violation**: they come from the argument above, not from a failing run, and may not all be needed.
Random and bounded searches missed the run of #6887 before; they do not replace the proof of P2.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Two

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

/-! ## The new conditions, in grid units -/

/-- A signal of the leader at `l` that is not obeyed yet **and that the follower obeys**: the follower is
above the row of the signal and not above `Ξ`.  So a signal never moves a follower upwards. -/
def Live (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b : ℝ) (l : ℝ × ℝ) (Ξ : ℝ) : Prop :=
  ∃ q ∈ Q, ∃ k, Signals n K Q b l Ξ q.1 k ∧ row Ξ k < q.1.2 ∧ q.1.2 ≤ Ξ

/-- Rule G1, revised: obey the signal of the own leader if the row of the signal is not above the robot and
the robot is not above `Ξ`. -/
def Heed (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  ∃ b, Base n b ∧ ∃ l ∈ Q, Near l.1.1 b ∧ ∃ Ξ k, Signals n K Q b l.1 Ξ (u, 0) k ∧
    row Ξ k ≤ 0 ∧ 0 ≤ Ξ ∧ t = (u, row Ξ k)

/-- Some leader is not exactly on the column of its base. -/
def Away (n : ℕ) (Q : GridView m) : Prop := ∃ b, Base n b ∧ ∃ l ∈ Q, Wide l.1.1 b ∧ l.1.1 ≠ b

/-- The height `v` is less than `1/2` below a leader that is at least `1/2` above every follower. -/
def Capped (n : ℕ) (Q : GridView m) (u v : ℝ) : Prop :=
  ∃ b, Base n b ∧ ∃ l ∈ Q, Wide l.1.1 b ∧ High n (pts Q u) l.1.2 ∧ l.1.2 - 1 / 2 < v

/-- The height `v` is at least `1` above every follower: the margin for the way out. -/
def Higher (n : ℕ) (A : Finset (ℝ × ℝ)) (v : ℝ) : Prop := ∀ p ∈ A, Inner n p.1 → p.2 + 1 ≤ v

/-- `l` is the other leader, and it is at distance exactly `1/2` from its base. -/
def Gone (n : ℕ) (b : ℝ) (l : (ℝ × ℝ) × Fin m) : Prop :=
  ∃ b', Base n b' ∧ b' ≠ b ∧ Wide l.1.1 b' ∧ |l.1.1 - b'| = 1 / 2

/-! ## The rules in grid units -/

/-- The move of a follower at `(u, 0)`: none while a leader is on its way out; a signal is obeyed downwards
only; a last signal only while all leaders are exactly on the columns of their bases, and never to a
height less than `1/2` below a high leader. -/
def FollowerStep (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (¬ Tight n (pts Q u)) (t = (u, 0))
    (Sel (∃ t', Obey n K Q u t') (Sel (∃ t', Heed n K Q u t') (Heed n K Q u t) (t = (u, 0)))
      (Sel (Away n Q) (t = (u, 0))
        (∃ t', (∃ c ∈ K, ∃ Ξ, LastAs n K (insert ((u, 0), c) Q) u c Ξ t') ∧
          Sel (Capped n Q u t'.2) (t = (u, 0)) (t = t'))))

/-- The break (repair D3, second revision).
1. A leader at exactly `1/2` from its base and at least `1/2` above all followers **stays**; only if the
   other leader is at `1/2` too, and higher, it goes back to its base column.
2. If the other leader is at `1/2` and at least `1/2` above all followers, go to its height, up or down, in the
   base column, and then out.
3. Otherwise go to the base column and up, to `1` above all followers or to the height of the other leader if
   that is high enough; at one height, at least `1` above all followers, go out to exactly `1/2`. -/
def UpStep (σ : ℝ) (n : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (|u - b| = 1 / 2 ∧ High n (pts Q u) 0)
    (Sel (∃ l ∈ Q, Gone n b l ∧ 0 < l.1.2) (t = (b, 0)) (t = (u, 0)))
    (Sel (∃ l ∈ Q, Gone n b l ∧ High n (pts Q u) l.1.2)
      (∃ l ∈ Q, Gone n b l ∧ High n (pts Q u) l.1.2 ∧
        Sel (l.1.2 = 0) (t = (b + outward σ b u / 2, 0)) (Sel (u ≠ b) (t = (b, 0)) (t = (b, l.1.2))))
      (Sel (¬ Higher n (pts Q u) 0 ∨ ∃ l ∈ Q, Other n b l ∧ 0 < l.1.2)
        (Sel (u ≠ b) (t = (b, 0))
          (Sel (∃ l ∈ Q, Other n b l ∧ Higher n (pts Q u) l.1.2)
            (∃ l ∈ Q, Other n b l ∧ Higher n (pts Q u) l.1.2 ∧ t = (b, l.1.2))
            (∃ p ∈ pts Q u, Inner n p.1 ∧ (∀ p' ∈ pts Q u, Inner n p'.1 → p'.2 ≤ p.2) ∧
              t = (b, p.2 + 1))))
        (Sel (∃ l ∈ Q, Other n b l ∧ l.1.2 < 0) (t = (u, 0)) (t = (b + outward σ b u / 2, 0)))))

/-- The other leader is off its base at the height of two followers, and has no signal to hold. -/
def OtherSkew (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) : Prop :=
  ∃ b', Base n b' ∧ b' ≠ b ∧ ∃ l ∈ Q, Wide l.1.1 b' ∧ l.1.1 ≠ b' ∧ Crowd n (pts Q u) l.1.2 ∧
    ¬ (Tight n (pts Q u) ∧ ∃ Ξ, Live n K Q b' l.1 Ξ)

/-- The leader has no move by `FinalStep`, but it stands neither on `Ξ` nor on a row. -/
def Astray (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) : Prop :=
  u = b ∧ FinalStep n K Q b u Ξ (u, 0) ∧ 0 ≠ Ξ ∧ ∀ k, 1 ≤ k → k ≤ K.card → 0 ≠ row Ξ k

/-- Rule G6, revised: a leader that would wait at a height which is neither `Ξ` nor a row goes to `Ξ`, so
that it stops no last signal (`Capped`). -/
def LastStep (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (Astray n K Q b u Ξ) (t = (b, Ξ)) (FinalStep n K Q b u Ξ t)

/-- The move of a leader at `(u, 0)` with base `b`. -/
def LeaderStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    Prop :=
  Sel (Tight n (pts Q u) ∧ ∃ Ξ, Live n K Q b (u, 0) Ξ) (t = (u, 0))
    (Sel (u ≠ b ∧ Crowd n (pts Q u) 0) (t = (b, 0))
      (Sel (OtherSkew n K Q b u) (t = (u, 0))
        (Sel (¬ Tight n (pts Q u)) (UpStep σ n Q b u t)
          (Sel (∃ Ξ, ActiveAt n K Q b (u, 0) Ξ) (t = (b, 0))
            (Sel (∃ Ξ, Service n K Q b u Ξ) (∃ Ξ, Service n K Q b u Ξ ∧ SignalStep σ n K Q b u Ξ t)
              (Sel (∃ Ξ, OtherActive n K Q b Ξ) (t = (u, 0))
                (Sel (∃ Ξ, Final n K Q Ξ) (∃ Ξ, Final n K Q Ξ ∧ LastStep n K Q b u Ξ t)
                  (UpStep σ n Q b u t))))))))

/-- The move in a frame, in grid units, of the robot at `(u, 0)`. -/
def GridStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (Inner n u) (FollowerStep n K Q u t) (∃ b, Base n b ∧ Wide u b ∧ LeaderStep σ n K Q b u t)

/-! ## The rules in the plane -/

/-- The move of a robot in a frame. -/
def OnFrame (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  ∃ α c, InFrame (O.card + 1) α c (pos own O) ∧
    GridStep σ (O.card + 1) (pal O) (unitView α c (own 1) O) (unit α c (own 1) own).1
      (unit α c (own 1) t)

/-- **The second revision of the program**, as a relation between what a robot sees and its destination `t`. -/
def Step (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  Sel ((pal O).card ≤ 1 ∧ (AllRow own O ∨ AllCol own O)) (t = own)
    (Sel (Shared own O) (Spread σ own O t)
      (Sel ((pal O).card ≤ 1) (Rise own O t)
        (Sel (O.card = 3) (Four own O t)
          (Sel (AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O)) (Line own O t)
            (Sel (∃ α c, InFrame (O.card + 1) α c (pos own O)) (OnFrame σ own O t)
              (Rise own O t))))))

/-- The destination: the one that the revised rules give, or the own position if they do not give
exactly one. -/
def worldDest (σ : ℝ) (own : P) (O : Seen m) : P := only own (Step σ own O)

/-- **SEPARATELINES with corrections, second revision**, for `separation/async`. -/
def program : ColouredProgram PlaneMultiplicity.none.level where
  dest _ v := worldDest 1 v.own v.others

/-- Before the first grid the revised rules are the rules of `Async/Program.lean`. -/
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

/-- Before the first grid the destination is the one of `Async/Program.lean`; so the lemmas of
`Async/Columns.lean` about one *Look* with a shared column hold for the revised program. -/
theorem worldDest_early {σ : ℝ} {own : P} {O : Seen m}
    (h : Shared own O ∨ (pal O).card ≤ 1 ∨ O.card = 3 ∨
      (AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O))) :
    worldDest σ own O = Async.worldDest σ own O :=
  congrArg (only own) (funext fun t => propext (step_early h t))

/-! ## P1, the reflection in grid units -/

theorem live_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b : ℝ) (l : ℝ × ℝ) (Ξ : ℝ) :
    Live n K (mirV Q) (-b) (mir l) Ξ ↔ Live n K Q b l Ξ := by
  unfold Live
  rw [ex_mirV]
  simp only [signals_mir, mir_snd]

theorem heed_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    Heed n K (mirV Q) (-u) (mir t) ↔ Heed n K Q u t := by
  unfold Heed
  rw [ex_neg]
  simp only [ex_mirV, mir_fst, base_neg, near_neg, mk_neg, signals_mir, mir_inj]

theorem away_mir (n : ℕ) (Q : GridView m) : Away n (mirV Q) ↔ Away n Q := by
  unfold Away
  rw [ex_neg]
  simp only [ex_mirV, mir_fst, base_neg, wide_neg, ne_eq, neg_inj]

theorem capped_mir (n : ℕ) (Q : GridView m) (u v : ℝ) :
    Capped n (mirV Q) (-u) v ↔ Capped n Q u v := by
  unfold Capped
  rw [ex_neg, pts_mir]
  simp only [ex_mirV, mir_fst, mir_snd, base_neg, wide_neg, high_mir]

theorem higher_mir (n : ℕ) (A : Finset (ℝ × ℝ)) (v : ℝ) :
    Higher n (A.image mir) v ↔ Higher n A v := by
  unfold Higher
  simp only [Finset.forall_mem_image, mir_fst, mir_snd, inner_neg]

theorem gone_mir (n : ℕ) (b : ℝ) (l : (ℝ × ℝ) × Fin m) : Gone n (-b) (mir l.1, l.2) ↔ Gone n b l := by
  unfold Gone
  rw [ex_neg]
  simp only [mir_fst, base_neg, wide_neg, abs_neg_sub_neg', ne_eq, neg_inj]

theorem followerStep_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    FollowerStep n K (mirV Q) (-u) (mir t) ↔ FollowerStep n K Q u t := by
  have e : mir t = (-u, 0) ↔ t = (u, 0) := by rw [mk_neg, mir_inj]
  unfold FollowerStep
  rw [pts_mir]
  refine sel_congr (not_congr (tight_mir ..)) e (sel_congr ?_
    (sel_congr ?_ (heed_mir ..) e) (sel_congr (away_mir ..) e ?_))
  · rw [ex_mir]; simp only [obey_mir]
  · rw [ex_mir]; simp only [heed_mir]
  · rw [ex_mir]
    simp only [insert_mirV, lastAs_mir, mir_snd, capped_mir, e, mir_inj]

theorem upStep_mir (σ : ℝ) (n : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    UpStep σ n (mirV Q) (-b) (-u) (mir t) ↔ UpStep (-σ) n Q b u t := by
  have h : -b + outward σ (-b) (-u) / 2 = -(b + outward (-σ) b u / 2) := by
    rw [outward_neg]; ring
  unfold UpStep
  rw [h, pts_mir]
  simp only [ex_mirV, other_mir, gone_mir, high_mir, higher_mir, Finset.exists_mem_image,
    Finset.forall_mem_image, mir_fst, mir_snd, inner_neg, mk_neg, mir_inj, ne_eq, neg_inj,
    abs_neg_sub_neg']

theorem otherSkew_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) :
    OtherSkew n K (mirV Q) (-b) (-u) ↔ OtherSkew n K Q b u := by
  unfold OtherSkew
  rw [ex_neg, pts_mir]
  simp only [ex_mirV, mir_fst, mir_snd, base_neg, wide_neg, crowd_mir, tight_mir, live_mir,
    ne_eq, neg_inj]

theorem lastStep_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) (t : ℝ × ℝ) :
    LastStep n K (mirV Q) (-b) (-u) Ξ (mir t) ↔ LastStep n K Q b u Ξ t := by
  unfold LastStep Astray
  simp only [mk_neg, finalStep_mir, mir_inj, neg_inj]

theorem leaderStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ)
    (t : ℝ × ℝ) :
    LeaderStep σ n K (mirV Q) (-b) (-u) (mir t) ↔ LeaderStep (-σ) n K Q b u t := by
  unfold LeaderStep
  rw [pts_mir]
  simp only [mk_neg, activeAt_mir, live_mir, service_mir, signalStep_mir, otherActive_mir, final_mir,
    lastStep_mir, upStep_mir, otherSkew_mir, tight_mir, crowd_mir, mir_inj, ne_eq, neg_inj]

/-- **P1 in grid units**: the revised rules commute with the reflection, which exchanges the sides. -/
theorem gridStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    GridStep σ n K (mirV Q) (-u) (mir t) ↔ GridStep (-σ) n K Q u t := by
  unfold GridStep
  refine sel_congr (inner_neg ..) (followerStep_mir ..) ?_
  rw [ex_neg]
  simp only [base_neg, wide_neg, leaderStep_mir]

/-! ## P1, the changes of coordinates with a common vertical axis -/

section axis

variable (g : AxisMap)

theorem onFrame_map (σ : ℝ) (own : P) (O : Seen m) (t : P) :
    OnFrame σ (g.f own) (g.map O) (g.f t) ↔ OnFrame (σ * g.ε) own O t := by
  unfold OnFrame
  rw [g.card_map, g.pal_map, g.ex_spacing]
  refine exists_congr fun α => ?_
  rw [g.ex_line]
  refine exists_congr fun c => and_congr (inFrame_map ..) ?_
  have hu : ∀ p, unit (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.f p) =
      (g.ε * (unit α c (own 1) p).1, (unit α c (own 1) p).2) := fun p =>
    Prod.ext (g.x_unit α c p) (g.y_unit α p own)
  have hv : unitView (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.map O) =
      (unitView α c (own 1) O).image
        (Prod.map (fun p : ℝ × ℝ => (g.ε * p.1, p.2)) id) := by
    unfold unitView AxisMap.map
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun q _ => ?_
    exact Prod.ext (hu q.1) rfl
  rw [hu, hu, hv]
  rcases g.hε with h | h
  · simp only [h, one_mul, mul_one]
    have : (Prod.map (fun p : ℝ × ℝ => (p.1, p.2)) id : (ℝ × ℝ) × Fin m → _) = id := rfl
    rw [this, Finset.image_id]
  · have e : (fun p : ℝ × ℝ => (g.ε * p.1, p.2)) = mir := by
      funext p; rw [h, neg_one_mul]; rfl
    rw [e]
    simp only [h, neg_one_mul, mul_neg_one]
    exact gridStep_mir ..

/-- **P1, the relation**: the revised rules commute with every change of coordinates that keeps the
vertical axis; a reflection only exchanges the preferred sides `σ`. -/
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

/-- **P1 for one frame**: the destination that the revised program computes in a one-axis frame `F` is,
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

/-! ## At most one destination per case, in grid units -/

section unique

variable {σ : ℝ} {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b : ℝ}

theorem Live.activeAt {l : ℝ × ℝ} {Ξ : ℝ} (h : Live n K Q b l Ξ) : ActiveAt n K Q b l Ξ := by
  obtain ⟨q, hq, k, hs, hr, -⟩ := h
  exact ⟨q, hq, k, hs, hr.ne'⟩

theorem Heed.obey {t : ℝ × ℝ} (h : Heed n K Q u t) : Obey n K Q u t := by
  obtain ⟨b, hb, l, hl, hn, Ξ, k, hs, -, -, rfl⟩ := h
  exact ⟨b, hb, l, hl, hn, Ξ, k, hs, rfl⟩

theorem Gone.other {l : (ℝ × ℝ) × Fin m} (h : Gone n b l) : Other n b l := by
  obtain ⟨b', hb', hne, hw, -⟩ := h
  exact ⟨b', hb', hne, hw⟩

theorem followerStep_unique (h : FrameFacts n K Q u) (hu : Inner n u) :
    AtMostOne (FollowerStep n K Q u) := by
  refine sel_unique (fun _ => eq_unique) fun ht => ?_
  have hg := h.grid (not_not.1 ht)
  refine sel_unique (fun _ => sel_unique (fun _ _ _ h1 h2 => obey_unique hg h1.obey h2.obey)
    fun _ => eq_unique) fun _ => sel_unique (fun _ => eq_unique) fun _ t t' => ?_
  rintro ⟨z, ⟨c, hc, Ξ, h1⟩, hz⟩ ⟨z', ⟨c', hc', Ξ', h2⟩, hz'⟩
  obtain rfl := last_unique hg hu.foll hc hc' h1 h2
  exact sel_unique (A := Capped n Q u z.2) (X := fun t => t = (u, 0)) (Y := fun t => t = z)
    (fun _ => eq_unique) (fun _ => eq_unique) t t' hz hz'

theorem upStep_unique (h : FrameFacts n K Q u) (hb : Base n b) : AtMostOne (UpStep σ n Q b u) := by
  refine sel_unique (fun _ => sel_unique (fun _ => eq_unique) fun _ => eq_unique) fun _ =>
    sel_unique ?_ fun _ => sel_unique (fun _ => sel_unique (fun _ => eq_unique) fun _ =>
      sel_unique ?_ ?_) fun _ => sel_unique (fun _ => eq_unique) fun _ => eq_unique
  · rintro - t t' ⟨l, hl, ho, -, h1⟩ ⟨l', hl', ho', -, h2⟩
    obtain rfl := h.other_unique hb hl hl' ho.other ho'.other
    exact sel_unique (A := l.1.2 = 0) (X := fun t => t = (b + outward σ b u / 2, 0))
      (Y := fun t => Sel (u ≠ b) (t = (b, 0)) (t = (b, l.1.2))) (fun _ => eq_unique)
      (fun _ => sel_unique (fun _ => eq_unique) fun _ => eq_unique) t t' h1 h2
  · rintro - t t' ⟨l, hl, ho, -, rfl⟩ ⟨l', hl', ho', -, rfl⟩
    rw [h.other_unique hb hl hl' ho ho']
  · rintro - t t' ⟨p, hp, hi, hm, rfl⟩ ⟨p', hp', hi', hm', rfl⟩
    rw [le_antisymm (hm' p hp hi) (hm p' hp' hi')]

theorem upStep_exists (h : FrameFacts n K Q u) : ∃ t, UpStep σ n Q b u t := by
  refine sel_exists (fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩) fun _ =>
    sel_exists ?_ fun _ => sel_exists (fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ =>
      sel_exists ?_ ?_) fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩
  · rintro ⟨l, hl, ho, hh⟩
    obtain ⟨t, ht⟩ := sel_exists (A := l.1.2 = 0) (X := fun t => t = (b + outward σ b u / 2, 0))
      (Y := fun t => Sel (u ≠ b) (t = (b, 0)) (t = (b, l.1.2))) (fun _ => ⟨_, rfl⟩)
      (fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩)
    exact ⟨t, l, hl, ho, hh, ht⟩
  · rintro ⟨l, hl, ho, hh⟩
    exact ⟨_, l, hl, ho, hh, rfl⟩
  · intro _
    obtain ⟨p, hp, hi⟩ := h.exists_inner
    obtain ⟨a, ha, hm⟩ := ((pts Q u).filter fun p => Inner n p.1).exists_max_image (fun p => p.2)
      ⟨p, Finset.mem_filter.2 ⟨hp, hi⟩⟩
    rw [Finset.mem_filter] at ha
    exact ⟨_, a, ha.1, ha.2, fun p' hp' hi' => hm p' (Finset.mem_filter.2 ⟨hp', hi'⟩), rfl⟩

theorem leaderStep_unique (hσ : σ = 1 ∨ σ = -1) (h : FrameFacts n K Q u) (hb : Base n b)
    (hu : Wide u b) : AtMostOne (LeaderStep σ n K Q b u) := by
  refine sel_unique (fun _ => eq_unique) fun _ => sel_unique (fun _ => eq_unique) fun _ =>
    sel_unique (fun _ => eq_unique) fun _ => sel_unique (fun _ => upStep_unique h hb) fun ht =>
      sel_unique (fun _ => eq_unique) fun ha => ?_
  have ht' := not_not.1 ht
  have hg := h.grid ht'
  have hn : Near u b := ht' _ (Finset.mem_insert_self _ _) b hb hu
  have old := Async.leaderStep_unique hσ hg hb hn
  refine sel_unique (fun hs t t' h1 h2 => ?_) fun hs => sel_unique (fun _ => eq_unique) fun ho =>
    sel_unique (fun hf t t' h1 h2 => ?_) fun _ => upStep_unique h hb
  · exact old _ _ (.inr ⟨ha, .inl ⟨hs, h1⟩⟩) (.inr ⟨ha, .inl ⟨hs, h2⟩⟩)
  · have fin : ∀ {z z' : ℝ × ℝ}, (∃ Ξ, Final n K Q Ξ ∧ FinalStep n K Q b u Ξ z) →
        (∃ Ξ, Final n K Q Ξ ∧ FinalStep n K Q b u Ξ z') → z = z' := fun e e' =>
      old _ _ (.inr ⟨ha, .inr ⟨hs, .inr ⟨ho, .inl ⟨hf, e⟩⟩⟩⟩)
        (.inr ⟨ha, .inr ⟨hs, .inr ⟨ho, .inl ⟨hf, e'⟩⟩⟩⟩)
    obtain ⟨Ξ, hF, h1⟩ := h1
    obtain ⟨Ξ', hF', h2⟩ := h2
    obtain rfl := final_unique hF hF'
    rcases h1 with ⟨a, rfl⟩ | ⟨a, h1⟩ <;> rcases h2 with ⟨a', rfl⟩ | ⟨a', h2⟩
    · rfl
    · exact absurd a a'
    · exact absurd a' a
    · exact fin ⟨Ξ, hF, h1⟩ ⟨Ξ, hF', h2⟩

/-- **A leader has a destination in every case of the table.** -/
theorem leaderStep_exists (h : FrameFacts n K Q u) (hb : Base n b) (hu : Wide u b) :
    ∃ t, LeaderStep σ n K Q b u t := by
  refine sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ =>
    sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists (fun _ => upStep_exists h) fun ht =>
      sel_exists (fun _ => ⟨_, rfl⟩) fun ha => ?_
  have ht' := not_not.1 ht
  have hn : Near u b := ht' _ (Finset.mem_insert_self _ _) b hb hu
  obtain ⟨t, ho⟩ := Async.leaderStep_exists (σ := σ) (h.grid ht') hb hn
  rcases ho with ⟨a, -⟩ | ⟨-, ⟨hs, h1⟩ | ⟨hs, ⟨a, h1⟩ | ⟨a, ⟨hf, h1⟩ | ⟨hf, -⟩⟩⟩⟩
  · exact absurd a ha
  · exact ⟨t, .inl ⟨hs, h1⟩⟩
  · exact ⟨t, .inr ⟨hs, .inl ⟨a, h1⟩⟩⟩
  · obtain ⟨Ξ, hF, h1⟩ := h1
    by_cases hA : Astray n K Q b u Ξ
    · exact ⟨_, .inr ⟨hs, .inr ⟨a, .inl ⟨hf, Ξ, hF, .inl ⟨hA, rfl⟩⟩⟩⟩⟩
    · exact ⟨t, .inr ⟨hs, .inr ⟨a, .inl ⟨hf, Ξ, hF, .inr ⟨hA, h1⟩⟩⟩⟩⟩
  · obtain ⟨t', h'⟩ := upStep_exists (σ := σ) (b := b) h
    exact ⟨t', .inr ⟨hs, .inr ⟨a, .inr ⟨hf, h'⟩⟩⟩⟩

/-- **The revised grid rules give at most one destination.** -/
theorem gridStep_unique (hσ : σ = 1 ∨ σ = -1) (h : FrameFacts n K Q u) :
    AtMostOne (GridStep σ n K Q u) := by
  refine sel_unique (fun hu => followerStep_unique h hu) (fun _ t t' => ?_)
  rintro ⟨b, hb, hw, h1⟩ ⟨b', hb', hw', h2⟩
  obtain rfl := wide_unique h.n5 hb hb' hw hw'
  exact leaderStep_unique hσ h hb hw _ _ h1 h2

/-! ### Every move stays in the cell of the robot, and no follower goes far up -/

/-- A follower of a frame moves only vertically. -/
theorem followerStep_vertical {t : ℝ × ℝ} (h : FollowerStep n K Q u t) : t.1 = u := by
  rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, z, ⟨c, -, Ξ, -, -, h⟩, hz⟩⟩⟩
  · rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h; rfl
  · rfl
  · rfl
  · rcases hz with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> rfl

/-- **A follower of a frame goes up by at most `α/2`** (at its *Look*): signals are obeyed downwards, and
a last signal starts and ends at most `1/4` from one row.  This is why the margin `1` for the way out
leaves `1/2` when all pending moves of followers are done. -/
theorem followerStep_low (hu : Foll n u) {t : ℝ × ℝ} (h : FollowerStep n K Q u t) : t.2 ≤ 1 / 2 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, z, ⟨c, -, Ξ, hF, -, h⟩, hz⟩⟩⟩
  · exact h0
  · obtain ⟨_, _, _, _, _, _, _, _, hr, _, rfl⟩ := h
    exact hr.trans h0
  · exact h0
  · exact h0
  · rcases hz with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact h0
    · have ho := (hF.1.2.1 _ (Finset.mem_insert_self _ _) hu).1
      unfold off at ho
      have ho' : |(0 : ℝ) - row Ξ (rk K c)| ≤ 1 / 4 := ho
      have := (abs_le.1 ho').1
      rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · show row Ξ (rk K c) - 1 / 4 ≤ 1 / 2; linarith
      · show row Ξ (rk K c) + 1 / 4 ≤ 1 / 2; linarith
      · show row Ξ (rk K c) ≤ 1 / 2; linarith

/-- **A leader stays within half a spacing of its base**, whatever rule applies. -/
theorem leaderStep_cell (hσ : σ = 1 ∨ σ = -1) (hu : Wide u b) {t : ℝ × ℝ}
    (h : LeaderStep σ n K Q b u t) : |t.1 - b| ≤ 1 / 2 := by
  have h0 := hu.abs
  have hz : |b - b| ≤ (1 : ℝ) / 2 := by norm_num
  have hout : |b + outward σ b u / 2 - b| ≤ (1 : ℝ) / 2 := by
    have := outward_abs hσ b u
    rw [add_sub_cancel_left, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  have up : UpStep σ n Q b u t → |t.1 - b| ≤ 1 / 2 := by
    rintro (⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, l, -, -, -, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩ |
      ⟨-, ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, l, -, -, -, rfl⟩ | ⟨-, p, -, -, -, rfl⟩⟩⟩ |
        ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩⟩)
    all_goals first | exact hz | exact h0 | exact hout
  rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, h⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, Ξ, -, h⟩ |
    ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, Ξ, -, h⟩ | ⟨-, h⟩⟩⟩⟩⟩⟩⟩⟩
  · exact h0
  · exact hz
  · exact h0
  · exact up h
  · exact hz
  · rcases h with ⟨-, ⟨-, q, -, -, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, q, -, -, -, rfl⟩ | ⟨-, rfl⟩⟩
    · exact sig_cell ..
    · exact h0
    · exact sig_cell ..
    · exact hz
  · exact h0
  · rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, k, -, rfl⟩ | ⟨-, rfl⟩⟩⟩⟩
    · exact hz
    · exact hz
    · exact hz
    · exact hz
    · exact h0
  · exact up h

/-- **A leader that is out and high stays**: at exactly `1/2` from its base and at least `1/2` above all
followers it has no destination but its own place, unless the other leader is out too, and higher.  In
#6886 it went back here, and this move was pending when the row was formed. -/
theorem upStep_stays (hu : |u - b| = 1 / 2) (hh : High n (pts Q u) 0)
    (ho : ¬ ∃ l ∈ Q, Gone n b l ∧ 0 < l.1.2) {t : ℝ × ℝ} (h : UpStep σ n Q b u t) : t = (u, 0) := by
  rcases h with ⟨-, ⟨a, -⟩ | ⟨-, h⟩⟩ | ⟨a, -⟩
  · exact absurd a ho
  · exact h
  · exact absurd ⟨hu, hh⟩ a

end unique

/-! ## One destination per case, in the plane -/

section plane

variable {own : P} {c₀ : Fin m} {O : Seen m}

/-- The robot is a follower of a frame, and neither a signal nor a final phase concerns it. -/
def Waits (own : P) (O : Seen m) : Prop :=
  ∃ α c, InFrame (O.card + 1) α c (pos own O) ∧
    Inner (O.card + 1) (unit α c (own 1) own).1 ∧
      ∀ t, ¬ FollowerStep (O.card + 1) (pal O) (unitView α c (own 1) O)
        (unit α c (own 1) own).1 t

/-- **One destination per case.**  In every configuration of distinct positions of a world of the
model, the revised `Step` gives exactly one destination, or the robot is a follower of a frame to
which no rule applies; then `Step` gives none. -/
theorem step_existsUnique_or_waits {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) :
    (∃! t, Step σ own O t) ∨ (Waits own O ∧ ∀ t, ¬ Step σ own O t) := by
  have sel_l : ∀ {A : Prop} {X Y : P → Prop}, A → ((∃! t, X t) ∨ (Waits own O ∧ ∀ t, ¬ X t)) →
      ((∃! t, Sel A (X t) (Y t)) ∨ (Waits own O ∧ ∀ t, ¬ Sel A (X t) (Y t))) := by
    intro A X Y a hx
    have : ∀ t, Sel A (X t) (Y t) ↔ X t := fun t => by simp [Sel, a]
    simpa only [this] using hx
  have sel_r : ∀ {A : Prop} {X Y : P → Prop}, ¬ A → ((∃! t, Y t) ∨ (Waits own O ∧ ∀ t, ¬ Y t)) →
      ((∃! t, Sel A (X t) (Y t)) ∨ (Waits own O ∧ ∀ t, ¬ Sel A (X t) (Y t))) := by
    intro A X Y a hy
    have : ∀ t, Sel A (X t) (Y t) ↔ Y t := fun t => by simp [Sel, a]
    simpa only [this] using hy
  unfold Step
  by_cases h1 : (pal O).card ≤ 1 ∧ (AllRow own O ∨ AllCol own O)
  · exact sel_l h1 (.inl existsUnique_eq)
  refine sel_r h1 ?_
  by_cases h2 : Shared own O
  · exact sel_l h2 (.inl (spread_existsUnique hσ h))
  refine sel_r h2 ?_
  by_cases h3 : (pal O).card ≤ 1
  · exact sel_l h3 (.inl rise_existsUnique)
  refine sel_r h3 ?_
  by_cases h4 : O.card = 3
  · exact sel_l h4 (.inl (four_existsUnique h h3 h4))
  refine sel_r h4 ?_
  by_cases h5 : AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O)
  · exact sel_l h5 (.inl (line_existsUnique h h2))
  refine sel_r h5 ?_
  by_cases h6 : ∃ α c, InFrame (O.card + 1) α c (pos own O)
  swap
  · exact sel_r h6 (.inl rise_existsUnique)
  refine sel_l h6 ?_
  obtain ⟨α, c, hg⟩ := h6
  have hn : 5 ≤ O.card + 1 := by have := h.three_le h3; omega
  have hf := frameFacts h hn hg.1
  have hon : ∀ t, OnFrame σ own O t ↔ GridStep σ (O.card + 1) (pal O) (unitView α c (own 1) O)
      (unit α c (own 1) own).1 (unit α c (own 1) t) := by
    intro t
    constructor
    · rintro ⟨α', c', hg', hs⟩
      have hg1 := hg.1
      have hg2 := hg'.1
      rw [← h.card_pos] at hg1 hg2 hn
      obtain ⟨rfl, rfl⟩ := frame_unique hn hg1 hg2
      exact hs
    · exact fun hs => ⟨α, c, hg, hs⟩
  simp only [hon]
  by_cases hex : ∃ z, GridStep σ (O.card + 1) (pal O) (unitView α c (own 1) O)
      (unit α c (own 1) own).1 z
  · left
    obtain ⟨z, hz⟩ := hex
    obtain ⟨t, rfl⟩ := unit_surj (c := c) (v := own 1) hg.1.1 z
    exact ⟨t, hz, fun t' ht' => unit_inj hg.1.1 (gridStep_unique hσ hf _ _ ht' hz)⟩
  · right
    push Not at hex
    have hfol : Inner (O.card + 1) (unit α c (own 1) own).1 := by
      by_contra hnf
      have hnf' := hnf
      unfold Inner at hnf'
      push Not at hnf'
      obtain ⟨b, hb, hu⟩ := hnf'
      obtain ⟨t, ht⟩ := leaderStep_exists (σ := σ) hf hb hu
      exact hex t (.inr ⟨hnf, b, hb, hu, ht⟩)
    exact ⟨⟨α, c, hg, hfol, fun t ht => hex t (.inl ⟨hfol, ht⟩)⟩, fun t => hex _⟩

/-- **At most one destination.** -/
theorem step_unique {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) {t t' : P}
    (ht : Step σ own O t) (ht' : Step σ own O t') : t = t' := by
  rcases step_existsUnique_or_waits hσ h with hu | ⟨-, hn⟩
  · exact hu.unique ht ht'
  · exact absurd ht (hn t)

/-- `worldDest` is the destination of the revised rules; it is the own position by default only for a
robot that `Waits`. -/
theorem worldDest_spec {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) :
    Step σ own O (worldDest σ own O) ∨ (Waits own O ∧ worldDest σ own O = own) := by
  rcases step_existsUnique_or_waits hσ h with ⟨t, ht, hu⟩ | ⟨hw, hn⟩
  · left; rwa [show worldDest σ own O = t from only_eq ht hu]
  · refine .inr ⟨hw, ?_⟩
    have : ¬ ∃! t, Step σ own O t := fun ⟨t, ht, _⟩ => hn t ht
    rw [worldDest, only, dite_eq_right this]

end plane

/-! ## P4 carries over -/

section transit

variable {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b Ξ : ℝ} {c : Fin m}

/-- In the signalling phase the rule for the service applies to a leader with no signal to hold, unless
the other leader has one. -/
theorem service_of_serving (h : Serving n K (insert ((u, 0), c) Q) Ξ) (hb : Base n b)
    (hu : Near u b) (ha : ¬ ∃ Ξ, ActiveAt n K Q b (u, 0) Ξ) (hno : ¬ ∃ Ξ, OtherActive n K Q b Ξ) :
    Service n K Q b u Ξ := by
  have hself := Finset.mem_insert_self (((u, 0) : ℝ × ℝ), c) Q
  have hin : ∀ q ∈ Q, q ∈ insert (((u, 0) : ℝ × ℝ), c) Q := fun q hq => Finset.mem_insert_of_mem hq
  have foQ : ∀ q ∈ insert (((u, 0) : ℝ × ℝ), c) Q, Foll n q.1.1 → q ∈ Q := fun q hq hf =>
    (Finset.mem_insert.1 hq).resolve_left fun e => hf b hb (by rw [e]; exact hu)
  have act : ∀ q ∈ Q, Foll n q.1.1 → ¬ Good K Ξ q → ∃ b', Base n b' ∧ Own b' q.1.1 ∧
      ∃ l ∈ insert (((u, 0) : ℝ × ℝ), c) Q, Near l.1.1 b' ∧ ActiveAt n K Q b' l.1 Ξ := by
    intro q hq hqf hg
    obtain ⟨b', hb', ho, l, hl, hln, hs, hne⟩ := h.transit (hin q hq) hqf hg
    exact ⟨b', hb', ho, l, hl, hln, q, hq, _, ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      fun r hr => hs.2.2.2.2.2 r (hin r hr)⟩, hne⟩
  refine ⟨⟨fun q hq hqf ho => ?_, h.disc _ hself b hb hu⟩, .inr ⟨hno, fun b' hb' hne l hl hln =>
    ⟨fun q hq hqf ho => ?_, h.disc l (hin l hl) b' hb' hln⟩, ?_⟩⟩
  · by_contra hg
    obtain ⟨b', hb', ho', l, hl, hln, hact⟩ := act q hq hqf hg
    obtain rfl := own_unique hb hb' (h.onCol (hin q hq) hqf) ho ho'
    obtain rfl := h.leader_unique hb hl hself hln hu
    exact ha ⟨Ξ, hact⟩
  · by_contra hg
    obtain ⟨b₁, hb₁, o₁, l₁, hl₁, n₁, hact⟩ := act q hq hqf hg
    obtain rfl := own_unique hb' hb₁ (h.onCol (hin q hq) hqf) ho o₁
    obtain rfl := h.leader_unique hb' (hin l hl) hl₁ hln n₁
    exact hno ⟨Ξ, b', hb', hne, l, hl, hln, hact⟩
  · obtain ⟨q, hq, hqf, hr⟩ := h.todo
    exact ⟨q, foQ q hq hqf, hqf, hr⟩

/-- **P4 for the second revision** (p. 188): the statement `P4_transit` of `Async/Revised.lean` with the new
rules.  At every moment of the signalling phase a *Look* of a follower of colour `c` gives its own
position or its right row, and a *Look* of a leader gives a point of its closed lower half disc. -/
def P4_transit : Prop := ∀ (m n : ℕ) (σ : ℝ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ)
  (c : Fin m) (Ξ : ℝ) (t : ℝ × ℝ), (σ = 1 ∨ σ = -1) → ((u, 0), c) ∉ Q →
  Serving n K (insert ((u, 0), c) Q) Ξ → GridStep σ n K Q u t →
    (Foll n u → t = (u, 0) ∨ t = (u, row Ξ (rk K c))) ∧
    ∀ b, Base n b → Near u b → t.2 ≤ Ξ ∧ |t.1 - b| ^ 2 + (t.2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2

/-- P4 carries over from `p4_transit` of `Async/DecodeTransit.lean`. -/
theorem p4_transit : P4_transit := by
  intro m n σ K Q u c Ξ t hσ hcQ h ht
  have hself := Finset.mem_insert_self (((u, 0) : ℝ × ℝ), c) Q
  have tight : Tight n (pts Q u) := by
    intro p hp b' hb' hw
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact h.near_of_wide hb' hself hw
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact h.near_of_wide hb' (Finset.mem_insert_of_mem hq) hw
  refine ⟨fun hf => ?_, fun b hb hu => ?_⟩
  · rcases ht with ⟨-, ht⟩ | ⟨-, b, hb, hw, -⟩
    · rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨ho, ⟨-, ht⟩ | ⟨-, rfl⟩⟩ | ⟨ho, ⟨-, rfl⟩ | ⟨ha, z, hz, ht⟩⟩⟩
      · exact .inl rfl
      · exact h.follower_dest hf (.inr ⟨not_not.2 tight, .inl ⟨ho, ht.obey⟩⟩)
      · exact .inl rfl
      · exact .inl rfl
      · rcases ht with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact .inl rfl
        · refine h.follower_dest hf (.inr ⟨not_not.2 tight, .inr ⟨ho, .inr ⟨?_, hz⟩⟩⟩)
          rintro ⟨b, hb, l, hl, hw, hne, -⟩
          exact ha ⟨b, hb, l, hl, hw, hne⟩
    · exact (hf b hb (h.near_of_wide hb hself hw)).elim
  · rcases ht with ⟨hi, -⟩ | ⟨-, b', hb', hw, ht⟩
    · exact (hi b hb (wide_of_near hu)).elim
    obtain rfl := wide_unique h.n5 hb hb' (wide_of_near hu) hw
    obtain ⟨d1, d2, -⟩ : 0 ≤ Ξ ∧ |u - b| ^ 2 + (0 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧ (u = b → 0 = Ξ) :=
      h.disc _ hself b hb hu
    have hstay : ((u, 0) : ℝ × ℝ).2 ≤ Ξ ∧
        |((u, 0) : ℝ × ℝ).1 - b| ^ 2 + (((u, 0) : ℝ × ℝ).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := ⟨d1, d2⟩
    have hback : ((b, 0) : ℝ × ℝ).2 ≤ Ξ ∧
        |((b, 0) : ℝ × ℝ).1 - b| ^ 2 + (((b, 0) : ℝ × ℝ).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := by
      refine ⟨d1, ?_⟩
      show |b - b| ^ 2 + (0 - Ξ) ^ 2 ≤ (1 / 3 : ℝ) ^ 2
      rw [sub_self, abs_zero]
      nlinarith [sq_nonneg |u - b|]
    rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨hc, ⟨-, rfl⟩ | ⟨hk, ⟨hnt, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨ha, ht⟩⟩⟩⟩⟩
    · exact hstay
    · exact hback
    · exact hstay
    · exact (hnt tight).elim
    · exact hback
    · have hk' : ¬ Revised.OtherSkew n K Q b u := by
        rintro ⟨b', hb', hne, l, hl, hw', hlb, hcr, hx⟩
        exact hk ⟨b', hb', hne, l, hl, hw', hlb, hcr, fun ⟨ht', Ξ', hv⟩ => hx ⟨ht', Ξ', hv.activeAt⟩⟩
      rcases ht with ⟨hs, ht⟩ | ⟨hns, ⟨-, rfl⟩ | ⟨hno, -⟩⟩
      · exact h.leader_dest hb hu (.inr ⟨fun e => ha e.2, .inr ⟨hc, .inr ⟨hk',
          .inr ⟨not_not.2 tight, .inl ⟨hs, ht⟩⟩⟩⟩⟩)
      · exact hstay
      · exact (hns ⟨Ξ, service_of_serving h hb hu ha hno⟩).elim

end transit

/-! ## The statements for the follow-up tasks: STATED ONLY

They are propositions about the second revision.  None is proved here. -/

/-- **No leader has a move left when the break is complete** (the point that fails for #6886), STATED ONLY.
In a complete break with distinct abscissae, not all robots at one height: a robot at the greatest height has
no move left, and every pending move of another robot is vertical and ends at most at that height. -/
def P2_break : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ t, Function.Injective (fun i => r.posAt t i 0) →
  (¬ ∀ i j, r.posAt t i 1 = r.posAt t j 1) → ∀ α c,
  IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) →
  Broken w.1.n α c (Finset.univ.image (r.posAt t)) →
  ∀ l, (∀ j, r.posAt t j 1 ≤ r.posAt t l 1) →
    Columns.aimOf (r.state t) l = r.posAt t l ∧
      ∀ i, Columns.aimOf (r.state t) i 0 = r.posAt t i 0 ∧
        Columns.aimOf (r.state t) i 1 ≤ r.posAt t l 1

/-- **What a leader at `α/2` can rely on**, STATED ONLY.  In a frame, if a leader is at exactly `α/2` from
its base and at least `α/2` above all followers, then every pending move of a follower ends at least
`α/2` below this leader. -/
def P2_high : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ t, Function.Injective (fun i => r.posAt t i 0) → ∀ α c,
  InFrame w.1.n α c (Finset.univ.image (r.posAt t)) → ∀ l b, Base w.1.n b →
  Wide ((r.posAt t l 0 - c) / α) b → |(r.posAt t l 0 - c) / α - b| = 1 / 2 →
  (∀ i, Inner w.1.n ((r.posAt t i 0 - c) / α) → r.posAt t i 1 + α / 2 ≤ r.posAt t l 1) →
  ∀ i, Inner w.1.n ((r.posAt t i 0 - c) / α) →
    Columns.aimOf (r.state t) i 1 + α / 2 ≤ r.posAt t l 1

/-- **The invariant that the revision is made for** (part of P2), STATED ONLY.  Whenever all robots are
on one row and not equidistant, every robot is on the way to its present place of `Line`, or has no
move left: no outdated target and no other kind of move is pending. -/
def P2_row : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ t, Function.Injective (fun i => r.posAt t i 0) →
  (∀ i j, r.posAt t i 1 = r.posAt t j 1) →
  (¬ ∃ α c, Equi w.1.n α c (Finset.univ.image (r.posAt t))) →
  ∀ i p p', (∀ j, r.posAt t p 0 ≤ r.posAt t j 0 ∧ r.posAt t j 0 ≤ r.posAt t p' 0) →
  ∀ z, IsSpot (Finset.univ.image (r.posAt t)) (r.posAt t i) (r.posAt t p) (r.posAt t p') z →
    Columns.aimOf (r.state t) i 1 = r.posAt t i 1 ∧
      Columns.aimOf (r.state t) i 0 ∈ Set.uIcc (r.posAt t i 0) z

/-- P2, first part, STATED ONLY: distinct abscissae keep their order for ever. -/
def P2_order : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) → ∀ t' ≥ t, ∀ i j,
    r.posAt t i 0 < r.posAt t j 0 → r.posAt t' i 0 < r.posAt t' j 0

/-- P2, second part, STATED ONLY: no two robots ever meet. -/
def P2_collision : Prop := CollisionFree program

/-- P3, STATED ONLY: distinct abscissae after `C n` epochs, and for ever. -/
def P3_columns : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ T, r.EpochsBetween (C * w.1.n) 0 T →
    ∀ t ≥ T, Function.Injective (fun i => r.posAt t i 0)

/-- P5, STATED ONLY: from any start to a grid that stays. -/
def P5_grid : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T →
    ∃ α c, ∀ t ≥ T, IsGrid w.1.n α c (Finset.univ.image (r.posAt t))

/-- P6, STATED ONLY: teams of at most four robots. -/
def P6_small : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n ≤ 4 →
  (modelAt δ).Solves program w ∧
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-- P7, STATED ONLY: the second revision of the program separates every world in the time of Theorem 2. -/
def P7_main : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld,
  (modelAt δ).Solves program w ∧
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-- **The lead back**: P7 for the second revision of the program gives Theorem 2 (p. 189) as an existence statement. -/
theorem theorem2_of_P7 (h : P7_main) : Theorem2 := by
  obtain ⟨C, h⟩ := h
  refine ⟨program, C, fun δ hδ w => ⟨(h δ hδ w).1, ?_⟩⟩
  have := (h δ hδ w).2
  rwa [epochs, ← mul_assoc] at this

/-- P7 for the second revision of the program gives the survey row; no row is booked here, since P7 is open. -/
theorem row_of_P7 (h : P7_main) :
    Claims.separation.obligation_Flocchini2025Separation_async_1
      model_async model_async_assumptions :=
  row_of_theorem2 (theorem2_of_P7 h)

end

end MobilityMatters.Survey.Separation.Async.Revised.Two
