module

public import MobilityMatters.Survey.Separation.Async.ThreeClean
public import MobilityMatters.Survey.Separation.Shared.OldrunStateCommon
public import MobilityMatters.Survey.Separation.Shared.ProgramLook

@[expose] public section

/-!
# Fourth revision of the program for `separation/async`: a break is a commitment

Hub task 7002.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 and Lemma 6 with the algorithm and proof, pp. 186-189.  **The program here is our own (repaired) program,
never the printed one**: nothing here says that the paper is right or wrong.  No survey row is booked.

**The design is proposed, not proved right.**  Proved: the program is well defined and equivariant, P4 holds, and the
open statements below give Theorem 2.  That a break ends (`BreakEnds`) rests on a search and on an argument by hand.

## Why a fourth revision

The time bound of the third revision (`Async/RevisedThree.lean`, unchanged) is false: `not_break_ends`, `not_P7_main` in
`Async/ThreeBreakRefuted.lean` (task 6994).  There a leader arrives at an outdated target at `2/5` after the other
one has arrived at `1/2`, and the break is incomplete again.

The third revision also has **a second fair livelock** (found by the search and replayed in 60-digit rational
arithmetic with tolerance `10⁻⁴⁰`; **not in Lean**): `n = 6`, folded units, colours `1,1,0,0,1,1`, the two halves mirror
images, a leader stopped `1/4` inside its base.  No break is ever complete in it: a leader that goes out from an
inside place is stopped at the abscissa of another signal, a follower obeys, and the leader is then stopped on its
base column, where the break is forgotten.  After each round the state is the same, `13/6` lower.  So a change of
`BreakAt` alone is not enough; three such changes were tried and each has a fair livelock.

## What changes

Only the rule of the leaders.  Followers, `Broken`, `IsFrame`, the readings and rules A, B, C and `Four` are the same.

* **D1, `BreakAt`.**  Not outside: from the base column out to `2/5` at once; from an inside place first *up* on the
  own abscissa to `v + κ + 1` (`v` the highest follower, `κ` the number of colours), where no follower can read a
  signal (`high_silent`), then out to `2/5`.  Outside: up to the other outside leader and to `v + 1`; level with it,
  out to `1/2`.  At `1/2` a leader stays; it goes up only if a follower is higher or the other outside leader is.
* **D2, `Breaks`.**  A break is on as soon as a leader is outside, also if the followers are level.
* **D3.**  In the final phase a leader off its base column goes home only if it is `Homing`; if not, it breaks.
* **D4.**  A leader that is not `Ready` for the service goes to `Ξ` only on its base column; if not, it breaks.

So the grid rules never take back a leader that is outside (`leaderStep_commits`).

## The pending targets in a break, and how each is used up

| robot when the break begins | target that can be pending | how it is used up |
|---|---|---|
| leader already outside | out, or up | it is not nearer to the base and not lower: it spoils nothing |
| leader not yet outside | one old target: signal point, `(b, Ξ)`, its row, a climb | it arrives or is stopped once; then D1 leads out |
| follower | one old vertical target | once; then it stays, or obeys a leader that is still inside |
| the same follower, arriving above the leaders | none | the leaders rise at `1/2` or `2/5`, at most once per old target |
| any robot when the break is complete | the common height, on its own column | rule B or C takes over; no sideways target of rule C is outdated |
| leader on a row, rule C | its place of rule C, may lead inwards | the place is constant (`Framed`), and all robots are level |

Only the first line is proved here (`leaderStep_commits`, for the destination at a *Look*).  The others are argued by
hand and are the content of `BreakEnds`.

## Status

| source | Lean | status |
|---|---|---|
| p. 187, the program, fourth revision (ours) | `Step`, `worldDest`, `program` | DEFINED |
| where the third and the fourth revision agree (ours) | `leaderStep_same`, `worldDest_early` | PROVED |
| equivariance (p. 184, one common axis) | `step_map`, `worldDest_map`, `program_frame` | PROVED |
| the *Look* in the model | `program_look` | PROVED |
| exactly one destination in every case | `step_existsUnique`, `step_unique`, `worldDest_spec` | PROVED |
| a destination of the grid rules is in the robot's own cell | `gridStep_cell`, `worldDest_cell` | PROVED |
| an outside leader is never led back (ours) | `leaderStep_commits` | PROVED |
| a leader `κ + 1` above a follower shows it no signal that it obeys (ours) | `high_silent` | PROVED |
| p. 187, distinct columns at some time within `n` epochs | `exists_distinct_columns` | PROVED |
| p. 188, P4: signals are read rightly, also with followers in transit | `p4_transit : P4_transit` | PROVED |
| P2-a, P2-b, P2-c, P2-d | `P2_early`, `P2_frame`, `P2_enter`, `P2_oneColour` | STATED ONLY |
| P5-a, a frame that stays | `P5_frame` | STATED ONLY |
| P5-b, in six pieces | `EnterRow`, `Spacing`, `RowClean`, `CleanKeeps`, `StartLeads`, `BreakEnds` | STATED ONLY |
| P6, P7-a, P7-b | `P6_small`, `P7_oneColour`, `P7_service` | STATED ONLY |
| P2, order | `P2_order` by `lanes_of`, `order_of` | PROVED (CONDITIONAL: P2-a, P2-b) |
| P2, collisions | `P2_collision` by `collision_of` | PROVED (CONDITIONAL: P2-a, P2-b, P2-d) |
| P3 | `P3_columns` by `columns_of` | PROVED (CONDITIONAL: P2-a, P2-b) |
| P5-b | `P5_settle` by `settle_of` | PROVED (CONDITIONAL: P2-b, P2-c, the six pieces) |
| P5 | `P5_grid` by `grid_of` | PROVED (CONDITIONAL: P3, P5-a, P5-b) |
| P7 | `P7_main` by `main_of_parts` | PROVED (CONDITIONAL: the thirteen open statements in it) |
| Theorem 2, p. 189, as an existence statement, and no collision | `theorem2_of_parts` | PROVED (CONDITIONAL: the fourteen open statements in it) |

## The proof tasks

"Word by word" means: the accepted text for the third revision was compiled in scratch in the namespace of this
file, against the new program, with no error and only the three standard axioms.  Nothing of this is in the library yet.

| statement | from | how much is new |
|---|---|---|
| `P2_early`, `P2_frame`, `P2_enter` | `Async/ThreeEarly.lean` | word by word |
| `P2_oneColour`, `P7_oneColour` | `Async/ThreeOneColour.lean` | word by word |
| `P5_frame` | `ThreeFrame`, `ThreeSmall`, `ThreeReachFrame` (in `Async/`) | word by word |
| `P6_small` | `Async/ThreeSmall.lean` | word by word |
| `EnterRow`, `Spacing`, `RowClean` | `Async/ThreeClean.lean` | word by word, `RowClean` with `C = 3` |
| `CleanKeeps` | `Async/ThreeKeep.lean` | **not** word by word: `serve_lead_dest`, `finish_lead_dest` need a new case split and one new step (a leader on its way home is `Homing`); compiled with that |
| the entry of the service, for `StartLeads` | `Async/ThreeStart.lean`, `entry_clean` | **not** word by word: `Attend.lead_dest` needs the same two changes; compiled with that |
| `StartLeads`, the rest | | open for every revision |
| `BreakEnds` | | new; the main task |
| `P7_service` | | open for every revision |

## Tests: evidence, not a proof

A C++ search on integers with tolerance `2·10⁻⁸`, so **not exact arithmetic**, for targets out of order, meetings,
stuck states, wrong final states and fair cycles.  States are taken **up to a vertical shift**, and in part of the runs
deep followers are identified, since the runs that refute the third revision grow or sink for ever.

* The new rule: 381647 starts, `n = 5, …, 8`, two to four colours, leaders and followers with and without old targets,
  about `1.6·10⁹` states: no failure.  **8227 state spaces were cut off.**  For `n = 6` with mirrored halves and idle
  starts all state spaces are complete.
* Controls: the same search finds the run of task 6994 and the second livelock in the third revision.
* The runs that refute the first three revisions: no failure of the new rule; the versions with places read in the
  plane, and one in folded units, were cut off at 300000 states.
* Each change taken away: without D2 there are stuck states; without the climb of D1, and without D3, there are
  fair livelocks.  Without D4 **no failure was found**: D4 is there for the principle, not because a test needs it.
* On about `9·10⁸` views reachable from an equidistant level row the third and the fourth revision agree.
* The grid rules were written a second time in Python: no difference from the C++ on 120000 views.
* Random walks end separated, but they do so for the refuted third revision too, so they are **no evidence**.
* **Not tested**: `n > 8`; starts with a shared column followed by the frame; `n ≤ 4` (rules unchanged).  The rule was
  changed after failures that the same search found, so it is partly tuned to these inputs.

## Names

The namespace is inside that of the third revision, so its unchanged definitions (`OutAt`, `CallStep`, `Join`, `Ready`,
`FollowerStep`, `Framed`, `Clean`, …) are meant without a prefix, and the names declared here hide the old ones.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four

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

/-! ## The changed rules in grid units (folded abscissae) -/

/-- **D2.**  A break has begun: a leader is outside its base. -/
def Breaks (n : ℕ) (Q : GridView m) (b u : ℝ) : Prop := Outside b u ∨ ∃ l ∈ Q, OutAt n b l

/-- The height that a leader outside its base needs, for followers of greatest height `v`: `1` above them; at
exactly `1/2` its own height is enough as long as no follower is higher. -/
def need (b u v : ℝ) : ℝ := if |u - b| = 1 / 2 ∧ v ≤ 0 then 0 else v + 1

/-- **D1, the break**, for followers of greatest height `v` and `κ` colours.
Not outside: from the base column out to `2/5` at once; from an inside place first up to `v + κ + 1`, where no
follower can read a signal (`high_silent`), and then out.  Outside: up to the other outside leader and to `need`;
on one height with it, out to exactly `1/2`; there the leader stays.  No case leads back (`leaderStep_commits`). -/
def BreakAt (σ : ℝ) (n κ : ℕ) (Q : GridView m) (b u v : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (¬ Outside b u)
    (Sel (u ≠ b ∧ 0 < v + κ + 1) (t = (u, v + κ + 1)) (t = (b + outward σ b u * (2 / 5), 0)))
    (Sel (∃ l ∈ Q, OutAt n b l ∧ need b u v ≤ l.1.2 ∧ 0 < l.1.2)
      (∃ l ∈ Q, (OutAt n b l ∧ need b u v ≤ l.1.2 ∧ 0 < l.1.2) ∧ t = (u, l.1.2))
      (Sel (0 < need b u v) (t = (u, need b u v))
        (Sel (|u - b| ≠ 1 / 2 ∧ ∀ l ∈ Q, Other n b l → OutAt n b l ∧ l.1.2 = 0)
          (t = (b + outward σ b u / 2, 0)) (t = (u, 0)))))

/-- The rule BREAK. -/
def BreakMove (σ : ℝ) (n κ : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) : Prop :=
  ∃ v, Top n (tidy n Q) v ∧ BreakAt σ n κ Q b u v t

/-- **D3.**  The leader at `(u, 0)` comes home from the service: all followers are on their rows under `Ξ`, and the
leader is in the closed half disc of its base. -/
def Homing (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) : Prop :=
  (∀ q ∈ Q, Foll n q.1.1 → Right K Ξ q) ∧ SideOK n K Q b (u, 0) Ξ

/-- The move of a leader at `(u, 0)` with base `b`.  **D3**: in the final phase a leader off its base column goes
home only if it is `Homing`.  **D4**: a leader that is not `Ready` for the service goes to `Ξ` only on its base column.
In the other cases it breaks. -/
def LeaderStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    Prop :=
  Sel (∃ Ξ, Two.Live n K (tidy n Q) b (u, 0) Ξ) (t = (u, 0))
    (Sel (Breaks n Q b u) (BreakMove σ n K.card Q b u t)
      (Sel (∃ Ξ, OtherLive n K (tidy n Q) b Ξ)
        (Sel (∃ Ξ, Join n K (tidy n Q) b u Ξ)
          (∃ Ξ, Join n K (tidy n Q) b u Ξ ∧ SignalStep σ n K (tidy n Q) b u Ξ t) (t = (u, 0)))
        (Sel (∃ Ξ, Reading n K (tidy n Q) Ξ ∧ Legit n K (tidy n Q) Ξ)
          (∃ Ξ, (Reading n K (tidy n Q) Ξ ∧ Legit n K (tidy n Q) Ξ) ∧
            Sel (u = b ∨ Homing n K (tidy n Q) b u Ξ) (CallStep n K (tidy n Q) b u Ξ t)
              (BreakMove σ n K.card Q b u t))
          (Sel ((¬ ∃ Ξ, Reading n K (tidy n Q) Ξ) ∧ ∃ Ξ, Servable n K (tidy n Q) Ξ)
            (∃ Ξ, Servable n K (tidy n Q) Ξ ∧
              Sel (Ready n K Q b u Ξ) (SignalStep σ n K (tidy n Q) b u Ξ t)
                (Sel (u = b) (t = (b, Ξ)) (BreakMove σ n K.card Q b u t)))
            (BreakMove σ n K.card Q b u t)))))

/-- The move in a frame, in folded grid units, of the robot at `(u, 0)`.  A follower moves as in the third
revision. -/
def GridStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (Inner n u) (FollowerStep n K Q u t) (∃ b, Base n b ∧ Wide u b ∧ LeaderStep σ n K Q b u t)

/-- **Where the two revisions agree.**  A leader moves as in the third revision if no leader is outside, the leader
is on its base column or `Homing` in the final phase and on its base column or `Ready` in the service, and one of the
two phases can be read.  The clean states of `Async/ThreeClean.lean` are meant to be of this kind. -/
theorem leaderStep_same {σ : ℝ} {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {b u : ℝ} {t : ℝ × ℝ}
    (h0 : ¬ Breaks n Q b u)
    (h1 : ∀ Ξ, Reading n K (tidy n Q) Ξ → Legit n K (tidy n Q) Ξ → u = b ∨ Homing n K (tidy n Q) b u Ξ)
    (h2 : ∀ Ξ, Servable n K (tidy n Q) Ξ → Ready n K Q b u Ξ ∨ u = b)
    (h3 : (∃ Ξ, Two.Live n K (tidy n Q) b (u, 0) Ξ) ∨ (∃ Ξ, OtherLive n K (tidy n Q) b Ξ) ∨
      (∃ Ξ, Reading n K (tidy n Q) Ξ ∧ Legit n K (tidy n Q) Ξ) ∨
      ((¬ ∃ Ξ, Reading n K (tidy n Q) Ξ) ∧ ∃ Ξ, Servable n K (tidy n Q) Ξ)) :
    LeaderStep σ n K Q b u t ↔ Three.LeaderStep σ n K Q b u t := by
  have h0' : ¬ Three.Breaks n Q b u := fun h => h0 h.2
  unfold LeaderStep Three.LeaderStep
  by_cases a1 : ∃ Ξ, Two.Live n K (tidy n Q) b (u, 0) Ξ
  · simp only [Sel, a1, true_and, not_true, false_and]
  by_cases a2 : ∃ Ξ, OtherLive n K (tidy n Q) b Ξ
  · simp only [Sel, a1, a2, h0, h0', true_and, not_true, false_and, not_false_eq_true, false_or]
  by_cases a3 : ∃ Ξ, Reading n K (tidy n Q) Ξ ∧ Legit n K (tidy n Q) Ξ
  · simp only [Sel, a1, a2, a3, h0, h0', true_and, not_true, false_and, not_false_eq_true, false_or, or_false]
    refine exists_congr fun Ξ => and_congr_right fun h => ?_
    simp only [h1 Ξ h.1 h.2, true_and, not_true, false_and, or_false]
  have a4 := ((h3.resolve_left a1).resolve_left a2).resolve_left a3
  simp only [Sel, a1, a2, a3, a4, h0, h0', true_and, not_true, false_and, not_false_eq_true, false_or,
    or_false]
  refine exists_congr fun Ξ => and_congr_right fun h => ?_
  by_cases a5 : Ready n K Q b u Ξ
  · simp only [a5, true_and, not_true, false_and, or_false]
  · simp only [(h2 Ξ h).resolve_left a5, true_and, not_true, false_and, or_false]

/-! ## The rules in the plane -/

/-- The move of a robot in a frame. -/
def OnFrame (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  ∃ α c, InFrame (O.card + 1) α c (pos own O) ∧
    ∃ z, GridStep σ (O.card + 1) (pal O) (view (O.card + 1) α c (own 1) O)
      (spot (O.card + 1) α c (own 1) own).1 z ∧ unit α c (own 1) t = (unfold (O.card + 1) z.1, z.2)

/-- **The fourth revision of the program**, as a relation between what a robot sees and its destination `t`. -/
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

/-- **SEPARATELINES with corrections, fourth revision** (our own program), for `separation/async`. -/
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

theorem breaks_mir (n : ℕ) (Q : GridView m) (b u : ℝ) :
    Breaks n (mirV Q) (-b) (-u) ↔ Breaks n Q b u := by
  unfold Breaks; simp only [ex_mirV, outside_neg, outAt_mir]

theorem need_neg (b u v : ℝ) : need (-b) (-u) v = need b u v := by
  unfold need; rw [abs_neg_sub_neg']

theorem breakMove_mir (σ : ℝ) (n κ : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    BreakMove σ n κ (mirV Q) (-b) (-u) (mir t) ↔ BreakMove (-σ) n κ Q b u t := by
  have h1 : -b + outward σ (-b) (-u) / 2 = -(b + outward (-σ) b u / 2) := by
    rw [outward_neg]; ring
  have h2 : -b + outward σ (-b) (-u) * (2 / 5) = -(b + outward (-σ) b u * (2 / 5)) := by
    rw [outward_neg]; ring
  unfold BreakMove BreakAt
  rw [h1, h2]
  simp only [tidy_mir, top_mir, ex_mirV, all_mirV, other_mir, outAt_mir, outside_neg, mir_snd,
    mk_neg, mir_inj, abs_neg_sub_neg', need_neg, ne_eq, neg_inj]

theorem homing_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) :
    Homing n K (mirV Q) (-b) (-u) Ξ ↔ Homing n K Q b u Ξ := by
  unfold Homing
  rw [mk_neg, sideOK_mir]
  simp only [all_mirV, mir_fst, foll_neg, right_mir]

theorem leaderStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ)
    (t : ℝ × ℝ) :
    LeaderStep σ n K (mirV Q) (-b) (-u) (mir t) ↔ LeaderStep (-σ) n K Q b u t := by
  unfold LeaderStep
  simp only [tidy_mir, breaks_mir, breakMove_mir, otherLive_mir, join_mir, reading_mir, legit_mir,
    callStep_mir, servable_mir, ready_mir, signalStep_mir, homing_mir, neg_inj]
  simp only [mk_neg, Two.live_mir, mir_inj]

/-- **P1 in grid units**: the rules commute with the reflection, which exchanges the sides. -/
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

/-! ## Exactly one destination per case, in grid units -/

section unique

variable {σ : ℝ} {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b : ℝ}

theorem breakMove_unique {κ : ℕ} (h : Facts n K Q u) (hb : Base n b) :
    AtMostOne (BreakMove σ n κ Q b u) := by
  rintro t t' ⟨v, ⟨⟨q, hq, hf, e⟩, hv⟩, h1⟩ ⟨v', ⟨⟨q', hq', hf', e'⟩, hv'⟩, h2⟩
  obtain rfl : v = v' := le_antisymm (e ▸ hv' q hq hf) (e' ▸ hv q' hq' hf')
  have key : AtMostOne (BreakAt σ n κ Q b u v) := by
    refine sel_unique (fun _ => sel_unique (fun _ => eq_unique) fun _ => eq_unique) fun _ =>
      sel_unique ?_ fun _ => sel_unique (fun _ => eq_unique) fun _ =>
        sel_unique (fun _ => eq_unique) fun _ => eq_unique
    rintro - t t' ⟨l, hl, ho, rfl⟩ ⟨l', hl', ho', rfl⟩
    rw [h.other_unique hb hl hl' ho.1 ho'.1]
  exact key t t' h1 h2

theorem breakMove_exists {κ : ℕ} (h : GridFacts n K (tidy n Q) b) : ∃ t, BreakMove σ n κ Q b u t := by
  obtain ⟨q, hq, hf⟩ := h.other_follower
  obtain ⟨a, ha, hm⟩ := ((tidy n Q).filter fun q => Foll n q.1.1).exists_max_image (fun q => q.1.2)
    ⟨q, Finset.mem_filter.2 ⟨hq, hf⟩⟩
  rw [Finset.mem_filter] at ha
  obtain ⟨t, ht⟩ : ∃ t, BreakAt σ n κ Q b u a.1.2 t := by
    refine sel_exists (fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩) fun _ =>
      sel_exists ?_ fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ =>
        sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩
    rintro ⟨l, hl, ho⟩
    exact ⟨_, l, hl, ho, rfl⟩
  exact ⟨t, _, ⟨⟨a, ha.1, ha.2, rfl⟩, fun q' hq' hf' => hm q' (Finset.mem_filter.2 ⟨hq', hf'⟩)⟩, ht⟩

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
    exact sel_unique (fun _ => callStep_unique) (fun _ => breakMove_unique h hb) t t' h2 h2'
  · rintro - t t' ⟨Ξ, h1, h2⟩ ⟨Ξ', h1', h2'⟩
    obtain rfl := servable_unique h1 h1'
    exact sel_unique (fun _ => signalStep_unique hσ hg hb)
      (fun _ => sel_unique (fun _ => eq_unique) fun _ => breakMove_unique h hb) t t' h2 h2'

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
    obtain ⟨t, ht⟩ := sel_exists (A := u = b ∨ Homing n K (tidy n Q) b u Ξ)
      (X := CallStep n K (tidy n Q) b u Ξ) (Y := BreakMove σ n K.card Q b u)
      (fun _ => callStep_exists Ξ) fun _ => breakMove_exists hg
    exact ⟨t, Ξ, h1, ht⟩
  · rintro ⟨-, Ξ, h1⟩
    obtain ⟨t, ht⟩ := sel_exists (A := Ready n K Q b u Ξ)
      (X := SignalStep σ n K (tidy n Q) b u Ξ)
      (Y := fun t => Sel (u = b) (t = (b, Ξ)) (BreakMove σ n K.card Q b u t))
      (fun _ => signalStep_exists Ξ) fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => breakMove_exists hg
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

/-! ### Every move stays in the cell of the robot, and a break is not taken back -/

/-- **A leader's destination is in its own cell**, whatever rule applies. -/
theorem leaderStep_cell (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b)
    {t : ℝ × ℝ} (ht : LeaderStep σ n K Q b u t) : Wide t.1 b := by
  have hg := h.gridLead hb hw
  have hz : Wide b b := wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)
  have brk : ∀ {t : ℝ × ℝ}, BreakMove σ n K.card Q b u t → Wide t.1 b := by
    rintro t ⟨v, -, ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, l, -, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩⟩⟩
    · exact hw
    · exact wide_out hσ (by norm_num) (by norm_num)
    · exact hw
    · exact hw
    · show Wide (b + outward σ b u / 2) b
      rw [div_eq_mul_inv]
      exact wide_out hσ (by norm_num) (by norm_num)
    · exact hw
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
  rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, ⟨-, Ξ, -, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, Ξ, -, ⟨-, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, Ξ, -, ⟨-, ht⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ht⟩⟩⟩ | ⟨-, ht⟩⟩⟩⟩⟩
  · exact hw
  · exact brk ht
  · exact sg ht
  · exact hw
  · rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, k, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩
    · exact hz
    · exact hz
    · exact hz
    · exact hw
  · exact brk ht
  · exact sg ht
  · exact hz
  · exact brk ht
  · exact brk ht

/-- **A break is a commitment.**  The grid rules never take back a leader that is outside its base: its next
destination is outside, not nearer to the base, and not lower.  (In the third revision a leader at `1/2` could be
sent back to `2/5`; `Async/ThreeBreakRefuted.lean`.) -/
theorem leaderStep_commits (hw : Wide u b) (ho : Outside b u) {t : ℝ × ℝ} (ht : LeaderStep σ n K Q b u t) :
    Outside b t.1 ∧ |u - b| ≤ |t.1 - b| ∧ 0 ≤ t.2 := by
  have stay : ∀ {y : ℝ}, 0 ≤ y → Outside b ((u, y) : ℝ × ℝ).1 ∧ |u - b| ≤ |((u, y) : ℝ × ℝ).1 - b| ∧
      0 ≤ ((u, y) : ℝ × ℝ).2 := fun hy => ⟨ho, le_rfl, hy⟩
  rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, v, -, ⟨hno, -⟩ | ⟨-, ⟨-, l, -, hl, rfl⟩ | ⟨-, ⟨hv, rfl⟩ |
    ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩⟩⟩ | ⟨hno, -⟩⟩
  · exact stay le_rfl
  · exact absurd ho hno
  · exact stay hl.2.2.le
  · exact stay hv.le
  · show Outside b (b + outward σ b u / 2) ∧ |u - b| ≤ |b + outward σ b u / 2 - b| ∧ (0 : ℝ) ≤ 0
    rw [add_sub_cancel_left]
    unfold Outside at ho ⊢
    unfold Wide at hw
    unfold outward
    by_cases hb : b = 0
    · subst hb
      simp only [ite_true] at ho hw ⊢
      have hu : u ≠ 0 := by rintro rfl; rw [abs_zero] at ho; norm_num at ho
      rw [ite_eq_right hu, zero_add, sub_zero]
      have e : |Real.sign u / 2| = 1 / 2 := by
        rcases sign_cases hu with e | e <;> rw [e] <;> norm_num [abs_div]
      rw [e]
      exact ⟨by norm_num, hw, le_rfl⟩
    · rw [ite_eq_right hb] at ho hw ⊢
      rw [ite_eq_right hb, add_sub_cancel_left]
      rcases sign_cases hb with e | e <;> rw [e] at ho hw ⊢
      · refine ⟨by norm_num, ?_, le_rfl⟩
        rw [abs_of_pos (by linarith), abs_of_pos (by norm_num)]; linarith [hw.2]
      · refine ⟨by norm_num, ?_, le_rfl⟩
        rw [abs_of_neg (by linarith), abs_of_neg (by norm_num)]; linarith [hw.2]
  · exact stay le_rfl
  · exact absurd (.inl ho) hno

/-- **Above `κ + 1` a leader shows no signal that a follower obeys.**  The follower is at height `0` on its
column.  So a leader that has climbed to `v + κ + 1` can cross all signal abscissae unread. -/
theorem high_silent (hb : Base n b) (hu : OnCol n u) {l : ℝ × ℝ} (hl : (K.card : ℝ) + 1 ≤ l.2) {Ξ : ℝ} {k : ℕ}
    (h : Signals n K Q b l Ξ (u, 0) k) : ¬ row Ξ k ≤ 0 := by
  obtain ⟨e, h1, h2, ho, hf, -⟩ := h
  have hd := (sig_disc (Ξ := Ξ) hb hu ho hf h1 h2).1
  rw [e] at hl
  have hk : (k : ℝ) ≤ K.card := by exact_mod_cast h2
  unfold row
  linarith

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

/-- **One destination per case, always.**  In every configuration of distinct positions of a world of the
model the fourth revision gives exactly one destination. -/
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

/-- **P4 for the fourth revision** (p. 188).  At every moment of the signalling phase (`Serving`, with the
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
  rcases ht with ⟨-, rfl⟩ | ⟨hl0, ⟨hB, -⟩ | ⟨-, ht⟩⟩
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
    rcases ht with ⟨-, ht⟩ | ⟨hnr, ht⟩
    · exact .inr (sigd ht)
    · rcases ht with ⟨-, rfl⟩ | ⟨-, -⟩
      · exact .inr hbase
      · refine absurd ?_ hnr
        unfold Ready
        rw [hT]
        exact ⟨⟨served, d1, d2, d3⟩, fun b' hb' _ l hl hw =>
          ⟨fun q hq hf _ => good q hq hf, h.disc l (hin l hl) b' hb' (h.near_of_wide hb' (hin l hl) hw)⟩⟩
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
/-- **P3 without "for ever"** (p. 187, repaired rule A), for the fourth revision: with at least two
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

A name with `P` is a proposition about the fourth revision.  All of them are STATED ONLY except P4.  `Lanes`, `Framed`, `IsGrid`,
`Clean` and `RowPhase` are those of the third revision: they speak about places and targets, not about the rule. -/

section runs

variable {δ : ℝ} {w : SepWorld}

/-- The target of robot `i` at time `t`, for the fourth revision: also for a robot that has only looked. -/
def aimAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) (i : Fin w.1.n) : P :=
  Two.aimBy program (r.state t) i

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

/-- P7 (task 6876): the fourth revision separates every world in the time of Theorem 2. -/
def P7_main : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld,
  (modelAt δ).Solves program w ∧
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-! ### The way from a frame to a clean state, in pieces -/

/-- **Task P5-b1**, STATED ONLY: a frame that is new is a level row. -/
def EnterRow : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t,
  (∀ s ≤ t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) →
  IsFrame w.1.n α c (Finset.univ.image (r.posAt (t + 1))) → RowPhase (r.posAt (t + 1)) (aimAt r (t + 1))

/-- **Task P5-b2**, STATED ONLY: the spacing of the first frame is bounded by the size of the start. -/
def Spacing : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t,
  (∀ s < t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) →
  IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1

/-- **Task P5-b3**, STATED ONLY: from a level row in a frame to a clean state. -/
def RowClean : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c s, Framed α c (r.posAt s) (aimAt r s) →
  RowPhase (r.posAt s) (aimAt r s) → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    ∃ u, s ≤ u ∧ u ≤ T ∧ Clean α c (r.posAt u) (aimAt r u) w.1.col

/-- **Task P5-b4**, STATED ONLY: every event keeps a clean state clean. -/
def CleanKeeps : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t, Clean α c (r.posAt t) (aimAt r t) w.1.col →
    Clean α c (r.posAt (t + 1)) (aimAt r (t + 1)) w.1.col

/-- **A break has begun**: a leader is outside its base.  The followers may be level. -/
def Breaking {n : ℕ} (α c : ℝ) (p : Fin n → P) : Prop :=
  ∃ b l, Leads (shape n α c p) b l ∧ Outside b (shape n α c p l).1

/-- **Task P5-b5**, STATED ONLY: from a start that is a frame the run comes to a clean state or a level row, or a
break begins. -/
def StartLeads : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T → ∃ u ≤ T,
    (Clean α c (r.posAt u) (aimAt r u) w.1.col ∨ RowPhase (r.posAt u) (aimAt r u)) ∨
      Breaking α c (r.posAt u)

/-- **Task P5-b6**, STATED ONLY: a break ends, in a run from a start that is a frame.  This is the statement that
is false for the third revision (`Async/ThreeBreakRefuted.lean`), here also for level followers. -/
def BreakEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ s, Breaking α c (r.posAt s) → ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → ∃ u, s ≤ u ∧ u ≤ T ∧
    (Clean α c (r.posAt u) (aimAt r u) w.1.col ∨ RowPhase (r.posAt u) (aimAt r u))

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

theorem epochs_earlier {s s' : ℕ} (hs : s' ≤ s) : ∀ {a T : ℕ}, r.EpochsBetween a s T → r.EpochsBetween a s' T
  | 0, _, h => hs.trans h
  | _ + 1, _, ⟨u, ⟨h1, h3⟩, h⟩ => ⟨u, ⟨hs.trans h1, fun i => by
      obtain ⟨a, b, x1, x2⟩ := h3 i
      exact ⟨a, b, hs.trans x1, x2⟩⟩, h⟩

theorem start_at (hr : EAdmitted (axesAt δ) w.1 r) : r.posAt 0 = w.1.start := by
  funext i
  show (r.c₀ i).1.1 = _
  rw [hr.1]; rfl

/-- **`P5_settle` from the statements about the frame, the row, the clean states and the break.** -/
theorem settle_of (h2b : P2_frame) (h2c : P2_enter) (he : EnterRow) (hs : Spacing) (hrow : RowClean)
    (hk : CleanKeeps) (ha : StartLeads) (hb : BreakEnds) : P5_settle := by
  obtain ⟨C₁, ha⟩ := ha
  obtain ⟨C₂, hb⟩ := hb
  obtain ⟨C₃, hrow⟩ := hrow
  refine ⟨C₁ + (C₂ + C₃), fun δ hδ w hn h2 r hr s α c hF T hE t ht => ?_⟩
  -- the first frame
  have hex : ∃ t, ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) := ⟨s, α, c, hF s le_rfl⟩
  set t₀ := Nat.find hex with ht₀
  obtain ⟨α', c', hF₀⟩ := Nat.find_spec hex
  have hmin : ∀ u < t₀, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt u)) :=
    fun u hu α c h => Nat.find_min hex hu ⟨α, c, h⟩
  have hts : t₀ ≤ s := Nat.find_min' hex ⟨α, c, hF s le_rfl⟩
  have hfr₀ := h2c δ hδ w r hr hn h2 α' c' t₀ hF₀
  have hfr := h2b δ hδ w r hr hn h2 α' c' t₀ hfr₀
  obtain ⟨rfl, rfl⟩ := frame_same hn (hF s le_rfl) (hfr s hts).isFrame
  have hα := hs δ hδ w r hr hn h2 α' c' t₀ hmin hF₀
  -- it is enough to reach a clean state
  suffices h : ∃ u ≤ T, Clean α' c' (r.posAt u) (aimAt r u) w.1.col by
    obtain ⟨u, hu, h⟩ := h
    have : ∀ v ≥ u, Clean α' c' (r.posAt v) (aimAt r v) w.1.col := fun v hv => by
      induction v, hv using Nat.le_induction with
      | base => exact h
      | succ v _ ih => exact hk δ hδ w r hr hn h2 α' c' v ih
    exact (this t (by omega)).isGrid
  have hE := epochs_earlier hts hE
  rw [add_mul, add_mul] at hE
  obtain ⟨T₁, e₁, hE⟩ := epochs_add _ hE
  obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hE
  have fin : ∀ u, t₀ ≤ u → u ≤ T₂ →
      (Clean α' c' (r.posAt u) (aimAt r u) w.1.col ∨ RowPhase (r.posAt u) (aimAt r u)) →
      ∃ u ≤ T, Clean α' c' (r.posAt u) (aimAt r u) w.1.col := by
    rintro u h1 h3 (h | h)
    · exact ⟨u, h3.trans (epochs_le e₃), h⟩
    · obtain ⟨v, -, hv, h⟩ := hrow δ hδ w hn h2 r hr α' c' u (hfr u h1) h hα T (epochs_earlier h3 e₃)
      exact ⟨v, hv, h⟩
  have l₁ := epochs_le e₁
  have l₂ := epochs_le e₂
  rcases Nat.eq_zero_or_pos t₀ with h0 | h0
  · -- the start is a frame
    have hst : IsFrame w.1.n α' c' (Finset.univ.image w.1.start) := by
      rw [← start_at hr, ← h0]; exact hF₀
    obtain ⟨u, hu, h | h⟩ := ha δ hδ w hn h2 r hr α' c' hst T₁ (epochs_earlier (Nat.zero_le _) e₁)
    · exact fin u (by omega) (by omega) h
    · obtain ⟨v, h1, h3, h⟩ := hb δ hδ w hn h2 r hr α' c' hst u h T₂ (epochs_earlier hu e₂)
      exact fin v (by omega) h3 h
  · -- the frame is entered on a level row
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have h1 := he δ hδ w r hr hn h2 α' c' d (fun u hu => hmin u (by omega)) (by
      have := hF₀; rw [← ht₀, hd] at this; exact this)
    exact fin t₀ le_rfl (by omega) (.inr (by rw [hd]; exact h1))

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

/-- **The lead back**: P7 for the fourth revision gives Theorem 2 (p. 189) as an existence statement. -/
theorem theorem2_of_P7 (h : P7_main) : Theorem2 := by
  obtain ⟨C, h⟩ := h
  refine ⟨program, C, fun δ hδ w => ⟨(h δ hδ w).1, ?_⟩⟩
  have := (h δ hδ w).2
  rwa [epochs, ← mul_assoc] at this

/-- **The assembly to the statement of the waiting task**: the open statements give `P7_main`. -/
theorem main_of_parts (h2a : P2_early) (h2b : P2_frame) (h2c : P2_enter) (h5a : P5_frame) (he : EnterRow)
    (hs : Spacing) (hrow : RowClean) (hk : CleanKeeps) (ha : StartLeads) (hb : BreakEnds) (h6 : P6_small)
    (h7a : P7_oneColour) (h7b : P7_service) : P7_main :=
  main_of (grid_of (columns_of (order_of (lanes_of h2a h2b))) h5a (settle_of h2b h2c he hs hrow hk ha hb))
    h6 h7a h7b

/-- **The whole plan**: the open statements together give Theorem 2 (p. 189) and freedom from collisions. -/
theorem theorem2_of_parts (h2a : P2_early) (h2b : P2_frame) (h2c : P2_enter) (h2d : P2_oneColour)
    (h5a : P5_frame) (he : EnterRow) (hs : Spacing) (hrow : RowClean) (hk : CleanKeeps) (ha : StartLeads)
    (hb : BreakEnds) (h6 : P6_small) (h7a : P7_oneColour) (h7b : P7_service) :
    Theorem2 ∧ CollisionFree program :=
  ⟨theorem2_of_P7 (main_of_parts h2a h2b h2c h5a he hs hrow hk ha hb h6 h7a h7b),
    collision_of (order_of (lanes_of h2a h2b)) h2d⟩

end runs

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four
