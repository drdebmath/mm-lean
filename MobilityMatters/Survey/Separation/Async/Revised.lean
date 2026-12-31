module

public import MobilityMatters.Survey.Separation.Async.Order
public import MobilityMatters.Survey.Separation.Shared.ProgramLook
public import MobilityMatters.Survey.Separation.Async.Columns

@[expose] public section

/-!
# A revised program for `separation/async`: no outdated `Line` target can pass a neighbour (design)

Hub task 6886.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored
Robots", Sections II to IV, pp. 184-189.  The label of all results is "Theorem 2 for SEPARATELINES with
corrections", never the algorithm as printed.  The program of `Async/Program.lean` (task 6852) lets a
robot pass its neighbour (`not_P2_order` in `Async/Order.lean`, task 6871).  This file changes the grid
case of that program and keeps the rest.  **It does not prove that the revised program keeps the order,
avoids collisions or separates the colours**: these are statements for later tasks.

| source | Lean name | status |
|---|---|---|
| the revised program, all cases | `Step`, `worldDest`, `program` | DEFINED |
| P1: the rules commute with every map that keeps the vertical axis | `step_map`, `worldDest_map` | PROVED |
| P1 for one frame of the axes (p. 185), and for the *Look* of `modelAt δ` | `program_frame`, `program_look` | PROVED |
| exactly one destination per case; none only for a follower to which no rule applies | `step_existsUnique_or_waits`, `step_unique`, `worldDest_spec` | PROVED |
| before the first grid the destination is that of `Async/Program.lean` | `step_early`, `worldDest_early` | PROVED |
| in a frame a follower's destination is in its column, a leader's at most `α/2` from its base | `followerStep_vertical`, `leaderStep_cell` | PROVED |
| no outdated target and no other move is pending on an unfinished row | `P2_row` | STATED ONLY |
| P2: the x-order is kept; no collision (ours, not in Theorem 2) | `P2_order`, `P2_collision` | STATED ONLY |
| P3: distinct columns (p. 187) | `P3_columns` | STATED ONLY |
| P4: the signals (p. 188) are read rightly, with followers in transit between `Ξ` and their rows | `P4_transit` | STATED ONLY |
| P5, P6, P7 | `P5_grid`, `P6_small`, `P7_main` | STATED ONLY |
| P7 gives Theorem 2 (p. 189) and the survey row | `theorem2_of_P7`, `row_of_P7` | PROVED (the implications; P7 is open) |

## What changes

All cases before the grid (`Spread`, `Rise`, `Four`, `Line`) and all rules for signals and for the final
phase are those of `Async/Program.lean`, in the same order; `Spread` stays before every grid rule.

| case | revised rule | Lean |
|---|---|---|
| frame | the grid rules apply while the followers are on their columns and every leader is less than `α/3` inwards or at most `α/2` outwards from its base, until the break is complete | `IsFrame`, `Wide`, `InFrame` |
| break complete | every leader is at exactly `α/2` from its base and nobody is higher; then everybody goes up to `L_u` | `Broken` |
| leader off its base at the height of two or more followers, no signal to hold | it goes half of the way back to its base column and `α/4` down; the others wait, except for a follower with a signal | `LeaderStep`, `OtherSkew` |
| break (repair D3) | base column first, then **up** to `α` above all followers or to the height of the other leader; at one height, both go out to exactly `α/2` | `UpStep` |
| a leader is on its way out | followers wait | `Tight`, `FollowerStep` |

`Line` stays before the grid.  With the grid first, a row on which some robots still move to their
places can look like another, narrower grid, and the leaders would move while targets are pending.

## Why no outdated `Line` target should remain: the plan for P2, NOT PROVED

1. `Line` applies only when all robots are on one row and not equidistant.  Then every robot with a move
   left moves on this row, the two ends are on their places, and nobody uses another rule until the row
   is equidistant.  So all targets belong to one grid.  This needs that no other move is pending when
   the first robot looks with `Line`: `P2_row`.
2. The row is formed by `Rise` after a complete break.  A leader leaves for `α/2` only when both leaders
   are at one height, at least `α/2` above all followers.  A leader goes up only in its base column, so at
   `α/2` it has no move left.  An outdated move of a follower ends below the leaders, so the follower
   has to finish it before it can go up to the row.
3. In a grid phase a row with a leader off its base could be formed only at the height of the
   followers.  A leader there leaves this height while the other leader waits, and no other rule takes
   a leader that is off its base to such a height.

The break also makes the row wider for even `n`: the leaders are never inside their bases when it is formed.

## Simulation (evidence, not proof)

A floating-point ASYNC simulation of a Python version (`ownscratch/lane3/t6886`: `rev.py`, `sim3.py`,
`cexfam.py`, `p4.py`); the Lean text is a transcription by hand.  It tests `P2_row` after every move, so a
single pending move of a wrong kind is a failure; the runs do not have to reach a crossing.  On the
program of task 6852 the same test fails in the first 1336 targeted runs.  With the final rules there was no failure in:
65169 runs from invalid grids and unfinished rows up to the first clean grid (`n = 5, …, 8`), 3669 runs
up to the end (`n = 2, …, 8`), 6083 runs with one robot frozen over up to 60 cycles and leaders stopped
early, from the start of `Async/Order.lean` and changed copies of it, and 60678 random views (seeds) for `P4_transit`.
Two earlier drafts failed `P2_row`; the seeds are in the notes of task 6886.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised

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

/-! ## The frame: a grid whose leaders may be on their way out -/

/-- A robot at abscissa `u` stands at the base `b`: less than `1/3` inwards, at most `1/2` outwards;
for the middle base at most `1/2` to either side. -/
def Wide (u b : ℝ) : Prop :=
  if b = 0 then |u| ≤ 1 / 2
  else -(1 / 3) < Real.sign b * (u - b) ∧ Real.sign b * (u - b) ≤ 1 / 2

/-- A robot at abscissa `u` is a follower of a frame: it stands at no base. -/
def Inner (n : ℕ) (u : ℝ) : Prop := ∀ b, Base n b → ¬ Wide u b

/-- The positions of all robots in grid units, for the robot at `(u, 0)`. -/
def pts (Q : GridView m) (u : ℝ) : Finset (ℝ × ℝ) := insert (u, 0) (Q.image Prod.fst)

/-- Every leader is less than `1/3` from its base: the frame is a grid. -/
def Tight (n : ℕ) (A : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ A, ∀ b, Base n b → Wide p.1 b → Near p.1 b

/-- At least two followers have the height `v`. -/
def Crowd (n : ℕ) (A : Finset (ℝ × ℝ)) (v : ℝ) : Prop :=
  ∃ p ∈ A, ∃ p' ∈ A, p ≠ p' ∧ Inner n p.1 ∧ Inner n p'.1 ∧ p.2 = v ∧ p'.2 = v

/-- The height `v` is at least `1/2` above every follower. -/
def High (n : ℕ) (A : Finset (ℝ × ℝ)) (v : ℝ) : Prop := ∀ p ∈ A, Inner n p.1 → p.2 + 1 / 2 ≤ v

/-- `l` is the leader with another base than `b`. -/
def Other (n : ℕ) (b : ℝ) (l : (ℝ × ℝ) × Fin m) : Prop := ∃ b', Base n b' ∧ b' ≠ b ∧ Wide l.1.1 b'

/-! ## The revised rules in grid units -/

/-- The move of a follower at `(u, 0)`: none while a leader is on its way out; obey a signal; none while
a leader is off its base at the height of two followers; otherwise the last signals. -/
def FollowerStep (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (¬ Tight n (pts Q u)) (t = (u, 0))
    (Sel (∃ t', Obey n K Q u t') (Obey n K Q u t)
      (Sel (∃ b, Base n b ∧ ∃ l ∈ Q, Wide l.1.1 b ∧ l.1.1 ≠ b ∧ Crowd n (pts Q u) l.1.2)
        (t = (u, 0))
        (∃ c ∈ K, ∃ Ξ, LastAs n K (insert ((u, 0), c) Q) u c Ξ t)))

/-- The break (repair D3, revised).  A leader goes to its base column and up, to `1` above all followers
or to the height of the other leader if that is high enough.  When both leaders are high and at one
height, they move out to exactly `1/2` from the base. -/
def UpStep (σ : ℝ) (n : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (¬ High n (pts Q u) 0 ∨ ∃ l ∈ Q, Other n b l ∧ 0 < l.1.2)
    (Sel (u ≠ b) (t = (b, 0))
      (Sel (∃ l ∈ Q, Other n b l ∧ High n (pts Q u) l.1.2)
        (∃ l ∈ Q, Other n b l ∧ High n (pts Q u) l.1.2 ∧ t = (b, l.1.2))
        (∃ p ∈ pts Q u, Inner n p.1 ∧ (∀ p' ∈ pts Q u, Inner n p'.1 → p'.2 ≤ p.2) ∧
          t = (b, p.2 + 1))))
    (Sel (∃ l ∈ Q, Other n b l ∧ l.1.2 < 0) (t = (u, 0)) (t = (b + outward σ b u / 2, 0)))

/-- The other leader is off its base at the height of two followers, and has no signal to hold. -/
def OtherSkew (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) : Prop :=
  ∃ b', Base n b' ∧ b' ≠ b ∧ ∃ l ∈ Q, Wide l.1.1 b' ∧ l.1.1 ≠ b' ∧ Crowd n (pts Q u) l.1.2 ∧
    ¬ (Tight n (pts Q u) ∧ ∃ Ξ, ActiveAt n K Q b' l.1 Ξ)

/-- The move of a leader at `(u, 0)` with base `b`. -/
def LeaderStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    Prop :=
  Sel (Tight n (pts Q u) ∧ ∃ Ξ, ActiveAt n K Q b (u, 0) Ξ) (t = (u, 0))
    (Sel (u ≠ b ∧ Crowd n (pts Q u) 0) (t = ((u + b) / 2, -(1 / 4)))
      (Sel (OtherSkew n K Q b u) (t = (u, 0))
        (Sel (¬ Tight n (pts Q u)) (UpStep σ n Q b u t)
          (Sel (∃ Ξ, Service n K Q b u Ξ) (∃ Ξ, Service n K Q b u Ξ ∧ SignalStep σ n K Q b u Ξ t)
            (Sel (∃ Ξ, OtherActive n K Q b Ξ) (t = (u, 0))
              (Sel (∃ Ξ, Final n K Q Ξ) (∃ Ξ, Final n K Q Ξ ∧ FinalStep n K Q b u Ξ t)
                (UpStep σ n Q b u t)))))))

/-- The move in a frame, in grid units, of the robot at `(u, 0)`. -/
def GridStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (Inner n u) (FollowerStep n K Q u t) (∃ b, Base n b ∧ Wide u b ∧ LeaderStep σ n K Q b u t)

/-! ## The revised rules in the plane -/

/-- The abscissae form a frame of spacing `α` about the line of symmetry `x = c`: the followers are on
their columns and every leader stands at its base in the sense of `Wide`. -/
def IsFrame (n : ℕ) (α c : ℝ) (S : Finset P) : Prop :=
  0 < α ∧ ∀ i < n, ∃ p ∈ S, Sel (Base n (i - half n)) (Wide ((p 0 - c) / α) (i - half n))
    ((p 0 - c) / α = i - half n)

/-- The break is complete: every leader is at distance exactly `α/2` from its base, and nobody is
higher than a leader. -/
def Broken (n : ℕ) (α c : ℝ) (S : Finset P) : Prop :=
  ∀ p ∈ S, ∀ b, Base n b → Wide ((p 0 - c) / α) b →
    |(p 0 - c) / α - b| = 1 / 2 ∧ ∀ q ∈ S, q 1 ≤ p 1

/-- The case of the grid rules: a frame whose break is not complete. -/
def InFrame (n : ℕ) (α c : ℝ) (S : Finset P) : Prop := IsFrame n α c S ∧ ¬ Broken n α c S

/-- The move of a robot in a frame. -/
def OnFrame (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  ∃ α c, InFrame (O.card + 1) α c (pos own O) ∧
    GridStep σ (O.card + 1) (pal O) (unitView α c (own 1) O) (unit α c (own 1) own).1
      (unit α c (own 1) t)

/-- **The revised program**, as a relation between what a robot sees and its destination `t`. -/
def Step (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  Sel ((pal O).card ≤ 1 ∧ (AllRow own O ∨ AllCol own O)) (t = own)
    (Sel (Shared own O) (Spread σ own O t)
      (Sel ((pal O).card ≤ 1) (Rise own O t)
        (Sel (O.card = 3) (Four own O t)
          (Sel (AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O)) (Line own O t)
            (Sel (∃ α c, InFrame (O.card + 1) α c (pos own O)) (OnFrame σ own O t)
              (Rise own O t))))))

/-- The only point with `X`, or `own` if there is not exactly one. -/
def only (own : P) (X : P → Prop) : P := if h : ∃! t, X t then h.choose else own

/-- The destination: the one that the revised rules give, or the own position if they do not give
exactly one. -/
def worldDest (σ : ℝ) (own : P) (O : Seen m) : P := only own (Step σ own O)

/-- **SEPARATELINES with corrections, revised**, for `separation/async`. -/
def program : ColouredProgram PlaneMultiplicity.none.level where
  dest _ v := worldDest 1 v.own v.others

theorem only_eq {own t : P} {X : P → Prop} (h : X t) (hu : ∀ t', X t' → t' = t) :
    only own X = t := by
  have h' : ∃! t, X t := ⟨t, h, hu⟩
  rw [only, dite_eq_left h']
  exact hu _ h'.choose_spec.1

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

theorem wide_neg (u b : ℝ) : Wide (-u) (-b) ↔ Wide u b := by
  have h : -Real.sign b * (-u - -b) = Real.sign b * (u - b) := by ring
  unfold Wide
  simp only [neg_eq_zero, Real.sign_neg, abs_neg, h]

theorem inner_neg (n : ℕ) (u : ℝ) : Inner n (-u) ↔ Inner n u := by
  unfold Inner; rw [all_neg]; simp only [base_neg, wide_neg]

theorem pts_mir (Q : GridView m) (u : ℝ) : pts (mirV Q) (-u) = (pts Q u).image mir := by
  unfold pts mirV
  rw [Finset.image_insert, Finset.image_image, Finset.image_image]
  rfl

theorem tight_mir (n : ℕ) (A : Finset (ℝ × ℝ)) : Tight n (A.image mir) ↔ Tight n A := by
  unfold Tight
  rw [Finset.forall_mem_image]
  refine forall₂_congr fun p _ => ?_
  rw [all_neg]
  simp only [mir_fst, base_neg, wide_neg, near_neg]

theorem crowd_mir (n : ℕ) (A : Finset (ℝ × ℝ)) (v : ℝ) : Crowd n (A.image mir) v ↔ Crowd n A v := by
  unfold Crowd
  simp only [Finset.exists_mem_image, mir_fst, mir_snd, inner_neg, ne_eq, mir_inj]

theorem high_mir (n : ℕ) (A : Finset (ℝ × ℝ)) (v : ℝ) : High n (A.image mir) v ↔ High n A v := by
  unfold High
  simp only [Finset.forall_mem_image, mir_fst, mir_snd, inner_neg]

theorem other_mir (n : ℕ) (b : ℝ) (l : (ℝ × ℝ) × Fin m) :
    Other n (-b) (mir l.1, l.2) ↔ Other n b l := by
  unfold Other
  rw [ex_neg]
  simp only [mir_fst, base_neg, wide_neg, ne_eq, neg_inj]

theorem followerStep_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    FollowerStep n K (mirV Q) (-u) (mir t) ↔ FollowerStep n K Q u t := by
  have e : mir t = (-u, 0) ↔ t = (u, 0) := by rw [mk_neg, mir_inj]
  unfold FollowerStep
  rw [pts_mir]
  refine sel_congr (not_congr (tight_mir ..)) e (sel_congr ?_ (obey_mir ..) (sel_congr ?_ e ?_))
  · rw [ex_mir]; simp only [obey_mir]
  · rw [ex_neg]
    simp only [ex_mirV, mir_fst, mir_snd, base_neg, wide_neg, crowd_mir, ne_eq, neg_inj]
  · simp only [insert_mirV, lastAs_mir]

theorem upStep_mir (σ : ℝ) (n : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    UpStep σ n (mirV Q) (-b) (-u) (mir t) ↔ UpStep (-σ) n Q b u t := by
  have h : -b + outward σ (-b) (-u) / 2 = -(b + outward (-σ) b u / 2) := by
    rw [outward_neg]; ring
  unfold UpStep
  rw [h, pts_mir]
  simp only [ex_mirV, other_mir, high_mir, Finset.exists_mem_image, Finset.forall_mem_image,
    mir_fst, mir_snd, inner_neg, mk_neg, mir_inj, ne_eq, neg_inj]

theorem otherSkew_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) :
    OtherSkew n K (mirV Q) (-b) (-u) ↔ OtherSkew n K Q b u := by
  unfold OtherSkew
  rw [ex_neg, pts_mir]
  simp only [ex_mirV, mir_fst, mir_snd, base_neg, wide_neg, crowd_mir, tight_mir, activeAt_mir,
    ne_eq, neg_inj]

theorem leaderStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ)
    (t : ℝ × ℝ) :
    LeaderStep σ n K (mirV Q) (-b) (-u) (mir t) ↔ LeaderStep (-σ) n K Q b u t := by
  have h : (-u + -b) / 2 = -((u + b) / 2) := by ring
  unfold LeaderStep
  rw [h, pts_mir]
  simp only [mk_neg, activeAt_mir, service_mir, signalStep_mir, otherActive_mir, final_mir,
    finalStep_mir, upStep_mir, otherSkew_mir, tight_mir, crowd_mir, mir_inj, ne_eq, neg_inj]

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

theorem isFrame_map (n : ℕ) (α c : ℝ) (own : P) (O : Seen m) :
    IsFrame n (g.s * α) (g.a + g.ε * g.s * c) (pos (g.f own) (g.map O)) ↔
      IsFrame n α c (pos own O) := by
  unfold IsFrame
  rw [mul_pos_iff_of_pos_left g.hs]
  refine and_congr Iff.rfl ?_
  simp only [g.ex_pos, g.x_unit]
  rcases g.hε with h | h <;> rw [h]
  · simp only [one_mul]
  · rw [← AxisMap.all_column (p := fun d => ∃ q ∈ pos own O, Sel (Base n d)
      (Wide ((q 0 - c) / α) d) ((q 0 - c) / α = d))]
    refine forall₂_congr fun i _ => exists_congr fun q => and_congr_right fun _ => ?_
    refine sel_congr (base_neg ..).symm ?_ ?_
    · rw [← wide_neg]; simp only [neg_mul, one_mul, neg_neg]
    · simp only [neg_mul, one_mul, neg_eq_iff_eq_neg]

theorem broken_map (n : ℕ) (α c : ℝ) (own : P) (O : Seen m) :
    Broken n (g.s * α) (g.a + g.ε * g.s * c) (pos (g.f own) (g.map O)) ↔
      Broken n α c (pos own O) := by
  unfold Broken
  simp only [g.all_pos, g.x_unit, g.y_le]
  refine forall₂_congr fun p _ => ?_
  rcases g.hε with h | h <;> rw [h]
  · simp only [one_mul]
  · rw [all_neg]
    simp only [neg_mul, one_mul, base_neg, wide_neg, abs_neg_sub_neg']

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

/-! ## The columns of a frame -/

theorem sign_cases {b : ℝ} (hb : b ≠ 0) : Real.sign b = 1 ∨ Real.sign b = -1 := by
  rcases lt_or_gt_of_ne hb with h | h
  · exact .inr (Real.sign_of_neg h)
  · exact .inl (Real.sign_of_pos h)

theorem Wide.abs {u b : ℝ} (h : Wide u b) : |u - b| ≤ 1 / 2 := by
  unfold Wide at h
  split_ifs at h with hb
  · rw [hb, sub_zero]; exact h
  · rw [abs_le]
    rcases sign_cases hb with e | e <;> rw [e] at h <;> constructor <;> linarith [h.1, h.2]

theorem wide_of_near {u b : ℝ} (h : Near u b) : Wide u b := by
  unfold Near at h
  unfold Wide
  split_ifs with hb
  · rw [hb, sub_zero] at h; linarith
  · rw [abs_lt] at h
    rcases sign_cases hb with e | e <;> rw [e] <;> constructor <;> linarith [h.1, h.2]

theorem Inner.foll {n : ℕ} {u : ℝ} (h : Inner n u) : Foll n u :=
  fun b hb hn => h b hb (wide_of_near hn)

/-- The abscissa `v` belongs to column `i` of a frame. -/
def FCol (n i : ℕ) (v : ℝ) : Prop :=
  Sel (Base n (i - half n)) (Wide v (i - half n)) (v = i - half n)

theorem FCol.abs {n i : ℕ} {v : ℝ} (h : FCol n i v) : |v - (i - half n)| ≤ 1 / 2 := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact h.abs
  · rw [h]; norm_num

/-- Two neighbouring columns are not both bases. -/
theorem not_base_succ {n i : ℕ} (hn : 5 ≤ n) (h : Base n ((i : ℝ) - half n))
    (h' : Base n (((i + 1 : ℕ) : ℝ) - half n)) : False := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  unfold Base half at h h'
  push_cast at h'
  by_cases ho : Odd n
  · rw [ite_eq_left ho] at h h'; linarith
  · rw [ite_eq_right ho] at h h'
    rcases h with h | h <;> rcases h' with h' | h' <;> linarith

theorem FCol.lt {n i j : ℕ} {v v' : ℝ} (hn : 5 ≤ n) (h : FCol n i v) (h' : FCol n j v')
    (hij : i < j) : v < v' := by
  have h1 := abs_le.1 h.abs
  have h2 := abs_le.1 h'.abs
  rcases Nat.lt_or_ge (i + 1) j with hj | hj
  · have : (i : ℝ) + 2 ≤ j := by exact_mod_cast hj
    linarith [h1.2, h2.1]
  · obtain rfl : j = i + 1 := by omega
    have hc : ((i + 1 : ℕ) : ℝ) = i + 1 := by push_cast; ring
    rcases h with ⟨hb, -⟩ | ⟨-, e⟩
    · rcases h' with ⟨hb', -⟩ | ⟨-, e'⟩
      · exact (not_base_succ hn hb hb').elim
      · rw [e', hc]; linarith [h1.2]
    · have := h2.1
      rw [hc] at this
      rw [e]; linarith

theorem FCol.index {n i j : ℕ} {v : ℝ} (hn : 5 ≤ n) (h : FCol n i v) (h' : FCol n j v) : i = j := by
  rcases lt_trichotomy i j with hl | hl | hl
  · exact absurd (h.lt hn h' hl) (lt_irrefl _)
  · exact hl
  · exact absurd (h'.lt hn h hl) (lt_irrefl _)

theorem fcol_of_wide {n : ℕ} (hn : 5 ≤ n) {b v : ℝ} (hb : Base n b) (h : Wide v b) :
    ∃ j < n, b = (j : ℝ) - half n ∧ FCol n j v := by
  obtain ⟨j, hj, rfl⟩ := base_index (by omega) hb
  exact ⟨j, hj, rfl, .inl ⟨hb, h⟩⟩

theorem wide_unique {n : ℕ} (hn : 5 ≤ n) {b b' v : ℝ} (hb : Base n b) (hb' : Base n b')
    (h : Wide v b) (h' : Wide v b') : b = b' := by
  obtain ⟨j, -, rfl, hc⟩ := fcol_of_wide hn hb h
  obtain ⟨j', -, rfl, hc'⟩ := fcol_of_wide hn hb' h'
  rw [hc.index hn hc']

theorem inner_of_fcol {n i : ℕ} (hn : 5 ≤ n) (hb : ¬ Base n (i - half n)) {v : ℝ}
    (h : FCol n i v) : Inner n v := by
  intro b hb' hw
  obtain ⟨j, -, rfl, hc⟩ := fcol_of_wide hn hb' hw
  exact hb (h.index hn hc ▸ hb')

/-- What the rules need to know of the other robots `Q` of a frame, seen by the robot at `u`. -/
structure FrameFacts (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) : Prop where
  n5 : 5 ≤ n
  inj : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ i, FCol n i q.1.1 → FCol n i q'.1.1 → q = q'
  full : ∀ i < n, FCol n i u ∨ ∃ q ∈ Q, FCol n i q.1.1
  grid : Tight n (pts Q u) → GridFacts n K Q u

namespace FrameFacts

variable {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u : ℝ}

theorem exists_inner (h : FrameFacts n K Q u) : ∃ p ∈ pts Q u, Inner n p.1 := by
  have hn := h.n5
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨i, hi, hb⟩ : ∃ i < n, ¬ Base n ((i : ℝ) - half n) := by
    by_cases ho : Odd n
    · refine ⟨0, by omega, ?_⟩
      unfold Base half; rw [ite_eq_left ho]; push_cast; intro e; linarith
    · refine ⟨1, by omega, ?_⟩
      unfold Base half; rw [ite_eq_right ho]; push_cast; rintro (e | e) <;> linarith
  rcases h.full i hi with hc | ⟨q, hq, hc⟩
  · exact ⟨(u, 0), Finset.mem_insert_self _ _, inner_of_fcol hn hb hc⟩
  · exact ⟨q.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq), inner_of_fcol hn hb hc⟩

/-- There is at most one other leader. -/
theorem other_unique (h : FrameFacts n K Q u) {b : ℝ} (hb : Base n b) {l l' : (ℝ × ℝ) × Fin m}
    (hl : l ∈ Q) (hl' : l' ∈ Q) (h1 : Other n b l) (h2 : Other n b l') : l = l' := by
  obtain ⟨a, ha, hab, hw⟩ := h1
  obtain ⟨a', ha', hab', hw'⟩ := h2
  have e : a = a' := by
    unfold Base at hb ha ha'
    split_ifs at hb ha ha' with ho
    · exact absurd (ha.trans hb.symm) hab
    · rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;>
        first | rfl | exact absurd rfl hab | exact absurd rfl hab'
  subst e
  obtain ⟨j, -, rfl, hc⟩ := fcol_of_wide h.n5 ha hw
  exact h.inj l hl l' hl' j hc (.inl ⟨ha, hw'⟩)

end FrameFacts

/-! ## At most one destination per case, in grid units -/

section unique

variable {σ : ℝ} {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b : ℝ}

theorem followerStep_unique (h : FrameFacts n K Q u) (hu : Inner n u) :
    AtMostOne (FollowerStep n K Q u) := by
  refine sel_unique (fun _ => eq_unique) fun ht => ?_
  have hg := h.grid (not_not.1 ht)
  refine sel_unique (fun _ _ _ => obey_unique hg) fun _ =>
    sel_unique (fun _ => eq_unique) fun _ t t' => ?_
  rintro ⟨c, hc, Ξ, h1⟩ ⟨c', hc', Ξ', h2⟩
  exact last_unique hg hu.foll hc hc' h1 h2

theorem upStep_unique (h : FrameFacts n K Q u) (hb : Base n b) : AtMostOne (UpStep σ n Q b u) := by
  refine sel_unique (fun _ => sel_unique (fun _ => eq_unique) fun _ => sel_unique ?_ ?_)
    fun _ => sel_unique (fun _ => eq_unique) fun _ => eq_unique
  · rintro - t t' ⟨l, hl, ho, -, rfl⟩ ⟨l', hl', ho', -, rfl⟩
    rw [h.other_unique hb hl hl' ho ho']
  · rintro - t t' ⟨p, hp, hi, hm, rfl⟩ ⟨p', hp', hi', hm', rfl⟩
    rw [le_antisymm (hm' p hp hi) (hm p' hp' hi')]

theorem upStep_exists (h : FrameFacts n K Q u) : ∃ t, UpStep σ n Q b u t := by
  refine sel_exists (fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists ?_ ?_)
    fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩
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
  refine sel_unique (fun _ => eq_unique) fun ha => sel_unique (fun _ => eq_unique) fun _ =>
    sel_unique (fun _ => eq_unique) fun _ => sel_unique (fun _ => upStep_unique h hb) fun ht => ?_
  have ht' := not_not.1 ht
  have hg := h.grid ht'
  have hn : Near u b := ht' _ (Finset.mem_insert_self _ _) b hb hu
  have ha' : ¬ ∃ Ξ, ActiveAt n K Q b (u, 0) Ξ := fun e => ha ⟨ht', e⟩
  have old := Async.leaderStep_unique hσ hg hb hn
  refine sel_unique (fun hs t t' h1 h2 => ?_) fun hs => sel_unique (fun _ => eq_unique) fun ho =>
    sel_unique (fun hf t t' h1 h2 => ?_) fun _ => upStep_unique h hb
  · exact old _ _ (.inr ⟨ha', .inl ⟨hs, h1⟩⟩) (.inr ⟨ha', .inl ⟨hs, h2⟩⟩)
  · exact old _ _ (.inr ⟨ha', .inr ⟨hs, .inr ⟨ho, .inl ⟨hf, h1⟩⟩⟩⟩)
      (.inr ⟨ha', .inr ⟨hs, .inr ⟨ho, .inl ⟨hf, h2⟩⟩⟩⟩)

/-- **A leader has a destination in every case of the table.** -/
theorem leaderStep_exists (h : FrameFacts n K Q u) (hb : Base n b) (hu : Wide u b) :
    ∃ t, LeaderStep σ n K Q b u t := by
  refine sel_exists (fun _ => ⟨_, rfl⟩) fun ha => sel_exists (fun _ => ⟨_, rfl⟩) fun _ =>
    sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists (fun _ => upStep_exists h) fun ht => ?_
  have ht' := not_not.1 ht
  have hn : Near u b := ht' _ (Finset.mem_insert_self _ _) b hb hu
  obtain ⟨t, ho⟩ := Async.leaderStep_exists (σ := σ) (h.grid ht') hb hn
  rcases ho with ⟨a, -⟩ | ⟨-, ⟨hs, h1⟩ | ⟨hs, ⟨a, h1⟩ | ⟨a, ⟨hf, h1⟩ | ⟨hf, -⟩⟩⟩⟩
  · exact absurd ⟨ht', a⟩ ha
  · exact ⟨t, .inl ⟨hs, h1⟩⟩
  · exact ⟨t, .inr ⟨hs, .inl ⟨a, h1⟩⟩⟩
  · exact ⟨t, .inr ⟨hs, .inr ⟨a, .inl ⟨hf, h1⟩⟩⟩⟩
  · obtain ⟨t', h'⟩ := upStep_exists (σ := σ) (b := b) h
    exact ⟨t', .inr ⟨hs, .inr ⟨a, .inr ⟨hf, h'⟩⟩⟩⟩

/-- **The revised grid rules give at most one destination.** -/
theorem gridStep_unique (hσ : σ = 1 ∨ σ = -1) (h : FrameFacts n K Q u) :
    AtMostOne (GridStep σ n K Q u) := by
  refine sel_unique (fun hu => followerStep_unique h hu) (fun _ t t' => ?_)
  rintro ⟨b, hb, hw, h1⟩ ⟨b', hb', hw', h2⟩
  obtain rfl := wide_unique h.n5 hb hb' hw hw'
  exact leaderStep_unique hσ h hb hw _ _ h1 h2

/-! ### Every move stays in the cell of the robot -/

/-- A follower of a frame moves only vertically. -/
theorem followerStep_vertical {t : ℝ × ℝ} (h : FollowerStep n K Q u t) : t.1 = u := by
  rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, h⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, c, -, Ξ, -, -, h⟩⟩⟩
  · rfl
  · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; rfl
  · rfl
  · rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> rfl

theorem sig_cell (n κ : ℕ) (b Ξ v : ℝ) (k : ℕ) : |(sig n κ b Ξ v k).1 - b| ≤ 1 / 2 := by
  have h1 : |Real.sign (v - b)| ≤ 1 := by
    rcases Real.sign_apply_eq (v - b) with e | e | e <;> rw [e] <;> norm_num
  have h2 := Real.abs_cos_le_one (ang n κ b v k)
  have e : (sig n κ b Ξ v k).1 - b = Real.sign (v - b) * Real.cos (ang n κ b v k) / 3 := by
    unfold sig; ring
  rw [e, abs_div, abs_mul]
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  rw [show |(3 : ℝ)| = 3 by norm_num]
  linarith

theorem outward_abs (hσ : σ = 1 ∨ σ = -1) (b u : ℝ) : |outward σ b u| ≤ 1 := by
  have hs : ∀ z : ℝ, |Real.sign z| ≤ 1 := fun z => by
    rcases Real.sign_apply_eq z with e | e | e <;> rw [e] <;> norm_num
  unfold outward
  split_ifs
  · rcases hσ with e | e <;> rw [e] <;> norm_num
  · exact hs _
  · exact hs _

/-- **A leader stays within half a spacing of its base**, whatever rule applies. -/
theorem leaderStep_cell (hσ : σ = 1 ∨ σ = -1) (hu : Wide u b) {t : ℝ × ℝ}
    (h : LeaderStep σ n K Q b u t) : |t.1 - b| ≤ 1 / 2 := by
  have h0 := hu.abs
  have hz : |b - b| ≤ (1 : ℝ) / 2 := by norm_num
  have up : UpStep σ n Q b u t → |t.1 - b| ≤ 1 / 2 := by
    rintro (⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, l, -, -, -, rfl⟩ | ⟨-, p, -, -, -, rfl⟩⟩⟩ |
      ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩)
    · exact hz
    · exact hz
    · exact hz
    · exact h0
    · have := outward_abs hσ b u
      show |b + outward σ b u / 2 - b| ≤ 1 / 2
      rw [add_sub_cancel_left, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      linarith
  rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, h⟩ | ⟨-, ⟨-, Ξ, -, h⟩ |
    ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, Ξ, -, h⟩ | ⟨-, h⟩⟩⟩⟩⟩⟩⟩
  · exact h0
  · show |(u + b) / 2 - b| ≤ 1 / 2
    rw [show (u + b) / 2 - b = (u - b) / 2 by ring, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_nonneg (u - b)]
  · exact h0
  · exact up h
  · rcases h with ⟨-, ⟨-, q, -, -, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, q, -, -, -, rfl⟩ | ⟨-, rfl⟩⟩
    · exact sig_cell ..
    · exact h0
    · exact sig_cell ..
    · exact hz
  · exact h0
  · rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, k, -, rfl⟩ | ⟨-, rfl⟩⟩⟩
    · exact hz
    · exact hz
    · exact hz
    · exact h0
  · exact up h

end unique

/-! ## One destination per case, in the plane -/

section plane

variable {own : P} {c₀ : Fin m} {O : Seen m}

/-- The robots of a frame in the order of the columns. -/
theorem frame_order {S : Finset P} (h5 : 5 ≤ S.card) {α c : ℝ} (hg : IsFrame S.card α c S) :
    ∃ f : Fin S.card → P, (∀ i, f i ∈ S) ∧ (∀ p ∈ S, ∃ i, f i = p) ∧
      StrictMono (fun i => f i 0) ∧ ∀ i : Fin S.card, FCol S.card i ((f i 0 - c) / α) := by
  have h' : ∀ i : Fin S.card, ∃ p ∈ S, FCol S.card i ((p 0 - c) / α) := fun i => hg.2 i i.isLt
  choose f hf hc using h'
  have hm : StrictMono (fun i => f i 0) := by
    intro i j hij
    have := (hc i).lt h5 (hc j) hij
    rw [div_lt_div_iff_of_pos_right hg.1] at this
    show f i 0 < f j 0
    linarith
  have hinj : Function.Injective f := fun i j e => hm.injective (congrArg (fun p : P => p 0) e)
  have himg : Finset.univ.image f = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp; exact hf i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨f, hf, fun p hp => ?_, hm, hc⟩
  rw [← himg] at hp
  obtain ⟨i, -, e⟩ := Finset.mem_image.1 hp
  exact ⟨i, e⟩

/-- The spacing and the line of symmetry of a frame of at least five robots are unique. -/
theorem frame_unique {S : Finset P} (h5 : 5 ≤ S.card)
    {α c α' c' : ℝ} (hg : IsFrame S.card α c S) (hg' : IsFrame S.card α' c' S) :
    α = α' ∧ c = c' := by
  obtain ⟨f, hf, hfs, hm, hc⟩ := frame_order h5 hg
  obtain ⟨f', hf', hfs', hm', hc'⟩ := frame_order h5 hg'
  have hff : (fun i => f i 0) = fun i => f' i 0 := by
    rw [← hm.range_inj_of_wellFoundedLT hm']
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, e⟩ := hfs' _ (hf i)
      exact ⟨j, by simp [e]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, e⟩ := hfs _ (hf' i)
      exact ⟨j, by simp [e]⟩
  have h5r : (5 : ℝ) ≤ S.card := by exact_mod_cast h5
  obtain ⟨j, hj, hb1, hb2⟩ : ∃ j : ℕ, j + 1 < S.card ∧ ¬ Base S.card (j - half S.card) ∧
      ¬ Base S.card ((j + 1 : ℕ) - half S.card) := by
    by_cases ho : Odd S.card
    · refine ⟨0, by omega, ?_, ?_⟩ <;> unfold Base half <;> rw [ite_eq_left ho] <;> push_cast <;>
        intro e <;> linarith
    · refine ⟨1, by omega, ?_, ?_⟩ <;> unfold Base half <;> rw [ite_eq_right ho] <;> push_cast <;>
        rintro (e | e) <;> linarith
  have key : ∀ i : Fin S.card, ¬ Base S.card (((i : ℕ) : ℝ) - half S.card) →
      c + α * ((i : ℕ) - half S.card) = c' + α' * ((i : ℕ) - half S.card) := by
    intro i hb
    have e1 : (f i 0 - c) / α = (i : ℕ) - half S.card := by
      rcases hc i with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hb
      · exact h
    have e2 : (f' i 0 - c') / α' = (i : ℕ) - half S.card := by
      rcases hc' i with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hb
      · exact h
    rw [div_eq_iff hg.1.ne'] at e1
    rw [div_eq_iff hg'.1.ne'] at e2
    have e3 : f i 0 = f' i 0 := congrFun hff i
    linarith
  have k1 := key ⟨j, by omega⟩ hb1
  have k2 := key ⟨j + 1, hj⟩ hb2
  simp only at k1 k2
  push_cast at k2
  have hα : α = α' := by linarith
  subst hα
  exact ⟨rfl, by linarith⟩

theorem pts_unit (α c : ℝ) (own : P) (O : Seen m) :
    pts (unitView α c (own 1) O) (unit α c (own 1) own).1 =
      (pos own O).image (unit α c (own 1)) := by
  have e : unit α c (own 1) own = ((unit α c (own 1) own).1, 0) := by
    unfold unit; rw [sub_self, zero_div]
  unfold pts unitView pos
  rw [Finset.image_insert, Finset.image_image, Finset.image_image, ← e]
  rfl

/-- What the robot sees of a frame, in grid units. -/
theorem frameFacts (h : Scene own c₀ O) (h5 : 5 ≤ O.card + 1) {α c : ℝ}
    (hg : IsFrame (O.card + 1) α c (pos own O)) :
    FrameFacts (O.card + 1) (pal O) (unitView α c (own 1) O) (unit α c (own 1) own).1 := by
  have hg0 := hg
  have h50 := h5
  rw [← h.card_pos] at hg h5
  obtain ⟨f, hf, hfs, hm, hc⟩ := frame_order h5 hg
  have hcard : ∀ (i : ℕ) (v : ℝ), FCol (pos own O).card i v → FCol (O.card + 1) i v :=
    fun i v hv => by rwa [h.card_pos] at hv
  refine ⟨h50, ?_, ?_, fun ht => gridFacts h h50 ⟨hg.1, fun i hi => ?_⟩⟩
  · intro q hq q' hq' i hi hi'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hq'
    obtain ⟨j, hj⟩ := hfs z.1 (mem_pos hz)
    obtain ⟨j', hj'⟩ := hfs z'.1 (mem_pos hz')
    have hi1 : FCol (O.card + 1) i ((z.1 0 - c) / α) := hi
    have hi2 : FCol (O.card + 1) i ((z'.1 0 - c) / α) := hi'
    rw [← hj] at hi1
    rw [← hj'] at hi2
    have a1 := hi1.index h50 (hcard _ _ (hc j))
    have a2 := hi2.index h50 (hcard _ _ (hc j'))
    have : j = j' := Fin.ext (a1.symm.trans a2)
    rw [h.inj z hz z' hz' (by rw [← hj, ← hj', this])]
  · intro i hi
    obtain ⟨p, hp, hpc⟩ := hg0.2 i hi
    rcases of_mem_pos hp with rfl | ⟨q, hq, rfl⟩
    · exact .inl hpc
    · exact .inr ⟨(unit α c (own 1) q.1, q.2), Finset.mem_image_of_mem _ hq, hpc⟩
  · obtain ⟨p, hp, hpc⟩ := hg0.2 i hi
    refine ⟨p, hp, ?_⟩
    rcases hpc with ⟨hb, hw⟩ | hpc
    · refine .inl ⟨hb, ?_⟩
      rw [pts_unit] at ht
      exact ht _ (Finset.mem_image_of_mem _ hp) _ hb hw
    · exact .inr hpc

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

/-! ## The statements for the follow-up tasks: STATED ONLY

They are propositions about the revised program.  None is proved here. -/

/-- The epochs of the source: `n (⌈h/δ⌉ + ⌈w/δ⌉)`. -/
def epochs (δ : ℝ) (w : ColouredWorld) : ℕ := w.n * (⌈height w / δ⌉₊ + ⌈width w / δ⌉₊)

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

/-- The robots `R` of a grid in the signalling phase with the row `Ξ`, seen at any moment.  A follower is
on `Ξ`, on its row, **or in transit between the two while its leader still holds the signal**; a leader
is at its base or off its column in the closed lower half disc, and a signal shown is a right one. -/
structure Serving (n : ℕ) (K : Finset (Fin m)) (R : GridView m) (Ξ : ℝ) : Prop where
  n5 : 5 ≤ n
  col : ∀ q ∈ R, ∃ i < n, Col n i q.1.1
  full : ∀ i < n, ∃ q ∈ R, Col n i q.1.1
  inj : ∀ q ∈ R, ∀ q' ∈ R, ∀ i, Col n i q.1.1 → Col n i q'.1.1 → q = q'
  colours : R.image Prod.snd = K
  two : 2 ≤ K.card
  twice : ∀ q ∈ R, ∃ q' ∈ R, q' ≠ q ∧ q'.2 = q.2
  disc : ∀ l ∈ R, ∀ b, Base n b → Near l.1.1 b →
    l.1.2 ≤ Ξ ∧ |l.1.1 - b| ^ 2 + (l.1.2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧ (l.1.1 = b → l.1.2 = Ξ)
  place : ∀ q ∈ R, Foll n q.1.1 → Good K Ξ q ∨
    (row Ξ (rk K q.2) < q.1.2 ∧ q.1.2 < Ξ ∧ ∃ b, Base n b ∧ ∃ l ∈ R, Near l.1.1 b ∧
      Signals n K R b l.1 Ξ q.1 (rk K q.2))
  right : ∀ l ∈ R, ∀ b, Base n b → Near l.1.1 b → ∀ q ∈ R, ∀ k,
    Signals n K R b l.1 Ξ q.1 k → k = rk K q.2
  todo : ∃ q ∈ R, Foll n q.1.1 ∧ ¬ Right K Ξ q

/-- P4 with followers in transit, STATED ONLY: at every moment of the signalling phase a *Look* of a
follower of colour `c` gives its own position or its right row, and a *Look* of a leader gives a point
of its closed lower half disc.  (`Async/Decode.lean` has the case without a follower in transit.) -/
def P4_transit : Prop := ∀ (m n : ℕ) (σ : ℝ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ)
  (c : Fin m) (Ξ : ℝ) (t : ℝ × ℝ), (σ = 1 ∨ σ = -1) → ((u, 0), c) ∉ Q →
  Serving n K (insert ((u, 0), c) Q) Ξ → GridStep σ n K Q u t →
    (Foll n u → t = (u, 0) ∨ t = (u, row Ξ (rk K c))) ∧
    ∀ b, Base n b → Near u b → t.2 ≤ Ξ ∧ |t.1 - b| ^ 2 + (t.2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2

/-- P5, STATED ONLY: from any start to a grid that stays. -/
def P5_grid : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T →
    ∃ α c, ∀ t ≥ T, IsGrid w.1.n α c (Finset.univ.image (r.posAt t))

/-- P6, STATED ONLY: teams of at most four robots. -/
def P6_small : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n ≤ 4 →
  (modelAt δ).Solves program w ∧
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-- P7, STATED ONLY: the revised program separates every world in the time of Theorem 2. -/
def P7_main : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld,
  (modelAt δ).Solves program w ∧
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-- **The lead back**: P7 for the revised program gives Theorem 2 (p. 189) as an existence statement. -/
theorem theorem2_of_P7 (h : P7_main) : Theorem2 := by
  obtain ⟨C, h⟩ := h
  refine ⟨program, C, fun δ hδ w => ⟨(h δ hδ w).1, ?_⟩⟩
  have := (h δ hδ w).2
  rwa [epochs, ← mul_assoc] at this

/-- P7 for the revised program gives the survey row; no row is booked here, since P7 is open. -/
theorem row_of_P7 (h : P7_main) :
    Claims.separation.obligation_Flocchini2025Separation_async_1
      model_async model_async_assumptions :=
  row_of_theorem2 (theorem2_of_P7 h)

end

end MobilityMatters.Survey.Separation.Async.Revised
