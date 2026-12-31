module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Runs

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: a design for `compact_skyline`

Hub task #7004 (proof design for hub task #1765, `compact_skyline`, Compact.lean). **This is our own
schedule, not the printed one.** It starts from the rule of [Michail2019Transformation] Theorem 19
(p. 32): always move the rightmost clockwise module that may leave, along the clockwise perimeter, to
the line that grows to the right of the lowest module of the rightmost column (Theorem 14, p. 29-30).
The printed proof says that pipelining is blocked only in dead-end tunnels of height 1, which the
walkers shortcut. In the move model of `GoodStep` (disjoint sweeps, static supports, static modules
connected) three more things can happen, and the rule here has a clause for each:

* the perimeter comes near itself across a gap that no single module can cross (a narrow diagonal
  corridor), so that walkers would go through the loop between one at a time: a walker is **parked**
  there, and a second one fills the diagonal contact that arises, which cuts the loop off (`Stops`);
* a diagonal contact of two modules closes a pocket and all modules outside are cut vertices (the
  16-cell example of hub task #1024): a module from inside the pocket **plugs** the contact
  (`PlugAt`), if necessary at a contact deeper inside (`Nested`);
* parked modules with nothing left beyond them are **released** (`Releases`) and leave as the others.

The rounds of the rule are a *sequential* plan (`SeqPlan`). The timetable is explicit (`start`): a walk
moves in every step once it has started, and round `m + 1` starts `C (c m + c (m + 1))` steps after
round `m`, where the charge `c m` is one, plus the wait for the last walk and for the last walk that
reached the line (`localLag`), plus the length of the walk if it is a plug.

**This design has failed (24 Dec 2026).** Of its obligations O3, O6 and O7 are refuted, so the assembly
`compactSkyline_of_design` has false hypotheses and says nothing about #1765. O1, O2 and O4 are proved
and may be reused. `compact_skyline` itself is not refuted; the second design is CompactDesignTwo.lean.

**Proved here:** the assembly `compactSkyline_of_design`: the obligations O1-O8 give the statement of
#1765. They are named `Prop`s and hypotheses of the assembly.

| Source | Lean name | Status |
|---|---|---|
| statement of hub task #1765, for [Michail2019Transformation] Thm 19 p. 32 | `CompactSkyline` | PROVED (CONDITIONAL: O1 `ScheduleSound`, O2 `InvKept`, O3 `Progress`, O4 `RouteLegal`, O5 `WalkShort`, O6 `ChargeLinear`, O7 `LagLocal`, O8 `RestConnected`) by `compactSkyline_of_design`; O3, O6, O7 are false, so it cannot be applied |
| O1, a separated timetable of a sequential plan is a good run (own) | `ScheduleSound` | PROVED: `scheduleSound` (DesignSchedule.lean, #7011) |
| O2, the invariant `Inv` of the rule (own) | `InvKept` | PROVED: `invKept` (DesignInvariant.lean, #7014) |
| O3, the rule is never stuck (own) | `Progress` | REFUTED: `not_progress` (DesignProgress.lean, #7015) |
| O4, routes are legal walks (own; cf. Lemma 11-13 p. 28-29) | `RouteLegal` | PROVED: `routeLegal` (DesignRoute.lean, #7009) |
| O5, walks are linearly long (own) | `WalkShort` | STATED ONLY |
| O6, the charges add up to `O(n)` (own) | `ChargeLinear` | REFUTED: `not_chargeLinear` (DesignCharge.lean, #7010) |
| O7, waiting for the recent walks is enough (own) | `LagLocal` | REFUTED: `not_lagLocal` (DesignLag.lean, #7016) |
| O8, the modules at rest stay connected (own) | `RestConnected` | STATED ONLY |
| the rounds form a sequential plan, given O2 and O4 | `IsRun.seqPlan` | PROVED (CONDITIONAL: O2, O4) |
| the rule ends in the line, given O2, O3 and O6 | `exists_finished` | PROVED (CONDITIONAL: O2, O3, O6) |
| the line is a skyline; an anchor exists | `line_skyline`, `exists_anchor` | PROVED |

## Proof tasks as planned on 24 Dec 2026, now closed (flat; each uses only the definitions of this file, and O2 where stated)

1. O1 `ScheduleSound`: label the modules along the plan; the modules in motion at time `t` are those of
   the walks under way, so the static set is the set of `Settled`. No contour, no rule. Do this first.
2. O4 `RouteLegal`: one step of `fwd` that changes the cell is a legal move; loop erasure keeps this.
3. O5 `WalkShort`: the cells of a route are distinct and each is next to a module; plugs by O6.
4. O2 `InvKept`: by cases on `Round`; `side` needs that a parked walk stops before the line.
5. O3 `Progress`: planar part. Without an event every scanned module is a cut vertex or parked; a leaf
   block of the shape then lies behind a contact, and a module of an innermost pocket can plug it.
6. O7 `LagLocal`: a walk that is not recent is ahead of the last walk that reached the line.
7. O8 `RestConnected`: the final cell of a walk under way is not needed for the modules at rest.
8. O6 `ChargeLinear`: the amortisation, the hard part of the program. A loop of the contour that delays
   a walk is cut off by the parked modules, or disappears with the next module that leaves.

## Tests (evidence, not proof; programs and parameters in the notes of hub task #7004)

The rule was run with an independent check of `GoodStep` on all shapes of at most 12 modules, on random
mazes and nested pockets of up to 450 modules, and against a hill-climbing adversary. O2 to O8 held in
every run of the final rule, O7 and O8 with `C = 8`, and in the measured cases O7 with `C = 1`; the
largest total charge found was `8.4 n` (at 110 modules), and the greedy timetable took at most about
`6 n` steps.
O6 and O7 are therefore supported by measurements only: a shape family that breaks them is not excluded.
The adversary's search for a large total charge had not levelled off when it stopped, so `8.4 n` is not an
estimate of the constant in O6. The proof of O6 must not use O5, whose plug case rests on O6.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

/-! ## Single moves and timetables (independent of the rule) -/

/-- The support cells of the move `a → b` along the support direction `d`: the pivot `a + d` of a
rotation, the line `a + d`, `b + d` of a sliding. -/
def mvSupp (a b d : Cell) : Set Cell := {c | c = a + d ∨ (grid.Adj a b ∧ c = b + d)}

/-- The cells swept by the move `a → b`: start, end, and the corner `b - d` of a rotation. -/
def mvSwept (a b d : Cell) : Set Cell := {c | c = a ∨ c = b ∨ (¬ grid.Adj a b ∧ c = b - d)}

/-- The move `a → b` over the resting modules `R` is a sliding or a rotation with support direction
`d`: its support lies in `R` and it sweeps no cell of `R`. -/
def LegalMv (R : Set Cell) (a b d : Cell) : Prop :=
  d ∈ unit4 ∧ (∃ w ∈ ({rot90 d, -rot90 d} : Set Cell), b = a + w ∨ b = a + d + w) ∧
    mvSupp a b d ⊆ R ∧ Disjoint (mvSwept a b d) R

/-- A walk of `len` moves over the resting modules `R`. -/
def IsWalk (R : Set Cell) (len : ℕ) (c d : ℕ → Cell) : Prop :=
  ∀ j < len, LegalMv R (c j) (c (j + 1)) (d j)

/-- What a round does. -/
inductive Kind
  | go | park | plug | release

/-- The action of a round: its kind and the walk (`len = 0` for a release). -/
structure Act where
  /-- the kind of the round -/
  kind : Kind
  /-- the number of moves -/
  len : ℕ
  /-- the cells of the walk -/
  c : ℕ → Cell
  /-- the support directions of the walk -/
  d : ℕ → Cell

/-- The cells swept by move `j` of an action. -/
def Act.swept (a : Act) (j : ℕ) : Set Cell := mvSwept (a.c j) (a.c (j + 1)) (a.d j)

/-- The support cells of move `j` of an action. -/
def Act.supp (a : Act) (j : ℕ) : Set Cell := mvSupp (a.c j) (a.c (j + 1)) (a.d j)

/-- Move `j` of the earlier action `a` and move `j'` of the later action `b` cannot be exchanged:
one sweeps a cell that the other sweeps or uses as support. -/
def Conflict (a b : Act) (j j' : ℕ) : Prop :=
  (a.swept j ∩ (b.swept j' ∪ b.supp j')).Nonempty ∨ (a.supp j ∩ b.swept j').Nonempty

/-- The sequential plan: `S m` is the shape before round `m`; a round with a walk takes one module
out of a shape that stays connected, walks it over the others, and puts it down. -/
def SeqPlan (N : ℕ) (S : ℕ → Set Cell) (a : ℕ → Act) : Prop :=
  ∀ m < N, ((a m).len = 0 → S (m + 1) = S m) ∧
    (0 < (a m).len → (a m).c 0 ∈ S m ∧ ConnectedShape (S m \ {(a m).c 0}) ∧
      IsWalk (S m \ {(a m).c 0}) (a m).len (a m).c (a m).d ∧
      S (m + 1) = insert ((a m).c (a m).len) (S m \ {(a m).c 0}))

/-- Conflicting moves of two rounds are executed in the order of the plan, when round `m` starts at
time `s m` and its walk moves in every step. -/
def Separated (N : ℕ) (a : ℕ → Act) (s : ℕ → ℕ) : Prop :=
  ∀ m < N, ∀ i < m, ∀ j < (a i).len, ∀ j' < (a m).len,
    Conflict (a i) (a m) j j' → s i + j < s m + j'

/-- The modules at rest form a connected shape: from the start of round `m` until the start of the
next round, the shape after round `m` without the final cells of the walks still under way. -/
def Settled (N : ℕ) (S : ℕ → Set Cell) (a : ℕ → Act) (s : ℕ → ℕ) : Prop :=
  ∀ m < N, ∀ t, s m ≤ t → (m + 1 < N → t < s (m + 1)) →
    ConnectedShape (S (m + 1) \ {p | ∃ i ≤ m, p = (a i).c (a i).len ∧ t < s i + (a i).len})

/-! ## The contour and the rule -/

open Classical in
/-- One step clockwise along the contour of `S`, for a state (empty cell, direction of the support):
turn to a cell ahead, slide, or rotate about the support. -/
noncomputable def fwd (S : Set Cell) (s : Cell × Cell) : Cell × Cell :=
  if s.1 + rot90 s.2 ∈ S then (s.1, rot90 s.2)
  else if s.1 + rot90 s.2 + s.2 ∈ S then (s.1 + rot90 s.2, s.2)
  else (s.1 + rot90 s.2 + s.2, -rot90 s.2)

open Classical in
/-- One step counterclockwise (upstream) along the contour of `S`. -/
noncomputable def bwd (S : Set Cell) (s : Cell × Cell) : Cell × Cell :=
  if s.1 - rot90 s.2 ∈ S then (s.1, -rot90 s.2)
  else if s.1 - rot90 s.2 + s.2 ∈ S then (s.1 - rot90 s.2, s.2)
  else (s.1 - rot90 s.2 + s.2, rot90 s.2)

/-- A configuration of the rule: the shape, the parked cells, and the length of the line built to the
right of the anchor. -/
structure Cfg where
  /-- the occupied cells -/
  S : Set Cell
  /-- the parked cells -/
  Q : Set Cell
  /-- the number of modules added to the line -/
  L : ℕ

/-- The line: the anchor `r` and the `L` cells to its right. -/
def lineC (r : Cell) (L : ℕ) : Set Cell := {p | p.2 = r.2 ∧ r.1 ≤ p.1 ∧ p.1 ≤ r.1 + L}

/-- The last cell of the line. -/
def tipCell (r : Cell) (L : ℕ) : Cell := (r.1 + L, r.2)

/-- The next cell of the line, where the walks end. -/
def goalCell (r : Cell) (L : ℕ) : Cell := (r.1 + L + 1, r.2)

/-- The `k`-th contour state upstream of the end of the line. -/
noncomputable def up (r : Cell) (X : Cfg) (k : ℕ) : Cell × Cell :=
  (bwd X.S)^[k] (goalCell r X.L, (-1, 0))

/-- The module that supports a contour state. -/
def sup (s : Cell × Cell) : Cell := s.1 + s.2

/-- A module that may leave: not in the line, not parked, and the others stay connected. -/
def Movable (r : Cell) (X : Cfg) (x : Cell) : Prop :=
  x ∈ X.S ∧ x ∉ lineC r X.L ∧ x ∉ X.Q ∧ ConnectedShape (X.S \ {x})

/-- The modules that `x` separates from the end of the line. -/
def Beyond (r : Cell) (X : Cfg) (x : Cell) : Set Cell :=
  {y | y ∈ X.S ∧ y ≠ x ∧
    ¬ ∃ A ⊆ X.S \ {x}, ConnectedShape A ∧ y ∈ A ∧ tipCell r X.L ∈ A}

/-- Everything beyond the unparked module `x` is parked (and there is something): the parked modules
have done their work. -/
def Releases (r : Cell) (X : Cfg) (x : Cell) : Prop :=
  x ∉ X.Q ∧ (Beyond r X x).Nonempty ∧ Beyond r X x ⊆ X.Q

/-- The region of empty cells (connected by sides) that contains `w`. -/
def region (S : Set Cell) (w : Cell) : Set Cell :=
  {z | ∃ A, ConnectedShape A ∧ Disjoint A S ∧ w ∈ A ∧ z ∈ A}

/-- A **diagonal contact**: the modules `x`, `x'` touch in a corner only; `p` and `w` are the two
empty cells of the square. -/
def Contact (S : Set Cell) (p x x' w : Cell) : Prop :=
  p ∉ S ∧ x ∈ S ∧ x' ∈ S ∧ w ∉ S ∧ ∃ d ∈ unit4, ∃ m ∈ ({rot90 d, -rot90 d} : Set Cell),
    x = p + d ∧ x' = p + m ∧ w = p + d + m

/-- A plugging walk at a contact `x`, `x'` with inner cell `w`: a movable module `a.c 0` next to the
region of `w` walks to an empty cell. -/
def PlugWalk (r : Cell) (X : Cfg) (x x' w : Cell) (a : Act) : Prop :=
  0 < a.len ∧ Movable r X (a.c 0) ∧ a.c 0 ≠ x ∧ a.c 0 ≠ x' ∧
    (∃ z ∈ region X.S w, grid.Adj (a.c 0) z) ∧ a.c a.len ≠ a.c 0 ∧
    IsWalk (X.S \ {a.c 0}) a.len a.c a.d

/-- After the plugging walk `x` or `x'` may leave. -/
def Frees (r : Cell) (X : Cfg) (x x' : Cell) (a : Act) : Prop :=
  ∃ y, (y = x ∨ y = x') ∧ y ∉ lineC r X.L ∧ y ∉ X.Q ∧
    ConnectedShape (insert (a.c a.len) (X.S \ {a.c 0}) \ {y})

/-- The plug chosen at a contact: a shortest walk that frees `x` or `x'`; if there is none, a shortest
walk that fills the inner cell `w`. -/
def PlugChoice (r : Cell) (X : Cfg) (x x' w : Cell) (a : Act) : Prop :=
  PlugWalk r X x x' w a ∧
    ((Frees r X x x' a ∧ ∀ b, PlugWalk r X x x' w b → Frees r X x x' b → a.len ≤ b.len) ∨
      ((∀ b, PlugWalk r X x x' w b → ¬ Frees r X x x' b) ∧ a.c a.len = w ∧
        ∀ b, PlugWalk r X x x' w b → b.c b.len = w → a.len ≤ b.len))

/-- The contacts examined from the contact `p₀, x₀, x₀', w₀`: itself, and, behind a contact without a
plug, the contacts between its inner region and a further region. -/
inductive Nested (r : Cell) (X : Cfg) (p₀ x₀ x₀' w₀ : Cell) : Cell → Cell → Cell → Cell → Prop
  | base : Nested r X p₀ x₀ x₀' w₀ p₀ x₀ x₀' w₀
  | step {p x x' w p₁ x₁ x₁' w₁ : Cell} : Nested r X p₀ x₀ x₀' w₀ p x x' w →
      (∀ a, ¬ PlugChoice r X x x' w a) → Contact X.S p₁ x₁ x₁' w₁ → p₁ ∈ region X.S w →
      w₁ ∉ region X.S w → w₁ ∉ region X.S p → Nested r X p₀ x₀ x₀' w₀ p₁ x₁ x₁' w₁

/-- The plug `a` is made when the scan crosses, from its `k`-th state to the next, a diagonal contact
whose next module cannot leave. -/
def PlugAt (r : Cell) (X : Cfg) (k : ℕ) (a : Act) : Prop :=
  (up r X (k + 1)).1 = (up r X k).1 ∧ ¬ Movable r X (sup (up r X (k + 1))) ∧
    ∃ p x x' w p₁ x₁ x₁' w₁, p = (up r X k).1 ∧ x = sup (up r X k) ∧ x' = sup (up r X (k + 1)) ∧
      Contact X.S p x x' w ∧ Nested r X p x x' w p₁ x₁ x₁' w₁ ∧ PlugChoice r X x₁ x₁' w₁ a

/-- The scan passes its `k`-th state without an event. -/
def Quiet (r : Cell) (X : Cfg) (k : ℕ) : Prop :=
  ¬ Releases r X (sup (up r X k)) ∧ ¬ Movable r X (sup (up r X k)) ∧ ∀ a, ¬ PlugAt r X k a

/-- The **route** of the module `x` met at the contour state `s`: the clockwise contour of the other
modules from the cell `x` to the end of the line, without its loops (after its last visit to a cell
the contour goes on to the next cell of the route). -/
def Route (r : Cell) (X : Cfg) (s : Cell × Cell) (x : Cell) (len : ℕ) (c d : ℕ → Cell) : Prop :=
  ∃ (b u M : ℕ) (σ : ℕ → Cell × Cell) (e : ℕ → ℕ),
    (∀ i < b, sup ((fwd X.S)^[i] s) = x) ∧ sup ((fwd X.S)^[b] s) ≠ x ∧
    (∀ i < u, ((bwd (X.S \ {x}))^[i] ((fwd X.S)^[b] s)).1 ≠ x) ∧
    σ 0 = (bwd (X.S \ {x}))^[u] ((fwd X.S)^[b] s) ∧ (σ 0).1 = x ∧
    (∀ i, σ (i + 1) = fwd (X.S \ {x}) (σ i)) ∧
    (σ M).1 = goalCell r X.L ∧ (∀ i < M, (σ i).1 ≠ goalCell r X.L) ∧
    c 0 = x ∧ c len = goalCell r X.L ∧
    (∀ j ≤ len, e j ≤ M ∧ (σ (e j)).1 = c j ∧ ∀ i, e j < i → i ≤ M → (σ i).1 ≠ c j) ∧
    ∀ j < len, c (j + 1) = (σ (e j + 1)).1 ∧ d j = (σ (e j)).2

/-- The first module that may leave once `x` is gone. -/
def Partner (r : Cell) (X : Cfg) (x y : Cell) : Prop :=
  ∃ k, y = sup (up r ⟨X.S \ {x}, X.Q, X.L⟩ k) ∧ Movable r ⟨X.S \ {x}, X.Q, X.L⟩ y ∧
    ∀ i < k, ¬ Movable r ⟨X.S \ {x}, X.Q, X.L⟩ (sup (up r ⟨X.S \ {x}, X.Q, X.L⟩ i))

open Classical in
/-- The support on which move `i` of a walk arrives. -/
noncomputable def arrival (c d : ℕ → Cell) (i : ℕ) : Cell :=
  if grid.Adj (c i) (c (i + 1)) then c (i + 1) + d i else c i + d i

/-- The walk of `x` stops after move `i`: the route crosses its own track more than three moves later
and the arrival support is not the next module to leave; or the cell reached fills a diagonal contact
with a parked module. -/
def Stops (r : Cell) (X : Cfg) (x : Cell) (len : ℕ) (c d : ℕ → Cell) (i : ℕ) : Prop :=
  i + 1 < len ∧
    ((∃ j, i + 3 < j ∧ j < len ∧
        (mvSwept (c i) (c (i + 1)) (d i) ∩ mvSwept (c j) (c (j + 1)) (d j)).Nonempty ∧
        ∃ y, Partner r X x y ∧ arrival c d i ≠ y) ∨
      ∃ v ∈ unit4, c (i + 1) + v ∈ X.S \ {x} ∧ c (i + 1) + rot90 v ∈ X.S \ {x} ∧
        c (i + 1) + v + rot90 v ∉ X.S \ {x} ∧ (c (i + 1) + v ∈ X.Q ∨ c (i + 1) + rot90 v ∈ X.Q))

/-- One **round** of the rule. The contour is scanned upstream from the end of the line; the first
event decides. -/
inductive Round (r : Cell) (X : Cfg) : Act → Cfg → Prop
  /-- parked modules with nothing left beyond them are released -/
  | release (k : ℕ) (c d : ℕ → Cell) : (∀ i < k, Quiet r X i) → Releases r X (sup (up r X k)) →
      Round r X ⟨.release, 0, c, d⟩ ⟨X.S, X.Q \ Beyond r X (sup (up r X k)), X.L⟩
  /-- a movable module walks to the end of the line -/
  | go (k len : ℕ) (c d : ℕ → Cell) : (∀ i < k, Quiet r X i) →
      ¬ Releases r X (sup (up r X k)) → Movable r X (sup (up r X k)) → 0 < len →
      Route r X (up r X k) (sup (up r X k)) len c d →
      (∀ i, ¬ Stops r X (sup (up r X k)) len c d i) →
      Round r X ⟨.go, len, c, d⟩ ⟨insert (c len) (X.S \ {c 0}), X.Q, X.L + 1⟩
  /-- a movable module walks to the first cell of its route where it must stop, and is parked -/
  | park (k len i : ℕ) (c d : ℕ → Cell) : (∀ i < k, Quiet r X i) →
      ¬ Releases r X (sup (up r X k)) → Movable r X (sup (up r X k)) →
      Route r X (up r X k) (sup (up r X k)) len c d →
      Stops r X (sup (up r X k)) len c d i → (∀ j < i, ¬ Stops r X (sup (up r X k)) len c d j) →
      Round r X ⟨.park, i + 1, c, d⟩
        ⟨insert (c (i + 1)) (X.S \ {c 0}), insert (c (i + 1)) X.Q, X.L⟩
  /-- a module from inside a pocket plugs a diagonal contact, and is parked -/
  | plug (k len : ℕ) (c d : ℕ → Cell) : (∀ i < k, Quiet r X i) →
      ¬ Releases r X (sup (up r X k)) → ¬ Movable r X (sup (up r X k)) →
      PlugAt r X k ⟨.plug, len, c, d⟩ →
      Round r X ⟨.plug, len, c, d⟩ ⟨insert (c len) (X.S \ {c 0}), insert (c len) X.Q, X.L⟩

/-- The anchor of a shape: the lowest module of its rightmost column. -/
def Anchor (F : Set Cell) (r : Cell) : Prop :=
  r ∈ F ∧ ∀ p ∈ F, p.1 < r.1 ∨ (p.1 = r.1 ∧ r.2 ≤ p.2)

/-- A run of `N` rounds of the rule from the connected finite shape `F` with anchor `r`. -/
structure IsRun (F : Set Cell) (r : Cell) (N : ℕ) (X : ℕ → Cfg) (a : ℕ → Act) : Prop where
  conn : ConnectedShape F
  fin : F.Finite
  anchor : Anchor F r
  init : X 0 = ⟨F, ∅, 0⟩
  round : ∀ m < N, Round r (X m) (a m) (X (m + 1))

/-- The **invariant** of the rule: `n` connected modules, the line among them and unparked, every other
module to the left of the anchor or above it in its column. -/
structure Inv (n : ℕ) (r : Cell) (X : Cfg) : Prop where
  fin : X.S.Finite
  card : X.S.ncard = n
  conn : ConnectedShape X.S
  line : lineC r X.L ⊆ X.S
  parked : X.Q ⊆ X.S \ lineC r X.L
  side : ∀ p ∈ X.S \ lineC r X.L, p.1 < r.1 ∨ (p.1 = r.1 ∧ r.2 < p.2)

/-! ## The explicit timetable -/

/-- Round `i` is the last walk before round `m`, or the last walk before it that reached the line. -/
def Recent (a : ℕ → Act) (m i : ℕ) : Prop :=
  i < m ∧ ((0 < (a i).len ∧ ∀ q, i < q → q < m → (a q).len = 0) ∨
    ((a i).kind = .go ∧ ∀ q, i < q → q < m → (a q).kind ≠ .go))

/-- The number of steps that round `m` must wait after the start of a recent walk. -/
noncomputable def localLag (a : ℕ → Act) (m : ℕ) : ℕ :=
  sSup {e | ∃ i j j', Recent a m i ∧ j < (a i).len ∧ j' < (a m).len ∧
    Conflict (a i) (a m) j j' ∧ e = j + 1 - j'}

open Classical in
/-- The **charge** of round `m`: one, its local lag, and the length of its walk if it is a plug. -/
noncomputable def charge (a : ℕ → Act) (m : ℕ) : ℕ :=
  1 + localLag a m + if (a m).kind = .plug then (a m).len else 0

/-- The start of round `m`: between two consecutive rounds, `C` times the sum of their charges. -/
noncomputable def start (C : ℕ) (a : ℕ → Act) (m : ℕ) : ℕ :=
  C * ∑ i ∈ Finset.range m, (charge a i + charge a (i + 1))

/-! ## The obligations -/

/-- **O1**: a sequential plan with a timetable that separates conflicting moves and keeps the resting
modules connected is a good run. No reference to the rule. -/
def ScheduleSound : Prop :=
  ∀ (N : ℕ) (S : ℕ → Set Cell) (a : ℕ → Act) (s : ℕ → ℕ) (T : ℕ), (S 0).Finite →
    ConnectedShape (S 0) → SeqPlan N S a → s 0 = 0 → (∀ m, s m < s (m + 1)) → Separated N a s →
    Settled N S a s → (∀ m < N, s m + (a m).len ≤ T) →
    ∃ x : ℕ → ℕ → Cell, GoodRun (S 0).ncard x T (S 0) (S N)

/-- **O2**: the rule keeps its invariant. -/
def InvKept : Prop :=
  ∀ F r N X a, IsRun F r N X a → Inv F.ncard r (X N)

/-- **O3**: the rule is never stuck before the shape is the line. -/
def Progress : Prop :=
  ∀ F r N X a, IsRun F r N X a → Inv F.ncard r (X N) → (X N).S ≠ lineC r (X N).L →
    ∃ b Y, Round r (X N) b Y

/-- **O4**: a route is a walk of legal moves over the other modules. -/
def RouteLegal : Prop :=
  ∀ F r N X a, IsRun F r N X a → Inv F.ncard r (X N) → ∀ k len c d,
    Movable r (X N) (sup (up r (X N) k)) →
    Route r (X N) (up r (X N) k) (sup (up r (X N) k)) len c d →
    IsWalk ((X N).S \ {c 0}) len c d

/-- **O5**: a walk has at most linearly many moves. -/
def WalkShort : Prop :=
  ∃ K : ℕ, ∀ F r N X a, IsRun F r N X a → ∀ m < N, (a m).len ≤ K * F.ncard

/-- **O6** (amortisation): the charges of a run add up to at most linearly many. -/
def ChargeLinear : Prop :=
  ∃ K : ℕ, ∀ F r N X a, IsRun F r N X a → ∑ m ∈ Finset.range N, charge a m ≤ K * F.ncard

/-- **O7** (locality of waiting): starting the rounds by their charges separates **all** conflicting
moves, not only those of recent walks. -/
def LagLocal : Prop :=
  ∃ C₀ : ℕ, ∀ C ≥ C₀, ∀ F r N X a, IsRun F r N X a → Separated N a (start C a)

/-- **O8**: with the same timetable the modules at rest stay connected. -/
def RestConnected : Prop :=
  ∃ C₀ : ℕ, ∀ C ≥ C₀, ∀ F r N X a, IsRun F r N X a → Settled N (fun m => (X m).S) a (start C a)

/-- The statement of hub task #1765 (`compact_skyline`, Compact.lean). -/
def CompactSkyline : Prop :=
  ∃ K : ℕ, ∀ F : Set Cell, ConnectedShape F → F.Finite →
    ∃ (x : ℕ → ℕ → Cell) (T : ℕ) (G : Set Cell), GoodRun F.ncard x T F G ∧ Skyline G ∧
      T ≤ K * F.ncard + K

/-! ## The assembly -/

/-- A finite nonempty shape has an anchor. -/
theorem exists_anchor {F : Set Cell} (hF : F.Finite) (hne : F.Nonempty) : ∃ r, Anchor F r := by
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image F (fun q : Cell => q.1) hF hne
  obtain ⟨r, ⟨hr, hr1⟩, hmin⟩ := Set.exists_min_image {q | q ∈ F ∧ q.1 = p.1} (fun q : Cell => q.2)
    (hF.subset fun q hq => hq.1) ⟨p, hp, rfl⟩
  refine ⟨r, hr, fun q hq => ?_⟩
  have h1 : q.1 ≤ p.1 := hmax q hq
  have hr1' : r.1 = p.1 := hr1
  rcases lt_or_eq_of_le h1 with h | h
  · left; omega
  · right; exact ⟨by omega, hmin q ⟨hq, h⟩⟩

/-- The line is a skyline (columns of height one). -/
theorem line_skyline (r : Cell) (L : ℕ) : Skyline (lineC r L) := by
  refine ⟨r.2, r.1, L + 1, fun _ => 1, Nat.succ_pos _, fun _ _ _ => Nat.one_pos, ?_⟩
  ext p
  simp only [lineC, Set.mem_ofPred_eq]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by omega, h1, by omega⟩

/-- A run can be extended by one round. -/
theorem IsRun.extend {F : Set Cell} {r : Cell} {N : ℕ} {X : ℕ → Cfg} {a : ℕ → Act}
    (h : IsRun F r N X a) {b : Act} {Y : Cfg} (hb : Round r (X N) b Y) :
    ∃ X' a', IsRun F r (N + 1) X' a' := by
  classical
  refine ⟨fun m => if m ≤ N then X m else Y, fun m => if m < N then a m else b,
    h.conn, h.fin, h.anchor, by simpa using h.init, fun m hm => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
  · simpa [hlt, hlt.le, Nat.succ_le_of_lt hlt] using h.round m hlt
  · simpa using hb

/-- An initial part of a run is a run. -/
theorem IsRun.prefix {F : Set Cell} {r : Cell} {N : ℕ} {X : ℕ → Cfg} {a : ℕ → Act}
    (h : IsRun F r N X a) {M : ℕ} (hM : M ≤ N) : IsRun F r M X a :=
  ⟨h.conn, h.fin, h.anchor, h.init, fun m hm => h.round m (hm.trans_le hM)⟩

/-- The rule finishes: some run ends with the shape equal to the line. -/
theorem exists_finished (h2 : InvKept) (h3 : Progress) (h6 : ChargeLinear) {F : Set Cell}
    (hc : ConnectedShape F) (hf : F.Finite) {r : Cell} (hr : Anchor F r) :
    ∃ N X a, IsRun F r N X a ∧ (X N).S = lineC r (X N).L := by
  by_contra hno
  push Not at hno
  have key : ∀ N, ∃ X a, IsRun F r N X a := by
    intro N
    induction N with
    | zero => exact ⟨fun _ => ⟨F, ∅, 0⟩, fun _ => ⟨.release, 0, fun _ => 0, fun _ => 0⟩,
        hc, hf, hr, rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    | succ N ih =>
      obtain ⟨X, a, h⟩ := ih
      obtain ⟨b, Y, hb⟩ := h3 F r N X a h (h2 F r N X a h) (hno N X a h)
      exact h.extend hb
  obtain ⟨K, hK⟩ := h6
  obtain ⟨X, a, h⟩ := key (K * F.ncard + 1)
  have h1 := hK F r _ X a h
  have h4 : K * F.ncard + 1 ≤ ∑ m ∈ Finset.range (K * F.ncard + 1), charge a m := by
    calc K * F.ncard + 1 = ∑ _m ∈ Finset.range (K * F.ncard + 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun m _ => by unfold charge; omega
  omega

/-- The rounds of a run form a sequential plan. -/
theorem IsRun.seqPlan (h2 : InvKept) (h4 : RouteLegal) {F : Set Cell} {r : Cell} {N : ℕ}
    {X : ℕ → Cfg} {a : ℕ → Act} (h : IsRun F r N X a) : SeqPlan N (fun m => (X m).S) a := by
  intro m hm
  have hp := h.prefix hm.le
  have hi := h2 F r m X a hp
  have hround := h.round m hm
  revert hround
  generalize a m = b
  generalize hY : X (m + 1) = Y
  intro hround
  simp only [hY]
  cases hround with
  | release k c d hq hrel => exact ⟨fun _ => rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
  | go k len c d hq hnr hmov hlen hrt hns =>
    have hw := h4 F r m X a hp hi k len c d hmov hrt
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc0, _⟩ := hrt
    refine ⟨fun h0 => absurd h0 hlen.ne', fun _ => ⟨?_, ?_, hw, rfl⟩⟩
    · show c 0 ∈ _
      rw [hc0]; exact hmov.1
    · show ConnectedShape (_ \ {c 0})
      rw [hc0]; exact hmov.2.2.2
  | park k len i c d hq hnr hmov hrt hst hfirst =>
    have hw := h4 F r m X a hp hi k len c d hmov hrt
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc0, _⟩ := hrt
    refine ⟨fun h0 => absurd h0 (Nat.succ_ne_zero i), fun _ =>
      ⟨?_, ?_, fun j hj => hw j (lt_trans hj hst.1), rfl⟩⟩
    · show c 0 ∈ _
      rw [hc0]; exact hmov.1
    · show ConnectedShape (_ \ {c 0})
      rw [hc0]; exact hmov.2.2.2
  | plug k len c d hq hnr hnm hpl =>
    obtain ⟨-, -, _, _, _, _, _, _, _, _, -, -, -, -, -, hch⟩ := hpl
    obtain ⟨⟨hlen, hmov, -, -, -, -, hw⟩, -⟩ := hch
    exact ⟨fun h0 => absurd h0 (Nat.pos_iff_ne_zero.1 hlen), fun _ =>
      ⟨hmov.1, hmov.2.2.2, hw, rfl⟩⟩

theorem start_zero (C : ℕ) (a : ℕ → Act) : start C a 0 = 0 := by simp [start]

theorem start_lt {C : ℕ} (hC : 0 < C) (a : ℕ → Act) (m : ℕ) : start C a m < start C a (m + 1) := by
  unfold start
  rw [Finset.sum_range_succ, Nat.mul_add]
  have h1 : 0 < charge a m + charge a (m + 1) := by unfold charge; omega
  have := Nat.mul_pos hC h1
  omega

/-- The start of a round of the run is bounded by the total charge. -/
theorem start_le (C : ℕ) (a : ℕ → Act) {m N : ℕ} (hm : m < N) :
    start C a m ≤ C * (2 * ∑ i ∈ Finset.range N, charge a i) := by
  unfold start
  refine Nat.mul_le_mul le_rfl ?_
  rw [Finset.sum_add_distrib, two_mul]
  refine Nat.add_le_add ?_ ?_
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono hm.le)
  · calc ∑ i ∈ Finset.range m, charge a (i + 1)
        ≤ ∑ i ∈ Finset.range (m + 1), charge a i := by
          rw [Finset.sum_range_succ']; exact Nat.le_add_right _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono hm)

/-- **The assembly**: the obligations O1-O8 give the statement of hub task #1765. -/
theorem compactSkyline_of_design (h1 : ScheduleSound) (h2 : InvKept) (h3 : Progress)
    (h4 : RouteLegal) (h5 : WalkShort) (h6 : ChargeLinear) (h7 : LagLocal) (h8 : RestConnected) :
    CompactSkyline := by
  obtain ⟨K₅, hK₅⟩ := h5
  obtain ⟨K₆, hK₆⟩ := id h6
  obtain ⟨C₇, hC₇⟩ := h7
  obtain ⟨C₈, hC₈⟩ := h8
  set C := C₇ + C₈ + 1 with hC
  refine ⟨C * (2 * K₆) + K₅, fun F hc hf => ?_⟩
  have hne : F.Nonempty := by
    obtain ⟨⟨p, hp⟩⟩ := (show (inducedGrid F).Connected from hc).nonempty
    exact ⟨p, hp⟩
  obtain ⟨r, hr⟩ := exists_anchor hf hne
  obtain ⟨N, X, a, hrun, hfin⟩ := exists_finished h2 h3 h6 hc hf hr
  have hS0 : (X 0).S = F := by rw [hrun.init]
  have hT : ∀ m < N, start C a m + (a m).len ≤ (C * (2 * K₆) + K₅) * F.ncard := by
    intro m hm
    have e1 := start_le C a hm
    have e2 : C * (2 * ∑ i ∈ Finset.range N, charge a i) ≤ C * (2 * (K₆ * F.ncard)) :=
      Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl (hK₆ F r N X a hrun))
    have e3 := hK₅ F r N X a hrun m hm
    calc start C a m + (a m).len ≤ C * (2 * (K₆ * F.ncard)) + K₅ * F.ncard := by omega
      _ = _ := by ring
  obtain ⟨x, hx⟩ := h1 N (fun m => (X m).S) a (start C a) ((C * (2 * K₆) + K₅) * F.ncard)
    (by simpa only [hS0] using hf) (by simpa only [hS0] using hc) (hrun.seqPlan h2 h4)
    (start_zero C a) (start_lt (by omega) a) (hC₇ C (by omega) F r N X a hrun)
    (hC₈ C (by omega) F r N X a hrun) hT
  simp only [hS0] at hx
  refine ⟨x, _, (X N).S, hx, ?_, Nat.le_add_right _ _⟩
  rw [hfin]
  exact line_skyline r _

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign
