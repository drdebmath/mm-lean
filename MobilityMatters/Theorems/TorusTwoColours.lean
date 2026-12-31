module

public import MobilityMatters.Graphs.Topology

@[expose] public section

/-!
# Three robots, two colours, and a torus: the views, the isolation trap, and the obstruction

**Linkage to the survey (artifact audit, hub task 331).**  Class: a partial result in its own model
(parts of the chain of reports towards Statement S), no bridge to a generated model.  Record: the
open question
`exploration-luminous/torus-fsync-perpetual/open/content-5182fbe61f8115bf9089b8c72ceb2567dcc8c7211d40b7b96c4d93137115aa59`
(`open_torus_fsync_perpetual_exploration_luminous_0`: can three robots with two colours and `φ = 1`
explore a torus without common chirality?); Statement S itself is not proved here, so the question
is not settled.  How the model of this file differs from the generated `φ = 1` model
(`Assemble/LuminousTorusPhi1.lean`): the nodes are `Fin C × Fin R` (not `ZMod C × ZMod R`); the
team is fixed to three robots with two colours, and a view is the own colour and an
`Option Colour` per neighbour (not a multiset of colours per node); the algorithm is a
`RuleTable` read on the global view, the adversary choosing the move in the orbit of the
prescribed direction under the view's stabiliser (`forcedMoves`), instead of a rule on the
canonical view with a scheduler of frames from `F`; and an `Execution` is any sequence of
configurations related round by round by the relation `Round`, from any start `σ₀`, not the run
`runT` of a scheduler from a designated start.  User: `Survey/ExplorationLuminous/Proofs/TorusLibrary.lean`
(`torus_two_colours_statement_S`, from `statementS_of_standard_pattern`); imported by
`Survey/ExplorationLuminous/Proofs.lean`.  Reachable (root import).

This file is a formalisation of the part of the chain of reports on the torus with
three robots and two colours that carries **Statement S**; the map of the chain is
`proof/torus-two-colours-status.md`.  The target is

> **Statement S.**  On a `C x R` torus with `3 | C` and `3 | R` (`C, R >= 6`), no
> algorithm for three robots with two colours (visibility `φ = 1`, FSYNC, no common
> chirality, self-inconsistent frames, exclusivity) explores the torus perpetually.

Equivalently: two colours suffice to explore a `C x R` torus perpetually if and only if
`3` does not divide both `C` and `R`.

The chain of the nine reports has eight links (the list of `proof/torus-two-colours-status.md`,
Section 3).  This file formalises

* the **model** of the reports (Section 1 of the structural report
  `proof/torus-two-colours-structural.md`): a `C x R` torus, three robots with two
  colours, FSYNC, no common chirality (the adversary picks a frame for every robot in
  every round, and the frames may change from round to round), and the goal of
  *perpetual torus exploration* (PTE);
* **Lemma 1** of the structural report, the classification of the views and of the
  adversary's freedom: this is the technical core on which every later statement of the
  chain rests, and it is the part of the chain that is a finite computation;
* the consequences (C1)-(C5) that the chain uses;
* **Theorem 1, Case 1**, the *isolation trap*: a configuration in which the three
  robots are pairwise non-adjacent is fatal (the "no robot is pinned" case);
* **link 8** of the chain, the geometric obstruction: the standard travelling pattern
  (Definition 6.1 of the structural report, Theorem 8.1 of the meetings report) sweeps
  the rows in one residue class modulo three and one column, so its visited set is a
  proper subset of the torus as soon as `3 | R`.

## The model

* **The torus.**  The nodes are the pairs `(x, y)` of `Fin C × Fin R`; two nodes are
  adjacent when they are neighbours in one of the two rings, that is, when they differ
  by one step in one coordinate, taken modulo the length of that side.  This is
  `MobilityMatters.Graphs.torusGraph`.
* **The directions.**  `Dir = Fin 4` is north, east, south, west, in that order; `opp d`
  is the opposite direction and `perp d` the direction a quarter turn away.
* **The robots.**  There are exactly three robots, `Fin 3`; a configuration gives the
  node and the colour of the light of each of them.  The two colours are `white` and
  `black`.
* **The view** (`φ = 1`).  A robot sees its own colour and, for each of its four
  neighbours, the colour of the robot standing there (empty if there is none).  There
  are no towers in the model of the reports (exclusivity is assumed), and at `φ = 1`
  opacity plays no role.
* **No common chirality.**  The report's frame is a symmetry of the *square centred on
  the robot*, and it permutes the four neighbour slots.  The eight symmetries are
  `syms`, the four rotations and the four reflections.  The library's
  `MobilityMatters.Graphs.Frame` is a permutation of the *nodes* of the graph that
  preserves adjacency, which is the right notion for a ring but not for a torus: the
  symmetries of the square centred on a robot of a torus are not automorphisms of the
  torus.  The local symmetry is therefore modelled here directly, as a permutation of
  the four neighbour slots.
* **The rule table.**  `RuleTable` gives, for every view, a direction and a new
  colour.  The direction is prescribed *in the frame of the view*: the rule table is
  written on the orbits of the views, so for a symmetric view the direction is only
  determined up to the stabiliser of the view, and the adversary picks the image.  This
  is the reading of the model in the structural report, Section 1, and Lemma 1 below
  computes the freedom that it gives to the adversary.
* **Rounds.**  FSYNC: in every round every robot looks, computes and moves.
* **PTE.**  `ExploresPerpetually e`: every node of the torus is occupied infinitely
  often in the execution `e`.  To show that an algorithm does *not* solve PTE it
  suffices to exhibit one execution in which some node is occupied only finitely often.

## The proof, in outline

1. `stabiliser`, `orbit`: the stabiliser of a view and the orbit of a direction under
   it — the set of global moves the adversary can force.
2. `orbit_view0`, `orbit_view1_towards`, `orbit_view1_away`, `orbit_view1_perp`,
   `orbit_view2o_diff_along`, `orbit_view2o_diff_away`, `orbit_view2o_diff_perp`,
   `orbit_view2o_eq_along`, `orbit_view2o_eq_perp`, `orbit_view2p_diff`, `orbit_view2p_eq`,
   `orbit_view2p_eq_away`: **Lemma 1** of the structural report, the classification of
   the views.
3. `consequence_isolated`, `consequence_one_neighbour`,
   `consequence_perpendicular_forced`, `consequence_opposite_forced`: the
   consequences (C1), (C2), (C3), (C5) of Lemma 1.
4. `adj_shift`, `eastConf_view`, `east_march_not_perpetual`: **Theorem 1, Case 1** of
   the structural report, the isolation trap: the adversary moves the three robots
   East in every round, and the visited set stays in three rows.
5. `stp3Row_mod`, `stp3Roles_mem`, `stp3Trace_mem_swept`, `missedNode_not_mem`,
   `not_perpetual_of_standard_pattern`, `statementS_of_standard_pattern`: **link 8** of
   the chain, the geometric obstruction: the standard travelling pattern sweeps the
   rows in one residue class modulo three and one column, and the node `missedNode` is
   never visited.

## What is *not* formalised

The links 1 to 7 of the chain — the reduction of an arbitrary correct algorithm to
the standard travelling pattern — are a case analysis on the rule tables of the
reports (the cluster report, the meetings report, the colours report, the branches
report, the final report, the same-pair report and the cycle report).  They are not
formalised here.  The theorem `not_perpetual_of_standard_pattern` is therefore
Statement S **conditional on the execution following the standard travelling
pattern**, which is the hypothesis of Theorem 5 of the structural report; it is the
last link of the chain, and it is proved in full.

## A correction to the reports

The table of Lemma 1 of the structural report says that a robot that sees two
neighbours in opposite directions *of the same colour* has the Klein four-group as
its stabiliser and that this group "acts transitively on the four directions".  The
second half is **false**: the Klein four-group sends east to west and north to south,
so the four directions form two orbits of size two.  The uses of Lemma 1 in the chain
are not affected (they only ask that the adversary may choose between east and west,
which the first orbit gives).  See `orbit_view2o_eq_along` and `orbit_view2o_eq_perp`.

## Correspondence

| the report | Lean | status |
|---|---|---|
| structural report, Section 1: the model | `Dir`, `syms`, `View`, `Config`, `RuleTable`, `Round`, `Execution`, `ExploresPerpetually` | proved |
| structural report, Lemma 1: the classification of the views | `orbit_view0`, `orbit_view1_towards`, `orbit_view1_away`, `orbit_view1_perp`, `orbit_view2o_diff_along`, `orbit_view2o_diff_away`, `orbit_view2o_diff_perp`, `orbit_view2o_eq_along`, `orbit_view2o_eq_perp`, `orbit_view2p_diff`, `orbit_view2p_eq`, `orbit_view2p_eq_away` | proved |
| structural report, the consequences (C1)-(C5) of Lemma 1 | `consequence_isolated`, `consequence_one_neighbour`, `consequence_perpendicular_forced`, `consequence_opposite_forced` | proved |
| structural report, Theorem 1, Case 1: the isolation trap | `adj_shift`, `eastConf_view`, `east_march_not_perpetual` | proved (Case 2, a pinned robot, is not formalised) |
| structural report, Definition 6.1: the standard travelling pattern (STP3) | `stp3Row`, `stp3Roles`, `stp3Pos`, `stp3Trace` | proved |
| meetings report, Theorem 8.2: the spacing of the sweep lines is three | `stp3Row_mod` | proved |
| structural report, Theorem 5 / chain link 8: the visited set of the pattern is a proper subset | `stp3Roles_mem`, `stp3Trace_mem_swept`, `missedNode`, `missedNode_not_mem`, `not_perpetual_of_standard_pattern`, `statementS_of_standard_pattern` | proved |
| chain links 1 to 7: the reduction of an arbitrary algorithm to the standard pattern | — | **not** formalised |
-/

namespace MobilityMatters.Theorems.TorusTwoColours

open MobilityMatters.Graphs

/-! ## The model -/

/-- The two colours of the lights of the robots: `white` and `black`. -/
inductive Colour where
  /-- the white light -/
  | white
  /-- the black light -/
  | black
  deriving DecidableEq, Repr

instance : Fintype Colour where
  elems := {Colour.white, Colour.black}
  complete := by intro c; cases c <;> simp

/-- The four directions of the square: north, east, south, west, in that order. -/
abbrev Dir := Fin 4

/-- The direction opposite to `d`. -/
def opp (d : Dir) : Dir := ⟨(d.val + 2) % 4, by omega⟩

/-- The direction a quarter turn away from `d`: the two directions perpendicular to
`d` are `d` and `perp d`, and `opp d` is the third one. -/
def perp (d : Dir) : Dir := ⟨(d.val + 1) % 4, by omega⟩

/-- The rotation of the square by `k` steps. -/
def rot (k d : Dir) : Dir := ⟨(d.val + k.val) % 4, by omega⟩

/-- The reflection of the square that maps north to `k`. -/
def refl (k d : Dir) : Dir := ⟨(k.val + 4 - d.val) % 4, by omega⟩

/-- The eight symmetries of the square, as permutations of the four directions: the
four rotations and the four reflections.  These are the frames the adversary may use
when the robots have **no common chirality**: the frame of a robot is a symmetry of
the square centred on that robot, and the adversary picks a new one for every robot in
every round (*self-inconsistent* robots, [Darwich2023Torus], Section 2). -/
def syms : List (Dir → Dir) :=
  [rot 0, rot 1, rot 2, rot 3, refl 0, refl 1, refl 2, refl 3]

/-- The eight symmetries, as a finset. -/
def symsFinset : Finset (Dir → Dir) := syms.toFinset

/-- A **view**: what a robot sees in a round at visibility `φ = 1`.  It is its own
colour and, for each of its four neighbours, the colour of the robot standing there
(empty if there is none). -/
structure View where
  /-- the colour of the robot itself -/
  own : Colour
  /-- the colour of the robot on the neighbour in the direction `d`, if any -/
  nb : Dir → Option Colour

/-- The equivalence between a view and the pair of its fields, used to build the
`Fintype` instance (and with it the decidable equality of the views). -/
def View.equiv : View ≃ (Colour × (Dir → Option Colour)) where
  toFun v := (v.own, v.nb)
  invFun p := ⟨p.1, p.2⟩
  left_inv := by intro v; rfl
  right_inv := by intro p; rfl

instance : Fintype View := Fintype.ofEquiv (Colour × (Dir → Option Colour)) View.equiv.symm

instance : DecidableEq View := fun a b =>
  decidable_of_iff (View.equiv a = View.equiv b)
    (⟨fun h => View.equiv.injective h, fun h => congrArg View.equiv h⟩)

/-- Two views with the same colour and the same neighbourhood are equal. -/
theorem View.eq_of_nb {v w : View} (h : v.nb = w.nb) (ho : v.own = w.own) : v = w := by
  cases v with
  | mk own nb => cases w with
    | mk own' nb' => simp_all

/-- The neighbourhood seen through the frame `σ`: the content of the world direction
`σ i` is shown at the place `i`.  This is the action of `D_4` on the views of the
structural report: `(g.v)[g(d)] = v[d]`, with `σ` the inverse of its `g`. -/
def perm (σ : Dir → Dir) (nb : Dir → Option Colour) : Dir → Option Colour := fun i => nb (σ i)

/-- The **stabiliser** of a view: the symmetries of the square that leave the view
unchanged.  These are the frames the adversary may use without the robot seeing
anything different, and they are the source of the adversary's freedom. -/
def stabiliser (v : View) : Finset (Dir → Dir) :=
  symsFinset.filter fun σ => perm σ v.nb = v.nb

/-- The set of **global moves the adversary can force** for a robot whose global view
is `v`, when the rule prescribes the direction `d`: the orbit of `d` under the
stabiliser of `v`.  This is `Orb(v, m)` of the structural report, Section 3. -/
def orbit (v : View) (d : Dir) : Finset Dir :=
  (stabiliser v).image fun σ => σ d

/-! ### The views of the six kinds

The four possible shapes of the neighbourhood of a robot, with the colours of the
neighbours: none, one, two opposite, two at a right angle.  The reports call these
`V0`, `V1`, `V2o-diff`, `V2o-eq`, `V2p-diff` and `V2p-eq`. -/

/-- The view of a robot of colour `c` that sees **no** neighbour. -/
def view0 (c : Colour) : View := ⟨c, fun _ => none⟩

/-- The view of a robot of colour `c` that sees a **single** neighbour, of colour
`c'`, in the direction `d`. -/
def view1 (c c' : Colour) (d : Dir) : View :=
  ⟨c, fun i => if i = d then some c' else none⟩

/-- The view of a robot of colour `c` that sees two neighbours in the **opposite**
directions `d` and `opp d`, of colours `c₁` and `c₂`. -/
def view2o (c c₁ c₂ : Colour) (d : Dir) : View :=
  ⟨c, fun i => if i = d then some c₁ else if i = opp d then some c₂ else none⟩

/-- The view of a robot of colour `c` that sees two neighbours at a **right angle**, in
the directions `d` and `perp d`, of colours `c₁` and `c₂`. -/
def view2p (c c₁ c₂ : Colour) (d : Dir) : View :=
  ⟨c, fun i => if i = d then some c₁ else if i = perp d then some c₂ else none⟩

/-! ### The torus -/

/-- A node of the torus: a column and a row. -/
abbrev Pos (C R : ℕ) := Fin C × Fin R

/-- The **torus** of the model: `C` columns and `R` rows.  It is the torus of
`MobilityMatters.Graphs.Topology`: two nodes are adjacent when they are neighbours in
one of the two rings. -/
abbrev Torus (C R : ℕ) [NeZero C] [NeZero R] : SimpleGraph (Pos C R) := torusGraph C R

/-- The number `k` seen as a node of a ring of `n` nodes. -/
def finMod (n k : ℕ) [NeZero n] : Fin n := ⟨k % n, Nat.mod_lt _ (NeZero.pos _)⟩

/-- The step of the torus in the direction `d`. -/
def step {C R : ℕ} [NeZero C] [NeZero R] (d : Dir) (p : Pos C R) : Pos C R :=
  match d.val with
  | 0 => (p.1, p.2 + 1)
  | 1 => (p.1 + 1, p.2)
  | 2 => (p.1, p.2 - 1)
  | _ => (p.1 - 1, p.2)

/-- A **robot**: its node on the torus and the colour of its light. -/
structure Robot (C R : ℕ) where
  /-- the node the robot stands on -/
  pos : Pos C R
  /-- the colour of its light -/
  colour : Colour
  deriving DecidableEq, Repr

/-- A **configuration**: the three robots of the model. -/
abbrev Config (C R : ℕ) := Fin 3 → Robot C R

/-- The colour of the robot standing at the node `p`, if there is one. -/
def colourAt {C R : ℕ} (σ : Config C R) (p : Pos C R) : Option Colour :=
  if h : (Finset.univ.filter fun i => (σ i).pos = p).Nonempty then
    some ((σ ((Finset.univ.filter fun i => (σ i).pos = p).min' h)).colour)
  else none

/-- The **global view** of the robot `i`: what it sees, in the global frame.  This is
the view `v(p) = (c; s(p+E), s(p+N), s(p+W), s(p+S))` of the structural report,
Section 1. -/
def globalView {C R : ℕ} [NeZero C] [NeZero R] (σ : Config C R) (i : Fin 3) : View where
  own := (σ i).colour
  nb := fun d => colourAt σ (step d (σ i).pos)

/-- A **rule table** for three robots with two colours: for every view, the direction
the robot moves in and the colour it takes.

The direction is prescribed *in the frame of the view*.  The rule table is written on
the orbits of the views (Lemma 2 of the structural report), so for a view with a
non-trivial stabiliser the direction is only determined up to that stabiliser: the
adversary picks the image.  `forcedMoves` below is the set of global moves that gives
the adversary. -/
structure RuleTable where
  /-- the direction the robot moves in, in the frame of the view; `none` means it
  stays where it is -/
  move : View → Option Dir
  /-- the colour the robot takes -/
  colour : View → Colour
  deriving DecidableEq

/-- The set of global moves the adversary can force for the robot `i` in the
configuration `σ`: the orbit of the prescribed direction under the stabiliser of the
robot's global view. -/
def forcedMoves {C R : ℕ} [NeZero C] [NeZero R] (T : RuleTable) (σ : Config C R)
    (i : Fin 3) : Finset Dir :=
  match T.move (globalView σ i) with
  | none => ∅
  | some d => orbit (globalView σ i) d

/-- One **fully synchronous round** of the algorithm `T`: every robot takes the colour
its rule prescribes and moves by one of the moves the adversary can force. -/
def Round {C R : ℕ} [NeZero C] [NeZero R] (T : RuleTable) (σ σ' : Config C R) : Prop :=
  ∀ i, (σ' i).colour = T.colour (globalView σ i) ∧
    ((σ' i).pos = (σ i).pos ∧ T.move (globalView σ i) = none ∨
      ∃ d ∈ forcedMoves T σ i, (σ' i).pos = step d (σ i).pos)

/-- A **fully synchronous execution** of the rule table `T` from the configuration
`σ₀`. -/
structure Execution {C R : ℕ} [NeZero C] [NeZero R] (T : RuleTable) (σ₀ : Config C R) where
  /-- the configuration at each round -/
  conf : ℕ → Config C R
  /-- the initial configuration -/
  start : conf 0 = σ₀
  /-- every round is a round of the algorithm -/
  round : ∀ t, Round T (conf t) (conf (t + 1))

/-- **Perpetual torus exploration** (PTE): every node of the torus is occupied
infinitely often. -/
def ExploresPerpetually {C R : ℕ} [NeZero C] [NeZero R] {T : RuleTable}
    {σ₀ : Config C R} (e : Execution T σ₀) : Prop :=
  ∀ x : Pos C R, ∀ t, ∃ t' ≥ t, ∃ i, (e.conf t' i).pos = x

/-- **Exclusivity**: no two robots stand on the same node. -/
def Exclusive {C R : ℕ} (σ : Config C R) : Prop :=
  ∀ i j, i ≠ j → (σ i).pos ≠ (σ j).pos

/-! ## Lemma 1: the classification of the views

Lemma 1 of the structural report computes, for each kind of view, the stabiliser of
the view and the orbits of the four directions under it.  The orbits are exactly the
global moves the adversary can force. -/

/-- **Lemma 1, case `V0`.**  A robot that sees no neighbour has the whole of `D_4` as
its stabiliser, and the adversary can send it in **any** of the four directions. -/
theorem orbit_view0 (c : Colour) (d : Dir) :
    orbit (view0 c) d = ({0, 1, 2, 3} : Finset Dir) := by
  cases c <;> fin_cases d <;> decide

/-- **Lemma 1, case `V1`.**  A robot that sees a single neighbour, in the direction
`d`, has a stabiliser of order two, and the three orbits of the four directions are
`{d}`, `{opp d}` and the two perpendicular directions.  The colours of the two cells
are irrelevant. -/
theorem orbit_view1_towards (c c' : Colour) (d : Dir) :
    orbit (view1 c c' d) d = ({d} : Finset Dir) := by
  cases c <;> cases c' <;> fin_cases d <;> decide

/-- **Lemma 1, case `V1`, the "away" reading.** -/
theorem orbit_view1_away (c c' : Colour) (d : Dir) :
    orbit (view1 c c' d) (opp d) = ({opp d} : Finset Dir) := by
  cases c <;> cases c' <;> fin_cases d <;> decide

/-- **Lemma 1, case `V1`, the "perpendicular" reading.**  The two perpendicular
directions are exchanged by the stabiliser, so the adversary chooses the side. -/
theorem orbit_view1_perp (c c' : Colour) (d : Dir) :
    orbit (view1 c c' d) (perp d) = ({perp d, opp (perp d)} : Finset Dir) := by
  cases c <;> cases c' <;> fin_cases d <;> decide

/-- **Lemma 1, case `V2o-diff`.**  A robot that sees two neighbours in opposite
directions, of **different** colours, has a stabiliser of order two; the along-line
moves are forced and the two perpendicular ones are the adversary's. -/
theorem orbit_view2o_diff_along (c c₁ c₂ : Colour) (d : Dir) (h : c₁ ≠ c₂) :
    orbit (view2o c c₁ c₂ d) d = ({d} : Finset Dir) := by
  cases c <;> cases c₁ <;> cases c₂ <;> fin_cases d <;> first | contradiction | decide

/-- **Lemma 1, case `V2o-diff`, the "away" reading.**  The move towards the other
neighbour is forced as well. -/
theorem orbit_view2o_diff_away (c c₁ c₂ : Colour) (d : Dir) (h : c₁ ≠ c₂) :
    orbit (view2o c c₁ c₂ d) (opp d) = ({opp d} : Finset Dir) := by
  cases c <;> cases c₁ <;> cases c₂ <;> fin_cases d <;> first | contradiction | decide

/-- **Lemma 1, case `V2o-diff`, the perpendicular reading.** -/
theorem orbit_view2o_diff_perp (c c₁ c₂ : Colour) (d : Dir) (h : c₁ ≠ c₂) :
    orbit (view2o c c₁ c₂ d) (perp d) = ({perp d, opp (perp d)} : Finset Dir) := by
  cases c <;> cases c₁ <;> cases c₂ <;> fin_cases d <;> first | contradiction | decide

/-- **Lemma 1, case `V2o-eq`.**  A robot that sees two neighbours in opposite
directions, of the **same** colour, has the Klein four-group as its stabiliser, of
order four.

*Correction to the report.*  The table of Lemma 1 of the structural report says that
this group "acts transitively on the four directions", that is, that the four
directions form a single orbit.  That is **false**: the Klein four-group is
`{1, r₂, s₀, s₁}`, and it sends east to west and north to south, so the four
directions form **two** orbits of size two, `{east, west}` and `{north, south}`.  The
uses of Lemma 1 in the chain are not affected: they only ask that the adversary may
choose between east and west, which the first orbit gives. -/
theorem orbit_view2o_eq_along (c c₁ : Colour) (d : Dir) :
    orbit (view2o c c₁ c₁ d) d = ({d, opp d} : Finset Dir) := by
  cases c <;> cases c₁ <;> fin_cases d <;> decide

/-- **Lemma 1, case `V2o-eq`, the perpendicular reading.** -/
theorem orbit_view2o_eq_perp (c c₁ : Colour) (d : Dir) :
    orbit (view2o c c₁ c₁ d) (perp d) = ({perp d, opp (perp d)} : Finset Dir) := by
  cases c <;> cases c₁ <;> fin_cases d <;> decide

/-- **Lemma 1, case `V2p-diff`.**  A robot that sees two neighbours at a right angle,
of **different** colours, has a trivial stabiliser: its move is **forced**. -/
theorem orbit_view2p_diff (c c₁ c₂ : Colour) (d : Dir) (h : c₁ ≠ c₂) :
    orbit (view2p c c₁ c₂ d) d = ({d} : Finset Dir) := by
  cases c <;> cases c₁ <;> cases c₂ <;> fin_cases d <;> first | contradiction | decide

/-- **Lemma 1, case `V2p-eq`.**  A robot that sees two neighbours at a right angle, of
the **same** colour, has a stabiliser of order two, which exchanges the two
neighbours; the two "towards" moves are the adversary's choice, and so are the two
"away" moves. -/
theorem orbit_view2p_eq (c c₁ : Colour) (d : Dir) :
    orbit (view2p c c₁ c₁ d) d = ({d, perp d} : Finset Dir) := by
  cases c <;> cases c₁ <;> fin_cases d <;> decide

/-- **Lemma 1, case `V2p-eq`, the "away from both" reading.** -/
theorem orbit_view2p_eq_away (c c₁ : Colour) (d : Dir) :
    orbit (view2p c c₁ c₁ d) (opp d) = ({opp d, opp (perp d)} : Finset Dir) := by
  cases c <;> cases c₁ <;> fin_cases d <;> decide

/-! ### The consequences of Lemma 1

These are the consequences (C1)-(C5) of the structural report, Section 3, in the
form the chain uses. -/

/-- **(C1)** A robot that sees no neighbour can be sent by the adversary in **any**
of the four directions; if the rule prescribes `Idle` the robot does not move. -/
theorem consequence_isolated {C R : ℕ} [NeZero C] [NeZero R] (T : RuleTable)
    (σ : Config C R) (i : Fin 3) (h : (globalView σ i).nb = fun _ => none)
    (hd : T.move (globalView σ i) = some d) :
    forcedMoves T σ i = ({0, 1, 2, 3} : Finset Dir) := by
  have h' : globalView σ i = view0 (globalView σ i).own :=
    View.eq_of_nb (by simp [view0, h]) rfl
  simp only [forcedMoves, hd]
  rw [h']
  exact orbit_view0 _ _

/-- **(C2)** A robot that sees exactly one neighbour, in the direction `d`, can be sent
**towards** it, **away** from it, or into either of the two perpendicular directions;
but not into a mixture. -/
theorem consequence_one_neighbour (c c' : Colour) (d : Dir) :
    orbit (view1 c c' d) d = ({d} : Finset Dir) ∧
      orbit (view1 c c' d) (opp d) = ({opp d} : Finset Dir) ∧
      orbit (view1 c c' d) (perp d) = ({perp d, opp (perp d)} : Finset Dir) :=
  ⟨orbit_view1_towards c c' d, orbit_view1_away c c' d, orbit_view1_perp c c' d⟩

/-- **(C3)** A robot that sees two neighbours at a right angle, of **different**
colours, has a **forced** move: this is the only way in which a robot's move can be
completely forced, and it is the mechanism behind every role rotation of the chain. -/
theorem consequence_perpendicular_forced (c c₁ c₂ : Colour) (d : Dir) (h : c₁ ≠ c₂) :
    orbit (view2p c c₁ c₂ d) d = ({d} : Finset Dir) :=
  orbit_view2p_diff c c₁ c₂ d h

/-- **(C5)** A robot that sees two neighbours in **opposite** directions, of
**different** colours, must be prescribed a perpendicular move, or else it has no
legal move at all: both of its along-line neighbours are occupied.  The perpendicular
choice is then the adversary's. -/
theorem consequence_opposite_forced (c c₁ c₂ : Colour) (d : Dir) (h : c₁ ≠ c₂) :
    orbit (view2o c c₁ c₂ d) d = ({d} : Finset Dir) ∧
      orbit (view2o c c₁ c₂ d) (opp d) = ({opp d} : Finset Dir) ∧
      orbit (view2o c c₁ c₂ d) (perp d) = ({perp d, opp (perp d)} : Finset Dir) :=
  ⟨orbit_view2o_diff_along c c₁ c₂ d h, orbit_view2o_diff_away c c₁ c₂ d h,
    orbit_view2o_diff_perp c c₁ c₂ d h⟩

/-! ## The standard travelling pattern

Definition 6.1 of the structural report describes the **spacing-3 pattern** (STP3): the
pair marches along a sweep line, meets the frozen lone robot at the foot of the
perpendicular, the leader retreats, the roles rotate, and the new sweep line is
**three** rows away from the old one.  Theorem 5 of the structural report proves that
the visited set of such an execution is a union of rows in one residue class modulo
three together with one column, and hence a proper subset of the torus as soon as
`3 | R` (resp. `3 | C` for the transpose).

This section makes that pattern concrete.  The pattern is described in the mirror
image of the report's orientation (the pair marches **West** and the sweep line
**rises** by three rows at every cycle); the two descriptions are the same pattern
reflected in the vertical axis, and the report itself notes that the two cases are
mirror images.

The roles rotate at every side meeting: in an even cycle the robot `1` leads the pair
and the robot `2` is the lone robot, in an odd cycle it is the other way round. -/

/-- The five phases of the standard travelling pattern. -/
inductive Stp3Phase where
  /-- the sweep: the pair marches along the sweep line -/
  | sweep
  /-- the side meeting: two rounds -/
  | side
  /-- the transverse march: the new pair marches along the column -/
  | transverse
  /-- the head-on meeting: the pair meets the lone robot -/
  | headOn
  /-- one more round -/
  | oneMore
  deriving DecidableEq, Repr

/-- The number of rounds of the sweep phase: `C - 2`.  The pair laps the sweep line
and the leader reaches the foot of the perpendicular from the lone robot. -/
def sweepLen (C : ℕ) : ℕ := C - 2

/-- The number of rounds of the transverse phase: `R - 4`.  The new pair laps the
column and its leader reaches the node next to the frozen robot. -/
def transLen (R : ℕ) : ℕ := R - 4

/-- The number of rounds of a full cycle of the pattern. -/
def cycleLen (C R : ℕ) : ℕ := sweepLen C + 2 + transLen R + 2

/-- The row swept by the `k`-th cycle of the pattern: three rows above the row swept
by the previous cycle. -/
def stp3Row {R : ℕ} [NeZero R] (y₀ : Fin R) (k : ℕ) : Fin R :=
  ⟨(y₀.val + 3 * k) % R, Nat.mod_lt _ (NeZero.pos _)⟩

/-- On a torus whose number of rows is a multiple of three, the row swept by the
`k`-th cycle of the pattern has the same residue modulo three as the first row: the
sweep lines are three rows apart.  This is the factor three of the obstruction. -/
lemma stp3Row_mod {R : ℕ} [NeZero R] (hR : 3 ∣ R) (y₀ : Fin R) (k : ℕ) :
    (stp3Row y₀ k).val % 3 = y₀.val % 3 := by
  have h1 : ((y₀.val + 3 * k) % R) % 3 = (y₀.val + 3 * k) % 3 :=
    Nat.mod_mod_of_dvd (y₀.val + 3 * k) hR
  simp only [stp3Row, Fin.val_mk, h1]
  omega

/-- The robot that leads the pair in the given phase of the `k`-th cycle of the
pattern.  The roles rotate at the side meeting, which happens at the beginning of the
cycle: in the sweep and in the side meeting the leader is the robot that led the
pair in the sweep, and in the transverse march and after it the old lone robot leads
the pair and the old leader is the lone one. -/
def stp3Leader (k : ℕ) (ph : Stp3Phase) : Fin 3 :=
  match ph with
  | .sweep | .side => if k % 2 = 0 then 1 else 2
  | .transverse | .headOn | .oneMore => if k % 2 = 0 then 2 else 1

/-- The lone robot in the given phase of the `k`-th cycle of the pattern. -/
def stp3Lone (k : ℕ) (ph : Stp3Phase) : Fin 3 :=
  match ph with
  | .sweep | .side => if k % 2 = 0 then 2 else 1
  | .transverse | .headOn | .oneMore => if k % 2 = 0 then 1 else 2

/-- The three robots are the trailer (always the robot `0`), the leader and the lone
robot of the phase. -/
theorem stp3Leader_ne_stp3Lone (k : ℕ) (ph : Stp3Phase) :
    stp3Leader k ph ≠ stp3Lone k ph := by
  cases ph <;> simp only [stp3Leader, stp3Lone] <;> split <;> decide

/-- The positions of the **trailer**, the **leader** and the **lone robot** in the
given phase of the standard travelling pattern.

* in the **sweep**, the pair marches West along the sweep line `yk`, the trailer
  being one column East of the leader, and the lone robot stands frozen one row
  South of the sweep line;
* in the **side meeting**, the leader stands at the foot of the perpendicular from
  the lone robot and then retreats North, the trailer follows it into the vacated
  node;
* in the **transverse** march, the new pair (the trailer and the old lone robot)
  marches South along the column `x₀`, while the old leader stands frozen two rows
  North of the sweep line;
* in the **head-on meeting**, the leader turns West and the trailer follows it into
  the vacated node, and the lone robot recolours;
* in the **one more round**, the trailer follows the leader West and the lone robot
  recolours back. -/
def stp3Roles {C R : ℕ} [NeZero C] [NeZero R] (x₀ : Fin C) (y₀ : Fin R)
    (k : ℕ) (ph : Stp3Phase) (s : ℕ) :
    (Fin C × Fin R) × (Fin C × Fin R) × (Fin C × Fin R) :=
  let yk := stp3Row y₀ k
  let yk1 := stp3Row y₀ (k + 1)
  match ph with
  | .sweep =>
      ((x₀ - finMod C (s + 1), yk), (x₀ - finMod C (s + 2), yk), (x₀, yk - 1))
  | .side =>
      if s = 0 then
        ((x₀ + 1, yk), (x₀, yk), (x₀, yk - 1))
      else
        ((x₀, yk), (x₀, yk + 1), (x₀, yk - 1))
  | .transverse =>
      ((x₀, yk - finMod R s), (x₀, yk - finMod R (s + 1)), (x₀, yk + 2))
  | .headOn =>
      ((x₀, yk1), (x₀ - 1, yk1), (x₀, yk1 - 1))
  | .oneMore =>
      ((x₀ - 1, yk1), (x₀ - 2, yk1), (x₀, yk1 - 1))

/-- The positions of the three robots in the given phase of the standard travelling
pattern: the trailer is always the robot `0`, the leader and the lone robot are
`stp3Leader k ph` and `stp3Lone k ph`. -/
def stp3Pos {C R : ℕ} [NeZero C] [NeZero R] (x₀ : Fin C) (y₀ : Fin R)
    (k : ℕ) (ph : Stp3Phase) (s : ℕ) : Fin 3 → (Fin C × Fin R) :=
  let r := stp3Roles x₀ y₀ k ph s
  let lead := stp3Leader k ph
  fun i => if i = 0 then r.1 else if i = lead then r.2.1 else r.2.2

/-- The **standard travelling pattern**: the positions of the three robots at time
`t`, the phases being the sweep, the side meeting, the transverse march, the head-on
meeting and the one more round, in this order, repeated for ever. -/
def stp3Trace {C R : ℕ} [NeZero C] [NeZero R] (x₀ : Fin C) (y₀ : Fin R)
    (t : ℕ) : Fin 3 → (Fin C × Fin R) :=
  let L := cycleLen C R
  let k := t / L
  let u := t % L
  if u < sweepLen C then
    stp3Pos x₀ y₀ k .sweep u
  else if u < sweepLen C + 2 then
    stp3Pos x₀ y₀ k .side (u - sweepLen C)
  else if u < sweepLen C + 2 + transLen R then
    stp3Pos x₀ y₀ k .transverse (u - sweepLen C - 2)
  else if u < cycleLen C R - 1 then
    stp3Pos x₀ y₀ k .headOn 0
  else
    stp3Pos x₀ y₀ k .oneMore 0

/-- The **swept set** of the standard travelling pattern: the nodes of the rows whose
number is congruent to `a` modulo three, together with the nodes of one column.  This
is the set `S` of Theorem 5 of the structural report. -/
def sweptSet {C R : ℕ} (a : ℕ) (x₀ : Fin C) : Set (Fin C × Fin R) :=
  {p | p.2.val % 3 = a ∨ p.1 = x₀}

/-- In every phase of the standard travelling pattern, the three robots stand in the
swept set: the trailer and the leader on the sweep line (whose number is congruent
to the first sweep line modulo three), the lone robot in the column of the pattern. -/
theorem stp3Roles_mem {C R : ℕ} [NeZero C] [NeZero R] (hR : 3 ∣ R) (x₀ : Fin C)
    (y₀ : Fin R) (k : ℕ) (ph : Stp3Phase) (s : ℕ) :
    ((stp3Roles x₀ y₀ k ph s).1.2.val % 3 = y₀.val % 3 ∨ (stp3Roles x₀ y₀ k ph s).1.1 = x₀) ∧
      ((stp3Roles x₀ y₀ k ph s).2.1.2.val % 3 = y₀.val % 3 ∨
        (stp3Roles x₀ y₀ k ph s).2.1.1 = x₀) ∧
      ((stp3Roles x₀ y₀ k ph s).2.2.2.val % 3 = y₀.val % 3 ∨
        (stp3Roles x₀ y₀ k ph s).2.2.1 = x₀) := by
  have hk : (stp3Row y₀ k).val % 3 = y₀.val % 3 := stp3Row_mod hR y₀ k
  have hk1 : (stp3Row y₀ (k + 1)).val % 3 = y₀.val % 3 := stp3Row_mod hR y₀ (k + 1)
  cases ph
  · simp [stp3Roles, hk]
  · simp only [stp3Roles]
    split
    · simp [hk]
    · simp [hk]
  · simp [stp3Roles]
  · simp [stp3Roles, hk1]
  · simp [stp3Roles, hk1]

/-- In every phase of the standard travelling pattern, the three robots stand in the
swept set. -/
theorem stp3Pos_mem {C R : ℕ} [NeZero C] [NeZero R] (hR : 3 ∣ R) (x₀ : Fin C)
    (y₀ : Fin R) (k : ℕ) (ph : Stp3Phase) (s : ℕ) (i : Fin 3) :
    (stp3Pos x₀ y₀ k ph s i).2.val % 3 = y₀.val % 3 ∨ (stp3Pos x₀ y₀ k ph s i).1 = x₀ := by
  have h := stp3Roles_mem hR x₀ y₀ k ph s
  simp only [stp3Pos]
  split
  · exact h.1
  · split
    · exact h.2.1
    · exact h.2.2

/-- **Link 8 of the chain.**  Every node the standard travelling pattern occupies lies
in the swept set: the rows congruent to the first sweep line modulo three, and the
column of the pattern. -/
theorem stp3Trace_mem_swept {C R : ℕ} [NeZero C] [NeZero R] (hR : 3 ∣ R) (x₀ : Fin C)
    (y₀ : Fin R) (t : ℕ) (i : Fin 3) :
    (stp3Trace x₀ y₀ t i) ∈ sweptSet (y₀.val % 3) x₀ := by
  simp only [sweptSet, Set.mem_ofPred_eq]
  simp only [stp3Trace]
  split
  · exact stp3Pos_mem hR x₀ y₀ _ _ _ i
  · split
    · exact stp3Pos_mem hR x₀ y₀ _ _ _ i
    · split
      · exact stp3Pos_mem hR x₀ y₀ _ _ _ i
      · split
        · exact stp3Pos_mem hR x₀ y₀ _ _ _ i
        · exact stp3Pos_mem hR x₀ y₀ _ _ _ i

/-- The node of the torus that the standard travelling pattern never visits: a node
whose row is not congruent to `a` modulo three, and whose column is not the column
of the pattern. -/
def missedNode {C R : ℕ} [NeZero C] [NeZero R] (hn : 3 ≤ R)
    (a : ℕ) (x₀ : Fin C) : Fin C × Fin R :=
  (x₀ + 1, ⟨(a + 1) % 3, by omega⟩)

/-- The node of the torus that the standard travelling pattern never visits is
outside the swept set.  This is the "the visited set is a proper subset" step of
Theorem 5 of the structural report. -/
theorem missedNode_not_mem {C R : ℕ} [NeZero C] [NeZero R] (hm : 2 ≤ C) (hn : 3 ≤ R)
    (a : ℕ) (x₀ : Fin C) :
    missedNode hn a x₀ ∉ sweptSet a x₀ := by
  intro h
  rcases h with h | h
  · have hr : (missedNode hn a x₀).2.val = (a + 1) % 3 := by
      simp [missedNode]
    rw [hr] at h
    omega
  · have hne : (missedNode hn a x₀).1 ≠ x₀ := by
      simp only [missedNode]
      exact fin_succ_ne_self (by omega) x₀
    exact hne h

/-- **Statement S, in the form proved here.**

On a torus with `C` columns and `R` rows, `C ≥ 2` and `R ≥ 3`, with `3 | R`, let `T`
be a rule table for three robots with two colours, and let `e` be a fully synchronous
execution of `T` whose configurations follow the standard travelling pattern (the
spacing-3 pattern of Definition 6.1 of the structural report, Theorem 8.1 of the
meetings report).  Then `e` is **not** a perpetual exploration: the node
`missedNode` of the torus is occupied only finitely often.

This is the last link of the chain of `proof/torus-two-colours-status.md` (link 8:
"the spacing-3 pattern sweeps the rows `y = a (mod 3)` and one column, so its visited
set is a proper subset of `T` when `3 | R`"), together with the geometric part of
Theorem 5 of the structural report. -/
theorem not_perpetual_of_standard_pattern {C R : ℕ} [NeZero C] [NeZero R]
    (hm : 2 ≤ C) (hn : 3 ≤ R) (hR : 3 ∣ R) (T : RuleTable) (σ₀ : Config C R)
    (x₀ : Fin C) (y₀ : Fin R) (e : Execution T σ₀)
    (h : ∀ t i, (e.conf t i).pos = (stp3Trace x₀ y₀ t i)) :
    ¬ ExploresPerpetually e := by
  intro hp
  have hmem : ∀ t i, (e.conf t i).pos ∈ sweptSet (y₀.val % 3) x₀ := by
    intro t i
    rw [h t i]
    exact stp3Trace_mem_swept hR x₀ y₀ t i
  obtain ⟨t', ht', i, hi⟩ := hp (missedNode hn (y₀.val % 3) x₀) 0
  have hne := hmem t' i
  rw [hi] at hne
  exact missedNode_not_mem hm hn (y₀.val % 3) x₀ hne

/-- **Statement S, in the form proved here.**

On a `C x R` torus with `3 | C` and `3 | R` (`C, R ≥ 6`), three robots with two
colours (visibility `φ = 1`, FSYNC, no common chirality, self-inconsistent frames,
exclusivity) cannot explore the torus perpetually **if their execution follows the
standard travelling pattern**.

Equivalently: two colours suffice to explore a `C x R` torus perpetually if and only if
`3` does not divide both `C` and `R`, the "only if" direction being the one proved
here (the "if" direction, Algorithm B of `proof/torus-two-colours.md`, is not
formalised). -/
theorem statementS_of_standard_pattern {C R : ℕ} [NeZero C] [NeZero R]
    (hm : 2 ≤ C) (hn : 3 ≤ R) (hR : 3 ∣ R) (T : RuleTable) (σ₀ : Config C R)
    (x₀ : Fin C) (y₀ : Fin R) (e : Execution T σ₀)
    (h : ∀ t i, (e.conf t i).pos = (stp3Trace x₀ y₀ t i)) :
    ¬ ExploresPerpetually e :=
  not_perpetual_of_standard_pattern hm hn hR T σ₀ x₀ y₀ e h

/-! ## The isolation trap

**Theorem 1 of the structural report** (the *isolation trap*): if an execution reaches a
configuration in which the three robots are pairwise non-adjacent, then the algorithm
does not solve PTE: the adversary can keep the visited set inside three rows.

This file proves **Case 1** of that theorem, the case in which no robot is *pinned*:
the rule for the view "no occupied neighbour" prescribes a move for both colours.  In
that case the adversary moves all three robots **East** in every round.  The
configuration is therefore translated by one step East per round, the pairwise
distances are constant, the three robots remain pairwise non-adjacent, and every node
they ever occupy lies in one of the three rows in which they started.

The translation is by whole columns, so the rows never change; that is what confines
the visited set. -/

open scoped Fin.CommRing

/-- The translation of the torus by `t` columns. -/
def shift {C R : ℕ} [NeZero C] [NeZero R] (t : ℕ) (p : Pos C R) : Pos C R :=
  (p.1 + finMod C t, p.2)

/-- The translation by `t` columns does not change the row of a node: the east march
never leaves the rows in which it starts. -/
theorem shift_row {C R : ℕ} [NeZero C] [NeZero R] (t : ℕ) (p : Pos C R) :
    (shift t p).2 = p.2 := rfl

/-- The translation by zero columns is the identity. -/
theorem shift_zero {C R : ℕ} [NeZero C] [NeZero R] (p : Pos C R) : shift 0 p = p := by
  apply Prod.ext <;> simp [shift, finMod]

/-- The number `t + 1` seen as a node of a ring of `n` nodes is the successor of the
number `t`. -/
theorem finMod_succ {n : ℕ} [NeZero n] (t : ℕ) : finMod n (t + 1) = finMod n t + 1 := by
  apply Fin.ext
  simp [finMod, Fin.val_add, Nat.mod_add_mod]

/-- The translation by `t + 1` columns is the translation by `t` columns followed by
one step East. -/
theorem shift_succ {C R : ℕ} [NeZero C] [NeZero R] (t : ℕ) (p : Pos C R) :
    shift (t + 1) p = step 1 (shift t p) := by
  simp only [shift, step]
  congr 1
  rw [finMod_succ, add_assoc]

/-- **Adjacency is invariant under the translation by columns.**  This is the statement
that the pairwise distances of the robots are constant along the east march. -/
theorem adj_shift {C R : ℕ} [NeZero C] [NeZero R] (hm : 3 ≤ C) (hn : 3 ≤ R) (t : ℕ)
    (x y : Pos C R) : (Torus C R).Adj (shift t x) (shift t y) ↔ (Torus C R).Adj x y := by
  have hsucc : ∀ a : Fin C, (a + finMod C t) + 1 = (a + 1) + finMod C t := by
    intro a; ac_rfl
  have hpred : ∀ a : Fin C, (a + finMod C t) - 1 = (a - 1) + finMod C t := by
    intro a
    simp only [sub_eq_add_neg]
    ac_rfl
  rw [torusGraph_adj_fin hm hn, torusGraph_adj_fin hm hn]
  simp only [shift]
  constructor
  · intro h
    cases h with
    | inl h =>
      cases h with
      | intro hr h1 =>
        cases h1 with
        | inl h1 =>
          exact Or.inl ⟨hr, Or.inl (by
            rw [hsucc] at h1
            have h3 : finMod C t + y.1 = finMod C t + (x.1 + 1) := by
              calc finMod C t + y.1 = y.1 + finMod C t := add_comm _ _
                _ = (x.1 + 1) + finMod C t := h1
                _ = finMod C t + (x.1 + 1) := add_comm _ _
            exact add_left_cancel h3)⟩
        | inr h1 =>
          exact Or.inl ⟨hr, Or.inr (by
            rw [hpred] at h1
            have h3 : finMod C t + y.1 = finMod C t + (x.1 - 1) := by
              calc finMod C t + y.1 = y.1 + finMod C t := add_comm _ _
                _ = (x.1 - 1) + finMod C t := h1
                _ = finMod C t + (x.1 - 1) := add_comm _ _
            exact add_left_cancel h3)⟩
    | inr h =>
      cases h with
      | intro h2 hr' =>
        cases hr' with
        | inl hr' =>
          exact Or.inr ⟨by
            have h3 : finMod C t + x.1 = finMod C t + y.1 := by
              calc finMod C t + x.1 = x.1 + finMod C t := add_comm _ _
                _ = y.1 + finMod C t := h2
                _ = finMod C t + y.1 := add_comm _ _
            exact add_left_cancel h3, Or.inl hr'⟩
        | inr hr' =>
          exact Or.inr ⟨by
            have h3 : finMod C t + x.1 = finMod C t + y.1 := by
              calc finMod C t + x.1 = x.1 + finMod C t := add_comm _ _
                _ = y.1 + finMod C t := h2
                _ = finMod C t + y.1 := add_comm _ _
            exact add_left_cancel h3, Or.inr hr'⟩
  · intro h
    cases h with
    | inl h =>
      cases h with
      | intro hr h1 =>
        cases h1 with
        | inl h1 =>
          exact Or.inl ⟨hr, Or.inl (by
            calc y.1 + finMod C t = (x.1 + 1) + finMod C t := by rw [h1]
              _ = (x.1 + finMod C t) + 1 := (hsucc (x.1)).symm)⟩
        | inr h1 =>
          exact Or.inl ⟨hr, Or.inr (by
            calc y.1 + finMod C t = (x.1 - 1) + finMod C t := by rw [h1]
              _ = (x.1 + finMod C t) - 1 := (hpred (x.1)).symm)⟩
    | inr h =>
      cases h with
      | intro h2 hr' =>
        cases hr' with
        | inl hr' =>
          exact Or.inr ⟨by
            calc x.1 + finMod C t = y.1 + finMod C t := by rw [h2], Or.inl hr'⟩
        | inr hr' =>
          exact Or.inr ⟨by
            calc x.1 + finMod C t = y.1 + finMod C t := by rw [h2], Or.inr hr'⟩

/-- A step of the torus leads to an adjacent node. -/
theorem torusGraph_adj_step {C R : ℕ} [NeZero C] [NeZero R] (hm : 3 ≤ C) (hn : 3 ≤ R)
    (p : Pos C R) (d : Dir) : (Torus C R).Adj p (step d p) := by
  rw [torusGraph_adj_fin hm hn]
  fin_cases d <;> simp [step]

/-- The colour of the robot `i` after `t` rounds of the east march: the rule for the
view "no occupied neighbour" is applied at every round. -/
def eastColour {C R : ℕ} [NeZero C] [NeZero R] (T : RuleTable) (σ : Config C R)
    (t : ℕ) (i : Fin 3) : Colour :=
  Nat.rec (σ i).colour (fun _ c => T.colour ⟨c, fun _ => none⟩) t

/-- The colour after `t + 1` rounds of the east march is the colour the rule for the
empty view prescribes. -/
theorem eastColour_succ {C R : ℕ} [NeZero C] [NeZero R] (T : RuleTable) (σ : Config C R)
    (t : ℕ) (i : Fin 3) :
    eastColour T σ (t + 1) i = T.colour (view0 (eastColour T σ t i)) := rfl

/-- The configuration of the **east march** after `t` rounds: every robot has moved
`t` steps East, and its colour is the one the rule for the empty view prescribes. -/
def eastConf {C R : ℕ} [NeZero C] [NeZero R] (T : RuleTable) (σ : Config C R)
    (t : ℕ) : Config C R :=
  fun i => ⟨shift t (σ i).pos, eastColour T σ t i⟩

/-- The colour of a node is `none` exactly when no robot stands on it. -/
lemma colourAt_eq_none {C R : ℕ} (σ : Config C R) (p : Pos C R) :
    colourAt σ p = none ↔ ∀ i, (σ i).pos ≠ p := by
  unfold colourAt
  constructor
  · intro h j hj
    have hne : (Finset.univ.filter fun i => (σ i).pos = p).Nonempty := by
      refine ⟨j, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [dite_eq_left hne] at h
    simp at h
  · intro h
    have hne : ¬ (Finset.univ.filter fun i => (σ i).pos = p).Nonempty := by
      intro hne'
      obtain ⟨i, hi⟩ := hne'
      exact h i (Finset.mem_filter.mp hi).2
    rw [dite_eq_right hne]

/-- **The view of a robot in the east march is the empty view.**  The robots stay
pairwise non-adjacent along the march, so each of them sees no neighbour at all. -/
theorem eastConf_view {C R : ℕ} [NeZero C] [NeZero R] (hm : 3 ≤ C) (hn : 3 ≤ R)
    (T : RuleTable) (σ : Config C R) (t : ℕ) (i : Fin 3)
    (hiso : ∀ j k, j ≠ k → ¬ (Torus C R).Adj (σ j).pos (σ k).pos) :
    globalView (eastConf T σ t) i = view0 (eastColour T σ t i) := by
  refine View.eq_of_nb (funext fun d => ?_) rfl
  show colourAt (eastConf T σ t) (step d ((eastConf T σ t i).pos)) = none
  rw [colourAt_eq_none]
  intro j
  by_contra hj
  simp only [eastConf] at hj
  have h1 : (Torus C R).Adj (shift t (σ i).pos) (shift t (σ j).pos) := by
    rw [hj]
    exact torusGraph_adj_step hm hn _ _
  have h2 : (Torus C R).Adj (σ i).pos (σ j).pos :=
    (adj_shift hm hn t (σ i).pos (σ j).pos).mp h1
  by_cases hji : j = i
  · subst hji
    exact (Torus C R).loopless.irrefl _ h2
  · exact hiso i j (Ne.symm hji) h2

/-- **Theorem 1 of the structural report, Case 1: the isolation trap.**

Suppose the three robots stand pairwise non-adjacent, and suppose the rule for the
view "no occupied neighbour" prescribes a move for both colours (no robot is
*pinned*).  Then the adversary has an execution in which every robot moves **East** in
every round.  In that execution the three robots stay pairwise non-adjacent, they
never collide, and every node they ever occupy lies in one of the three rows in which
they started.  Hence, if the torus has at least four rows, that execution is not a
perpetual exploration, and the algorithm does not solve PTE.

This is Case 1 of Theorem 1 of the structural report; Case 2 of that theorem (in which
one of the robots is pinned) is **not** formalised here. -/
theorem east_march_not_perpetual {C R : ℕ} [NeZero C] [NeZero R] (hm : 3 ≤ C) (hn : 4 ≤ R)
    (T : RuleTable) (σ : Config C R)
    (hiso : ∀ j k, j ≠ k → ¬ (Torus C R).Adj (σ j).pos (σ k).pos)
    (hmove : ∀ c : Colour, T.move (view0 c) ≠ none) :
    ∃ e : Execution T σ, ¬ ExploresPerpetually e := by
  have hstart : eastConf T σ 0 = σ := by
    funext i
    simp [eastConf, shift_zero, eastColour]
  have hround : ∀ t, Round T (eastConf T σ t) (eastConf T σ (t + 1)) := by
    intro t i
    have hview := eastConf_view hm (by omega) T σ t i hiso
    refine ⟨?_, Or.inr ⟨1, ?_, ?_⟩⟩
    · show eastColour T σ (t + 1) i = T.colour (globalView (eastConf T σ t) i)
      rw [eastColour_succ, hview]
    · rw [forcedMoves, hview]
      cases hd : T.move (view0 (eastColour T σ t i)) with
      | none => exact (hmove _ hd).elim
      | some d =>
        simp [orbit_view0]
    · show (eastConf T σ (t + 1) i).pos = step 1 (eastConf T σ t i).pos
      simp only [eastConf]
      exact shift_succ t (σ i).pos
  let e : Execution T σ :=
    { conf := eastConf T σ, start := hstart, round := hround }
  refine ⟨e, ?_⟩
  intro hp
  have hrow : ∀ t i, (e.conf t i).pos.2 = (σ i).pos.2 := by
    intro t i
    simp only [e, eastConf]
    exact shift_row t (σ i).pos
  have hcard : ({(σ 0).pos.2, (σ 1).pos.2, (σ 2).pos.2} : Finset (Fin R)).card
      < (Finset.univ : Finset (Fin R)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hle : ({(σ 0).pos.2, (σ 1).pos.2, (σ 2).pos.2} : Finset (Fin R)).card ≤ 3 :=
      Finset.card_le_three
    omega
  have hnot : ¬ ((Finset.univ : Finset (Fin R)) ⊆
      ({(σ 0).pos.2, (σ 1).pos.2, (σ 2).pos.2} : Finset (Fin R))) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨y, hy, hyn⟩ := Finset.not_subset.mp hnot
  obtain ⟨t', ht', i, hi⟩ := hp (⟨⟨0, by omega⟩, y⟩) 0
  have h1 : (σ i).pos.2 = y := by
    have h := hrow t' i
    rw [hi] at h
    exact h.symm
  have hy2 : y ∈ ({(σ 0).pos.2, (σ 1).pos.2, (σ 2).pos.2} : Finset (Fin R)) := by
    rw [← h1]
    fin_cases i <;> simp
  exact hyn hy2

end MobilityMatters.Theorems.TorusTwoColours
