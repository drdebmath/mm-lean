module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# The interface of the survey's claims

Every claim the survey records -- a result, a lower bound, an optimality claim, an open
question -- is a statement made **under the assumptions of one variant of one problem**.  This
file defines the interface they are all stated over, so that the assumptions of a claim are
never mixed with those of another.

A *model* of a family of problems carries:

* the **assumptions** of the variant it is for (the value of each of the family's axes, as
  the survey records them);
* the type of instances, of algorithms, the goal, and the relation "the algorithm meets the
  goal in the instance";
* the parameters the survey's bounds are written in terms of, and the measures an algorithm
  uses.

A **claim** is then: *some algorithm with the recorded measures meets the goal in every
instance of the family, under these assumptions*.  A **lower bound** is: *no algorithm using
less of this measure meets the goal*.  A **question** is the negation of a claim.

The survey writes its bounds either exactly (`2n`, `Δ+1`, `4`) or asymptotically (`O(n^2)`,
`Ω(n^2)`, `Θ(n^2)`), and the two are not the same statement: `O(n^2)` says that the measure
is at most a *constant multiple* of `n^2`.  The asymptotic bounds therefore have shapes of
their own: `Bound.bigO` for the upper ones, `NeedsOmega` for the lower ones, and
`ThetaBound` for a tightness, which is both.

`MobilityMatters.Formalization.Claims` is generated from the survey's data by
`scripts/formalize.py`.  Every obligation it contains takes the assumptions of its own
variant as a hypothesis, so an obligation about one variant can never be used for another.
The obligations are `def`s, so that the generated file needs no `sorry`: it says what is to be
proved.  `MobilityMatters.Formalization.Proved` carries the proofs that have been given.

Since 12 Nov 2026 this is `Framework/Core.lean`: the `Model` structure, the bounds and the
shapes every family uses (`Claim`, `ClaimOn`, `Needs`, `Question`, `QuestionOn`).  The
specialised shapes are in small files of their own (`Framework/Real.lean`,
`Framework/Omega.lean`, `Framework/Complexity.lean`), and `Framework.lean` imports them all.
A new shape goes into a new small file, never into this one.
-/

namespace MobilityMatters.Formalization


/-- A **bound** on a measure, as the survey records it: an exact value, an upper or a lower
bound as a function of the instance, an **asymptotic** upper bound `O(f)`, "finite", or
"impossible".  The function is over the instances of the family, so that "O(n)" can be
written with the instance's own size.

The asymptotic bound is `Bound.bigO` and not `Bound.atMost`, because the survey writes
`O(n^2)` to say that the measure is at most a *constant multiple* of `n^2`, and not at
most `n^2` itself: the latter is a stronger claim, and one the survey does not make. -/
inductive Bound (W : Type _) where
  /-- the measure is at most `f w` in the instance `w` -/
  | atMost (f : W → ℕ)
  /-- the measure is at least `f w` in the instance `w` -/
  | atLeast (f : W → ℕ)
  /-- the measure is at most `O(f w)`: one constant `C` works for every instance of the
  family, so the measure is at most `C * f w + C` -/
  | bigO (f : W → ℕ)
  /-- the measure is exactly `n` -/
  | exact (n : ℕ)
  /-- the measure is finite (the survey writes "finite") -/
  | finite
  /-- no algorithm with that measure meets the goal (the survey writes "impossible") -/
  | impossible

/-- Whether a measure satisfies a bound. -/
def Bound.holds {W : Type _} : Bound W → (W → ℕ) → Prop
  | .atMost f, g => ∀ w, g w ≤ f w
  | .atLeast f, g => ∀ w, f w ≤ g w
  | .bigO f, g => ∃ C, ∀ w, g w ≤ C * f w + C
  | .exact n, g => ∀ w, g w = n
  | .finite, _ => True
  | .impossible, _ => False

/-- **An exact upper bound is an asymptotic one.**  A measure that is at most `f` in every
instance of the family is at most `O(f)`: the constant is `1`.

This is why the survey's `O(n^2)` is *weaker* than "at most `n^2`", and why a bound the
survey writes with an `O` is not stated with `Bound.atMost`: the latter would claim more
than the survey does, and may be false. -/
theorem Bound.atMost_bigO {W : Type _} (f : W → ℕ) (g : W → ℕ) :
    Bound.holds (Bound.atMost f) g → Bound.holds (Bound.bigO f) g := by
  intro h
  refine ⟨1, fun w => ?_⟩
  have hw : g w ≤ f w := h w
  calc g w ≤ f w := hw
    _ ≤ 1 * f w + 1 := by omega

/-- A **real bound** on a measure, as the survey records it for the families whose measure
is a real number: the **competitive ratio** of the search families (the time until the
robot reaches the target, divided by the distance to the target), the **evacuation
time** of the disk, and the **idle time** of the fence the patrollers walk.

These bounds are real numbers, and not natural ones, because the measures are ratios:
the competitive ratio of the doubling strategy is `9`, the evacuation time of the disk
is `1 + 2π/3 + √3`, and the idle time of a fence is a length of time that need not be a
whole number of rounds.  A bound the survey records as "finite" -- it records no
constraint on the measure -- is `RBound.finite`. -/
inductive RBound (W : Type _) where
  /-- the measure is at most `r` -/
  | atMost (r : ℝ)
  /-- the measure is at least `r` -/
  | atLeast (r : ℝ)
  /-- the measure is exactly `r` -/
  | exact (r : ℝ)
  /-- the survey records no constraint on the measure -/
  | finite

/-- Whether a real measure satisfies a real bound. -/
def RBound.holds {W : Type _} : RBound W → (W → ℝ) → Prop
  | .atMost r, g => ∀ w, g w ≤ r
  | .atLeast r, g => ∀ w, r ≤ g w
  | .exact r, g => ∀ w, g w = r
  | .finite, _ => True

/-- **An exact real bound is an upper one.**  A measure that is exactly `r` in every
instance is at most `r` in every instance. -/
theorem RBound.exact_atMost {W : Type _} {r : ℝ} {g : W → ℝ}
    (h : RBound.holds (RBound.exact r) g) : RBound.holds (RBound.atMost r) g := by
  intro w
  rw [h w]

/-- **An exact real bound is a lower one.** -/
theorem RBound.exact_atLeast {W : Type _} {r : ℝ} {g : W → ℝ}
    (h : RBound.holds (RBound.exact r) g) : RBound.holds (RBound.atLeast r) g := by
  intro w
  rw [h w]

/-- **A measure that is at most `r` and at least `r` is exactly `r`**: this is how a
tightness of the survey -- the measure is `r` -- is stated with an upper and a lower
bound. -/
theorem RBound.exact_of_atMost_atLeast {W : Type _} {r : ℝ} {g : W → ℝ}
    (h1 : RBound.holds (RBound.atMost r) g) (h2 : RBound.holds (RBound.atLeast r) g) :
    RBound.holds (RBound.exact r) g := by
  intro w
  have h1' := h1 w
  have h2' := h2 w
  linarith

/-- **The "finite" real bound is no constraint at all.** -/
theorem RBound.finite_holds {W : Type _} (g : W → ℝ) : RBound.holds (RBound.finite) g :=
  trivial

/-- **The real parameters of an instance** (11 Nov 2026, G7 of the fix queue): the
real-valued quantities of an instance that the survey's real bounds are written in -- the
speed `u` and the initial distance `d` of a moving target, the speed `v` of a robot, the
weight `w` of a heavy robot.  A model reads them through `Model.realParam`; the generator
(`scripts/formalize.py`, `REAL_PARAM_VARIANTS`) reads a parameter only in the reviewed variants
whose model sets it. -/
inductive RealParam where
  /-- the speed `u` of the moving target (the family `moving-target-search`) -/
  | targetSpeed
  /-- the initial distance `d` of the moving target from the origin -/
  | targetDist
  /-- the speed `v` of a robot, when the robots' speeds are a datum of the instance -/
  | robotSpeed
  /-- the weight `w` of the heavy robot -/
  | weight
  /-- the number `m` of rays of a star (12 Nov 2026) -/
  | rays
  /-- the length of the fence to be patrolled (12 Nov 2026) -/
  | fenceLength
  /-- the maximum speed of robot `i`, when the speeds are a datum of the instance (12 Nov 2026) -/
  | speedOf (i : ℕ)
  /-- the offset of the robots' start on the boundary of a polygon (11 Nov 2026): the distance
  from the start to the nearest midpoint of an edge of the triangle, or to the nearest corner of
  the square ([Czyzowicz2015Wireless] Theorems 1, 3, 6) -/
  | startOffset
  /-- the longest side `a` of the triangle the robots search, `a ≥ b ≥ c` (hub task 389)
  [Georgiou2026Triangle] -/
  | sideA
  /-- the middle side `b` of the triangle -/
  | sideB
  /-- the shortest side `c` of the triangle -/
  | sideC
  /-- the distance from the robots' start to the point of the shortest side that halves the
  perimeter with the opposite vertex, the best start of [Georgiou2026Triangle] Theorem 1 -/
  | startSplitOffset
  deriving DecidableEq, Repr

/-- The **assumptions** of a variant: the value of each axis of the family, as the survey
records it.  Two variants of the same problem differ in this list, and a claim made under one
of them says nothing about the other. -/
abbrev Assumptions := List (String × String)

/-- **The diameter of a graph** (6 Nov 2026, `proof/generator-dropped-bounds-2026-11-06.md`):
the largest distance between two nodes, Mathlib's `SimpleGraph.diam`.  It is the measure `D`
of the survey's bounds (`O(D)`, `O(D log Δ)`, `Ω(D²)`), and it is defined once, here, for the
simple graph that every graph assembler carries (the graph itself, or the simple graph under
its port labelling).

The definition is **total**: a graph with one node has diameter `0`, and so has a
disconnected graph or an infinite one whose distances are unbounded (`SimpleGraph.diam` is
`ediam.toNat`, and `⊤.toNat = 0`).  The instances of the graph families are connected (the
assemblers' well-formedness), so the junk value `0` is never the diameter of an admitted
instance with two nodes or more (`Mathlib`'s `connected_iff_diam_ne_zero`). -/
noncomputable def graphDiameter {V : Type*} (G : SimpleGraph V) : ℕ := G.diam

/-- Two nodes of a connected finite graph are at most the diameter apart. -/
theorem dist_le_graphDiameter {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) : G.dist u v ≤ graphDiameter G := by
  have : Nonempty V := hG.nonempty
  exact SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG)

/-- **A model of a family of problems, for one variant of it.**  `assumptions` is the value
of each axis of the family, and is the *same* for every claim made about this variant.
`World` is an instance of the family, `Algo` an algorithm for it, `goal alg w` the goal in
the instance, and `Solves alg w` says that the algorithm meets it.  The remaining fields are
the parameters the survey's bounds are written in terms of (`team`, `size`, `edges`,
`degree`, `diameter`) and the measures an algorithm uses (`agents`, `colours`, `bits`, `time`). -/
structure Model where
  /-- the assumptions of the variant this model is for -/
  assumptions : Assumptions
  /-- an instance of the family -/
  World : Type
  /-- an algorithm for the family -/
  Algo : Type
  /-- the goal the algorithm must meet in the instance; it may depend on the algorithm,
  since the goal of a trajectory task is a statement about the algorithm's trajectory -/
  goal : Algo → World → Prop
  /-- the algorithm meets the goal in the instance -/
  Solves : Algo → World → Prop
  /-- the number of agents the instance has -/
  team : World → ℕ
  /-- the number of nodes of the instance -/
  size : World → ℕ
  /-- the number of edges of the instance -/
  edges : World → ℕ
  /-- the maximum degree of the instance -/
  degree : World → ℕ
  /-- the number of agents the algorithm uses -/
  agents : Algo → ℕ
  /-- the number of colours the algorithm uses -/
  colours : Algo → ℕ
  /-- the memory the algorithm uses, in the instance -/
  bits : Algo → World → ℕ
  /-- the time the algorithm takes, in the instance -/
  time : Algo → World → ℕ
  /-- the **real** measure the algorithm achieves, in the instance: the competitive ratio
  of the search families, the evacuation time of the disk, the idle time of the fence.
  These measures are real numbers -- a ratio, a time -- and so they cannot be read off
  the natural measure `time`; by default the real measure *is* the time, read as a real
  number.  A model whose measure is a real one sets this field. -/
  cost : Algo → World → ℝ := fun alg w => (time alg w : ℝ)
  /-- **The instance fits the algorithm**: the instance is one the algorithm is meant to
  solve.  A model whose instances are all interchangeable with respect to the algorithm
  leaves this field at its default, `True`.

  The field matters when the *team* of an algorithm and the *team* of an instance are two
  different things: the number of robots is a measure of the algorithm (`agents`), while
  an instance may hold a configuration for any number of robots.  A claim then asks for
  one algorithm that solves every instance **it admits** -- for the team it was built
  for -- and not for every instance of the family.  A model says which instances an
  algorithm admits here. -/
  admits : Algo → World → Prop := fun _ _ => True
  /-- **The time is a uniform bound** (4 Nov 2026): the algorithm has, on the instance, a
  uniform bound on its time over the executions the model admits.  A model whose time measure
  is always such a bound leaves the field at `True`.  When it fails the time is **unbounded**,
  and the field `time` holds a junk value (`0`, the library's convention); the time-specific
  lower-bound shapes (`NeedsOmegaTime`, `NeedsTime`, `ThetaBoundTime`, `AtLeastTime`) read an
  unbounded algorithm as meeting every lower bound, as `time = ∞` does. -/
  timeBounded : Algo → World → Prop := fun _ _ => True
  /-- **The team of the run of `alg` on `w`** (5 Nov 2026, option A of
  `proof/team-from-instance-plan.md`).  A model whose algorithm chooses its team (the
  resource reading: luminous exploration, black-hole search) leaves the default, the team the
  algorithm declares; a model whose instance carries the team (the input reading: dispersion,
  gathering, collision-free exploration) sets it to `team w`.  Only the shapes of
  `Formalization/TeamFromInstance.lean` (`ClaimT`, `QuestionOnT`, `NeedsAgents`, …) read it;
  the shapes of this file read `agents`. -/
  teamAt : Algo → World → ℕ := fun alg _ => agents alg
  /-- **The colours the program uses on `w`**: `colours alg` (the default), unless the robots
  are told `n` or `k` and the palette depends on it.  Read by the `…T` shapes only. -/
  coloursAt : Algo → World → ℕ := fun alg _ => colours alg
  /-- **The diameter of the instance's graph** (6 Nov 2026), the parameter `D` of the survey's
  bounds: `graphDiameter` of the graph of the instance, set by the graph assemblers
  (`GraphAgents`, `BroadcastAgents`, `EnergyDelivery`, `CollisionFree`, `DecidingAgents`,
  `BlackHole`) and carried by the model transformers (`teamFromInstance`, `withBoundFixed`,
  `excluding`).  A model whose instances have no graph leaves the default `0`, a junk value:
  the generator (`scripts/formalize.py`, `DIAMETER_VARIANTS`) reads `D` only in the variants
  whose model is assembled by one of the assemblers above from a **static** graph, and stops
  when such a variant's model comes from another assembler. -/
  diameter : World → ℕ := fun _ => 0
  /-- The smallest agent label `λ`, when modelled. -/
  minLabel : World → ℕ := fun _ => 0
  /-- Size of the instance's agent-label space; zero when the model has no such measure. -/
  labelSpace : World → ℕ := fun _ => 0
  /-- **The initial distance `d`** of the agents (10 Nov 2026, fix queue): the largest
  distance, in the instance's graph, between two start nodes (for two agents, the distance
  between them).  Set by the arbitrary-label rendezvous assembler
  (`Assemble/GraphAgentsArbitraryLabels.lean`); elsewhere the junk default `0`, which the
  generator reads only in the variants of `RENDEZVOUS_LABEL_VARIANTS` (`scripts/formalize.py`),
  all assembled by that assembler. -/
  startDistance : World → ℕ := fun _ => 0
  /-- **The known bound `N`** on the size of the instance (10 Nov 2026, fix queue): the upper
  bound `N ≥ n` the agents are given.  Set by the dynamic-ring assembler
  (`Assemble/DynamicRing.lean`) to the bound its agents read, `n + 3 + boundSlack`; elsewhere the
  junk default `0`, which the generator reads only in the results of `KNOWN_BOUND_RESULTS`
  (`scripts/formalize.py`), whose models set the field. -/
  knownBound : World → ℕ := fun _ => 0
  /-- **The real parameters of the instance** (11 Nov 2026, G7): `realParam p w` is the value
  of the parameter `p` (`RealParam`) in the instance `w`.  Set by the moving-target assembler
  (`Assemble/MovingTarget.lean`: the target's speed and initial distance); elsewhere the junk
  default `0`, which the generator reads only in the variants of `REAL_PARAM_VARIANTS`
  (`scripts/formalize.py`), whose models set the parameters it reads. -/
  realParam : RealParam → World → ℝ := fun _ _ => 0
  /-- **The moves** (6 Nov 2026): the number of edge traversals the agents make on the
  instance, a measure **separate from the rounds** (`time`).  A model with a move measure
  (`Assemble/UniformDeployment.lean`) sets it to the largest number of traversals over the
  admitted runs, and `movesBounded` to "such a bound exists".  A model without one leaves the
  defaults: the junk `0`, and no move bound holds (`movesBounded` is `False`), so a move row
  stated on a model without moves is never met by reading its rounds.  The generator states
  the move rows of the families that have the measure on `Model.onMoves`. -/
  moves : Algo → World → ℕ := fun _ _ => 0
  /-- **The moves are a uniform bound** on the instance (as `timeBounded` for the time). -/
  movesBounded : Algo → World → Prop := fun _ _ => False

/-- **A model with the instances its sources exclude removed** (5 Nov 2026): the instances on
which `P` fails are not instances of the family -- the sources treat them as trivial or set
them aside (an already gathered start of a gathering family, say).  They are not admitted, and
no algorithm meets the goal on them, so that a per-instance statement (`∀ alg w, … → ¬ Solves
alg w`) speaks of the family's instances only.  The other fields are those of `M`.  The table
of the exclusions is `SOURCE_EXCLUSIONS` of `scripts/generate_models.py`. -/
def Model.excluding (M : Model) (P : M.Algo → M.World → Prop) : Model :=
  { M with
    Solves := fun alg w => M.Solves alg w ∧ P alg w
    admits := fun alg w => M.admits alg w ∧ P alg w }

/-- **The model read on its moves** (6 Nov 2026): the same model whose time measure is the
move measure (`moves`, `movesBounded`, and the real `cost` read from the moves).  The shapes
of the Framework read the time slot; a move row is the shape over `M.onMoves`. -/
def Model.onMoves (M : Model) : Model :=
  { M with
    time := M.moves
    timeBounded := M.movesBounded
    cost := fun alg w => (M.moves alg w : ℝ) }

@[simp] theorem Model.onMoves_assumptions (M : Model) :
    M.onMoves.assumptions = M.assumptions := rfl

@[simp] theorem Model.excluding_assumptions (M : Model) (P : M.Algo → M.World → Prop) :
    (M.excluding P).assumptions = M.assumptions := rfl

theorem Model.excluding_solves (M : Model) (P : M.Algo → M.World → Prop) (alg : M.Algo)
    (w : M.World) : (M.excluding P).Solves alg w ↔ M.Solves alg w ∧ P alg w := Iff.rfl

theorem Model.excluding_admits (M : Model) (P : M.Algo → M.World → Prop) (alg : M.Algo)
    (w : M.World) : (M.excluding P).admits alg w ↔ M.admits alg w ∧ P alg w := Iff.rfl

/-- **The time bound of a claim** (4 Nov 2026): the time meets the bound, and, unless the bound
is `finite` (no constraint), the time is a **uniform** bound on every admitted instance
(`Model.timeBounded`) -- an algorithm without one has the junk time `0`, which must not pass an
upper bound. -/
def TimeHolds (M : Model) (t : Bound M.World) (alg : M.Algo) : Prop :=
  match t with
  | .finite => True
  | t => Bound.holds t (fun w => M.time alg w) ∧ ∀ w : M.World, M.admits alg w → M.timeBounded alg w

/-- The time bound of a claim gives the bound on the time. -/
theorem TimeHolds.holds {M : Model} {t : Bound M.World} {alg : M.Algo} (h : TimeHolds M t alg) :
    Bound.holds t (fun w => M.time alg w) := by
  cases t <;> first | exact h.1 | trivial

/-- In a model whose time is always a uniform bound (`timeBounded` is `True`, the default), the
time bound of a claim is the bound. -/
theorem TimeHolds.of_holds {M : Model} {t : Bound M.World} {alg : M.Algo}
    (h : Bound.holds t (fun w => M.time alg w)) (hb : ∀ w, M.timeBounded alg w) :
    TimeHolds M t alg := by
  cases t <;> first | exact ⟨h, fun w _ => hb w⟩ | trivial

/-- **A claim of the survey**: some algorithm meets the bounds and meets the goal in every
instance of the family **that the algorithm admits** (see `Model.admits`).  The four bounds are
on the number of agents, the number of colours, the memory and the time; a bound of
`Bound.finite` means that the survey does not record that measure, and so puts no constraint on
it.

**The inhabitation guard** (5 Nov 2026): the algorithm admits at least one instance
(`∃ w, M.admits alg w`), as in `QuestionOn` (and its witness `QuestionOn.Met`).  Without it an
algorithm that admits no instance -- written for a team, or a start, that the model has no
instance of -- meets the goal "in every instance it admits" vacuously, and the claim holds for
no reason.  The open question `Question := ¬ Claim` reads accordingly: no algorithm within the
bounds admits an instance and meets the goal in every instance it admits. -/
def Claim (M : Model) (a c b t : Bound M.World) : Prop :=
  ∃ alg : M.Algo,
    Bound.holds a (fun _ => M.agents alg) ∧ Bound.holds c (fun _ => M.colours alg) ∧
    Bound.holds b (fun w => M.bits alg w) ∧ TimeHolds M t alg ∧
    (∃ w : M.World, M.admits alg w) ∧
    ∀ w : M.World, M.admits alg w → M.Solves alg w

/-- A claim restricted to an instance class, with an admitted instance in the class. -/
def ClaimOn (M : Model) (P : M.World → Prop) (a c b t : Bound M.World) : Prop :=
  ∃ alg : M.Algo,
    Bound.holds a (fun _ => M.agents alg) ∧ Bound.holds c (fun _ => M.colours alg) ∧
    Bound.holds b (fun w => M.bits alg w) ∧ TimeHolds M t alg ∧
    (∃ w : M.World, M.admits alg w ∧ P w) ∧
    ∀ w : M.World, M.admits alg w → P w → M.Solves alg w

/-- **The per-instance lower bound**, on one measure: every algorithm fails in **every**
admitted instance in which it uses less than `b` of the measure.  The measure is a function of
the algorithm and of the instance, so that the memory and the time -- which depend on the
instance -- can be used as well.

The shape is **per instance**: it says more than "no algorithm using less than `b` meets the
goal in every instance it admits", which is the survey's reading of a lower bound.  It is false
as soon as an algorithm below the bound meets the goal in a single admitted instance -- an
algorithm built for that instance, or a degenerate instance in which the goal holds at once
(the ring of two nodes, the grid of one node, two robots that start gathered).  It is the
faithful statement only of a bound whose argument defeats every algorithm on every instance
(a single agent never locates a black hole: `BlackHoleSearch.Proofs.paperGraph_needs_two`).
The uniform reading is `QuestionOn` with the bound in the slot of its measure
(`Needs.questionOn_agents`, `Needs.questionOn_colours`: the per-instance bound implies it);
`verify/ranking-notes.md` ("Needs rows: audit 24 Oct") says which rows use which. -/
def Needs (M : Model) (μ : M.Algo → M.World → ℕ) (b : ℕ) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, M.admits alg w → μ alg w < b → ¬ M.Solves alg w

/-- **An open question of the survey**, in the same shape: it is the negation of a claim,
namely that no algorithm with the stated measures meets the goal in every instance. -/
def Question (M : Model) (a c b t : Bound M.World) : Prop := ¬ Claim M a c b t

/-- **An impossibility of the survey on a class of instances**: among the algorithms with the
stated measures that admit at least one instance of the class `P`, none meets the goal in
every instance of the class that it admits.

This is the shape of an impossibility the survey records under a precondition on the
**team** (or on the class of instances) that the axes of the variant do not carry --
"impossible for `k ≥ 5`" ([Kshemkalyani2020Dynamic]), "`n = 3`, `f = 1`"
([Agmon2006Fault]), "three particles in a row" ([Navarra2025Scattering]).  In a model in
which the team is the algorithm's measure (an algorithm admits the instances of its own team,
`Model.admits`), `Question M a c b t` -- no algorithm meets the goal in *every* instance it
admits -- is false as soon as one team outside the precondition has a solver (one agent is
always dispersed, one particle always elects itself), so it cannot state these
impossibilities; `QuestionOn` with `P := fun w => 5 ≤ M.team w` states the first one.

The clause `∃ w, M.admits alg w ∧ P w` keeps the algorithms that are algorithms **for the
class**: an algorithm that admits no instance of the class meets the goal in all of them
vacuously, and without the clause the one-agent algorithm would refute "impossible for
`k ≥ 5`".  With the clause, a class that **no** algorithm admits makes the shape true
(`QuestionOn.of_not_inhabited`).  So a proof of a `QuestionOn` obligation is a result only
together with a witness that the class is inhabited (`QuestionOn.Inhabited`) and that the
model is not degenerate (some algorithm meets the goal in an admitted instance) -- the
analogue, for this shape, of the rule that a lower bound counts only in a model in which some
algorithm meets the goal.  The strong witness is `QuestionOn.Met` (the goal is met in an
admitted instance of the class itself); it cannot be asked for in general, since some
impossibilities say that *every* instance of the class is unsolvable (two adjacent particles
under a weak scheduler, [Bazzi2019Stationary]).  No witness rules out an artefact of a model
(an admitted instance on which the goal fails for a reason that is not the survey's); that is
checked against the survey's argument.

The shape agrees with `Question` when every algorithm admits an instance of the class
(`QuestionOn.question`, `Question.questionOn_true`). -/
def QuestionOn (M : Model) (P : M.World → Prop) (a c b t : Bound M.World) : Prop :=
  ¬ ∃ alg : M.Algo,
    Bound.holds a (fun _ => M.agents alg) ∧ Bound.holds c (fun _ => M.colours alg) ∧
    Bound.holds b (fun w => M.bits alg w) ∧ TimeHolds M t alg ∧
    (∃ w : M.World, M.admits alg w ∧ P w) ∧
    ∀ w : M.World, M.admits alg w → P w → M.Solves alg w

/-- **The class of a `QuestionOn` is inhabited**: some algorithm admits an instance of it.
Without it the shape holds for no reason (`QuestionOn.of_not_inhabited`). -/
def QuestionOn.Inhabited (M : Model) (P : M.World → Prop) : Prop :=
  ∃ alg : M.Algo, ∃ w : M.World, M.admits alg w ∧ P w

/-- **The class of a `QuestionOn` is met**: some algorithm meets the goal in an instance of
the class that it admits.  This is the strong non-vacuity witness: the class is inhabited and
the goal is not out of reach on it. -/
def QuestionOn.Met (M : Model) (P : M.World → Prop) : Prop :=
  ∃ alg : M.Algo, ∃ w : M.World, M.admits alg w ∧ P w ∧ M.Solves alg w

/-- **A met class is inhabited.** -/
theorem QuestionOn.Met.inhabited {M : Model} {P : M.World → Prop} (h : QuestionOn.Met M P) :
    QuestionOn.Inhabited M P := by
  obtain ⟨alg, w, hw, hp, -⟩ := h
  exact ⟨alg, w, hw, hp⟩

/-- **How a `QuestionOn` is proved**: every algorithm that admits an instance of the class
fails in some admitted instance of the class. -/
theorem QuestionOn.of_forall {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (h : ∀ alg : M.Algo, (∃ w : M.World, M.admits alg w ∧ P w) →
      ∃ w : M.World, M.admits alg w ∧ P w ∧ ¬ M.Solves alg w) :
    QuestionOn M P a c b t := by
  rintro ⟨alg, -, -, -, -, hin, hall⟩
  obtain ⟨w, hw, hp, hns⟩ := h alg hin
  exact hns (hall w hw hp)

/-- **An impossibility on a class gives the plain one when every algorithm admits an
instance of the class.**  This is why `Question` is the faithful statement of an
impossibility whose precondition every algorithm of the model meets on some admitted
instance (a team the axis of the variant already fixes, a start the instances of every
team include). -/
theorem QuestionOn.question {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (h : QuestionOn M P a c b t) (hcov : ∀ alg : M.Algo, ∃ w : M.World, M.admits alg w ∧ P w) :
    Question M a c b t := by
  rintro ⟨alg, ha, hc, hb, ht, -, hall⟩
  exact h ⟨alg, ha, hc, hb, ht, hcov alg, fun w hw _ => hall w hw⟩

/-- **The plain impossibility is the impossibility on the class of all instances.** -/
theorem Question.questionOn_true {M : Model} {a c b t : Bound M.World}
    (h : Question M a c b t) : QuestionOn M (fun _ => True) a c b t := by
  rintro ⟨alg, ha, hc, hb, ht, ⟨w, hw, -⟩, hall⟩
  exact h ⟨alg, ha, hc, hb, ht, ⟨w, hw⟩, fun w hw => hall w hw trivial⟩

/-- **The degenerate case**: when no algorithm admits an instance of the class, the shape
holds for no reason at all.  This is the case a proof must rule out (`QuestionOn.Met`). -/
theorem QuestionOn.of_not_inhabited {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (h : ¬ QuestionOn.Inhabited M P) :
    QuestionOn M P a c b t := by
  rintro ⟨alg, -, -, -, -, ⟨w, hw, hp⟩, -⟩
  exact h ⟨alg, w, hw, hp⟩

/-- **A model with a trivial solver for the team of one.**  An instance is a team and a size,
an algorithm is the team it is written for and admits the instances of that team; the team of
one meets the goal everywhere, and a team of two or more meets it only on the instances of
size `0`.  It is the situation of the survey's impossibilities "for `k ≥ 5`": the plain
`Question` is false, the impossibility on the class of teams of at least two holds, and its
class is met. -/
def teamModel : Model where
  assumptions := []
  World := ℕ × ℕ
  Algo := ℕ
  goal alg w := alg ≤ 1 ∨ w.2 = 0
  Solves alg w := alg ≤ 1 ∨ w.2 = 0
  team w := w.1
  size w := w.2
  edges _ := 0
  degree _ := 0
  agents alg := alg
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  admits alg w := w.1 = alg

/-- **In `teamModel` the plain `Question` is false**: the team of one meets the goal in every
instance it admits. -/
theorem teamModel_not_question :
    ¬ Question teamModel Bound.finite Bound.finite Bound.finite Bound.finite := by
  intro h
  exact h ⟨(1 : ℕ), trivial, trivial, trivial, trivial, ⟨((1, 0) : ℕ × ℕ), rfl⟩,
    fun _ _ => Or.inl (le_refl 1)⟩

/-- **In `teamModel` the impossibility on the teams of at least two holds**: an algorithm
that admits an instance of the class is written for a team of at least two, and it fails on
the instance of its team of size `1`. -/
theorem teamModel_questionOn :
    QuestionOn teamModel (fun w => 2 ≤ teamModel.team w)
      Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine QuestionOn.of_forall (fun (alg : ℕ) hin => ?_)
  obtain ⟨⟨k, s⟩, hw, hp⟩ := hin
  have hw' : k = alg := hw
  have hp' : 2 ≤ k := hp
  have h2 : 2 ≤ alg := hw' ▸ hp'
  refine ⟨((alg, 1) : ℕ × ℕ), rfl, h2, ?_⟩
  intro hs
  have hs' : alg ≤ 1 ∨ (1 : ℕ) = 0 := hs
  omega

/-- **The class of `teamModel_questionOn` is met**: the team of two meets the goal on its
instance of size `0`, so the impossibility is not that of an empty class. -/
theorem teamModel_questionOn_met : QuestionOn.Met teamModel (fun w => 2 ≤ teamModel.team w) :=
  ⟨(2 : ℕ), ((2, 0) : ℕ × ℕ), rfl, le_rfl, Or.inr rfl⟩

/-! ### The uniform reading of a lower bound, and the per-instance one

A lower bound of the survey -- "at least `b` robots", "two colours do not suffice for two
robots", "impossible for `n = 3`" -- is read **uniformly**: no algorithm within the bounds meets
the goal in every instance of the class that it admits; equivalently, the adversary can choose
an admitted instance of the class that defeats the algorithm (`QuestionOn.of_forall`).  The
per-instance shapes (`Needs`, `NeedsWith`, `NeedsOmegaEach`, and the generated
`∀ alg w, … → ¬ M.Solves alg w`) say that the algorithm fails in *every* instance of the class,
which is stronger, and false as soon as a single instance of the class is solved.  The lemmas
below say that the per-instance statements imply the uniform ones, so that a per-instance
theorem, where it is true, discharges the uniform obligation. -/

/-- **A per-instance impossibility gives the impossibility on the class**: if every algorithm
within the bounds fails in every admitted instance of the class, no algorithm within the bounds
meets the goal in every admitted instance of the class. -/
theorem QuestionOn.of_each {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (h : ∀ alg : M.Algo, Bound.holds a (fun _ => M.agents alg) →
      Bound.holds c (fun _ => M.colours alg) → Bound.holds b (fun w => M.bits alg w) →
      Bound.holds t (fun w => M.time alg w) →
      ∀ w : M.World, M.admits alg w → P w → ¬ M.Solves alg w) :
    QuestionOn M P a c b t := by
  rintro ⟨alg, ha, hc, hb, ht, ⟨w, hw, hp⟩, hall⟩
  exact h alg ha hc hb ht.holds w hw hp (hall w hw hp)

/-- **A model in which no algorithm meets the goal in any instance** satisfies every
`QuestionOn`.  Such a discharge is vacuous, and is named `_vacuous` by the rule of the
library. -/
theorem QuestionOn.of_never_solves {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (h : ∀ alg : M.Algo, ∀ w : M.World, ¬ M.Solves alg w) : QuestionOn M P a c b t :=
  QuestionOn.of_each (fun alg _ _ _ _ w _ _ => h alg w)

/-- **The per-instance bound on the number of agents gives the uniform one**: if every
algorithm with fewer than `k + 1` agents fails in every admitted instance, no algorithm with at
most `k` agents meets the goal in every admitted instance of any class. -/
theorem Needs.questionOn_agents {M : Model} {P : M.World → Prop} {k : ℕ} {c b t : Bound M.World}
    (h : Needs M (fun alg _ => M.agents alg) (k + 1)) :
    QuestionOn M P (Bound.atMost (fun _ => k)) c b t := by
  refine QuestionOn.of_each (fun alg ha _ _ _ w hw _ => h alg w hw ?_)
  have hk : M.agents alg ≤ k := ha w
  show M.agents alg < k + 1
  omega

/-- **The per-instance bound on the number of colours gives the uniform one**, whatever the
bound on the team. -/
theorem Needs.questionOn_colours {M : Model} {P : M.World → Prop} {k : ℕ} {a b t : Bound M.World}
    (h : Needs M (fun alg _ => M.colours alg) (k + 1)) :
    QuestionOn M P a (Bound.atMost (fun _ => k)) b t := by
  refine QuestionOn.of_each (fun alg _ hc _ _ w hw _ => h alg w hw ?_)
  have hk : M.colours alg ≤ k := hc w
  show M.colours alg < k + 1
  omega

/-- **A model with degenerate instances.**  An instance is a team and a size, an algorithm is
the team it is written for and admits the instances of that team; a team of two or more meets
the goal everywhere, a team of at most one only on the instances of size `0` (the degenerate
instance in which the goal holds at once).  It is the situation of the survey's lower bounds
"at least two robots" on the ring of two nodes or the grid of one node. -/
def degenerateModel : Model where
  assumptions := []
  World := ℕ × ℕ
  Algo := ℕ
  goal alg w := 2 ≤ alg ∨ w.2 = 0
  Solves alg w := 2 ≤ alg ∨ w.2 = 0
  team w := w.1
  size w := w.2
  edges _ := 0
  degree _ := 0
  agents alg := alg
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  admits alg w := w.1 = alg

/-- **In `degenerateModel` the uniform bound "at least two agents" holds**: an algorithm with at
most one agent fails on the instance of its team of size `1`. -/
theorem degenerateModel_uniform :
    QuestionOn degenerateModel (fun _ => True)
      (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite Bound.finite := by
  rintro ⟨(alg : ℕ), ha, -, -, -, ⟨w, -, -⟩, hall⟩
  have ha' : alg ≤ 1 := ha w
  have hs : 2 ≤ alg ∨ (1 : ℕ) = 0 := hall ((alg, 1) : ℕ × ℕ) rfl trivial
  omega

/-- **In `degenerateModel` the per-instance bound is false**: the team of one meets the goal on
its instance of size `0`.  So the per-instance `Needs` does not state the survey's lower bound
in a model with degenerate instances, and the uniform `QuestionOn` does. -/
theorem degenerateModel_not_perInstance :
    ¬ Needs degenerateModel (fun alg _ => degenerateModel.agents alg) 2 := fun h =>
  h (1 : ℕ) ((1, 0) : ℕ × ℕ) rfl (by show 1 < 2; omega) (Or.inr rfl)

/-- **The uniform bound of `degenerateModel` is not that of an empty class, nor of a model in
which the goal is out of reach**: the team of two meets the goal on an admitted instance. -/
theorem degenerateModel_met : QuestionOn.Met degenerateModel (fun _ => True) :=
  ⟨(2 : ℕ), ((2, 5) : ℕ × ℕ), rfl, trivial, Or.inl le_rfl⟩

theorem Claim.of_impossible (M : Model) (a c b t : Bound M.World)
    (h : ∀ alg : M.Algo, ¬ (∀ w : M.World, M.admits alg w → M.Solves alg w)) :
    ¬ Claim M a c b t := by
  rintro ⟨alg, _, _, _, _, _, hsol⟩
  exact h alg hsol

end MobilityMatters.Formalization
