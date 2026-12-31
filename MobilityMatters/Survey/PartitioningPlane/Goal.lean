module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Plane.Lights
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/PartitioningPlane/Models.lean`.
-/

/-!
# Partitioning: the goal of the family, its measures and its defaults

The survey's family `partitioning-plane` (`data/problems/partitioning-plane.json`)
asks `n` anonymous **robots** in the plane to **partition themselves** into `k`
**groups** of exactly `n / k` robots each, each **group** gathered at its own
**fixed point** of the plane, and to **stay** there.  The `k` fixed points are given
in advance and visible to every robot; `k` divides `n`.

This is the *fixed-point* version of the problem, the one the papers call **`k`-EPF**
-- "exactly `n/k` robots at each fixed point" -- and, for the same robots and the
same fixed points, **k-circle formation**: disjoint circles of `n / k` robots each,
centred at the fixed points ([Bhagat2021kCircle], Abstract and §1).  The earlier
problem of Efrima and Peleg **fixes the number of groups** instead of their size,
and is the sibling family `k-grouping` of the survey; the two coincide for
equal-sized groups ([Efrima2009Partition], §1).

This file fixes the goal of the family **once**, together with its **measures**, its
**defaults** and the **instances** it is about.  It is built on

* `MobilityMatters.Common.Goals`, the temporal vocabulary shared by every model
  (`EventuallyForever`, `FirstTime`, `constRun`);
* `MobilityMatters.Common.Round`, the Look–Compute–Move engine, whose executions
  are the runs the goal is stated about (`Execution`);
* the **spec predicate** of the family, `Specs.Partitions`
  (`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: partitioning-plane`),
  which is reused rather than restated.

## The goal

The family has **one** variant, `k-epf`, and it asks for **one** goal.

| variant | the goal | the Lean definition |
|---|---|---|
| `k-epf` (the **standard** variant) | the robots form `k` groups of `n / k` robots, each at its own fixed point, and stay there | `GoalKEpf` (the goal of the family is `Goal`) |

The two coincide -- `goalKEpf_iff` -- because what distinguishes the variants of a
family is the *model* (the assumptions), and not the goal.  Here there is only one
variant, so the two readings are the same statement.

The goal is the temporal goal of `Common/Goals.lean` "from some round on, the
configuration is a valid partition of the fixed points, and it does not change
any more": `goal_iff_validPartition` splits it into the two halves the survey's
statement names -- the robots *reach* a partition, and they *keep* it -- and
`goal_imp_eventuallyForever` reads it as an `EventuallyForever` goal.

The **easy extreme** of the family is `k = 1`: with a single fixed point, every
robot walks to it and stops, and no coordination is needed, because the fixed
point is a landmark that all the robots recognise (the primer of the family).  This
is the relation to the sibling family `gathering`, and it is
`goal_singleton_iff_gathersAt`: partitioning at one given point *is* gathering at
that point.

## The measures

* **Time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done;
  'finite' when only solvability is known" (`partitioning-plane.json`, `measures`).
  The round-based measure is `PartitioningTime`, the first round at which the
  robots form a valid partition.  The **epoch** measure of the asynchronous
  scheduler is `EpochTime`; the **epoch index** of an execution -- the number of
  epochs that are over when a round begins -- is **PENDING** in
  `MobilityMatters/Plane/LCM.lean`, the engine of `Common/Round.lean` leaving "the
  relation between an asynchronous schedule and the rounds it induces" to the
  domain layers.  The result of [Bhagat2021kCircle] records the time as
  "finite", that is, the measure is finite -- which is `Bound.finite` in the
  obligation, and not a bound the model can state.
* **Colours**: "colours of the light per robot (0 for oblivious robots)".  This is
  the measure `colours` of `MobilityMatters/Common/Memory.lean` (`Common.Colours`
  and `Common.colours`, the number of colours of the light type), counted the way
  the survey counts it: **no colour** for an oblivious robot, whose light is
  trivial.  The standard variant `k-epf` is **oblivious** -- the `memory` axis is
  not among the axes the JSON fixes for it, so it takes its level-`0` value -- and
  the survey records "0 colours" for the result of [Bhagat2021kCircle], and
  records the measure as **tight** ("No colours").

## The variants, and the Lean component of each assumption

The second column is what the survey's data records for the variant
(`data/problems/partitioning-plane.json`); the axes it does not mention are the
**defaults** of the family, listed below.  The last column gives, for every axis,
the Lean component that realises the value: an existing definition of `Common`,
`Plane` or `Specs`, or **PENDING** with the file it will come from.  The
parameters a component needs are written next to it: `Plane.NonRigidMove` needs
the minimum move `δ > 0`.

| variant | assumptions (JSON) | Lean component |
|---|---|---|
| `k-epf` (the **standard** variant) | body = point; visibility = unlimited; opacity = transparent; faults = none; frames = one-axis | goal → `GoalKEpf`; body = point → `Plane.PointConfig`; visibility = unlimited → `Plane.SeesUnlimited`; opacity = transparent → `Plane.SeesTransparent`; faults = none → `Plane.PlaneNoFaults`; frames = one-axis → `Plane.OneAxis`; scheduler = async → `Schedule.IsAsync`; memory = oblivious → `Plane.OBLOT`; movement = non-rigid → `Plane.NonRigidMove` (δ); multiplicity = none → `Common.Multiplicity.none`; algorithm = deterministic → `Plane.DeterministicCompute`; ids = anonymous → `Plane.AnonymousRobots`; the **model** of the variant → **missing** `Survey/PartitioningPlane/Models/KEpf.lean` (E-PP1, #724); the **plane assembler** `Assemble/Plane` exists but has no partitioning family with landmarks (#724) |

Two things are still missing for this family, and they are the business of the
layer named:

* the **model of the variant** `k-epf`: `Survey/PartitioningPlane/Models/KEpf.lean`
  does not exist, because `scripts/generate_models.py` has no `partitioning-plane`
  entry (audit #302, finding E-PP1); the plane assembler `Assemble/Plane` exists, but
  has no partitioning family with landmarks (the fixed points given to the program);
  this is a separate engine task;
* the **epoch index** of an asynchronous execution.

The **Look–Compute–Move system of the plane** exists -- `Plane.planeSystem`, in
`MobilityMatters/Plane/LCM.lean` -- and the goal of the family is stated here over
the generic engine of `Common/Round.lean`, and read off the plane's executions
with `ExecGoal`.

## The assumptions the papers make and the survey does not

These are **preconditions** of the results, not part of the model; the model layer
records them as hypotheses of the corresponding obligation.

* The papers name the **group size** `k`; the survey names the **number of fixed
  points** `k` and the group size `n / k` (the `statement` of
  `partitioning-plane.json`: "the papers' `k`-EPF and `k`-circle formation name
  the group size `k`, which is `n/k` here").  The divisibility `k | n` is
  therefore a precondition of the result; it is recorded on the **instance**
  (`Instance.divides`), and not in the goal.
* the **start** of the paper matters: the result is a *characterisation* of the
  configurations and the numbers `k` for which the task is solvable with one
  common axis, and the parity obstruction below is part of it.  The start is part
  of the **instance** (`Instance.start`), and not of the goal.
* the **multiplicity detection** is not among the axes the JSON fixes, so it takes
  the level-`0` value (`none`, `Common.Multiplicity.none`).  [Bhagat2021kCircle] does
  not assume multiplicity detection (§2 p.4; Algokepf creates multiplicities only on the
  fixed points, p.24): `Common.Multiplicity.none` is faithful (audit #302).
* the **start class** of [Bhagat2021kCircle]: the robots are stationary and at
  **distinct** positions (§2, p. 4; §6, p. 22), recorded as `Instance.distinct`,
  and `0 < n` (`Instance.hn`).  Thm 4 (p. 23) solves `k`-EPF under **one-axis
  agreement** (the agreed `y`-axis, through the centroid of `F`, §2, p. 4) from
  every start in `I1 ∪ … ∪ I5` that does not satisfy the unsolvability criterion of
  Thm 1 (p. 6): `C(0) ∈ I5` and the group size odd, where `I5` is the class in
  which the agreed `y`-axis is a line of symmetry of `F ∪ R(0)`, with `F_y ≠ ∅`
  and `R_y(0) = ∅`.  Thm 1 is stated for `k`-circle formation (Thm 3, p. 22, only
  gives "`k`-circle solvable ⇒ `k`-EPF solvable"); the mirror-twin parity argument
  transfers to `k`-EPF but the paper does not state it, so **no lower-bound row is
  recorded**.  The exclusion `¬ (I5 ∧ n / k odd)` is not a field of `Instance`: it is
  the instance class of the rows, set in `scripts/formalize.py` (coordinator patch
  of audit #302).  The argument is a statement about the *model* and it is **not**
  proved here.

## What is proved here

* the goal of the family **is** the specification `Specs.Partitions`, and it
  splits into the two halves the survey's statement names: the robots reach a
  valid partition of the fixed points, and they keep it;
* the goal is an `EventuallyForever` goal of `Common/Goals.lean`
  (`goal_imp_eventuallyForever`, `eventuallyForever_imp_goal`), and the goal of
  the variant `k-epf` is the goal of the family;
* a valid partition of `k` fixed points, when `k` divides `n`, is a genuine
  partition of the robots: the `k` groups hold `n / k` robots each, and together
  they hold all `n` robots (`validPartition_covers`, `group_size`); and the group
  size is positive, so every fixed point really receives a group
  (`group_size_pos`);
* **partitioning with one fixed point is gathering at that point**
  (`goal_singleton_iff_gathersAt`, `goal_singleton_imp_gathers`);
* the **time** measure is the first success and the least one
  (`partitioningTime_spec`, `partitioningTime_le`, `partitioningTime_eq_zero`);
* the **colour** measure counts **no colour** for the oblivious robots of the
  family (`colours_oblivious`, `colours_of_the_standard_variant`);
* the **defaults** of the family are the values of the six axes that the JSON
  does not fix for the variant, and the **ignored axes** are empty
  (`ignoredAxes`): every axis of the model is read by the model of the variant;
* **sanity**: the goal is satisfiable on a trivial instance -- two robots, two
  fixed points a unit apart, one robot at each -- and it is **not** trivially
  true: two robots that stand at the same point are never two groups, and two
  robots that exchange their fixed points in every round never *keep* a partition.

[Bhagat2021kCircle]: https://doi.org/10.3390/a14020062
[Efrima2009Partition]: https://doi.org/10.1016/j.tcs.2008.04.042
-/

namespace MobilityMatters.Survey.PartitioningPlane

open MobilityMatters.Common (System Algorithm Execution Configuration)
open MobilityMatters.Formalization (Assumptions)
open MobilityMatters.Goals
open MobilityMatters.Plane (Config P)
open MobilityMatters.Specs

variable {n : ℕ}

/-! ## The groups of a configuration -/

/-- The number of **robots** standing at the point `q` of the configuration `cfg`.
This is the size of the **group** that the fixed point `q` receives.

The definition is `noncomputable` because the points of the plane are reals, and
the equality of two of them is not decidable in general. -/
noncomputable def robotsAt (cfg : Config n) (q : P) : ℕ :=
  (Finset.univ.filter (fun i => cfg i = q)).card

/-- A configuration is a **valid partition** of the fixed points `Q`: every robot
stands at one of the `k` fixed points, and every one of them receives exactly
`n / k` robots -- the **group** of that fixed point.

The fixed points are the **landmarks** of the task: they are given in advance and
visible to every robot, and they are what breaks the symmetry the robots cannot
break themselves. -/
def ValidPartition (Q : Finset P) (cfg : Config n) : Prop :=
  (∀ i, cfg i ∈ Q) ∧ (∀ q ∈ Q, robotsAt cfg q = n / Q.card)

/-! ## The goal of the family -/

/-- **Partitioning**: with `k` dividing `n`, the `n` robots form `k` **groups** of
exactly `n / k` robots each, each **group** gathered at its own **fixed point** of
`Q`, and they **stay** there.

This is the goal of the survey's family `partitioning-plane`, and it is the spec
predicate `Specs.Partitions` of `MobilityMatters/Specs/Plane.lean` (tagged
`-- problem: partitioning-plane`), which the survey's statement fixes: "$n$ robots,
with $k$ dividing $n$, must partition themselves into $k$ groups of exactly $n/k$
robots, each group gathered at its own point, and stay there." -/
def Goal (Q : Finset P) (c : ℕ → Config n) : Prop :=
  Specs.Partitions Q c

/-- **The goal of the variant `k-epf`**: with `k` dividing `n`, the `n` robots form
`k` groups of exactly `n / k` robots each, each group gathered at its own given
fixed point, and they stay there ([Bhagat2021kCircle], §1: the `k`-EPF problem,
together with the `k`-circle formation problem).

The variant is the **standard** one of the family, and the survey records for it
the assumptions `body = point`, `visibility = unlimited`, `opacity = transparent`,
`faults = none` and `frames = one-axis`.  What the variant asks for is the goal of
the family. -/
def GoalKEpf (Q : Finset P) (c : ℕ → Config n) : Prop :=
  Specs.Partitions Q c

/-- **The goal of the variant `k-epf` is the goal of the family**: what the robots
may do changes from one variant to the next -- the frames, the scheduler, the
memory -- but what they must achieve does not. -/
theorem goalKEpf_iff {Q : Finset P} {c : ℕ → Config n} :
    GoalKEpf Q c ↔ Goal Q c := Iff.rfl

/-- **The goal of the family** splits into the two halves the survey's statement
names: the robots **reach** a valid partition of the fixed points, and they
**keep** it -- the configuration does not change any more. -/
theorem goal_iff_validPartition {Q : Finset P} {c : ℕ → Config n} :
    Goal Q c ↔ ∃ T, ValidPartition Q (c T) ∧ ∀ t ≥ T, c t = c T := by
  constructor
  · rintro ⟨T, hmem, hcounts, hstay⟩
    exact ⟨T, ⟨hmem, hcounts⟩, hstay⟩
  · rintro ⟨T, ⟨hmem, hcounts⟩, hstay⟩
    exact ⟨T, hmem, hcounts, hstay⟩

/-- **The goal of the family is an `EventuallyForever` goal**: from the round in
which the robots reach their groups on, the configuration is a valid partition of
the fixed points in every round.  This is the reading of the goal in the temporal
vocabulary of `Common/Goals.lean`. -/
theorem goal_imp_eventuallyForever {Q : Finset P} {c : ℕ → Config n} (h : Goal Q c) :
    EventuallyForever c (fun cfg => ValidPartition Q cfg) := by
  obtain ⟨T, hvalid, hstay⟩ := (goal_iff_validPartition).1 h
  refine ⟨T, fun t ht => ?_⟩
  have hEq : c t = c T := hstay t ht
  rw [hEq]
  exact hvalid

/-- The goal of the family is met by a run in which the robots **keep** a valid
partition: the partition is reached at some round, and the configuration is
constant from then on. -/
theorem eventuallyForever_imp_goal {Q : Finset P} {c : ℕ → Config n}
    (h : ∃ T, ValidPartition Q (c T) ∧ ∀ t ≥ T, c t = c T) : Goal Q c :=
  (goal_iff_validPartition).2 h

/-! ## The instance of the family -/

/-- An **instance** of the family `partitioning-plane`: `n` robots, the `k` **fixed
points** of the plane they must gather at, and the configuration they start in.

The survey's statement fixes "`n` robots, with `k` dividing `n`", and the
*characterisation* of [Bhagat2021kCircle] is a statement about the **start**: the
task is solvable from some configurations and not from others.  The divisibility
and the start are therefore recorded here, on the instance, and not in the goal. -/
structure Instance (n : ℕ) where
  /-- the initial configuration of the robots -/
  start : Config n
  /-- the `k` **fixed points** of the plane, given in advance and visible to every
  robot -/
  points : Finset P
  /-- the fixed points are `k` distinct points, and `k` is positive -/
  hk : 0 < points.card
  /-- the group size `n / k` is an integer: `k` divides `n` -/
  divides : points.card ∣ n
  /-- there is at least one robot: `n = km` with `m > 0` ([Bhagat2021kCircle], §2,
  p. 4) -/
  hn : 0 < n
  /-- the robots start at **distinct** positions ([Bhagat2021kCircle], §2, p. 4:
  "all the robots are stationary and are placed at distinct positions"; §6, p. 22) -/
  distinct : Function.Injective start

/-- An instance has at least one robot, so the survey's group size `n / k` is
positive. -/
theorem Instance.group_size_pos (inst : Instance n) : 0 < n / inst.points.card :=
  Nat.div_pos (Nat.le_of_dvd inst.hn inst.divides) inst.hk

/-- There is no instance with `0` robots. -/
instance : IsEmpty (Instance 0) := ⟨fun inst => absurd inst.hn (lt_irrefl 0)⟩

/-- The **goal of an instance**: the run starts at the configuration of the
instance, and the robots form the `k` groups of the instance, each of them of
`n / k` robots, at the `k` given fixed points. -/
def Instance.goal (inst : Instance n) (c : ℕ → Config n) : Prop :=
  c 0 = inst.start ∧ Goal inst.points c

/-! ## The measures -/

/-- The **partitioning time**: the first round in which the robots form a valid
partition of the fixed points.  This is the survey's measure `time` for the
round-based schedulers ("rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is
done", `partitioning-plane.json`, §measures). -/
noncomputable abbrev PartitioningTime (Q : Finset P) (c : ℕ → Config n)
    (h : ∃ t, ValidPartition Q (c t)) : ℕ :=
  Measures.firstTime (P := fun cfg : Config n => ValidPartition Q cfg) (c := c) h

/-- In the round of the partitioning time the robots form a valid partition of the
fixed points. -/
theorem partitioningTime_spec {Q : Finset P} {c : ℕ → Config n}
    {h : ∃ t, ValidPartition Q (c t)} : ValidPartition Q (c (PartitioningTime Q c h)) :=
  Measures.firstTime_spec (P := fun cfg : Config n => ValidPartition Q cfg) (c := c) (h := h)

/-- The partitioning time is the *least* round in which the robots form a valid
partition of the fixed points. -/
theorem partitioningTime_le {Q : Finset P} {c : ℕ → Config n}
    {h : ∃ t, ValidPartition Q (c t)} {t : ℕ} (ht : ValidPartition Q (c t)) :
    PartitioningTime Q c h ≤ t :=
  Measures.firstTime_le (P := fun cfg : Config n => ValidPartition Q cfg) (c := c) (h := h) ht

/-- The **partitioning time of a run whose robots are already partitioned in round
`0` is `0`**. -/
theorem partitioningTime_eq_zero {Q : Finset P} {c : ℕ → Config n}
    {h : ∃ t, ValidPartition Q (c t)} (h0 : ValidPartition Q (c 0)) :
    PartitioningTime Q c h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := fun cfg : Config n => ValidPartition Q cfg)
    (c := c) (h := h)).2 h0

/-- An **index of epochs** for the rounds of a run: `ep t` is the number of epochs
that are over when round `t` begins.  Under FSYNC and SSYNC the epochs are the
rounds themselves; under ASYNC an epoch is an interval of time in which every
robot completes one cycle, and the relation between the epochs of an asynchronous
schedule and the rounds of the Look–Compute–Move engine is left to the domain
layer (PENDING, `MobilityMatters/Plane/LCM.lean`). -/
abbrev EpochIndex := Measures.EpochIndex

/-- The **epoch time**: the number of epochs the algorithm needs.  This is the
measure `time` of the asynchronous variant -- the standard one, the paper being
about *asynchronous* robots ([Bhagat2021kCircle], Title). -/
noncomputable abbrev EpochTime (Q : Finset P) (c : ℕ → Config n)
    (h : ∃ t, ValidPartition Q (c t)) (ep : ℕ → ℕ) : ℕ :=
  Measures.epochTime ep (P := fun cfg : Config n => ValidPartition Q cfg) (c := c) h

/-- The **colour measure** of the family, in the survey's counting: the number of
colours of the light of a robot, and **no colour** for an oblivious robot, whose
light is trivial.

The light access is the value of the `memory` axis of `Common/Memory.lean`
(`Common.LightAccess`); the number of colours of the light type is
`Common.colours`. -/
def Colours {ι : Type*} (sys : System ι) [Fintype sys.Light]
    (a : Common.LightAccess) : ℕ :=
  if a = Common.LightAccess.none then 0 else Common.colours (L := sys.Light)

/-- The **oblivious** robots carry no light, and the survey counts **no colour**
for them. -/
theorem colours_oblivious {ι : Type*} (sys : System ι) [Fintype sys.Light] :
    Colours sys Common.LightAccess.none = 0 := by
  simp [Colours]

/-- A robot that carries a light with `c` colours uses `c` colours. -/
theorem colours_of_light {ι : Type*} (sys : System ι) [Fintype sys.Light]
    {c : ℕ} (h : Common.Colours c sys) : Colours sys Common.LightAccess.both = c := by
  have hcard : Common.colours (L := sys.Light) = c := Common.colours_of_Colours h
  simp [Colours, hcard]

/-- The **oblivious** light model of the plane is the `none` light access of
`Common/Memory.lean`. -/
theorem lightAccess_oblivious :
    Common.LightAccess.ofPlane Plane.OBLOT = Common.LightAccess.none := rfl

/-- The colour measure of the **standard variant** `k-epf`: its robots are
oblivious, and the survey records "0 colours" for the result of
[Bhagat2021kCircle] -- the optimality of the measure is "tight: No colours". -/
theorem colours_of_the_standard_variant {ι : Type*} (sys : System ι)
    [Fintype sys.Light] :
    Colours sys (Common.LightAccess.ofPlane Plane.OBLOT) = 0 := by
  rw [lightAccess_oblivious]
  exact colours_oblivious sys

/-! ## The defaults of the family -/

/-- The **axes** of the model *mobile robots in the plane* that the family reads:
the `axis_order` of `partitioning-plane.json`. -/
def axes : List String :=
  ["body", "visibility", "opacity", "faults", "scheduler", "memory", "frames",
    "movement", "multiplicity", "algorithm", "ids"]

/-- The **defaults** of the family `partitioning-plane`: the value of every axis
that the survey's variant `k-epf` does not fix.  They are the level-`0` values of
the axes of the model *mobile robots in the plane*
(`data/models/mobile-robots-in-the-plane.json`): the **scheduler** is asynchronous
(the paper is about *asynchronous* robots), the robots are **oblivious**, their
moves are **non-rigid** (with a minimum distance `δ > 0`), they do **not** detect
multiplicities, they are **deterministic** and they are **anonymous**.

The family **ignores no axis**: the `ignore_axes` of `partitioning-plane.json` is
the empty list, so every axis of the model is read by the model of the variant. -/
def defaults : Assumptions :=
  [("scheduler", "async"), ("memory", "oblivious"), ("movement", "non-rigid"),
    ("multiplicity", "none"), ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **standard values** of the family: the assumptions the survey records for
the standard variant `k-epf`, together with the defaults for the axes it does not
mention. -/
def standardAssumptions : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "one-axis"),
    ("opacity", "transparent"), ("visibility", "unlimited")] ++ defaults

/-- The **ignored axes** of the family: there are none.  The JSON records an empty
`ignore_axes` for `partitioning-plane` (`data/problems/partitioning-plane.json`),
so every axis of the model *mobile robots in the plane* that the family uses is
fixed, either by the variant `k-epf` or by the **defaults** above. -/
def ignoredAxes : Assumptions := []

/-- The family **ignores no axis**: the list of ignored axes is empty. -/
theorem ignoredAxes_nil : ignoredAxes = [] := rfl

/-- The standard values of the family mention **every axis** of the model: the
family ignores no axis. -/
theorem standardAssumptions_covers :
    axes.all (fun a => standardAssumptions.any (fun p => p.1 = a)) = true := by
  decide

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **positions** of the entities of an execution of the Look–Compute–Move
engine: the run that the goals of the survey are about. -/
def positions {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-- The goal of the family, read on an **execution** of a Look–Compute–Move system
whose positions are points of the plane: the positions of the robots form a valid
partition of the fixed points, and they keep it.  The hypothesis `hpos` says that
the positions of the system are points of the plane; for the plane's own system
(`Plane.planeSystem`, in `MobilityMatters/Plane/LCM.lean`) it holds by
definition, and the goal layer does not depend on that file. -/
def ExecGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (Q : Finset P) (hpos : sys.Pos = P) : Prop :=
  Goal Q (fun t i => Eq.mpr hpos.symm (positions e t i))

/-! ## The trivial instances -/

/-- The **origin** of the plane. -/
def origin : P := !₂[0, 0]

/-- The point one unit to the east of the origin. -/
def eastOne : P := !₂[1, 0]

/-- The distance between the origin and the point one unit to the east of it. -/
theorem dist_origin_eastOne : dist origin eastOne = 1 := by
  show dist (!₂[0, 0] : P) (!₂[1, 0] : P) = 1
  have h2 : dist (!₂[0, 0] : P) (!₂[1, 0] : P) ^ 2 = 1 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h0 : 0 ≤ dist (!₂[0, 0] : P) (!₂[1, 0] : P) := dist_nonneg
  nlinarith

/-- The origin and the point one unit to the east of it are two different points. -/
theorem origin_ne_eastOne : origin ≠ eastOne := by
  intro h
  have hd : dist origin eastOne = 0 := by rw [h, dist_self]
  rw [dist_origin_eastOne] at hd
  norm_num at hd

/-- **Two robots, one at the origin and one at the eastern point**: the trivial
instance of the family, with `k = 2` fixed points and groups of `n / k = 1` robot
each. -/
def twoRobots : Config 2 := fun i => if i.val = 0 then origin else eastOne

/-- Robot `0` of the trivial instance stands at the origin. -/
theorem twoRobots_zero : twoRobots (0 : Fin 2) = origin := by
  simp [twoRobots]

/-- Robot `1` of the trivial instance stands at the eastern point. -/
theorem twoRobots_one : twoRobots (1 : Fin 2) = eastOne := by
  simp [twoRobots]

/-- Robot `0` of the trivial instance does not stand at the eastern point. -/
theorem twoRobots_zero_ne : twoRobots (0 : Fin 2) ≠ eastOne := by
  rw [twoRobots_zero]
  exact origin_ne_eastOne

/-- Robot `1` of the trivial instance does not stand at the origin. -/
theorem twoRobots_one_ne : twoRobots (1 : Fin 2) ≠ origin := by
  rw [twoRobots_one]
  exact origin_ne_eastOne.symm

/-- The two **fixed points** of the trivial instance.  The definition is
`noncomputable` because the points of the plane are reals, and a set of them is
a set of reals. -/
noncomputable def trivialPoints : Finset P := {origin, eastOne}

/-- The trivial instance has `k = 2` fixed points. -/
theorem trivialPoints_card : trivialPoints.card = 2 := by
  simp [trivialPoints, origin_ne_eastOne]

/-- The number of robots of the trivial instance that stand at the origin: one. -/
theorem robotsAt_twoRobots_origin : robotsAt twoRobots origin = 1 := by
  have h : Finset.univ.filter (fun i : Fin 2 => twoRobots i = origin) = {0} := by
    ext i
    fin_cases i <;> simp [twoRobots_zero, twoRobots_one_ne]
  rw [robotsAt, h]
  simp

/-- The number of robots of the trivial instance that stand at the eastern point:
one. -/
theorem robotsAt_twoRobots_eastOne : robotsAt twoRobots eastOne = 1 := by
  have h : Finset.univ.filter (fun i : Fin 2 => twoRobots i = eastOne) = {1} := by
    ext i
    fin_cases i <;> simp [twoRobots_zero_ne, twoRobots_one]
  rw [robotsAt, h]
  simp

/-- **The two robots of the trivial instance form a valid partition of the two
fixed points**: each fixed point receives exactly one robot, that is, `n / k = 1`. -/
theorem validPartition_twoRobots : ValidPartition trivialPoints twoRobots := by
  constructor
  · intro i
    fin_cases i
    · simp [trivialPoints, twoRobots_zero]
    · simp [trivialPoints, twoRobots_one]
  · intro q hq
    simp only [trivialPoints, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · rw [trivialPoints_card]
      norm_num
      exact robotsAt_twoRobots_origin
    · rw [trivialPoints_card]
      norm_num
      exact robotsAt_twoRobots_eastOne

/-- A run in which the two robots of the trivial instance stand still: the trivial
**instance** of the goal of the family. -/
def trivialRun : ℕ → Config 2 := constRun twoRobots

/-- The two robots of the trivial instance start at distinct positions. -/
theorem twoRobots_injective : Function.Injective twoRobots := by
  intro i j h
  apply Fin.ext
  simp only [twoRobots] at h
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · omega
    · simp only [hi, hj, ↓reduceIte] at h
      exact absurd h origin_ne_eastOne
  · by_cases hj : j.val = 0
    · simp only [hi, hj, ↓reduceIte] at h
      exact absurd h.symm origin_ne_eastOne
    · have := i.isLt
      have := j.isLt
      omega

/-- The trivial instance is a valid instance of the family: the two fixed points
are distinct, `k = 2` divides `n = 2`, there are robots, and they start at distinct
positions. -/
noncomputable def trivialInstance : Instance 2 where
  start := twoRobots
  points := trivialPoints
  hk := by simp [trivialPoints_card]
  divides := by simp [trivialPoints_card]
  hn := by norm_num
  distinct := twoRobots_injective

/-! ## Sanity: the goals can be met -/

/-- **The goal of the family is satisfiable**: the two robots of the trivial
instance stand at the two fixed points, one robot at each, and they stay there. -/
theorem goal_trivial : Goal trivialPoints trivialRun := by
  refine (goal_iff_validPartition).2 ⟨0, ?_, fun t _ => rfl⟩
  exact validPartition_twoRobots

/-- **The goal of the variant `k-epf` is satisfiable**: the same trivial instance
satisfies it. -/
theorem goalKEpf_trivial : GoalKEpf trivialPoints trivialRun :=
  goal_trivial

/-- The goal of the trivial instance is the goal of the instance: the run starts
at the configuration of the instance, and the robots form the groups of the
instance. -/
theorem goal_of_trivialInstance : trivialInstance.goal trivialRun := by
  refine ⟨rfl, goal_trivial⟩

/-! ## Sanity: the goals are not trivially true -/

/-- A run in which the two robots stand at the **same** point, the origin, for
ever: the trivial **failure** of the family. -/
def togetherRun : ℕ → Config 2 := fun _ _ => origin

/-- The number of robots of `togetherRun` that stand at the origin: two. -/
theorem robotsAt_togetherRun_origin (t : ℕ) : robotsAt (togetherRun t) origin = 2 := by
  have h : Finset.univ.filter (fun i : Fin 2 => togetherRun t i = origin) = {0, 1} := by
    ext i
    fin_cases i <;> simp [togetherRun]
  rw [robotsAt, h]
  simp

/-- **The goal of the family is not trivial**: two robots that stand at the same
point for ever are never two groups of one robot each. -/
theorem not_goal_togetherRun : ¬ Goal trivialPoints togetherRun := by
  intro h
  obtain ⟨T, ⟨hmem, hcounts⟩, hstay⟩ := (goal_iff_validPartition).1 h
  have h1 := hcounts origin (by simp [trivialPoints])
  have h2 : 2 / trivialPoints.card = 1 := by
    simp [trivialPoints_card]
  have h3 : robotsAt (togetherRun T) origin = 2 := robotsAt_togetherRun_origin T
  rw [h2, h3] at h1
  omega

/-- **The goal of the variant `k-epf` is not trivial**: the same run does not
satisfy it. -/
theorem not_goalKEpf_togetherRun : ¬ GoalKEpf trivialPoints togetherRun :=
  not_goal_togetherRun

/-- A run in which the two robots of the trivial instance **exchange** their fixed
points in every round: there is always one robot at each fixed point, but the
robots never settle, so the run never *keeps* a partition. -/
def swappingRun : ℕ → Config 2 :=
  fun t i => if t % 2 = 0 then twoRobots i else (if i.val = 0 then eastOne else origin)

/-- In an even round, robot `0` of the swapping run stands at the origin. -/
theorem swappingRun_zero_even (t : ℕ) (h : t % 2 = 0) : swappingRun t 0 = origin := by
  simp [swappingRun, h, twoRobots_zero]

/-- In an odd round, robot `0` of the swapping run stands at the eastern point. -/
theorem swappingRun_zero_odd (t : ℕ) (h : t % 2 = 1) : swappingRun t 0 = eastOne := by
  simp [swappingRun, h]

/-- **The goal of the family is not merely "reach a partition"**: two robots that
exchange their fixed points in every round reach a valid partition in every
round, and never keep it.  This is the "and stay there" of the survey's
statement. -/
theorem not_goal_swappingRun : ¬ Goal trivialPoints swappingRun := by
  intro h
  obtain ⟨T, ⟨hmem, hcounts⟩, hstay⟩ := (goal_iff_validPartition).1 h
  have hnext := hstay (T + 1) (by omega)
  by_cases hT : T % 2 = 0
  · have hT1 : (T + 1) % 2 = 1 := by omega
    have e0 : swappingRun T 0 = origin := swappingRun_zero_even T hT
    have e1 : swappingRun (T + 1) 0 = eastOne := swappingRun_zero_odd (T + 1) hT1
    have : origin = eastOne := by
      rw [← e0, ← e1]
      exact (congrFun hnext 0).symm
    exact origin_ne_eastOne this
  · have hT1 : T % 2 = 1 := by omega
    have hT2 : (T + 1) % 2 = 0 := by omega
    have e0 : swappingRun T 0 = eastOne := swappingRun_zero_odd T hT1
    have e1 : swappingRun (T + 1) 0 = origin := swappingRun_zero_even (T + 1) hT2
    have : eastOne = origin := by
      rw [← e0, ← e1]
      exact (congrFun hnext 0).symm
    exact origin_ne_eastOne.symm this

/-- **The goal of the family is not met by every run**. -/
theorem goal_not_trivial : ¬ (∀ (Q : Finset P) (c : ℕ → Config 2), Goal Q c) := by
  intro h
  exact not_goal_togetherRun (h trivialPoints togetherRun)

/-- **The goal of the variant `k-epf` is not met by every run**. -/
theorem goalKEpf_not_trivial :
    ¬ (∀ (Q : Finset P) (c : ℕ → Config 2), GoalKEpf Q c) := by
  intro h
  exact not_goalKEpf_togetherRun (h trivialPoints togetherRun)

/-! ## The groups of a valid partition cover all the robots -/

/-- **A valid partition is a genuine partition of the robots**: when `k` divides
`n`, the `k` groups hold `n / k` robots each, and together they hold all `n`
robots of the swarm.  This is the *size-balance* of the task, and it is what
makes the `n / k` of the statement meaningful. -/
theorem validPartition_covers {Q : Finset P} {cfg : Config n} (hk : Q.card ∣ n)
    (h : ValidPartition Q cfg) :
    (∑ q ∈ Q, robotsAt cfg q) = n := by
  calc (∑ q ∈ Q, robotsAt cfg q) = ∑ _q ∈ Q, n / Q.card := by
        rw [Finset.sum_congr rfl (fun q hq => h.2 q hq)]
    _ = Q.card * (n / Q.card) := Finset.sum_const_nat (fun _ _ => rfl)
    _ = n := (Nat.mul_comm (Q.card) (n / Q.card)).trans (Nat.div_mul_cancel hk)

/-- The size of the **group** of a fixed point in a valid partition: `n / k`
robots, the same number for every fixed point. -/
theorem group_size {Q : Finset P} {cfg : Config n} (h : ValidPartition Q cfg)
    (q : Q) : robotsAt cfg q = n / Q.card :=
  h.2 q q.property

/-- The **group size** is positive: when `k` divides `n` and there is at least one
robot, `n / k ≥ 1`, so every one of the `k` fixed points really receives a group,
and the goal of the family is not vacuous. -/
theorem group_size_pos {Q : Finset P} {n : ℕ} (hk : Q.card ∣ n) (hn : 0 < n) :
    0 < n / Q.card := by
  have hle : Q.card ≤ n := Nat.le_of_dvd hn hk
  exact Nat.div_pos hle (Nat.pos_of_dvd_of_pos hk hn)

/-! ## The easy extreme: one fixed point is gathering -/

/-- **The easy extreme of the family**: partitioning with a single fixed point is
gathering at that point -- the robots walk to the point and stay there, and no
coordination is needed, because the fixed point is a landmark that all the
robots recognise (the primer of the family). -/
theorem goal_singleton_iff_gathersAt {p : P} {c : ℕ → Config n} :
    Goal {p} c ↔ ∃ T, ∀ t ≥ T, ∀ i, c t i = p := by
  constructor
  · intro h
    obtain ⟨T, hmem, hcounts, hstay⟩ := h
    refine ⟨T, fun t ht i => ?_⟩
    have hp : c T i = p := Finset.mem_singleton.mp (hmem i)
    have hEq := congrFun (hstay t ht) i
    exact hEq.trans hp
  · rintro ⟨T, hT⟩
    refine ⟨T, ?_, ?_, ?_⟩
    · intro i
      exact Finset.mem_singleton.mpr (hT T le_rfl i)
    · intro q hq
      have hqp : q = p := Finset.mem_singleton.mp hq
      rw [hqp]
      have hfilter : Finset.univ.filter (fun i : Fin n => c T i = p)
          = (Finset.univ : Finset (Fin n)) := by
        ext i
        simp [hT T le_rfl i]
      rw [hfilter]
      simp
    · intro t ht
      funext i
      exact (hT t ht i).trans (hT T le_rfl i).symm

/-- **Partitioning with a single fixed point is gathering**: the robots all reach
the fixed point and stay there.  This is the relation of the family
`partitioning-plane` to the sibling family `gathering`, and the reason the
catalogue derives `gathering` from `k-grouping` and `partitioning`. -/
theorem goal_singleton_imp_gathers {p : P} {c : ℕ → Config n} (h : Goal {p} c) :
    GathersPlane c := by
  obtain ⟨T, hmem, hcounts, hstay⟩ := h
  refine ⟨T, p, fun t ht i => ?_⟩
  have hp : c T i = p := Finset.mem_singleton.mp (hmem i)
  have hEq := congrFun (hstay t ht) i
  exact hEq.trans hp

end MobilityMatters.Survey.PartitioningPlane
