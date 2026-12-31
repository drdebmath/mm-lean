module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Plane.Lights
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Common.Measures
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Multiset.Functor

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/PatternFormation/Models.lean`.
-/

/-!
# Pattern formation: the goal of the family, once

The survey's family `pattern-formation` asks which **patterns** a swarm of `n`
anonymous robots can form, and from which initial configurations
([Suzuki1999Formation], [Flocchini2008Arbitrary]).  Every robot is given the same
**pattern** `P`, a multiset of `n` points in its own **local coordinate system**, and
the robots must reach a configuration **similar** to `P` -- equal up to a
translation, a rotation, a uniform scaling and, when the robots agree on nothing,
possibly a **reflection** -- and stay there.

This file fixes the **goal** of the family, once, and the **measures** the survey
records for it.  The variants of the family differ in their *assumptions*, not in
their goal; what the assumptions change is the *reading* of the goal, and the file
gives one Lean definition per reading.

| reading | the goal | the variants that use it |
|---|---|---|
| `Goal` | the pattern is formed and kept (`Specs.FormsPattern`) | every variant |
| `GoalDirect` | the pattern is formed up to a **direct** similarity -- no reflection -- and kept | `randomized-chirality` |
| `GoalTerminating` | the robots **stop** at the pattern | `async-disoriented`, `chirality` (hub task 305), `compass` (hub task 306), `one-axis`, `randomized` (hub task 308), `opaque-lights`, `opaque-lights-compass` (hub task 307), `limited`, `opaque-oblivious-compass` (the strict reading of "and stay there") |
| `GoalMultiplicity` | a pattern with a **point of multiplicity** is formed and kept, gathering excluded | Historical (hub task 308) |
| `GoalFat` | the discs of the robots never overlap, and the robots **stop** at the pattern | `fat-lights`, `fat-randomized-fsync` |

The **measures** of the family are the **time** (`FormationTime`, in rounds; and
`EpochTime`, in epochs, for the variants whose scheduler is ASYNC) and the
**colours** (`Colours`: the number of colours of the light of each robot, `0` for
oblivious robots).

Two remarks on the shape of the goal.

* The family has **no perpetual goal**: the survey's task is "reach a configuration
  similar to `P` *and stay there*" ([Suzuki1999Formation], §2), which is a
  *terminating* goal, and the two readings of it are `Goal` (the configuration stays
  similar to the pattern) and `GoalTerminating` (the robots stop there).
* The variants of the family ask for **arbitrary pattern formation**: the pattern
  and the start are part of the *instance*, and the model layer quantifies over
  them.  The goal of one instance is `Goal` (or one of its readings); the goal of a
  single algorithm that forms *every* pattern is the specification of the sibling
  family `universal-pattern-formation`, `MobilityMatters.Specs.FormsEveryPattern`.

## The variants and their assumptions

The table below lists, for each of the eleven variants of the family, the
assumptions the survey records for it (`data/problems/pattern-formation.json`) and
the Lean component that realises each of them.  A component marked **PENDING** is
one that the layer it belongs to has still to write; the layer is named.

| variant | assumptions (from the JSON) | Lean component |
|---|---|---|
| `async-disoriented` | body = point; visibility = unlimited; opacity = transparent; faults = none; (title: ASYNC, no agreement on coordinates; 0 colours, so oblivious) | `Plane.PointConfig`, `Plane.SeesUnlimited`, `Plane.SeesTransparent`, `Plane.PlaneNoFaults`, `Schedule.IsAsync`, `Plane.NoAgreement`, `Plane.OBLOT`, strong multiplicity detection (hub task 305); goal `GoalTerminating` |
| `chirality` | body = point; visibility = unlimited; opacity = transparent; faults = none; frames = chirality | `Plane.PointConfig`, `Plane.SeesUnlimited`, `Plane.SeesTransparent`, `Plane.PlaneNoFaults`, `Plane.CommonChirality`, strong multiplicity detection (hub task 305); goal `GoalTerminating` (hub task 305) |
| `one-axis` | body = point; visibility = unlimited; opacity = transparent; faults = none; frames = one-axis | `Plane.PointConfig`, `Plane.SeesUnlimited`, `Plane.SeesTransparent`, `Plane.PlaneNoFaults`, `Plane.OneAxis`; goal `Goal` |
| `compass` | body = point; visibility = unlimited; opacity = transparent; faults = none; frames = compass | `Plane.PointConfig`, `Plane.SeesUnlimited`, `Plane.SeesTransparent`, `Plane.PlaneNoFaults`, `Plane.Compass`; goal `GoalTerminating` (hub task 306) |
| `randomized` | body = point; visibility = unlimited; opacity = transparent; faults = none; algorithm = randomized | `Plane.PointConfig`, `Plane.SeesUnlimited`, `Plane.SeesTransparent`, `Plane.PlaneNoFaults`, `Plane.RandomizedCompute`; goal `GoalTerminating` |
| `opaque-lights` | body = point; visibility = unlimited; faults = none; memory = lights; frames = one-axis; movement = rigid; (title: opaque robots) | `Plane.PointConfig`, `Plane.SeesUnlimited`, `Plane.SeesOpaque`, `Plane.PlaneNoFaults`, `Plane.LUMI`, `Plane.OneAxis`, `Plane.RigidMove`; goal `Goal` |
| `limited` | body = point; opacity = transparent; faults = none; (title: limited visibility) | `Plane.PointConfig`, `Plane.SeesLimited`, `Plane.SeesTransparent`, `Plane.PlaneNoFaults`; goal `Goal` |
| `opaque-lights-compass` | body = point; visibility = unlimited; faults = none; memory = lights; frames = compass; movement = rigid; (title: opaque robots) | `Plane.PointConfig`, `Plane.SeesUnlimited`, `Plane.SeesOpaque`, `Plane.PlaneNoFaults`, `Plane.LUMI`, `Plane.Compass`, `Plane.RigidMove`; goal `GoalDirect` |
| `opaque-oblivious-compass` | body = point; visibility = unlimited; faults = none; frames = compass; (title: opaque, oblivious robots) | `Plane.PointConfig`, `Plane.SeesUnlimited`, `Plane.SeesOpaque`, `Plane.PlaneNoFaults`, `Plane.Compass`, `Plane.OBLOT`; goal `GoalDirect` |
| `fat-lights` | body = fat; visibility = unlimited; faults = none; memory = lights; frames = one-axis; (title: opaque fat robots) | `Plane.FatConfig`, `Plane.SeesUnlimited`, `Plane.SeesOpaque`, `Plane.PlaneNoFaults`, `Plane.LUMI`, `Plane.OneAxis`; goal `GoalFat` (5 Nov 2026), patterns that are sets, `n ≥ 3` |
| `fat-randomized-fsync` | body = fat; visibility = unlimited; faults = none; memory = lights; scheduler = fsync; movement = rigid; algorithm = randomized | `Plane.FatConfig`, `Plane.SeesUnlimited`, `Plane.SeesOpaque`, `Plane.PlaneNoFaults`, `Plane.LUMI`, `Schedule.IsFSync`, `Plane.RigidMove`, `Plane.RandomizedCompute`; goal `GoalFat` (5 Nov 2026), patterns that are sets |

The JSON records only the axes that a variant fixes; the ones in brackets come from
the title of the variant or from the paper it cites.  Some axes are recorded by
**no** variant of this family, and are left to the model layer, which reads them
from the papers: the **scheduler** of `limited`; the **multiplicity detection** of
every variant (`async-disoriented` and `chirality` read it as **strong**, from their sources,
hub task 305); the **movement** of the variants that do not fix it (the default is
non-rigid, `Plane.NonRigidMove`); the **algorithm** of the variants that do not fix
it (the default is deterministic, `Plane.DeterministicCompute`); the
**identifiers** of every variant (the robots are anonymous,
`Plane.AnonymousRobots`); and the **opacity** of `fat-randomized-fsync` (fat robots
hide each other in any case, and the title of that variant does not mention
opacity).

The components above are the ones of the **plane** layer (`MobilityMatters.Plane`,
file `Plane/Robots.lean`) and of the **common** layer
(`MobilityMatters.Schedule`, file `Common/Schedule.lean`).  Three things are still
missing for this family, and they are the business of the layer named:

* the **Look–Compute–Move system of the plane** -- the `System` of
  `Common/Round.lean` whose positions are points of the plane -- is written by the
  plane layer (`Plane/LCM.lean`, `Plane.planeSystem`).  The goal layer does **not**
  depend on it, so that it stays the goal layer alone: it reads the run of the
  *generic* engine (`Execution.positions`, `ExecGoal`) and the components of the
  plane (`Plane/Robots.lean`), and the model layer instantiates `ExecGoal` with the
  plane's own system;
* the **multiplicity detection** the variants assume is not recorded by the family;
  the plane's snapshots are `Plane.strongSnapshot` (strong), `Plane.weakSnapshot`
  (weak) and `Plane.plainSnapshot` (none), and the axis itself is
  `Common.Multiplicity` (`Common/Multiplicity.lean`);
* the **epoch index** of an ASYNC execution -- the number of epochs of
  `Common/Schedule.lean` at each round of the Look–Compute–Move engine -- is
  **PENDING** (`Plane/LCM.lean`; the engine itself says that the relation between
  an asynchronous schedule and the rounds it induces is left to the domain layer).

## What is proved here

* the goal of the family **is** the specification `Specs.FormsPattern`, and it is
  the temporal goal "from some round on the configuration is similar to the
  pattern" (`Common.Goals.EventuallyForever`);
* the readings are ordered: `GoalDirect` implies `Goal`, and `GoalTerminating`
  implies `Goal`;
* the readings are **not** the same: a reflection of the plane is not a direct
  similarity, so the robots that agree on their chirality can tell the mirror image
  of the pattern from the pattern;
* every goal is **satisfiable** on a trivial instance, and **none** of them is met
  by every run;
* two robots at distinct points are **not** a leader configuration
  (`not_isLeaderConfig_twoRobots`), one robot is (`isLeaderConfig_one`), and one point is a
  regular `1`-gon about any centre (`isRegularGon_one`).

## The classes of the sources' results (hub task 305)

The sources of `async-disoriented` and `chirality` state **characterisations** over the pair
(start `R`, pattern `F`), not one algorithm for every start, so their rows are stated on a
class of instances (`ClaimTOn`, coordinator ruling of 23 Nov 2026 on task 305).  The classes
are defined here, on the start and the pattern of an instance; nothing about them is proved
beyond the small facts above.

| definition | source | reading |
|---|---|---|
| `IsLeaderConfig` | [Cicerone2019Asynchronous] Def. 6 (§3.1): "a robot r ∈ R such that for each isometry ϕ, ϕ(r) = r" | some robot whose position every distance-preserving self-map of the robots fixes |
| `symmetricity` | [Fujinaga2015Pattern] p.743 (§1.3): "the maximum m such that there is a regular partition of P into k regular m-gons" with common centre `c(P)`, the centre of the smallest enclosing circle | `sSup` of the `m > 0` with a partition of `F` into regular `m`-gons about an SEC centre (`IsSECCentre`, `IsRegularGon`, `HasRegularPartition`); `m` points at the centre are a regular `m`-gon, as in the source |
| `ChiralityFormable` | [Cicerone2021Solving] Thm 6.12 (§VI) and §IV (`n ≥ 3`); [Cicerone2020Methodology] Thm 3 and §5 | `3 ≤ n` and `ρ(R) ∣ ρ(F)` |
| `DieudonneClass` | [Dieudonne2010Leader] Thm 2 (§3, `n ≥ 4`), Def. 2 (a pattern is a set); leader election with chirality is solvable iff `ρ(R) = 1` ([Fujinaga2015Pattern] Thm 2, p.744) | `4 ≤ n`, the pattern has no point of multiplicity, `ρ(R) = 1` |

The SEC centre of a nonempty finite multiset exists and is unique (the plane is strictly
convex); this is **not** proved here, and `symmetricity` is `0` when no SEC centre exists
(the empty pattern).

The survey's results themselves -- which patterns are formable from which starts
([Suzuki1999Formation], [Dieudonne2010Leader], [Cicerone2019Asynchronous],
[Bose2021Opaque], [Bose2020Fat], [Hahn2024Large], [Alsaedi2025Pattern]) -- are
**not** proved here: they are statements about *algorithms*, and the models of the
variants, with their schedules, their frames and their snapshots, are built in the
layer above this one (`MobilityMatters/Survey/PatternFormation/<Variant>.lean`).

[Suzuki1999Formation]: https://doi.org/10.1109/ROBOT.1999.828795
[Dieudonne2010Leader]: https://hal.science/hal-00433375
[Cicerone2019Asynchronous]: https://doi.org/10.1109/ROBOT.2019.8793716
[Bose2021Opaque]: https://arxiv.org/abs/2009.10117
[Bose2020Fat]: https://arxiv.org/abs/1910.02706
[Hahn2024Large]: https://doi.org/10.1016/j.robot.2023.104016
[Alsaedi2025Pattern]: https://arxiv.org/abs/2308.16310
[Flocchini2008Arbitrary]: https://doi.org/10.1016/j.tcs.2007.09.010
[Fujinaga2015Pattern]: https://doi.org/10.1137/140958682
[Cicerone2021Solving]: https://doi.org/10.1109/access.2021.3089081
[Cicerone2020Methodology]: https://arxiv.org/abs/2010.12463
-/

namespace MobilityMatters.Survey.PatternFormation

open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs

variable {n : ℕ}

/-! ## The run -/

/-- The **positions** of the entities of an execution, round by round: the run that
the goals of the survey are about.  For the plane this is the sequence of
configurations `c t = fun i => (e.conf t i).1.1`. -/
def Execution.positions {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-! ## Instances -/

/-- An **instance** of pattern formation: `n` robots start at the points of `start`,
and every robot is given the same **pattern**, a multiset of `n` points in its own
local coordinate system ([Suzuki1999Formation], §2). -/
structure Instance (n : ℕ) where
  /-- the initial configuration of the robots -/
  start : Config n
  /-- the pattern: `n` points, given to every robot in its own local coordinate system -/
  pattern : Multiset P
  /-- the pattern has as many points as there are robots -/
  card : pattern.card = n

/-! ## The goal of the family -/

/-- **The goal of the family `pattern-formation`**: the robots form the pattern `F` and
keep a configuration similar to it.  This is the specification of the family,
`MobilityMatters.Specs.FormsPattern` (tagged `-- problem: pattern-formation`).

It is the goal of every variant of the family, read in the way the variants that do
*not* assume a common chirality read it: the configuration has to be similar to the
pattern, that is, equal up to a translation, a rotation, a uniform scaling and
possibly a **reflection** ([Suzuki1999Formation], §2). -/
def Goal (c : ℕ → Config n) (F : Multiset P) : Prop :=
  FormsPattern c F

/-- The goal of the family is the temporal goal "from some round on, the configuration
is similar to the pattern", i.e. `Common.Goals.EventuallyForever`. -/
theorem goal_iff_eventuallyForever {c : ℕ → Config n} {F : Multiset P} :
    Goal c F ↔ EventuallyForever c (fun cfg => SimilarTo cfg F) := Iff.rfl

/-- The **goal of an instance**: the run starts at the configuration of the instance
and forms the pattern of the instance.  This is where the *start* of the variants
enters the goal; the conditions that the survey puts on the start (a start that is
not symmetric about a line, a start of diameter at most `1`, ...) are conditions on
the instance, and they are read in the model layer. -/
def Instance.goal (inst : Instance n) (c : ℕ → Config n) : Prop :=
  c 0 = inst.start ∧ Goal c inst.pattern

/-! ## The goal variants -/

/-- The **signed area** of the triangle `x y z`: twice its area, with the sign that
records the orientation of the triangle.  It is positive when `z` lies to the left of
the directed line `x y`. -/
def signedArea (x y z : P) : ℝ :=
  (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

/-- A **direct similarity** of the plane: a map that scales every distance by `r > 0`
and does not reverse the orientation -- the signed area of every triangle is
multiplied by `r²`.  A direct similarity is a translation, followed by a positive
scaling and a rotation; the other similarities reverse the orientation.  Robots that
agree on their **chirality**, the sense of *clockwise*, tell the two apart
([Suzuki1999Formation], §2; [Dieudonne2010Leader], §3). -/
def IsDirectSimilarity (σ : P → P) : Prop :=
  ∃ r > 0, (∀ x y, dist (σ x) (σ y) = r * dist x y) ∧
    (∀ x y z, signedArea (σ x) (σ y) (σ z) = r ^ 2 * signedArea x y z)

/-- The configuration is similar to the pattern `F` by a **direct** similarity: no
reflection is allowed. -/
def SimilarToDirect (c : Config n) (F : Multiset P) : Prop :=
  ∃ σ, IsDirectSimilarity σ ∧ strongSnapshot c = F.map σ

/-- **The goal with a common chirality**: the robots form the pattern `F` up to a
*direct* similarity -- the mirror image of the pattern does not count -- and keep it.
This is the reading of the variant `randomized-chirality` (`chirality`,
`opaque-lights-compass` and `compass` read `GoalTerminating` since hub tasks 305, 307 and 306), in which
the robots agree on the sense of *clockwise* and
therefore distinguish the mirror image of the pattern from the pattern itself. -/
def GoalDirect (c : ℕ → Config n) (F : Multiset P) : Prop :=
  ∃ T, ∀ t ≥ T, SimilarToDirect (c t) F

/-- A direct similarity is a similarity: **the goal with a common chirality implies
the goal of the family**.  Forming the pattern up to a rotation is harder than
forming it up to a rotation *or* a reflection. -/
theorem goalDirect_imp_goal {c : ℕ → Config n} {F : Multiset P}
    (h : GoalDirect c F) : Goal c F := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨σ, hσ, hmap⟩ := hT t ht
  obtain ⟨r, hr, hdist, harea⟩ := hσ
  exact ⟨σ, ⟨r, hr, hdist⟩, hmap⟩

/-- The robot `i` is **stopped** in the run `c` from round `t` on: it never moves
again. -/
def StoppedFrom (c : ℕ → Config n) (i : Fin n) (t : ℕ) : Prop :=
  ∀ t' ≥ t, c t' i = c t i

/-- **The goal, read as termination**: from some round on the robots do not move
anymore, and the configuration they stop in is similar to the pattern.  This is the
strict reading of "the robots must reach a configuration similar to `P` *and stay
there*" ([Suzuki1999Formation], §2): the robots stop at the pattern. -/
def GoalTerminating (c : ℕ → Config n) (F : Multiset P) : Prop :=
  ∃ T, (∀ i, StoppedFrom c i T) ∧ SimilarTo (c T) F

/-- **Forming the pattern and stopping at it implies forming the pattern and keeping
it**: the goal read as termination is at least as hard as the goal of the family. -/
theorem goalTerminating_imp_goal {c : ℕ → Config n} {F : Multiset P}
    (h : GoalTerminating c F) : Goal c F := by
  obtain ⟨T, hstop, hsim⟩ := h
  have hconst : ∀ t ≥ T, c t = c T := by
    intro t ht
    funext i
    exact hstop i t ht
  refine ⟨T, fun t ht => ?_⟩
  rw [hconst t ht]
  exact hsim

/-- **The goal of the fat variants** ([Bose2020Fat] §2, [Alsaedi2025Pattern] §2, 5 Nov 2026):
the robots are unit discs, and their discs **never overlap** -- in every round the centres are
at distance at least `2` (`Plane.FatConfig`, the condition of the body on the start) -- and they
stop at a configuration similar to the pattern (`GoalTerminating`).  Both sources ask for the
pattern "without collisions": [Alsaedi2025Pattern] §2 requires the discs to stay apart "at all
times", [Bose2020Fat] §2 has the robots stop at the pattern. -/
def GoalFat (c : ℕ → Config n) (F : Multiset P) : Prop :=
  (∀ t, Plane.FatConfig (c t)) ∧ GoalTerminating c F

/-- **The fat goal implies the goal read as termination.** -/
theorem goalFat_imp_terminating {c : ℕ → Config n} {F : Multiset P} (h : GoalFat c F) :
    GoalTerminating c F :=
  h.2

/-- **The fat goal implies the goal of the family.** -/
theorem goalFat_imp_goal {c : ℕ → Config n} {F : Multiset P} (h : GoalFat c F) : Goal c F :=
  goalTerminating_imp_goal h.2

/-- A **point of multiplicity** of a pattern: a point that carries more than one
robot. -/
def HasMultiplicityPoint (F : Multiset P) : Prop := ∃ p, 2 ≤ F.count p

/-- The **gathering pattern**: all the robots at one point. -/
def IsGathering (n : ℕ) (F : Multiset P) : Prop := F.card = n ∧ F.toFinset.card = 1

/-- Historical goal requiring a point of multiplicity and excluding the gathering target.
No generated model uses this reading since hub task 308. [Bramas2016Probabilistic] permits
multiplicity in the target and asks the robots to stop, as in `GoalTerminating`. -/
def GoalMultiplicity (c : ℕ → Config n) (F : Multiset P) : Prop :=
  Goal c F ∧ HasMultiplicityPoint F ∧ ¬ IsGathering n F

/-- The goal of the family, read on an **execution** of a Look–Compute–Move system
whose positions are points of the plane: the positions of the robots form the
pattern `F` and keep forming it.  The hypothesis `hpos` says that the positions of
the system are points of the plane; for the plane's own system
(`Plane.planeSystem`, in `Plane/LCM.lean`) it holds by definition, and the goal
layer does not depend on that file. -/
def ExecGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (F : Multiset P) (hpos : sys.Pos = P) : Prop :=
  Goal (fun t i => Eq.mpr hpos.symm ((e.conf t i).1.1)) F

/-- The goal with a common chirality, read on an execution of a Look–Compute–Move
system whose positions are points of the plane. -/
def ExecGoalDirect {n : ℕ} {sys : System (Fin n)} {S : Type*}
    {alg : Algorithm sys S}
    (e : Execution sys alg) (F : Multiset P) (hpos : sys.Pos = P) : Prop :=
  GoalDirect (fun t i => Eq.mpr hpos.symm ((e.conf t i).1.1)) F

/-! ## The measures -/

/-- The **time** of a run: the first round at which the configuration is similar to
the pattern.  This is the survey's measure `time` for this family ("rounds (FSYNC,
SSYNC) or epochs (ASYNC) until the task is done"); the survey writes "finite" when
only the solvability of the task is known. -/
noncomputable abbrev FormationTime (c : ℕ → Config n) (F : Multiset P)
    (h : ∃ t, SimilarTo (c t) F) : ℕ :=
  Measures.firstTime (P := fun cfg : Config n => SimilarTo cfg F) (c := c) h

/-- The pattern is formed in the round of the **formation time**. -/
theorem formationTime_spec {c : ℕ → Config n} {F : Multiset P}
    {h : ∃ t, SimilarTo (c t) F} :
    SimilarTo (c (FormationTime c F h)) F :=
  Measures.firstTime_spec (P := fun cfg : Config n => SimilarTo cfg F) (c := c) (h := h)

/-- The **formation time** is the least round at which the pattern is formed. -/
theorem formationTime_le {c : ℕ → Config n} {F : Multiset P}
    {h : ∃ t, SimilarTo (c t) F} {t : ℕ} (ht : SimilarTo (c t) F) :
    FormationTime c F h ≤ t :=
  Measures.firstTime_le (P := fun cfg : Config n => SimilarTo cfg F) (c := c) (h := h) ht

/-- An **index of epochs** for the rounds of a run: `ep t` is the number of epochs
that are over when round `t` begins.  Under FSYNC and SSYNC the epochs are the
rounds themselves; under ASYNC an epoch is an interval of time in which every robot
completes one cycle, and the relation between the epochs of an asynchronous schedule
and the rounds of the Look–Compute–Move engine is left to the domain layer. -/
abbrev EpochIndex := Measures.EpochIndex

/-- The **epoch time**: the number of epochs that the algorithm needs.  This is the
measure `time` of the variants whose scheduler is ASYNC. -/
noncomputable abbrev EpochTime (c : ℕ → Config n) (F : Multiset P)
    (h : ∃ t, SimilarTo (c t) F) (ep : ℕ → ℕ) : ℕ :=
  Measures.epochTime ep (P := fun cfg : Config n => SimilarTo cfg F) (c := c) h

/-- The **colours** measure of the family: the number of colours of the light that
each robot carries.  Oblivious robots carry no light at all and the measure is `0`
(the survey records "0 colours" for every variant with `memory = oblivious`); the
variants with lights record `3`, `6`, `7` or `10` colours. -/
abbrev Colours (m : LightModel) (c : ℕ) : ℕ :=
  Common.Lights.colours (Common.LightAccess.ofPlane m) c

/-- Oblivious robots have no light: the colour measure is `0`. -/
theorem colours_oblivious (c : ℕ) : Colours OBLOT c = 0 := by
  rw [Colours]
  exact Common.Lights.colours_ofPlane_oblivious c

/-- A robot that carries a light has one colour for each colour of the light. -/
theorem colours_of_light {c : ℕ} {m : LightModel} (hm : m.own || m.others) :
    Colours m c = c := by
  rw [Colours, Common.Lights.colours_ofPlane]
  simp [hm]

/-! ## Sanity: the goals can be met, and they are not met by every run -/
/-- The point of the plane with the coordinates `a` and `b`. -/
def pt (a b : ℝ) : P :=
  WithLp.toLp 2 ((fun i : Fin 2 => if i = 0 then a else b) : Fin 2 → ℝ)

/-- Two robots: the first at `p`, the second at `q`. -/
def twoRobots (p q : P) : Config 2 :=
  (Fin.cons p ((Fin.cons q (fun _ => q) : Fin 1 → P)) : Fin 2 → P)

/-- Three robots: the first two at `p`, the third at `q`. -/
def threeRobots (p q : P) : Config 3 :=
  (Fin.cons p ((Fin.cons p ((Fin.cons q (fun _ => q) : Fin 1 → P)) : Fin 2 → P))
    : Fin 3 → P)

/-- The multiset of the positions of the two robots is the multiset of the pattern
mapped by the identity, when the robots stand at the points of the pattern. -/
theorem strongSnapshot_twoRobots {p q : P} :
    strongSnapshot (twoRobots p q) = (p ::ₘ q ::ₘ 0).map id := by
  have huniv : (Finset.univ : Finset (Fin 2)).val = (0 : Fin 2) ::ₘ (1 : Fin 2) ::ₘ 0 := by
    decide
  simp only [strongSnapshot, huniv, Multiset.map_cons, Multiset.map_zero,
    Multiset.map_cons, Multiset.map_zero]
  rfl

/-- The three robots at `p`, `p` and `q` form the pattern `{p, p, q}`. -/
theorem strongSnapshot_threeRobots {p q : P} :
    strongSnapshot (threeRobots p q) = (p ::ₘ p ::ₘ q ::ₘ 0).map id := by
  have huniv : (Finset.univ : Finset (Fin 3)).val =
      (0 : Fin 3) ::ₘ (1 : Fin 3) ::ₘ (2 : Fin 3) ::ₘ 0 := by
    decide
  simp only [strongSnapshot, huniv, Multiset.map_cons, Multiset.map_zero,
    Multiset.map_cons, Multiset.map_zero, Multiset.map_cons, Multiset.map_zero]
  rfl

/-- The two robots at `p` and at `q` form the pattern `{p, q}`: the identity is the
similarity that does it. -/
theorem similar_twoRobots {p q : P} :
    SimilarTo (twoRobots p q) (p ::ₘ q ::ₘ 0) :=
  ⟨id, ⟨1, by norm_num, by intro x y; simp⟩, strongSnapshot_twoRobots⟩

/-- The three robots at `p`, `p` and `q` form the pattern `{p, p, q}`. -/
theorem similar_threeRobots {p q : P} :
    SimilarTo (threeRobots p q) (p ::ₘ p ::ₘ q ::ₘ 0) :=
  ⟨id, ⟨1, by norm_num, by intro x y; simp⟩, strongSnapshot_threeRobots⟩

/-- The identity is a **direct similarity**: it scales the distances by `1` and does
not reverse the orientation. -/
theorem isDirectSimilarity_id : IsDirectSimilarity id := by
  refine ⟨1, by norm_num, ?_, ?_⟩
  · intro x y
    simp
  · intro x y z
    simp [signedArea]

/-- **The goal is satisfiable**: two robots, one at `p` and one at `q`, form the
pattern `{p, q}` and stay there. -/
theorem goal_twoRobots {p q : P} :
    Goal (constRun (twoRobots p q)) (p ::ₘ q ::ₘ 0) :=
  ⟨0, fun _ _ => similar_twoRobots⟩

/-- **The goal with a common chirality is satisfiable**: the same two robots form the
pattern `{p, q}` by a direct similarity -- the identity. -/
theorem goalDirect_twoRobots {p q : P} :
    GoalDirect (constRun (twoRobots p q)) (p ::ₘ q ::ₘ 0) :=
  ⟨0, fun _ _ => ⟨id, isDirectSimilarity_id, strongSnapshot_twoRobots⟩⟩

/-- **The goal read as termination is satisfiable**: the two robots form the pattern
`{p, q}` and stop there. -/
theorem goalTerminating_twoRobots {p q : P} :
    GoalTerminating (constRun (twoRobots p q)) (p ::ₘ q ::ₘ 0) :=
  ⟨0, fun _ _ _ => rfl, similar_twoRobots⟩

/-- **The goal of the randomized variant is satisfiable**: the three robots at `p`,
`p` and `q` form the pattern `{p, p, q}`, which has a point of multiplicity and is
not the gathering pattern. -/
theorem goalMultiplicity_threeRobots {p q : P} (hpq : p ≠ q) :
    GoalMultiplicity (constRun (threeRobots p q)) (p ::ₘ p ::ₘ q ::ₘ 0) := by
  refine ⟨⟨0, fun _ _ => similar_threeRobots⟩, ⟨p, ?_⟩, ?_⟩
  · simp
  · intro h
    obtain ⟨hcard, hsup⟩ := h
    have hmemP : p ∈ (p ::ₘ p ::ₘ q ::ₘ 0).toFinset := Multiset.mem_toFinset.mpr (by simp)
    have hmemQ : q ∈ (p ::ₘ p ::ₘ q ::ₘ 0).toFinset := Multiset.mem_toFinset.mpr (by simp)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsup
    have hp : p = a := by rw [ha] at hmemP; exact Finset.mem_singleton.mp hmemP
    have hq : q = a := by rw [ha] at hmemQ; exact Finset.mem_singleton.mp hmemQ
    exact hpq (hp.trans hq.symm)

/-- **The goal is not trivial**: two robots at the same point do not form the pattern
of two distinct points, because a similarity scales the distance between the two
points by a positive factor. -/
theorem not_similar_const {p q : P} (hpq : p ≠ q) :
    ¬ SimilarTo (fun _ => p : Config 2) (p ::ₘ q ::ₘ 0) := by
  rintro ⟨σ, ⟨r, hr, hdist⟩, hmap⟩
  have hcount : (Finset.univ.val.map (fun _ : Fin 2 => p)).count p = 2 := by
    simp [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have h2 : ((p ::ₘ q ::ₘ 0).map σ).count p = 2 := by
    rw [← hmap]
    exact hcount
  have h3 : (σ p ::ₘ σ q ::ₘ 0).count p = 2 := by
    simpa [Multiset.map_cons, Multiset.map_zero] using h2
  have h4 : Multiset.count p (σ q ::ₘ 0) = (if p = σ q then 1 else 0) := by
    rw [Multiset.count_cons, Multiset.count_zero]
    simp
  have hsum : (if p = σ q then 1 else 0) + (if p = σ p then 1 else 0) = 2 := by
    rw [Multiset.count_cons, h4] at h3
    exact h3
  have hsp : σ p = p ∧ σ q = p := by
    by_cases hq : p = σ q
    · rw [ite_eq_left hq] at hsum
      by_cases hp : p = σ p
      · rw [ite_eq_left hp] at hsum
        exact ⟨hp.symm, hq.symm⟩
      · rw [ite_eq_right hp] at hsum
        omega
    · rw [ite_eq_right hq] at hsum
      by_cases hp : p = σ p
      · rw [ite_eq_left hp] at hsum
        omega
      · rw [ite_eq_right hp] at hsum
        omega
  have hdist' := hdist p q
  rw [hsp.1, hsp.2, dist_self] at hdist'
  have hpos : 0 < r * dist p q := mul_pos hr (dist_pos.mpr hpq)
  linarith

/-- **The goal is not met by every run**: the two robots at one point never form the
pattern of two distinct points. -/
theorem goal_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ Goal (constRun (fun _ => p : Config 2)) (p ::ₘ q ::ₘ 0) := by
  rintro ⟨T, hT⟩
  exact not_similar_const hpq (hT T le_rfl)

/-- **The goal with a common chirality is not trivial**: it implies the goal of the
family, which is not met by every run. -/
theorem goalDirect_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ GoalDirect (constRun (fun _ => p : Config 2)) (p ::ₘ q ::ₘ 0) :=
  fun h => goal_not_trivial hpq (goalDirect_imp_goal h)

/-- **The goal read as termination is not trivial**: the two robots at one point never
stop at the pattern of two distinct points. -/
theorem goalTerminating_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ GoalTerminating (constRun (fun _ => p : Config 2)) (p ::ₘ q ::ₘ 0) := by
  rintro ⟨T, _, hsim⟩
  exact not_similar_const hpq hsim

/-- A pattern of two distinct points has no point of multiplicity. -/
theorem not_hasMultiplicityPoint_two {p q : P} (hpq : p ≠ q) :
    ¬ HasMultiplicityPoint (p ::ₘ q ::ₘ 0) := by
  rintro ⟨x, hx⟩
  have h2 : Multiset.count x (p ::ₘ q ::ₘ 0) ≤ 1 := by
    rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_zero]
    split_ifs with hxq hxp
    · exact absurd (hxq.symm.trans hxp) hpq.symm
    · omega
    · omega
    · omega
  omega

/-- **The goal of the randomized variant is not trivial**: a pattern without a point
of multiplicity is never formed by it. -/
theorem goalMultiplicity_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ GoalMultiplicity (constRun (twoRobots p q)) (p ::ₘ q ::ₘ 0) := by
  rintro ⟨_, hmul, _⟩
  exact not_hasMultiplicityPoint_two hpq hmul

/-! ## The two readings of the goal are different: a reflection is not a direct
similarity -/

/-- The reflection of the plane in the `x`-axis. -/
def reflectX (x : P) : P :=
  WithLp.toLp 2 ((fun i : Fin 2 => if i = 0 then x 0 else -(x 1)) : Fin 2 → ℝ)

/-- The reflection reverses the orientation of the triangles. -/
theorem signedArea_reflectX (x y z : P) :
    signedArea (reflectX x) (reflectX y) (reflectX z) = - signedArea x y z := by
  have h0 : ∀ w : P, reflectX w 0 = w 0 := by
    intro w
    simp [reflectX]
  have h1 : ∀ w : P, reflectX w 1 = -(w 1) := by
    intro w
    simp [reflectX]
  simp only [signedArea]
  rw [h0 y, h0 x, h1 z, h1 x, h1 y, h0 z]
  ring

/-- The signed area of the unit right triangle is `1`. -/
theorem signedArea_unit : signedArea (pt 0 0) (pt 1 0) (pt 0 1) = 1 := by
  simp [signedArea, pt]

/-- **The reflection in the `x`-axis is not a direct similarity**: it reverses the
orientation of the triangles, while a direct similarity multiplies their signed area
by the positive number `r²`.  This is why the goal of the variants that assume a
common chirality (`GoalDirect`) is not the goal of the other variants (`Goal`):
the robots that agree on the sense of *clockwise* tell the mirror image of the
pattern from the pattern itself. -/
theorem not_isDirectSimilarity_reflectX : ¬ IsDirectSimilarity reflectX := by
  rintro ⟨r, hr, _, harea⟩
  have h := harea (pt 0 0) (pt 1 0) (pt 0 1)
  rw [signedArea_reflectX, signedArea_unit] at h
  nlinarith [sq_nonneg r]


/-! ## The classes of the sources' results (hub task 305) -/

/-- The **rotation** of the plane about the point `c` by the angle `θ`. -/
noncomputable def rotAbout (c : P) (θ : ℝ) (x : P) : P :=
  pt (c 0 + Real.cos θ * (x 0 - c 0) - Real.sin θ * (x 1 - c 1))
    (c 1 + Real.sin θ * (x 0 - c 0) + Real.cos θ * (x 1 - c 1))

/-- `c` is the centre of a **smallest enclosing circle** of the points of `F`: some radius
`r` encloses `F` about `c`, and no circle of smaller radius encloses `F` about any centre
([Fujinaga2015Pattern] p.743, `c(P)`). -/
def IsSECCentre (F : Multiset P) (c : P) : Prop :=
  ∃ r : ℝ, (∀ p ∈ F, dist p c ≤ r) ∧
    ∀ (c' : P) (r' : ℝ), (∀ p ∈ F, dist p c' ≤ r') → r ≤ r'

/-- `Q` is a **regular `m`-gon with centre `c`**: the images of one point `p` under the `m`
rotations about `c` by the multiples of `2π/m`.  With `p = c` these are `m` points at the
centre, which the source counts as a regular `m`-gon ([Fujinaga2015Pattern] p.743). -/
def IsRegularGon (c : P) (m : ℕ) (Q : Multiset P) : Prop :=
  ∃ p : P, Q = (Finset.univ : Finset (Fin m)).val.map
    (fun j => rotAbout c (2 * Real.pi * ((j : ℕ) : ℝ) / (m : ℝ)) p)

/-- A **regular partition** of `F` into regular `m`-gons with common centre `c`. -/
def HasRegularPartition (F : Multiset P) (c : P) (m : ℕ) : Prop :=
  ∃ parts : Multiset (Multiset P), parts.sum = F ∧ ∀ Q ∈ parts, IsRegularGon c m Q

/-- The **symmetricity** `ρ(F)` ([Fujinaga2015Pattern] p.743): the largest `m` such that `F`
has a regular partition into regular `m`-gons about the centre of its smallest enclosing
circle.  For a nonempty `F` the set contains `1` (if an SEC centre exists, which is not proved
here) and is bounded by the size of `F`; it is `0` for the empty pattern. -/
noncomputable def symmetricity (F : Multiset P) : ℕ :=
  sSup {m : ℕ | 0 < m ∧ ∃ c, IsSECCentre F c ∧ HasRegularPartition F c m}

/-- A **leader configuration** ([Cicerone2019Asynchronous] Def. 6, §3.1): some robot `i` whose
position is fixed by every isometry of the configuration, i.e. by every map of the robots to
the robots that preserves the distances between their positions. -/
def IsLeaderConfig (c : Config n) : Prop :=
  ∃ i : Fin n, ∀ φ : Fin n → Fin n,
    (∀ j k, dist (c (φ j)) (c (φ k)) = dist (c j) (c k)) → c (φ i) = c i

/-- `ρ(R)` divides `ρ(F)`: the condition of [Suzuki1999Formation] and
[Cicerone2021Solving] Thm 6.12 for the start `R` and the pattern `F`. -/
def SymmetricityDivides (start : Config n) (F : Multiset P) : Prop :=
  symmetricity (strongSnapshot start) ∣ symmetricity F

/-- **The class of [Cicerone2021Solving] Thm 6.12** (and [Cicerone2020Methodology] Thm 3):
at least three robots (§IV) and `ρ(R) ∣ ρ(F)`. -/
def ChiralityFormable (start : Config n) (F : Multiset P) : Prop :=
  3 ≤ n ∧ SymmetricityDivides start F

/-- **The class of [Dieudonne2010Leader] Thm 2** with chirality: at least four robots, a
pattern that is a set (Def. 2), and a start on which a leader can be elected, `ρ(R) = 1`
([Fujinaga2015Pattern] Thm 2). -/
def DieudonneClass (start : Config n) (F : Multiset P) : Prop :=
  4 ≤ n ∧ F.Nodup ∧ symmetricity (strongSnapshot start) = 1

/-- **A connected pattern** ([Hahn2024Large] §2, arXiv v2 p.4): the unit-disc graph of the
points of `F`, with an edge between two distinct points at distance at most `1` ("E = {{p,q} ⊆ S |
dist(p,q) ∈ (0,1]} ... S is connected if G_S is connected"), is connected (hub task 306).  The
empty pattern is not connected (`SimpleGraph.Connected` asks for a vertex). -/
def UnitDiscConnected (F : Multiset P) : Prop :=
  (SimpleGraph.fromRel (fun x y : {p : P // p ∈ F} => dist x.1 y.1 ≤ 1)).Connected

/-- **A single point is a connected pattern** ([Hahn2024Large] §2: a point is a 1-gon). -/
theorem unitDiscConnected_singleton (p : P) : UnitDiscConnected {p} := by
  have : Subsingleton {x : P // x ∈ ({p} : Multiset P)} :=
    ⟨fun a b => Subtype.ext (by
      rw [Multiset.mem_singleton.1 a.2, Multiset.mem_singleton.1 b.2])⟩
  have : Nonempty {x : P // x ∈ ({p} : Multiset P)} := ⟨⟨p, Multiset.mem_singleton_self p⟩⟩
  exact ⟨fun a b => by rw [Subsingleton.elim a b]⟩

/-- **Two points at distance `2` are not a connected pattern**: the predicate is not trivial. -/
theorem not_unitDiscConnected_pair {p q : P} (h : dist p q = 2) :
    ¬ UnitDiscConnected ({p, q} : Multiset P) := by
  intro hc
  have hp : p ∈ ({p, q} : Multiset P) := by simp
  have hq : q ∈ ({p, q} : Multiset P) := by simp
  obtain ⟨w⟩ := hc.preconnected ⟨p, hp⟩ ⟨q, hq⟩
  have key : ∀ (a b : {x : P // x ∈ ({p, q} : Multiset P)}),
      (SimpleGraph.fromRel (fun x y : {z : P // z ∈ ({p, q} : Multiset P)} =>
        dist x.1 y.1 ≤ 1)).Reachable a b → a.1 = p → b.1 = p := by
    intro a b ⟨w⟩
    induction w with
    | nil => exact id
    | @cons x y z hadj _ ih =>
      intro ha
      apply ih
      rcases y with ⟨y, hy⟩
      simp only [SimpleGraph.fromRel_adj] at hadj
      obtain ⟨-, hd⟩ := hadj
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · rfl
      · exfalso
        rw [ha] at hd
        rcases hd with hd | hd
        · linarith
        · rw [dist_comm] at hd; linarith
  have : q = p := key _ _ ⟨w⟩ rfl
  rw [this, dist_self] at h
  norm_num at h

/-- **Two robots at distinct points are not a leader configuration**: swapping them is an
isometry that moves every robot. -/
theorem not_isLeaderConfig_twoRobots {p q : P} (hpq : p ≠ q) :
    ¬ IsLeaderConfig (twoRobots p q) := by
  rintro ⟨i, hi⟩
  have h := hi (fun j => if j = 0 then 1 else 0) (by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [twoRobots, dist_comm])
  fin_cases i <;> simp [twoRobots] at h
  · exact hpq h.symm
  · exact hpq h

/-- One robot is a leader configuration. -/
theorem isLeaderConfig_one (c : Config 1) : IsLeaderConfig c :=
  ⟨0, fun φ _ => by rw [Subsingleton.elim (φ 0) 0]⟩

/-- One point is a regular `1`-gon about any centre. -/
theorem isRegularGon_one (c p : P) : IsRegularGon c 1 {p} := by
  refine ⟨p, ?_⟩
  have h : rotAbout c 0 p = p := by
    ext i; fin_cases i <;> simp [rotAbout, pt]
  simp [h]

end MobilityMatters.Survey.PatternFormation
