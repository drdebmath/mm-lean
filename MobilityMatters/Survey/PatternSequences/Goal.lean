module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Survey.PatternFormation.Goal
public import MobilityMatters.Common.Measures
public import MobilityMatters.Formalization.Framework.Symmetricity
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are the
files `*Model.lean` in `MobilityMatters/Survey/PatternSequences/`.
-/

/-!
# Pattern sequences: the goal of the family, its measures and its defaults

The survey's family `pattern-sequences` (`data/problems/pattern-sequences.json`) is
the family of **mobile robots in the plane** that must form a given **sequence of
patterns**, one after the other, again and again.  It is the *generalisation* of
the sibling family `pattern-formation`: forming one pattern is the case `m = 1` of
forming a sequence of `m` patterns, and the difference is that a sequence has to be
*remembered* -- the robots must know which pattern comes next.

The **robots** are points of the plane; they are **identical**, **silent** and
**oblivious** (nothing survives from one **Look–Compute–Move** cycle to the next,
unless the variant gives them a **light**), each of them has its own **local
coordinate system**, and the **scheduler** decides when each robot is
**activated**.  A **pattern** `P` is a set of points; the robots have **formed**
it when the configuration of the swarm is *similar* to it -- equal up to a
translation, a rotation and a uniform scaling ([Das2020Luminous], §II-B: two
patterns are *isomorphic* when one is obtained from the other by a combination of
translation, rotation and scaling).

The survey's statement of the family is: "Robots are given a sequence of
**patterns** $P_1, P_2, \dots, P_m$ and must form them in order, repeatedly, with
all robots taking part in each."  The specification of the family in the
repository is `MobilityMatters.Specs.FormsSequence`
(`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: pattern-sequences`); it
is **reused** here, not restated.

## The goals

The family has one goal in two readings, and one goal **per variant**.

| goal | statement | Lean |
|---|---|---|
| the goal of the family | the robots form the patterns `F 0, …, F (m-1)` in order, and then begin again with `F 0`, for ever | `Goal` (= `Specs.FormsSequence`) |
| the goal read with a **direct** similarity | the same, but no **reflection**: the mirror image of a pattern does not count | `GoalDirect` |

The two readings differ because the **chirality** axis does: the robots that
agree on the sense of *clockwise* tell the mirror image of a pattern from the
pattern itself ([Suzuki1999Formation], §2; [Dieudonne2010Leader], §3), and the
disoriented robots do not.  The direct reading is the stronger one
(`goalDirect_imp_goal`), and it is the reading of the two variants whose robots
agree on their chirality.

| variant | its goal | why |
|---|---|---|
| `ssync-chirality` | `GoalSsyncChirality` (= `GoalDirect`) | the robots agree on their **chirality** (`frames = chirality`) |
| `lights-async` | `GoalLightsAsync` (= `GoalDirect`) | the robots agree on their **chirality** (`frames = chirality`) |
| `dancing-sequential` | `GoalDancingSequential` (= `Goal`) | the robots are **disoriented** ([Feletti2026Dancing]: "completely disoriented robots") |

What the variants do *not* change is the goal itself: the *scheduler*, the
*memory*, the *movement* and the *multiplicity detection* say what the robots
**may** do, not what they must achieve.  What the variants do change is the set of
**instances** that can be solved, and those conditions -- the **symmetricity** of
the patterns and of the start ([Das2015Sequences]; [Das2020Luminous], §II-B), the
number of **colours** needed to tell the repetitions apart ([Das2020Luminous],
Theorem 18), the length of the choreography that `c` colours can perform
([Feletti2026Dancing], §2.5) -- are *preconditions* of the survey's results, and
they are read in the model layer.

## The measures

* **Time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done;
  'finite' when only solvability is known" (`pattern-sequences.json`, `measures`).
  The task is never *done*: the sequence is formed again and again, for ever.
  The round measure is therefore the first round at which the robots form the
  **first** pattern of the sequence (`PatternTime`), and the first round by
  which they have formed the **whole** sequence once (`CycleTime`); the epoch
  measure of the asynchronous variant `lights-async` is `EpochTime`.
* **Colours**: "colours of the light per robot (0 for oblivious robots)".  It is
  the measure of the sibling family `pattern-formation`
  (`MobilityMatters.Survey.PatternFormation.Colours`), which reads the light
  model of the plane.  The standard variant `ssync-chirality` is **oblivious**
  and its colour measure is `0`; the two variants with lights record the number
  of colours of their light.

## The variants of the family, and the Lean component of each assumption

The second column is what the survey's data records for the variant
(`data/problems/pattern-sequences.json`); the axes the variant does not mention
take the value of the **defaults** below.  The last column gives, for every
axis, the Lean component that realises the value: an existing definition of
`Common`, `Plane` or `Specs`, or PENDING with the layer file it will come from.
The parameters that a component needs are written next to it:
`Plane.NonRigidMove` needs the minimum move `δ > 0`.

| variant | assumptions (JSON) | Lean component or PENDING (with the layer file) |
|---|---|---|
| `ssync-chirality` (the **standard** variant) | body=point; visibility=unlimited; opacity=transparent; faults=none; scheduler=ssync; frames=chirality; movement=rigid | goal `GoalSsyncChirality` (= `GoalDirect`); body=point→`Plane.PointConfig`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; scheduler=ssync→`Schedule.IsSSync`; memory=oblivious→`Plane.OBLOT` (default); frames=chirality→`Plane.CommonChirality`; movement=rigid→`Plane.RigidMove`; multiplicity=none→`Common.Multiplicity.none` (default); algorithm=deterministic→`Plane.DeterministicCompute` (default); ids=anonymous→`Plane.AnonymousRobots` (default); measures `PatternTime`, `CycleTime`, `Colours`; defaults `defaultAssumptions`; the **assembler** → `Assemble.Plane.Sequence.seqModel` (hub task 92); the **model** → `MobilityMatters/Survey/PatternSequences/Models/SsyncChirality.lean` via `seqModel` (**PENDING** the generator, the coordinator's step 2b) |
| `lights-async` | body=point; visibility=unlimited; opacity=transparent; faults=none; memory=lights; frames=chirality; (title: ASYNC, non-rigid) | goal `GoalLightsAsync` (= `GoalDirect`); body=point→`Plane.PointConfig`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; scheduler=async→`Schedule.IsAsync`; memory=lights→`Plane.LUMI`; frames=chirality→`Plane.CommonChirality`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=weak→`Common.Multiplicity.weak` (the result of the variant assumes "weak chromatic multiplicity detection"); algorithm=deterministic→`Plane.DeterministicCompute` (default); ids=anonymous→`Plane.AnonymousRobots` (default); measures `PatternTime`, `CycleTime`, `EpochTime`, `Colours`; the **model** → `MobilityMatters/Survey/PatternSequences/Models/LightsAsync.lean` via `seqModel` (**PENDING** the generator, step 2b) |
| `dancing-sequential` | body=point; visibility=unlimited; opacity=transparent; faults=none; memory=lights; scheduler=sequential; multiplicity=strong; (title: disoriented, non-rigid) | goal `GoalDancingSequential` (= `Goal`); body=point→`Plane.PointConfig`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; scheduler=sequential→`Schedule.IsSequential`; memory=lights→`Plane.LUMI`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=strong→`Common.Multiplicity.strong`; algorithm=deterministic→`Plane.DeterministicCompute` (default); ids=anonymous→`Plane.AnonymousRobots` (default); measures `PatternTime`, `CycleTime`, `Colours`; the **model** → `MobilityMatters/Survey/PatternSequences/Models/DancingSequential.lean` via `seqModel` (**PENDING** the generator, step 2b) |

The JSON records only the axes that a variant fixes; the ones in brackets come
from the title of the variant or from the paper it cites.  The ones that **no**
variant of the family records are the level-0 values of the axes of the plane
model: `memory = oblivious` (for `ssync-chirality`), `multiplicity = none`
(for `ssync-chirality`), `algorithm = deterministic` and `ids = anonymous`
(for the three of them).  The family **ignores no axis** (`ignore_axes` is
empty): every axis is either recorded by one of the three variants or fixed by
the defaults.

The components of the family that were missing, with their status after hub task 92
(9 Dec 2026):

* the **assembler** of the family's model -- which turns the values of the axes into a
  `Formalization.Model` -- is `seqModel` of `MobilityMatters/Assemble/Plane/Sequence.lean`
  (hub task 92), built from the parts of `Assemble/Plane/Compose.lean`;
* the **model** of each of the three variants: the assembler is `seqModel` of
  `MobilityMatters/Assemble/Plane/Sequence.lean` (hub task 92, with the sequence instance
  `SeqInstance` and the programs `SeqProgram` that read the sequence); the three models
  are emitted by `scripts/generate_models.py` as
  `MobilityMatters/Survey/PatternSequences/Models/<Variant>.lean` (**PENDING** the
  coordinator's step 2b);
* the **symmetricity** of a configuration and of a pattern -- the largest `q`
  such that the points, grouped by the concentric circles centred at the centre
  of their smallest enclosing circle, split into regular `q`-gons, a point at
  that centre counting as a `1`-gon ([Das2015Sequences];
  [Das2020Luminous], §II-B) -- is `symQ` / `alpha` of
  `MobilityMatters/Formalization/Framework/Symmetricity.lean` (hub task 92; centre read as the
  centroid, ruling Q5; an occupied centre forces `q = 1`, ruling of 9 Dec 2026 16:2x):
  it is the condition that characterises the sequences that oblivious robots can
  form ([Das2015Sequences]; [Das2020Luminous], Theorem 2), and it is a condition
  on the *instance*;
* the **epoch index** of an asynchronous execution -- the number of epochs that
  are over when a round begins -- is **PENDING** (the model layer: the engine
  of `Common/Round.lean` leaves the relation between an asynchronous schedule
  and the rounds it induces to the domain layer);
* the **contraction** reading of the goal is `GoalSet` / `GoalSetDirect` at the end of
  this file (hub task 92; in this file, not in `Specs/Plane.lean`, ruling Q2): the paper
  defines "the robots have formed the pattern `P` at time `t`" by the *set* of
  the distinct occupied points ([Das2020Luminous], §II-B), so a pattern may
  have fewer points than there are robots, whereas `Specs.SimilarTo` compares
  the *multiset* of the positions of the robots with the pattern.  With the
  present specification every pattern of the sequence has as many points as
  there are robots (`goal_card`); the set reading has no such restriction
  (`goalSetDirect_satisfiable`, a contraction).

## What is proved here

* the goal of the family **is** the specification `Specs.FormsSequence`, and it
  is the temporal goal "the patterns are formed in order, again and again"
  (`goal_iff_formsSequence`);
* the readings are ordered: `GoalDirect` implies `Goal` (`goalDirect_imp_goal`);
* the goal of each variant is the reading it is given
  (`goalSsyncChirality_iff`, `goalLightsAsync_iff`, `goalDancingSequential_iff`);
* the goal is **perpetual**: every pattern of the sequence is formed in
  arbitrarily late rounds (`goal_infinitelyOften`), and the whole sequence is
  formed once in a finite number of rounds (`goal_formedBy`);
* the goal **forces** every pattern of the sequence to have as many points as
  there are robots (`goal_card`);
* the measures are the first success (`patternTime_spec`, `patternTime_le`) and
  the least round by which the sequence has been formed once (`cycleTime_spec`,
  `cycleTime_le`, `cycleTime_lower`); the colour measure is `0` for the
  oblivious robots of the standard variant (`colours_oblivious`);
* **non-vacuity**: the goal of every variant is met by a trivial instance --
  the two robots of `trivialRun` form the two patterns of `trivialSequence` in
  turn (`goal_satisfiable`, `goalDirect_satisfiable`,
  `goalSsyncChirality_satisfiable`, `goalLightsAsync_satisfiable`,
  `goalDancingSequential_satisfiable`);
* **non-triviality**: no goal is met by every run -- the two robots that stand
  at one and the same point never form the pattern of two distinct points
  (`goal_not_trivial`, `goalDirect_not_trivial`, `goalSsyncChirality_not_trivial`,
  `goalLightsAsync_not_trivial`, `goalDancingSequential_not_trivial`).

The survey's results themselves -- which sequences of patterns the oblivious
robots can form ([Das2015Sequences]), which ones the luminous robots can form
and with how many colours ([Das2020Luminous], Theorems 2, 17 and 18), and which
choreographies the sequential scheduler allows ([Feletti2026Dancing],
Theorem 2) -- are **not** proved here: they are statements about *algorithms*,
and the models of the variants, with their schedules, their frames and their
snapshots, are built in the layer above this one
(`MobilityMatters/Survey/PatternSequences/Models/<Variant>.lean`, through `seqModel`).

[Das2015Sequences]: https://doi.org/10.1007/s00446-014-0220-9
[Das2020Luminous]: https://doi.org/10.1109/ACCESS.2020.2994052
[Feletti2026Dancing]: https://doi.org/10.1007/978-3-032-26465-7_16
[Suzuki1999Formation]: https://doi.org/10.1137/S009753979628292X
[Dieudonne2010Leader]: https://doi.org/10.1007/978-3-642-15763-9_26
-/

namespace MobilityMatters.Survey.PatternSequences

open Classical
open MobilityMatters.Common (System Algorithm Execution Configuration)
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Survey

variable {n : ℕ}

/-- The squared distance of two points of the plane, by coordinates (hub task #6918; moved here
from `Shared/SqDist.lean`, hub task #6911). -/
theorem sq_dist_coord (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-! ## The goal of the family -/

/-- **The goal of the family `pattern-sequences`**: the robots form the patterns
`F 0, …, F (m-1)` in order, and then begin again with `F 0`, for ever, with all
the robots taking part in each pattern.

This is the specification of the family, `MobilityMatters.Specs.FormsSequence`
(`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: pattern-sequences`),
which is what the survey's statement fixes: "Robots are given a sequence of
patterns $P_1, P_2, \dots, P_m$ and must form them in order, repeatedly, with
all robots taking part in each."

It is the *choreography* of [Das2020Luminous], §II-B: the infinite periodic
sequence $\langle S_0, S_1, \dots, S_{m-1}\rangle^\infty$, of which the paper
says that the robots "repeatedly form" it.

The hypothesis `hm : 0 < m` says the sequence is nonempty.  The argument
`c : ℕ → Config n` is the run, the configuration of the `n` robots at each
round, and `F : Fin m → Multiset P` is the sequence of the `m` patterns.
The conclusion is exactly `FormsSequence hm c F`. -/
-- problem: pattern-sequences
def Goal {m : ℕ} (hm : 0 < m) (c : ℕ → Config n) (F : Fin m → Multiset P) : Prop :=
  FormsSequence hm c F

/-- The goal of the family is the specification of the family. -/
theorem goal_iff_formsSequence {m : ℕ} (hm : 0 < m) (c : ℕ → Config n)
    (F : Fin m → Multiset P) : Goal hm c F ↔ FormsSequence hm c F := Iff.rfl

/-- **The goal of the family, read with a direct similarity**: at every step of
the sequence the configuration is similar to the pattern by a **direct**
similarity -- a translation, a positive scaling and a rotation, but no
**reflection**.

This is the reading of the variants whose robots agree on their **chirality**:
the robots that agree on the sense of *clockwise* tell the mirror image of a
pattern from the pattern itself ([Suzuki1999Formation], §2;
[Dieudonne2010Leader], §3).  The direct similarity is the one of the sibling
family `pattern-formation`, `MobilityMatters.Survey.PatternFormation.IsDirectSimilarity`.

The hypothesis `hm : 0 < m` says the sequence is nonempty.  The argument
`c : ℕ → Config n` is the run, the configuration of the `n` robots at each
round, and `F : Fin m → Multiset P` is the sequence of the `m` patterns.
The conclusion is the existence of a strictly monotone `τ : ℕ → ℕ` such that
for every `i`, `PatternFormation.SimilarToDirect (c (τ i)) (F ⟨i % m, Nat.mod_lt i hm⟩)`;
that is, the pattern indexed by `i % m` is formed, directly, at round `τ i`. -/
-- problem: pattern-sequences
def GoalDirect {m : ℕ} (hm : 0 < m) (c : ℕ → Config n) (F : Fin m → Multiset P) : Prop :=
  ∃ τ : ℕ → ℕ, StrictMono τ ∧
    ∀ i, PatternFormation.SimilarToDirect (c (τ i)) (F ⟨i % m, Nat.mod_lt i hm⟩)

/-- **The direct reading implies the reading of the family**: a direct similarity
is a similarity, so a run that forms the sequence in the direct sense forms it in
the family's sense as well.  Forming a pattern up to a rotation is easier than
forming it up to a rotation *or* a reflection. -/
theorem goalDirect_imp_goal {m : ℕ} (hm : 0 < m) {c : ℕ → Config n}
    {F : Fin m → Multiset P} (h : GoalDirect hm c F) : Goal hm c F := by
  obtain ⟨τ, hτ, hform⟩ := h
  refine ⟨τ, hτ, fun i => ?_⟩
  obtain ⟨σ, hσ, hmap⟩ := hform i
  obtain ⟨r, hr, hdist, -⟩ := hσ
  exact ⟨σ, ⟨r, hr, hdist⟩, hmap⟩

/-! ## The goals of the variants -/

/-- **The goal of the variant `ssync-chirality`** (the **standard** variant of
the family): the oblivious robots, which agree on their **chirality**, form the
sequence of patterns, up to a direct similarity.

The hypothesis `hm : 0 < m` says the sequence is nonempty.  The argument
`c : ℕ → Config n` is the run, the configuration of the `n` robots at each
round, and `F : Fin m → Multiset P` is the sequence of the `m` patterns.
The conclusion is exactly `GoalDirect hm c F`; the variant's scheduler,
memory and other model assumptions are not arguments of this definition. -/
-- problem: pattern-sequences
def GoalSsyncChirality {m : ℕ} (hm : 0 < m) (c : ℕ → Config n)
    (F : Fin m → Multiset P) : Prop :=
  GoalDirect hm c F

/-- **The goal of the variant `lights-async`**: the luminous robots, which agree
on their **chirality**, form the sequence of patterns, up to a direct
similarity.  The lights do not change what the robots must achieve; they are
what lets them *know* which pattern comes next ([Das2020Luminous], §I: "the
presence of repetitions would not allow the robots to 'understand' which
repetition of the same pattern they are currently forming without an external
indication").

The hypothesis `hm : 0 < m` says the sequence is nonempty.  The argument
`c : ℕ → Config n` is the run, the configuration of the `n` robots at each
round, and `F : Fin m → Multiset P` is the sequence of the `m` patterns.
The conclusion is exactly `GoalDirect hm c F`; the variant's scheduler,
memory and other model assumptions are not arguments of this definition. -/
-- problem: pattern-sequences
def GoalLightsAsync {m : ℕ} (hm : 0 < m) (c : ℕ → Config n)
    (F : Fin m → Multiset P) : Prop :=
  GoalDirect hm c F

/-- **The goal of the variant `dancing-sequential`**: the luminous robots, which
are **disoriented**, form the sequence of patterns.  Their frames may be
reflected, so the similarity of the pattern may be a reflection as well
([Feletti2026Dancing]: "our algorithm ... for completely disoriented robots").

The hypothesis `hm : 0 < m` says the sequence is nonempty.  The argument
`c : ℕ → Config n` is the run, the configuration of the `n` robots at each
round, and `F : Fin m → Multiset P` is the sequence of the `m` patterns.
The conclusion is exactly `Goal hm c F`; the variant's scheduler, memory
and other model assumptions are not arguments of this definition. -/
-- problem: pattern-sequences
def GoalDancingSequential {m : ℕ} (hm : 0 < m) (c : ℕ → Config n)
    (F : Fin m → Multiset P) : Prop :=
  Goal hm c F

/-- The goal of the variant `ssync-chirality` is the direct reading of the goal
of the family. -/
theorem goalSsyncChirality_iff {m : ℕ} (hm : 0 < m) (c : ℕ → Config n)
    (F : Fin m → Multiset P) : GoalSsyncChirality hm c F ↔ GoalDirect hm c F :=
  Iff.rfl

/-- The goal of the variant `lights-async` is the direct reading of the goal of
the family. -/
theorem goalLightsAsync_iff {m : ℕ} (hm : 0 < m) (c : ℕ → Config n)
    (F : Fin m → Multiset P) : GoalLightsAsync hm c F ↔ GoalDirect hm c F :=
  Iff.rfl

/-- The goal of the variant `dancing-sequential` is the goal of the family. -/
theorem goalDancingSequential_iff {m : ℕ} (hm : 0 < m) (c : ℕ → Config n)
    (F : Fin m → Multiset P) : GoalDancingSequential hm c F ↔ Goal hm c F :=
  Iff.rfl

/-- The two variants whose robots agree on their chirality have the same goal,
and it implies the goal of the disoriented variant. -/
theorem goals_agree {m : ℕ} (hm : 0 < m) (c : ℕ → Config n) (F : Fin m → Multiset P) :
    GoalSsyncChirality hm c F ↔ GoalLightsAsync hm c F ∧
      (GoalDirect hm c F → GoalDancingSequential hm c F) := by
  refine ⟨fun h => ⟨h, fun h' => goalDirect_imp_goal hm h'⟩, fun ⟨h, _⟩ => h⟩

/-! ## The instances -/

/-- An **instance** of the family `pattern-sequences`: `n` robots start at the
points of `start` and are given the **sequence** of the `m` patterns `sequence`,
which they are to form in order, again and again, for ever.

The condition `card` says that every pattern of the sequence has as many points
as there are robots: **all the robots take part in each pattern**.  It is not a
restriction on the instances that can be solved: the goal itself forces it
(`goal_card`).  (A pattern with *fewer* points than robots -- a **contraction**
of [Das2020Luminous], §II-B -- is not covered by the present specification
`Specs.SimilarTo`, which compares multisets.) -/
structure Instance (n m : ℕ) where
  /-- the initial configuration of the robots -/
  start : Config n
  /-- the sequence of patterns, in the order in which they are to be formed -/
  sequence : Fin m → Multiset P
  /-- the sequence is not empty: there is a first pattern -/
  length : 0 < m
  /-- every pattern of the sequence has as many points as there are robots -/
  card : ∀ i, (sequence i).card = n

/-- The **goal of an instance**: the run starts at the configuration of the
instance and forms the sequence of patterns of the instance, in order, for ever.
The condition `c 0 = inst.start` says that the run *is* the execution from that
start; it is a condition on the *model* of the variant, and it is recorded
separately from the goal. -/
def Instance.goal {n m : ℕ} (inst : Instance n m) (c : ℕ → Config n) : Prop :=
  c 0 = inst.start ∧ Goal inst.length c inst.sequence

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The goal of the family, read on an **execution** of a Look–Compute–Move
system whose positions are points of the plane.  The hypothesis `hpos` says that
the positions of the system are points of the plane; for the plane's own system
(`Plane.planeSystem`, in `Plane/LCM.lean`) it holds by definition, and the goal
layer does not depend on that file. -/
def ExecGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) {m : ℕ} (hm : 0 < m) (F : Fin m → Multiset P)
    (hpos : sys.Pos = P) : Prop :=
  Goal hm (fun t i => Eq.mpr hpos.symm ((e.conf t i).1.1)) F

/-- The goal of the family, read with a direct similarity, on an execution of a
Look–Compute–Move system whose positions are points of the plane. -/
def ExecGoalDirect {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) {m : ℕ} (hm : 0 < m) (F : Fin m → Multiset P)
    (hpos : sys.Pos = P) : Prop :=
  GoalDirect hm (fun t i => Eq.mpr hpos.symm ((e.conf t i).1.1)) F

/-! ## The measures -/

/-- The predicate "the configuration `cfg` **is** the pattern `F`", in the
reading of the family: a similarity, which may reverse the orientation. -/
def IsPattern (cfg : Config n) (F : Multiset P) : Prop := SimilarTo cfg F

/-- The predicate "the configuration `cfg` **is** the pattern `F`", in the
reading of the variants whose robots agree on their chirality: a **direct**
similarity, which does not reverse the orientation. -/
def IsPatternDirect (cfg : Config n) (F : Multiset P) : Prop :=
  PatternFormation.SimilarToDirect cfg F

/-- The **pattern time**: the first round at which the robots form the **first**
pattern of the sequence.  This is the survey's measure `time` read on the
beginning of the sequence: the robots form the patterns one after the other, and
the first one is formed first. -/
noncomputable abbrev PatternTime {m : ℕ} (hm : 0 < m) (c : ℕ → Config n)
    (F : Fin m → Multiset P) (formed : Config n → Multiset P → Prop)
    (h : ∃ t, formed (c t) (F ⟨0, hm⟩)) : ℕ :=
  Measures.firstTime (P := fun cfg : Config n => formed cfg (F ⟨0, hm⟩)) (c := c) h

/-- In the round of the **pattern time** the robots form the first pattern of
the sequence. -/
theorem patternTime_spec {m : ℕ} (hm : 0 < m) {c : ℕ → Config n}
    {F : Fin m → Multiset P} {formed : Config n → Multiset P → Prop}
    {h : ∃ t, formed (c t) (F ⟨0, hm⟩)} :
    formed (c (PatternTime hm c F formed h)) (F ⟨0, hm⟩) :=
  Measures.firstTime_spec (P := fun cfg : Config n => formed cfg (F ⟨0, hm⟩)) (c := c) (h := h)

/-- The **pattern time** is the least round at which the robots form the first
pattern of the sequence. -/
theorem patternTime_le {m : ℕ} (hm : 0 < m) {c : ℕ → Config n}
    {F : Fin m → Multiset P} {formed : Config n → Multiset P → Prop}
    {h : ∃ t, formed (c t) (F ⟨0, hm⟩)} {t : ℕ} (ht : formed (c t) (F ⟨0, hm⟩)) :
    PatternTime hm c F formed h ≤ t :=
  Measures.firstTime_le (P := fun cfg : Config n => formed cfg (F ⟨0, hm⟩))
    (c := c) (h := h) ht

/-- The sequence of patterns has been **formed by** the round `t`: there are `m`
rounds, in increasing order and all of them at or before `t`, at which the `m`
patterns of the sequence are formed. -/
def FormedBy {m : ℕ} (c : ℕ → Config n) (F : Fin m → Multiset P)
    (formed : Config n → Multiset P → Prop) (t : ℕ) : Prop :=
  ∃ τ : Fin m → ℕ, StrictMono τ ∧ (∀ i, τ i ≤ t) ∧ ∀ i, formed (c (τ i)) (F i)

/-- The **cycle time**: the least round by which the robots have formed the
**whole** sequence once.  This is the survey's measure `time` read on the
sequence as a whole: the robots form the `m` patterns one after the other, and
the cycle is over when the last of them is formed. -/
noncomputable abbrev CycleTime {m : ℕ} (c : ℕ → Config n) (F : Fin m → Multiset P)
    (formed : Config n → Multiset P → Prop) (h : ∃ t, FormedBy c F formed t) : ℕ :=
  Measures.firstTime (P := fun t => FormedBy c F formed t) (c := fun t : ℕ => t) h

/-- In the round of the **cycle time** the whole sequence has been formed once. -/
theorem cycleTime_spec {m : ℕ} {c : ℕ → Config n} {F : Fin m → Multiset P}
    {formed : Config n → Multiset P → Prop} {h : ∃ t, FormedBy c F formed t} :
    FormedBy c F formed (CycleTime c F formed h) :=
  Measures.firstTime_spec (P := fun t => FormedBy c F formed t) (c := fun t : ℕ => t) (h := h)

/-- The **cycle time** is the least round by which the whole sequence has been
formed once. -/
theorem cycleTime_le {m : ℕ} {c : ℕ → Config n} {F : Fin m → Multiset P}
    {formed : Config n → Multiset P → Prop} {h : ∃ t, FormedBy c F formed t} {t : ℕ}
    (ht : FormedBy c F formed t) : CycleTime c F formed h ≤ t :=
  Measures.firstTime_le (P := fun t => FormedBy c F formed t) (c := fun t : ℕ => t) (h := h) ht

/-- The `m` patterns of the sequence are formed at `m` **different** rounds: the
witness of the goal is strictly monotone.  So the cycle takes at least `m - 1`
rounds. -/
theorem formedBy_card {m : ℕ} {c : ℕ → Config n} {F : Fin m → Multiset P}
    {formed : Config n → Multiset P → Prop} {t : ℕ}
    (h : FormedBy c F formed t) : m ≤ t + 1 := by
  obtain ⟨τ, hτ, hle, -⟩ := h
  have hinj : Function.Injective τ := hτ.injective
  have himage : ((Finset.univ : Finset (Fin m)).image τ).card = m := by
    rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin m)) hinj]
    simp
  have hsub : ((Finset.univ : Finset (Fin m)).image τ) ⊆ Finset.range (t + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    have h' := hle i
    exact Finset.mem_range.mpr (by omega)
  calc m = ((Finset.univ : Finset (Fin m)).image τ).card := himage.symm
    _ ≤ (Finset.range (t + 1)).card := Finset.card_le_card hsub
    _ = t + 1 := Finset.card_range _

/-- The **cycle time** is at least the number of patterns of the sequence minus
one: the `m` patterns are formed at `m` different rounds. -/
theorem cycleTime_lower {m : ℕ} {c : ℕ → Config n} {F : Fin m → Multiset P}
    {formed : Config n → Multiset P → Prop} {h : ∃ t, FormedBy c F formed t} :
    m - 1 ≤ CycleTime c F formed h := by
  have h' := formedBy_card (cycleTime_spec (F := F) (formed := formed) (h := h))
  omega

/-- The **epoch time**: the number of **epochs** the algorithm needs.  This is
the measure `time` of the variant `lights-async`, whose scheduler is
asynchronous: an epoch is an interval of time in which every robot completes one
cycle ([Das2020Luminous], §I-A).  The epoch index `ep` is read through
`PatternFormation.EpochIndex`. -/
noncomputable abbrev EpochTime {m : ℕ} (c : ℕ → Config n) (F : Fin m → Multiset P)
    (formed : Config n → Multiset P → Prop) (h : ∃ t, FormedBy c F formed t)
    (ep : ℕ → ℕ) : ℕ :=
  Measures.epochTime ep (P := fun t => FormedBy c F formed t) (c := fun t : ℕ => t) h

/-- The **colours** measure of the family: the number of colours of the light
that each robot carries.  It is the measure of the sibling family
`pattern-formation` (`MobilityMatters.Survey.PatternFormation.Colours`), which
reads the light model of the plane.  The standard variant `ssync-chirality` is
**oblivious** -- the family records no `memory` value for it, and the level-0
value of that axis is `oblivious` -- so its colour measure is `0`. -/
abbrev Colours := PatternFormation.Colours

/-- The robots of the standard variant are **oblivious**: they carry no light at
all, and the colour measure is `0`. -/
theorem colours_oblivious (c : ℕ) : Colours OBLOT c = 0 :=
  PatternFormation.colours_oblivious c

/-- A robot that carries a light has one colour for each colour of the light:
this is the colour measure of the two variants with lights. -/
theorem colours_of_light {c : ℕ} {m : LightModel} (hm : m.own || m.others) :
    Colours m c = c :=
  PatternFormation.colours_of_light hm

/-! ## The defaults of the family -/

/-- The **standard variant** of the family: `ssync-chirality`, the one the survey
marks `standard` (`"standard": true` in `data/problems/pattern-sequences.json`). -/
def standardVariant : String := "ssync-chirality"

/-- The **default assumptions** of the family `pattern-sequences`: the survey's
`standard` values -- those of the variant `ssync-chirality` -- together with the
value of each axis that no variant of the family records.  Those are the
level-0 values of the axes of the plane model: `memory = oblivious`,
`multiplicity = none`, `algorithm = deterministic` and `ids = anonymous`. -/
def defaultAssumptions : Formalization.Assumptions :=
  [("body", "point"), ("visibility", "unlimited"), ("opacity", "transparent"),
    ("faults", "none"), ("scheduler", "ssync"), ("memory", "oblivious"),
    ("frames", "chirality"), ("movement", "rigid"), ("multiplicity", "none"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **ignored axes** of the family: it ignores none.  Every axis of the
plane model is either recorded by one of the three variants of the family or
fixed by the defaults above (`data/problems/pattern-sequences.json`,
`ignore_axes`). -/
def ignoredAxes : Formalization.Assumptions := []

/-- The defaults contain every assumption the survey records for the standard
variant, and fix the axes the variant leaves out. -/
theorem defaultAssumptions_contains :
    ("body", "point") ∈ defaultAssumptions ∧
      ("visibility", "unlimited") ∈ defaultAssumptions ∧
      ("opacity", "transparent") ∈ defaultAssumptions ∧
      ("faults", "none") ∈ defaultAssumptions ∧
      ("scheduler", "ssync") ∈ defaultAssumptions ∧
      ("memory", "oblivious") ∈ defaultAssumptions ∧
      ("frames", "chirality") ∈ defaultAssumptions ∧
      ("movement", "rigid") ∈ defaultAssumptions ∧
      ("multiplicity", "none") ∈ defaultAssumptions ∧
      ("algorithm", "deterministic") ∈ defaultAssumptions ∧
      ("ids", "anonymous") ∈ defaultAssumptions := by
  simp [defaultAssumptions]

/-- The family ignores no axis. -/
theorem ignoredAxes_empty : ignoredAxes = [] := rfl

/-! ## The trivial instance -/

/-- The **trivial sequence**: the two patterns `{p, q}` and `{p, p}`.  The first
one has the two robots apart, the second one brings them together; the two are
distinct, so the sequence is not a repetition of one pattern. -/
def trivialSequence (p q : P) : Fin 2 → Multiset P
  | 0 => p ::ₘ q ::ₘ 0
  | 1 => p ::ₘ p ::ₘ 0

/-- The **trivial run**: the two robots stand at `p` and at `q` in every even
round, and come together at `p` in every odd round.  The run forms the trivial
sequence, in order, again and again. -/
def trivialRun (p q : P) : ℕ → Config 2 :=
  fun t => if t % 2 = 0 then PatternFormation.twoRobots p q
    else PatternFormation.twoRobots p p

/-- The two robots at `p` and at `q` form the pattern `{p, q}`. -/
theorem similar_trivial (p q : P) :
    SimilarTo (PatternFormation.twoRobots p q : Config 2) (p ::ₘ q ::ₘ 0) :=
  PatternFormation.similar_twoRobots

/-- The two robots at `p` and at `p` form the pattern `{p, p}`. -/
theorem similar_trivial_same (p : P) :
    SimilarTo (PatternFormation.twoRobots p p : Config 2) (p ::ₘ p ::ₘ 0) := by
  refine ⟨id, ⟨1, by norm_num, by intro x y; simp⟩, ?_⟩
  exact PatternFormation.strongSnapshot_twoRobots (p := p) (q := p)

/-- The **trivial instance** of the family: two robots, and the trivial sequence
of the two patterns `{p, q}` and `{p, p}`. -/
def trivialInstance (p q : P) : Instance 2 2 where
  start := PatternFormation.twoRobots p q
  sequence := trivialSequence p q
  length := by decide
  card := by intro i; fin_cases i <;> simp [trivialSequence]

/-! ## What the goal forces -/

/-- A configuration of `n` robots is similar to the pattern `F` only if the
pattern has as many points as there are robots: the specification compares the
**multiset** of the positions of the robots with the pattern. -/
theorem similar_card {c : Config n} {F : Multiset P} (h : SimilarTo c F) :
    F.card = n := by
  obtain ⟨σ, ⟨r, hr, -⟩, hmap⟩ := h
  calc F.card = (F.map σ).card := (Multiset.card_map σ F).symm
    _ = (strongSnapshot c).card := by rw [← hmap]
    _ = n := by
      simp [strongSnapshot]

/-- **Every pattern of the sequence has as many points as there are robots**:
the goal of the family forces it.  This is the *contraction* of
[Das2020Luminous], §II-B -- a pattern with fewer points than robots -- which the
present specification does not cover. -/
theorem goal_card {m : ℕ} (hm : 0 < m) {c : ℕ → Config n} (F : Fin m → Multiset P)
    (h : Goal hm c F) : ∀ i : Fin m, (F i).card = n := by
  obtain ⟨τ, _, hform⟩ := h
  intro i
  have h' := hform i.val
  have hidx : (⟨i.val % m, Nat.mod_lt i.val hm⟩ : Fin m) = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  rw [hidx] at h'
  exact similar_card h'

/-- A strictly monotone function of the naturals grows at least by one in every
step. -/
theorem strictMono_ge_add {f : ℕ → ℕ} (hf : StrictMono f) (k : ℕ) : f 0 + k ≤ f k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h := hf (by omega : k < k + 1)
      omega

/-- **The goal is a perpetual goal**: every pattern of the sequence is formed in
arbitrarily late rounds, because the sequence is formed again and again, for
ever ([Das2020Luminous], §II-B: the robots "repeatedly form `S`"). -/
theorem goal_infinitelyOften {m : ℕ} (hm : 0 < m) {c : ℕ → Config n}
    (F : Fin m → Multiset P) (h : Goal hm c F) (j : Fin m) :
    InfinitelyOften c (fun cfg => IsPattern cfg (F j)) := by
  obtain ⟨τ, hτ, hform⟩ := h
  intro t
  have hmul : t + 1 ≤ m * (t + 1) := by
    have h := Nat.mul_le_mul (show 1 ≤ m by omega) (le_refl (t + 1))
    simpa using h
  refine ⟨τ (j.val + m * (t + 1)), ?_, ?_⟩
  · have h1 := strictMono_ge_add hτ (j.val + m * (t + 1))
    omega
  · have h' := hform (j.val + m * (t + 1))
    have hidx : (⟨(j.val + m * (t + 1)) % m, Nat.mod_lt (j.val + m * (t + 1)) hm⟩ : Fin m)
        = j := by
      apply Fin.ext
      calc (j.val + m * (t + 1)) % m = j.val % m := Nat.add_mul_mod_self_left _ _ _
        _ = j.val := Nat.mod_eq_of_lt j.isLt
    rw [hidx] at h'
    exact h'

/-- **The whole sequence is formed once in a finite number of rounds**: the goal
of the family implies it, and the **cycle time** is therefore well defined. -/
theorem goal_formedBy {m : ℕ} (hm : 0 < m) {c : ℕ → Config n} (F : Fin m → Multiset P)
    (h : Goal hm c F) : ∃ t, FormedBy c F IsPattern t := by
  obtain ⟨τ, hτ, hform⟩ := h
  refine ⟨τ (m - 1), ⟨fun i => τ i.val, ?_, ?_, ?_⟩⟩
  · intro i j hij
    have hij' : i.val < j.val := by exact hij
    exact hτ hij'
  · intro i
    have hle : i.val ≤ m - 1 := by
      have := i.isLt
      omega
    exact hτ.monotone hle
  · intro i
    have h' := hform i.val
    have hidx : (⟨i.val % m, Nat.mod_lt i.val hm⟩ : Fin m) = i := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.isLt
    rw [hidx] at h'
    exact h'

/-! ## Sanity: the goals can be met -/

/-- **The goal of the family is satisfiable**: the trivial run forms the trivial
sequence, in order, again and again. -/
theorem goal_satisfiable (p q : P) :
    Goal (m := 2) (hm := by decide) (trivialRun p q) (trivialSequence p q) := by
  refine ⟨fun i => i, fun _ _ hab => hab, ?_⟩
  intro i
  by_cases h : i % 2 = 0
  · have hidx : (⟨i % 2, Nat.mod_lt i (by decide)⟩ : Fin 2) = 0 := by
      apply Fin.ext
      exact h
    rw [hidx]
    show SimilarTo (trivialRun p q i) (p ::ₘ q ::ₘ 0)
    rw [trivialRun, ite_eq_left h]
    exact similar_trivial p q
  · have hidx : (⟨i % 2, Nat.mod_lt i (by decide)⟩ : Fin 2) = 1 := by
      apply Fin.ext
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · exact absurd h0 h
      · exact h1
    rw [hidx]
    show SimilarTo (trivialRun p q i) (p ::ₘ p ::ₘ 0)
    rw [trivialRun, ite_eq_right h]
    exact similar_trivial_same p

/-- **The direct reading of the goal is satisfiable**: the same trivial run forms
the trivial sequence up to a direct similarity -- the identity is one. -/
theorem goalDirect_satisfiable (p q : P) :
    GoalDirect (m := 2) (hm := by decide) (trivialRun p q) (trivialSequence p q) := by
  refine ⟨fun i => i, fun _ _ hab => hab, ?_⟩
  intro i
  by_cases h : i % 2 = 0
  · have hidx : (⟨i % 2, Nat.mod_lt i (by decide)⟩ : Fin 2) = 0 := by
      apply Fin.ext
      exact h
    rw [hidx]
    show PatternFormation.SimilarToDirect (trivialRun p q i) (p ::ₘ q ::ₘ 0)
    rw [trivialRun, ite_eq_left h]
    exact ⟨id, PatternFormation.isDirectSimilarity_id,
      PatternFormation.strongSnapshot_twoRobots (p := p) (q := q)⟩
  · have hidx : (⟨i % 2, Nat.mod_lt i (by decide)⟩ : Fin 2) = 1 := by
      apply Fin.ext
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · exact absurd h0 h
      · exact h1
    rw [hidx]
    show PatternFormation.SimilarToDirect (trivialRun p q i) (p ::ₘ p ::ₘ 0)
    rw [trivialRun, ite_eq_right h]
    exact ⟨id, PatternFormation.isDirectSimilarity_id,
      PatternFormation.strongSnapshot_twoRobots (p := p) (q := p)⟩

/-- **The goal of the variant `ssync-chirality` is satisfiable**: the trivial
instance. -/
theorem goalSsyncChirality_satisfiable (p q : P) :
    GoalSsyncChirality (m := 2) (hm := by decide) (trivialRun p q) (trivialSequence p q) :=
  goalDirect_satisfiable p q

/-- **The goal of the variant `lights-async` is satisfiable**: the trivial
instance. -/
theorem goalLightsAsync_satisfiable (p q : P) :
    GoalLightsAsync (m := 2) (hm := by decide) (trivialRun p q) (trivialSequence p q) :=
  goalDirect_satisfiable p q

/-- **The goal of the variant `dancing-sequential` is satisfiable**: the trivial
instance. -/
theorem goalDancingSequential_satisfiable (p q : P) :
    GoalDancingSequential (m := 2) (hm := by decide) (trivialRun p q) (trivialSequence p q) :=
  goal_satisfiable p q

/-- **The goal of the trivial instance is satisfiable**: the run starts at the
configuration of the instance and forms its sequence. -/
theorem instanceGoal_satisfiable (p q : P) :
    Instance.goal (trivialInstance p q) (trivialRun p q) := by
  refine ⟨?_, goal_satisfiable p q⟩
  simp [trivialRun, trivialInstance]

/-! ## Sanity: the goals are not trivial -/

/-- **The goal of the family is not met by every run**: the two robots that
stand at one and the same point never form the pattern of two distinct points,
because a similarity scales the distance between the two points by a positive
factor. -/
theorem goal_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ Goal (m := 2) (hm := by decide) (constRun (fun _ => p : Config 2))
      (fun _ => p ::ₘ q ::ₘ 0) := by
  rintro ⟨τ, _, h⟩
  have h0 := h 0
  have h0' : SimilarTo (fun _ => p : Config 2) (p ::ₘ q ::ₘ 0) := by
    simpa [constRun] using h0
  exact PatternFormation.not_similar_const hpq h0'

/-- **The direct reading of the goal is not met by every run**: it implies the
goal of the family, which is not met by every run. -/
theorem goalDirect_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ GoalDirect (m := 2) (hm := by decide) (constRun (fun _ => p : Config 2))
      (fun _ => p ::ₘ q ::ₘ 0) := by
  intro h
  exact goal_not_trivial hpq (goalDirect_imp_goal (by decide) h)

/-- **The goal of the variant `ssync-chirality` is not met by every run**. -/
theorem goalSsyncChirality_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ GoalSsyncChirality (m := 2) (hm := by decide) (constRun (fun _ => p : Config 2))
      (fun _ => p ::ₘ q ::ₘ 0) :=
  goalDirect_not_trivial hpq

/-- **The goal of the variant `lights-async` is not met by every run**. -/
theorem goalLightsAsync_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ GoalLightsAsync (m := 2) (hm := by decide) (constRun (fun _ => p : Config 2))
      (fun _ => p ::ₘ q ::ₘ 0) :=
  goalDirect_not_trivial hpq

/-- **The goal of the variant `dancing-sequential` is not met by every run**. -/
theorem goalDancingSequential_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ GoalDancingSequential (m := 2) (hm := by decide) (constRun (fun _ => p : Config 2))
      (fun _ => p ::ₘ q ::ₘ 0) :=
  goal_not_trivial hpq

/-! ## The set (contraction) reading of the goal (hub task 92)

The models of the three variants (`Assemble/Plane/Sequence.lean`, `seqModel`) read the goal on
the **set** of the occupied points, as [Das2020Luminous] §II-B does, and up to a direct
similarity (`lights-async`, `ssync-chirality`) or any similarity (`dancing-sequential`).
-/

noncomputable section

/-- The **set of the occupied points** of a configuration (the paper's `L(Γ(t))`, distinct
points, [Das2020Luminous] §II-B p. 90580). -/
def points (c : Config n) : Finset P := Finset.univ.image c

/-- **The set reading of the goal, with a direct similarity** (hub task 92, L1/L2): there are
infinitely many steps `τ 0 < τ 1 < …` at which the *set* of occupied points is the pattern
`S (i mod m)` up to a direct similarity ([Das2020Luminous] §II-B pp. 90580-81: "formed" means
`L(Γ(t)) ≡ S_i` on the distinct points, so a pattern may have fewer points than there are
robots: a **contraction**).  Read by the variants `lights-async` and `ssync-chirality`
(`Assemble/Plane/Sequence.lean`).  The multiset goals `Goal`/`GoalDirect` above stay as they are. -/
def GoalSetDirect {m : ℕ} (hm : 0 < m) (c : ℕ → Config n) (S : Fin m → Finset P) : Prop :=
  ∃ τ : ℕ → ℕ, StrictMono τ ∧
    ∀ i, Formalization.Symmetricity.DirectSim (S ⟨i % m, Nat.mod_lt i hm⟩) (points (c (τ i)))

/-- **The set reading of the goal, with any similarity** (reflections allowed): the reading of
the variant `dancing-sequential` (no chirality). -/
def GoalSet {m : ℕ} (hm : 0 < m) (c : ℕ → Config n) (S : Fin m → Finset P) : Prop :=
  ∃ τ : ℕ → ℕ, StrictMono τ ∧
    ∀ i, Formalization.Symmetricity.SetSimilar (S ⟨i % m, Nat.mod_lt i hm⟩) (points (c (τ i)))

/-- The direct set reading implies the set reading. -/
theorem goalSetDirect_imp_goalSet {m : ℕ} (hm : 0 < m) {c : ℕ → Config n}
    {S : Fin m → Finset P} (h : GoalSetDirect hm c S) : GoalSet hm c S := by
  obtain ⟨τ, hτ, h⟩ := h
  exact ⟨τ, hτ, fun i => (h i).setSimilar⟩

/-- The **trivial set sequence** `⟨{p, q}, {p}⟩`: a contraction (two robots, one point). -/
def trivialSetSequence (p q : P) : Fin 2 → Finset P := ![{p, q}, {p}]

/-- The two robots at `p` and `q` occupy the set `{p, q}`. -/
theorem points_twoRobots (p q : P) : points (PatternFormation.twoRobots p q) = {p, q} := by
  ext x
  simp [points, PatternFormation.twoRobots, Fin.exists_fin_two, eq_comm]

/-- The trivial run occupies, at time `t`, the pattern `t mod 2` of the trivial set sequence. -/
theorem points_trivialRun (p q : P) (t : ℕ) :
    points (trivialRun p q t) = trivialSetSequence p q ⟨t % 2, Nat.mod_lt t two_pos⟩ := by
  unfold trivialRun
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · simp only [h, ite_true, points_twoRobots]
    simp [trivialSetSequence]
  · simp only [h, one_ne_zero, ite_false, points_twoRobots]
    simp [trivialSetSequence]

/-- **The set goal is satisfiable** (with a contraction): the trivial run forms `⟨{p,q},{p}⟩`. -/
theorem goalSetDirect_satisfiable (p q : P) :
    GoalSetDirect (m := 2) two_pos (trivialRun p q) (trivialSetSequence p q) :=
  ⟨id, strictMono_id, fun i => by
    rw [id_eq, points_trivialRun]
    exact Formalization.Symmetricity.directSim_refl _⟩

/-- The set goal with reflections is satisfiable. -/
theorem goalSet_satisfiable (p q : P) :
    GoalSet (m := 2) two_pos (trivialRun p q) (trivialSetSequence p q) :=
  goalSetDirect_imp_goalSet _ (goalSetDirect_satisfiable p q)

end

end MobilityMatters.Survey.PatternSequences
