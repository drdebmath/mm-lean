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

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/UniversalPatternFormation/Models.lean`.
-/

/-!
# Universal pattern formation: the goal of the family, its measures and its defaults

The survey's family `universal-pattern-formation`
(`data/problems/universal-pattern-formation.json`) is the family of **mobile robots
in the plane** that must form **every** pattern, from **every** initial
configuration.  It is a *strengthening* of the sibling family `pattern-formation`:
pattern formation asks which patterns are formable from a given start, universal
pattern formation asks for all patterns from all starts -- which symmetry forbids
under FSYNC and SSYNC, but which sequential schedulers allow
([Flocchini2026Universal]).

The **robots** are points of the plane; they are **identical**, **silent** and
**oblivious** (nothing survives from one **Look–Compute–Move** cycle to the next;
[Suzuki1999Formation], §2), each of them has its own **local coordinate system**,
and the **scheduler** decides when each robot is **activated**.  The **pattern** is
a multiset of `n` points given to every robot in its own local coordinate system
in the reading `Goal` (the paper's pattern is a *set* of at most `n` points, read by
`GoalUPF` / `GoalUPFStar`, see the table below);
it is **formed** when the configuration is *similar* to it -- equal up to a
translation, a rotation, a uniform scaling and possibly a reflection.  Several
robots may start on the same point: such a point is a **multiplicity**.

The **scheduler** of the family is **sequential**: in each round exactly one robot
is activated, and every robot is activated again and again
([Flocchini2026Universal], §2.2).  Under a sequential scheduler the activated robot
is the only one that moves, so it can *split* a multiplicity -- the power that the
paper shows FSYNC does not have, even with a leader and strong multiplicity
detection ([Flocchini2026Universal], Theorem 1).

The **goal** of the family is the paper's predicate ([Flocchini2026Universal], §2.3):

> $\mathrm{UPF} \equiv \forall \hat P \subset \mathbb{R}^2,\ \forall n \ge |\hat P|,\
> \forall C \in (\mathbb{R}^2)^n,\ (C(0) = C) \Rightarrow \exists t \ge 0 :
> (Q(t) \in B(\hat P)) \wedge (\forall t' > t,\ C(t') = C(t))$

That is: from every initial configuration, the robots form the pattern and *no
longer move*.  The specification of the family in the repository is
`MobilityMatters.Specs.FormsEveryPattern` (`MobilityMatters/Specs/Plane.lean`,
tagged `-- problem: universal-pattern-formation`), which is the second half of the
predicate -- "the pattern is formed and kept" -- for a run given to every pattern;
this file adds the quantifier over the initial configurations, and the readings of
the goal that the paper distinguishes.

## The goals

The family has one goal in three readings; the readings differ in how much the goal
demands, and they are ordered.

| goal | statement | Lean |
|---|---|---|
| universal pattern formation | from every start, every pattern of `n` points is formed and kept | `Goal` (= `Specs.FormsEveryPattern`, quantified over the starts) |
| the same, read as termination | the robots form the pattern and **stop** there -- the paper's "and no longer move" | `GoalTerminating` |
| multiset patterns with `1 < F.card` | the multiset goal with more than one *element*; for `n ≥ 2` it equals `Goal` and does **not** exclude gathering | `GoalNonGathering` |
| **UPF** (the paper, §2.3 p.5) | from every start, every *set* pattern of `1` to `n` points is formed (several robots may share a point) and the robots stop | `GoalUPF` |
| **UPF\*** (the paper, §2.3 p.5) | the same for set patterns of `2` to `n` points; gathering is excluded | `GoalUPFStar` |

Audit #326 (23 Nov 2026): the paper's pattern is a **set** of points and the goal asks
the robots to stop; `Goal`, over multisets of exactly `n` points, is the paper's
*weighted* pattern formation (§7, p.22, strong multiplicity detection).  The survey's
row for the variant `sequential` (Theorems 2 and 3) is `GoalUPFStar`; no generated
model of the family exists yet, so the rows are not yet tied to it.

The goal of the **variant `sequential`** (the standard one) is the goal of the
family, `GoalSequential`: the **scheduler** is an assumption, not a goal, and what
changes from one scheduler to another is what the robots *may* do, not what they
*must* achieve.

The goal of **one instance** -- a start `s` and a pattern `F` -- is `InstanceGoal`;
the goal of the family quantifies over all the instances.  The condition
`c 0 = s` (the run *is* the execution from `C`) is the hypothesis of the paper's
predicate, and it is recorded separately, as `StartsAt`: it is a condition on the
*model* of the variant (the initial configuration of the execution), not on the
goal.

The readings are ordered: `GoalTerminating` implies `Goal` (`goalTerminating_imp_goal`),
and `Goal` implies `GoalNonGathering` (`goal_imp_goalNonGathering`); conversely
`GoalNonGathering` implies `Goal` as soon as there are two robots or more
(`goalNonGathering_imp_goal`), because then every pattern of `n` points has more
than one point.  The exclusion of the single point is not a technicality: gathering
is **unsolvable** under a sequential scheduler without **weak multiplicity
detection** ([Flocchini2026Universal], Theorem 4) and **solvable** with it
(Theorem 5); weak multiplicity detection -- a robot sees whether a point holds one
robot or more than one, but not how many -- is the capability that gathering needs
in general ([Prencipe2007Impossibility]).

## The measures

* **Time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done; 'finite'
  when only solvability is known" (`universal-pattern-formation.json`, `measures`).
  Under the sequential scheduler a **round** is the activation of one robot, so the
  round measure is `FormationTime`, the first round at which the configuration is
  similar to the pattern; the **stop time** `StopTime` is the round at which the
  robots have reached their final positions, and it is the round at which the task
  is *done*, since the goal asks the robots to form the pattern and no longer move.
  The paper measures the time of its algorithms in **epochs** ([Flocchini2026Universal],
  §2.2: an epoch ends when every robot has been activated once); under a sequential
  scheduler an epoch lasts `n` rounds, and `EpochTime` reads the round measure
  through an epoch index.  The survey records the time of the best result as
  "finite" and the optimality of the time as *unknown* ("Time not analysed"), so no
  bound is claimed here; the bounds of the paper (Theorem 2:
  $2(n+1)\lceil \rho/\delta \rceil + 2$ epochs, Theorem 3:
  $2(n-2)\lceil |q_1 q_2|/\delta \rceil + 2$ epochs) are statements about the
  *algorithm*, and belong to the model layer.
* **Colours**: "colours of the light per robot (0 for oblivious robots)".  It is the
  measure of the sibling family `pattern-formation`
  (`MobilityMatters.Survey.PatternFormation.Colours`), which reads the light model
  of the plane: the robots of this family are **oblivious** (`Plane.OBLOT`), so the
  measure is `0`.

## The variants of the family, and the Lean component of each assumption

The second column is what the survey's data records for the variant
(`data/problems/universal-pattern-formation.json`); the axes the variant does not
mention take the value of the **defaults** below.  The last column gives, for every
axis, the Lean component that realises the value: an existing definition of
`Common`, `Plane` or `Specs`, or PENDING with the layer file it will come from.
The parameters that a component needs are written next to it:
`Plane.NonRigidMove` needs the minimum move `δ > 0`.

| variant | assumptions (JSON) | Lean component or PENDING (with the layer file) |
|---|---|---|
| `sequential` (the **standard** variant) | body=point; visibility=unlimited; opacity=transparent; faults=none; scheduler=sequential | goal `Goal` (= `GoalSequential`); body=point→`Plane.PointConfig`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; scheduler=sequential→`Schedule.IsSequential`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; measures `FormationTime`, `EpochTime`, `Colours`; defaults `defaultAssumptions`; the **assembler** of the plane → **PENDING** `MobilityMatters/Assemble/Plane.lean`; the **model** → **PENDING** `MobilityMatters/Survey/UniversalPatternFormation/Sequential.lean` |

The JSON records only the axes that a variant fixes; the ones in brackets come from
the paper the variant cites, and are the level-0 values of the axes of the plane
model: `memory = oblivious`, `frames = none`, `movement = non-rigid`,
`multiplicity = none`, `algorithm = deterministic` and `ids = anonymous`.  The
family **ignores no axis** (`ignore_axes` is empty): every axis is either recorded
by the variant or fixed by the defaults.

Three components of the family are still missing, and are marked **PENDING**:

* the **assembler** of the plane model -- the `assemble` of `DESIGN.md`, §"Layer 2",
  which turns the values of the axes into a `Formalization.Model` -- is **PENDING**
  (`MobilityMatters/Assemble/Plane.lean`); the assembler of the *search* model is
  the only one that exists (`MobilityMatters/Assemble/Search.lean`);
* the **epoch index** of a sequential execution -- the round at which each epoch
  ends, an epoch being one activation of every robot -- is **PENDING** (the model
  layer: the engine of `Common/Round.lean` leaves the relation between a schedule
  and the rounds it induces to the domain layer);
* the **smallest enclosing circle** of a configuration, which the paper's algorithm
  scales the pattern by ([Flocchini2026Universal], §3.3), is **PENDING** (the model
  layer: the goal layer does not need it).

The **Look–Compute–Move system of the plane** is `Plane.planeSystem`
(`MobilityMatters/Plane/LCM.lean`); the goal of the family is stated here over the
generic engine of `Common/Round.lean`, and the plane's executions are read off with
`ExecGoal`.

## What is proved here

* the goal of the family **is** the specification `Specs.FormsEveryPattern`,
  quantified over the initial configurations, and it is the temporal goal of
  `Common.Goals` "from some round on the configuration is similar to the pattern"
  (`formsPattern_iff_eventuallyForever`);
* the readings are ordered (`goalTerminating_imp_goal`,
  `goal_imp_goalNonGathering`, `goalNonGathering_imp_goal`,
  `goalTerminating_imp_goalNonGathering`), and the goal of the variant `sequential`
  is the goal of the family (`goalSequential_iff`);
* the goal of the family gives the goal of every instance
  (`goal_imp_instanceGoal`);
* the measures are the first success (`formationTime_spec`, `formationTime_le`) and
  the first round at which every robot is at its final position (`stopTime_spec`,
  `stopTime_eq_zero`); the colour measure is `0` for the oblivious robots of the
  family (`colours_oblivious`);
* **non-vacuity**: the goal of every instance is met by a trivial instance --
  the `n` robots that stand at one point form the pattern of the `n` copies of that
  point (`instanceGoal_satisfiable`, `instanceGoalTerminating_satisfiable`,
  `instanceGoalNonGathering_satisfiable`, `instanceGoal_twoRobots`);
* **non-triviality**: the goal of the family is not met by every family of runs
  (`goal_not_trivial`, `goalTerminating_not_trivial`,
  `goalNonGathering_not_trivial`): the robots that all stand at one point never
  form the pattern of two distinct points; and the same holds for the goal of one
  instance (`instanceGoal_not_trivial`, `instanceGoalTerminating_not_trivial`,
  `instanceGoalNonGathering_not_trivial`).

* **the paper's goal over set patterns** (audit #326): `Occupied`, `SimilarToSet`,
  `GoalUPF`, `GoalUPFStar` and their instance forms; `goalUPF_imp_goalUPFStar`;
  sanity S1 `instanceGoalUPFStar_satisfiable` (two robots at distinct points form
  `{p, q}` and stop), `instanceGoalUPF_gathering`, and S2
  `instanceGoalUPFStar_not_trivial`, `goalUPFStar_not_trivial`,
  `goalUPF_not_trivial` (robots at one point never form `{p, q}`).

The survey's results themselves -- that universal pattern formation is solvable
under a sequential scheduler ([Flocchini2026Universal], Theorems 2 and 3), that it
is unsolvable under FSYNC even with a leader and strong multiplicity detection
(Theorem 1), and that gathering under a sequential scheduler needs weak
multiplicity detection (Theorems 4 and 5) -- are **not** proved here: they are
statements about *algorithms*, and the models of the variants, with their
schedules, their frames and their snapshots, are built in the layer above this one
(`MobilityMatters/Survey/UniversalPatternFormation/<Variant>.lean`).

[Flocchini2026Universal]: https://doi.org/10.1007/s00446-026-00504-3
[Suzuki1999Formation]: https://doi.org/10.1137/S009753979628292X
[Prencipe2007Impossibility]: https://doi.org/10.1016/j.tcs.2007.04.023
-/

namespace MobilityMatters.Survey.UniversalPatternFormation

open MobilityMatters.Common (System Algorithm Execution Configuration)
open MobilityMatters.Goals (FirstTime EventuallyForever constRun)
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Survey

variable {n : ℕ}

/-! ## The runs -/

/-- A **family of runs** of the family: one run for every initial configuration
and every pattern.  The first argument is the initial configuration (the *start*),
the second the **pattern** the robots are given, the third the round. -/
abbrev Runs (n : ℕ) : Type := Config n → Multiset P → ℕ → Config n

/-! ## The goal of the family -/

/-- **The goal of the family `universal-pattern-formation`**: from every initial
configuration, the robots form every pattern of `n` points and keep it.

This is the specification of the family, `MobilityMatters.Specs.FormsEveryPattern`
(`MobilityMatters/Specs/Plane.lean`, tagged
`-- problem: universal-pattern-formation`), read on a family of runs and quantified
over the initial configurations: the paper's predicate is
"$\forall \hat P$, $\forall n \ge |\hat P|$, $\forall C$, $(C(0) = C) \Rightarrow
\exists t \ge 0 : (Q(t) \in B(\hat P)) \wedge (\forall t' > t,\ C(t') = C(t))$"
([Flocchini2026Universal], §2.3).  The condition `C(0) = C` is the hypothesis of
that predicate, and it is recorded separately, as `StartsAt`.

For a family `runs : Runs n`, `Goal runs` says that for every `start : Config n`,
`Specs.FormsEveryPattern (runs start)` holds. That is, for every pattern
`F : Multiset P` with `F.card = n`, the run `runs start F` satisfies
`Specs.FormsPattern`: from some round `T` onward, its configuration is `SimilarTo`
`F`. No hypothesis on `runs` is stated here; in particular, `Goal` does not by itself
say `(runs start F) 0 = start` — that starting condition is `StartsAt`. -/
--
-- Audit #326: this is the paper's *weighted* pattern formation (§7, p.22): the pattern
-- is a multiset of exactly `n` points, with multiplicities, and is only kept, not
-- necessarily with the robots stopped.  The paper's UPF and UPF* over set patterns are
-- `GoalUPF` and `GoalUPFStar` below.
-- problem: universal-pattern-formation
def Goal (runs : Runs n) : Prop :=
  ∀ start : Config n, Specs.FormsEveryPattern (runs start)

/-- **The goal of the variant `sequential`** of the family (the **standard**
variant, `data/problems/universal-pattern-formation.json`): the goal of the family.
The **scheduler** is an assumption, not a goal: what the robots must achieve does
not depend on it, and what changes from one scheduler to another is what they *may*
do.

`GoalSequential runs` is definitionally `Goal runs`: for every `start : Config n`,
`Specs.FormsEveryPattern (runs start)` holds, i.e. for every `F : Multiset P` with
`F.card = n`, the run `runs start F` eventually stays `SimilarTo` `F`. The sequential
scheduler is an assumption about the model, not a hypothesis of this goal; no
hypothesis on `runs` beyond what `Goal` states is added. -/
-- problem: universal-pattern-formation
def GoalSequential (runs : Runs n) : Prop :=
  Goal runs

/-- The goal of the variant `sequential` is the goal of the family. -/
theorem goalSequential_iff (runs : Runs n) : GoalSequential runs ↔ Goal runs := Iff.rfl

/-- The **goal of one instance**: the run that starts at `s` forms the pattern `F`
and keeps it.  The condition `c 0 = s` is the hypothesis of the paper's predicate
-- the run *is* the execution from the configuration `C` -- and the rest is its
conclusion. -/
def InstanceGoal (s : Config n) (F : Multiset P) (c : ℕ → Config n) : Prop :=
  c 0 = s ∧ Specs.FormsPattern c F

/-- The family of runs **starts where it is said to**: the run for the start `s` and
the pattern `F` begins in the configuration `s`.  This is the hypothesis of the
paper's predicate; it is a condition on the *model* of the variant -- the initial
configuration of the execution -- and not on the goal. -/
def StartsAt (runs : Runs n) : Prop :=
  ∀ start : Config n, ∀ F : Multiset P, (runs start F) 0 = start

/-- **The goal of the family gives the goal of every instance**: from every start,
the run for that start and that pattern forms the pattern and keeps it. -/
theorem goal_imp_instanceGoal {runs : Runs n} (h : Goal runs) (hs : StartsAt runs)
    (start : Config n) (F : Multiset P) (hF : F.card = n) :
    InstanceGoal start F (runs start F) := by
  refine ⟨hs start F, h start F hF⟩

/-- The goal of the family, read in the temporal vocabulary of `Common/Goals.lean`:
"from some round on, the configuration is similar to the pattern". -/
theorem formsPattern_iff_eventuallyForever {c : ℕ → Config n} {F : Multiset P} :
    Specs.FormsPattern c F ↔ EventuallyForever c (fun cfg => SimilarTo cfg F) :=
  Iff.rfl

/-! ## The readings of the goal -/

/-- **The goal read as termination**: the robots form the pattern and **stop**
there -- the paper's "and no longer move" ([Flocchini2026Universal], §2.3).  The
robots stand still from some round on, and the configuration they stand in is
similar to the pattern.

`GoalTerminating runs` says that for every `start : Config n` and every `F : Multiset P`
with `F.card = n`, there is a round `T` such that `(runs start F) t = (runs start F) T`
for all `t ≥ T` and `SimilarTo ((runs start F) T) F`. Thus the run both reaches a
configuration similar to `F` and is constant from `T` onward, whereas `Goal` requires
only eventual similarity through `Specs.FormsPattern`. -/
-- problem: universal-pattern-formation
def GoalTerminating (runs : Runs n) : Prop :=
  ∀ start : Config n, ∀ F : Multiset P, F.card = n →
    ∃ T, (∀ t ≥ T, (runs start F) t = (runs start F) T) ∧
      SimilarTo ((runs start F) T) F

/-- The **goal of one instance, read as termination**: the run that starts at `s`
forms the pattern `F` and stops there. -/
def InstanceGoalTerminating (s : Config n) (F : Multiset P) (c : ℕ → Config n) : Prop :=
  c 0 = s ∧ ∃ T, (∀ t ≥ T, c t = c T) ∧ SimilarTo (c T) F

/-- **The goal read as termination implies the goal of the family**: a run that
stops at the pattern keeps the pattern. -/
theorem goalTerminating_imp_goal {runs : Runs n} (h : GoalTerminating runs) :
    Goal runs := by
  intro start F hF
  obtain ⟨T, hT, hsim⟩ := h start F hF
  refine ⟨T, fun t ht => ?_⟩
  rw [hT t ht]
  exact hsim

/-- The goal read as termination gives the goal of every instance, read as
termination. -/
theorem goalTerminating_imp_instanceGoalTerminating {runs : Runs n}
    (h : GoalTerminating runs) (hs : StartsAt runs) (start : Config n) (F : Multiset P)
    (hF : F.card = n) : InstanceGoalTerminating start F (runs start F) := by
  refine ⟨hs start F, ?_⟩
  obtain ⟨T, hT, hsim⟩ := h start F hF
  exact ⟨T, hT, hsim⟩

/-- **The multiset goal restricted to patterns of more than one element** (`1 < F.card`).

Caution (audit #326): since `F.card = n`, the condition `1 < F.card` excludes nothing
as soon as `n ≥ 2` (`goalNonGathering_imp_goal`); in particular it does **not**
exclude the gathering pattern `replicate n p`, which has a single *point*.  It is
therefore **not** the paper's `UPF*` ([Flocchini2026Universal], §2.3, p.5, where
gathering is excluded because it is unsolvable under a sequential scheduler without
weak multiplicity detection, Theorem 4, and solvable with it, Theorem 5).  The
paper's `UPF*` is `GoalUPFStar` below, over set patterns.

`GoalNonGathering runs` says that for every `start : Config n` and every `F : Multiset P`
with `F.card = n` and `1 < F.card`, `Specs.FormsPattern ((runs start) F) F` holds: the
run eventually stays `SimilarTo` `F`. The hypothesis `1 < F.card` counts elements of
the multiset `F`, not distinct points, so for `n ≥ 2` it admits the gathering pattern
`Multiset.replicate n p`; it therefore does not exclude gathering and is not
`GoalUPFStar`. -/
-- problem: universal-pattern-formation
def GoalNonGathering (runs : Runs n) : Prop :=
  ∀ start : Config n, ∀ F : Multiset P, F.card = n → 1 < F.card →
    Specs.FormsPattern ((runs start) F) F

/-- The **goal of one instance**, with the condition `1 < F.card` on the multiset
pattern.  Caution (audit #326): `1 < F.card` counts elements, not points, so the
gathering pattern `replicate n p` with `n ≥ 2` is admitted; the paper's instance goal
of `UPF*` is `InstanceGoalUPFStar`. -/
def InstanceGoalNonGathering (s : Config n) (F : Multiset P) (c : ℕ → Config n) : Prop :=
  c 0 = s ∧ 1 < F.card ∧ Specs.FormsPattern c F

/-- **The goal of the family implies the goal of the case `UPF*`**: forming every
pattern is forming, in particular, every pattern with more than one point. -/
theorem goal_imp_goalNonGathering {runs : Runs n} (h : Goal runs) :
    GoalNonGathering runs := by
  intro start F hF hF1
  exact h start F hF

/-- **`GoalNonGathering` implies the goal of the family** as soon as there are two
robots or more: then every multiset pattern of `n` elements has more than one
element, and nothing is excluded -- which is why `GoalNonGathering` is not `UPF*`. -/
theorem goalNonGathering_imp_goal {runs : Runs n} (hn : 2 ≤ n)
    (h : GoalNonGathering runs) : Goal runs := by
  intro start F hF
  have hF1 : 1 < F.card := by omega
  exact h start F hF hF1

/-- The goal read as termination implies the goal of the case `UPF*`: forming the
pattern and stopping there is forming it. -/
theorem goalTerminating_imp_goalNonGathering {runs : Runs n}
    (h : GoalTerminating runs) : GoalNonGathering runs :=
  goal_imp_goalNonGathering (goalTerminating_imp_goal h)

/-! ## The paper's goal: patterns as sets of points

The paper's pattern is "a set of distinct points" $\hat P$, formed at round `t` when
the set $Q(t)$ of the occupied points is similar to it, $Q(t) \in B(\hat P)$, for every
$n \ge |\hat P|$ ([Flocchini2026Universal], §2.3, p.5): the robots may end with several
of them on one point, and the pattern prescribes no multiplicity.  `UPF*` is the case
$|\hat P| > 1$ (p.5); the case $|\hat P| = 1$ is gathering (Theorems 4 and 5).  The
goal `Goal` above, over multisets of exactly `n` points, is the paper's *weighted*
pattern formation (§7, p.22), which needs strong multiplicity detection; the survey's
row for the variant `sequential` (Theorems 2 and 3) is `GoalUPFStar` below. -/

/-- The **occupied points** of a configuration, the paper's $Q(t)$: the set (not the
multiset) of the positions of the robots. -/
noncomputable def Occupied (c : Config n) : Finset P := Finset.univ.image c

/-- The configuration **forms the set pattern** `S`, the paper's $Q(t) \in B(\hat P)$
([Flocchini2026Universal], §2.3): the occupied points are the image of `S` under a
similarity. -/
def SimilarToSet (c : Config n) (S : Finset P) : Prop :=
  ∃ σ, IsSimilarity σ ∧ Occupied c = S.image σ

/-- A **family of runs** for set patterns: one run for every start and every pattern
given as a finite set of points. -/
abbrev SetRuns (n : ℕ) : Type := Config n → Finset P → ℕ → Config n

/-- **UPF** ([Flocchini2026Universal], §2.3, p.5): from every start, for every set
pattern of at most `n` points (gathering, `S.card = 1`, included), the robots form the
pattern and **no longer move**.

`GoalUPF runs` says that for every `start : Config n` and every set pattern
`S : Finset P` with `0 < S.card` and `S.card ≤ n`, there is a round `T` such that
`(runs start S) t = (runs start S) T` for all `t ≥ T` and
`SimilarToSet ((runs start S) T) S`. The hypothesis `0 < S.card` excludes the empty
pattern, while `S.card = 1` (gathering) is included; `SimilarToSet` concerns the
occupied points `Occupied` of the configuration, so no multiplicity of `S` is prescribed. -/
-- problem: universal-pattern-formation
def GoalUPF (runs : SetRuns n) : Prop :=
  ∀ start : Config n, ∀ S : Finset P, 0 < S.card → S.card ≤ n →
    ∃ T, (∀ t ≥ T, (runs start S) t = (runs start S) T) ∧ SimilarToSet ((runs start S) T) S

/-- **UPF\*** ([Flocchini2026Universal], §2.3, p.5, the case $|\hat P| > 1$): from
every start, for every set pattern of `2` to `n` points, the robots form the pattern
and no longer move.  This is the goal of the survey's best result for the variant
`sequential` (Theorems 2 and 3).

`GoalUPFStar runs` says that for every `start : Config n` and every set pattern
`S : Finset P` with `1 < S.card` and `S.card ≤ n`, there is a round `T` such that
`(runs start S) t = (runs start S) T` for all `t ≥ T` and
`SimilarToSet ((runs start S) T) S`. The hypothesis `1 < S.card` excludes the singleton
pattern `S.card = 1`, i.e. gathering, leaving set patterns of `2` to `n` points; as in
`GoalUPF`, `SimilarToSet` is about the occupied points `Occupied`, not about
multiplicities. -/
-- problem: universal-pattern-formation
def GoalUPFStar (runs : SetRuns n) : Prop :=
  ∀ start : Config n, ∀ S : Finset P, 1 < S.card → S.card ≤ n →
    ∃ T, (∀ t ≥ T, (runs start S) t = (runs start S) T) ∧ SimilarToSet ((runs start S) T) S

/-- The goal of one instance of **UPF**: the run starts at `s`, the set pattern `S`
has between `1` and `n` points, and the run stops at a configuration that forms it. -/
def InstanceGoalUPF (s : Config n) (S : Finset P) (c : ℕ → Config n) : Prop :=
  c 0 = s ∧ 0 < S.card ∧ S.card ≤ n ∧ ∃ T, (∀ t ≥ T, c t = c T) ∧ SimilarToSet (c T) S

/-- The goal of one instance of **UPF\***: as `InstanceGoalUPF`, with `S` of more
than one point. -/
def InstanceGoalUPFStar (s : Config n) (S : Finset P) (c : ℕ → Config n) : Prop :=
  c 0 = s ∧ 1 < S.card ∧ S.card ≤ n ∧ ∃ T, (∀ t ≥ T, c t = c T) ∧ SimilarToSet (c T) S

/-- The family of set runs starts where it is said to (the hypothesis $C(0) = C$). -/
def StartsAtSet (runs : SetRuns n) : Prop :=
  ∀ start : Config n, ∀ S : Finset P, (runs start S) 0 = start

/-- UPF implies UPF\*. -/
theorem goalUPF_imp_goalUPFStar {runs : SetRuns n} (h : GoalUPF runs) : GoalUPFStar runs :=
  fun start S h1 hn => h start S (by omega) hn

/-- An instance of UPF\* is an instance of UPF. -/
theorem instanceGoalUPFStar_imp_instanceGoalUPF {s : Config n} {S : Finset P}
    {c : ℕ → Config n} (h : InstanceGoalUPFStar s S c) : InstanceGoalUPF s S c :=
  ⟨h.1, lt_trans Nat.zero_lt_one h.2.1, h.2.2⟩

/-- UPF\* gives the goal of every instance of UPF\*. -/
theorem goalUPFStar_imp_instanceGoalUPFStar {runs : SetRuns n} (h : GoalUPFStar runs)
    (hs : StartsAtSet runs) (start : Config n) (S : Finset P) (h1 : 1 < S.card)
    (hn : S.card ≤ n) : InstanceGoalUPFStar start S (runs start S) :=
  ⟨hs start S, h1, hn, h start S h1 hn⟩

/-- UPF gives the goal of every instance of UPF. -/
theorem goalUPF_imp_instanceGoalUPF {runs : SetRuns n} (h : GoalUPF runs)
    (hs : StartsAtSet runs) (start : Config n) (S : Finset P) (h0 : 0 < S.card)
    (hn : S.card ≤ n) : InstanceGoalUPF start S (runs start S) :=
  ⟨hs start S, h0, hn, h start S h0 hn⟩

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- **The goal of the family, read on the executions of the Look–Compute–Move
engine**: for every initial configuration and every pattern, the execution forms
the pattern and keeps it.  The hypothesis `hpos` says that the positions of the
system are points of the plane; for the plane's own system (`Plane.planeSystem`,
in `Plane/LCM.lean`) it holds by definition, and the goal layer does not depend on
that file. -/
def ExecGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (execs : Config n → Multiset P → Execution sys alg) (hpos : sys.Pos = P) : Prop :=
  ∀ start : Config n, ∀ F : Multiset P, F.card = n →
    Specs.FormsEveryPattern
      (fun F => fun t i => Eq.mpr hpos.symm
        (PatternFormation.Execution.positions (execs start F) t i))

/-! ## The measures -/

/-- The **formation time** of the run for the start `start` and the pattern `F`:
the first round in which the configuration is similar to `F`.  This is the survey's
`time` measure, read in **rounds**: under a sequential scheduler a round is the
activation of one robot. -/
noncomputable abbrev FormationTime {n : ℕ} (runs : Runs n) (start : Config n) (F : Multiset P)
    (h : ∃ t, SimilarTo ((runs start F) t) F) : ℕ :=
  PatternFormation.FormationTime (runs start F) F h

/-- In the round of the **formation time** the configuration is similar to the
pattern. -/
theorem formationTime_spec {n : ℕ} {runs : Runs n} {start : Config n} {F : Multiset P}
    {h : ∃ t, SimilarTo ((runs start F) t) F} :
    SimilarTo ((runs start F) (FormationTime runs start F h)) F :=
  PatternFormation.formationTime_spec (h := h)

/-- The **formation time** is the least round in which the configuration is similar
to the pattern. -/
theorem formationTime_le {n : ℕ} {runs : Runs n} {start : Config n} {F : Multiset P}
    {h : ∃ t, SimilarTo ((runs start F) t) F} {t : ℕ}
    (ht : SimilarTo ((runs start F) t) F) : FormationTime runs start F h ≤ t :=
  PatternFormation.formationTime_le (h := h) ht

/-- The **stop time** of a run whose final configuration is `final`: the first round
in which every robot is at its final position.  Under the paper's goal the task is
done when the robots have formed the pattern *and no longer move*, so the stop time
is the round at which the task is done. -/
noncomputable abbrev StopTime {n : ℕ} (c : ℕ → Config n) (final : Config n)
    (h : ∃ t, ∀ i, c t i = final i) : ℕ :=
  Measures.firstTime (P := fun cfg : Config n => ∀ i, cfg i = final i) (c := c) h

/-- In the round of the **stop time** every robot is at its final position. -/
theorem stopTime_spec {n : ℕ} {c : ℕ → Config n} {final : Config n}
    {h : ∃ t, ∀ i, c t i = final i} (i : Fin n) :
    c (StopTime c final h) i = final i :=
  Measures.firstTime_spec (P := fun cfg : Config n => ∀ i, cfg i = final i) (c := c) (h := h) i

/-- The **stop time** of a run whose robots are already at their final positions in
round `0` is `0`. -/
theorem stopTime_eq_zero {n : ℕ} {c : ℕ → Config n} {final : Config n}
    {h : ∃ t, ∀ i, c t i = final i} (h0 : ∀ i, c 0 i = final i) :
    StopTime c final h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := fun cfg : Config n => ∀ i, cfg i = final i)
    (c := c) (h := h)).2 h0

/-- The **epoch time**: the number of **epochs** the algorithm needs.  The paper
measures the time of its algorithms in epochs ([Flocchini2026Universal], §2.2: an
epoch ends as soon as all the robots have been activated and have completed their
Look–Compute–Move cycle); under a sequential scheduler, where one round activates
one robot, an epoch lasts `n` rounds.  The epoch index `ep` is read through
`PatternFormation.EpochIndex`. -/
noncomputable abbrev EpochTime {n : ℕ} (runs : Runs n) (start : Config n) (F : Multiset P)
    (h : ∃ t, SimilarTo ((runs start F) t) F) (ep : ℕ → ℕ) : ℕ :=
  Measures.epochTime ep (P := fun cfg : Config n => SimilarTo cfg F) (c := runs start F) h

/-- The **colours** measure of the family: the number of colours of the light that
each robot carries.  It is the measure of the sibling family `pattern-formation`
(`MobilityMatters.Survey.PatternFormation.Colours`), which reads the light model
of the plane: the robots of this family are **oblivious** (`Plane.OBLOT`), and the
survey counts no colour for an oblivious robot. -/
abbrev Colours := PatternFormation.Colours

/-- The robots of the family are **oblivious**: they carry no light at all, and
the colour measure is `0`. -/
theorem colours_oblivious (c : ℕ) : Colours OBLOT c = 0 :=
  PatternFormation.colours_oblivious c

/-! ## The defaults of the family -/

/-- The **default assumptions** of the family `universal-pattern-formation`: the
survey's `standard` values -- those of the variant `sequential`, which the survey
marks `standard` -- together with the value of each axis that the variant does not
record.  Those are the level-0 values of the axes of the plane model:
`memory = oblivious`, `frames = none`, `movement = non-rigid`,
`multiplicity = none`, `algorithm = deterministic` and `ids = anonymous`. -/
def defaultAssumptions : Formalization.Assumptions :=
  [("body", "point"), ("visibility", "unlimited"), ("opacity", "transparent"),
    ("faults", "none"), ("scheduler", "sequential"), ("memory", "oblivious"),
    ("frames", "none"), ("movement", "non-rigid"), ("multiplicity", "none"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **ignored axes** of the family: it ignores none.  Every axis of the plane
model is either recorded by the variant `sequential` or fixed by the defaults above
(`data/problems/universal-pattern-formation.json`, `ignore_axes`). -/
def ignoredAxes : Formalization.Assumptions := []

/-- The defaults contain every assumption the survey records for the standard
variant, and fix the axes the variant leaves out. -/
theorem defaultAssumptions_contains :
    ("body", "point") ∈ defaultAssumptions ∧
      ("visibility", "unlimited") ∈ defaultAssumptions ∧
      ("opacity", "transparent") ∈ defaultAssumptions ∧
      ("faults", "none") ∈ defaultAssumptions ∧
      ("scheduler", "sequential") ∈ defaultAssumptions ∧
      ("memory", "oblivious") ∈ defaultAssumptions ∧
      ("frames", "none") ∈ defaultAssumptions ∧
      ("movement", "non-rigid") ∈ defaultAssumptions ∧
      ("multiplicity", "none") ∈ defaultAssumptions ∧
      ("algorithm", "deterministic") ∈ defaultAssumptions ∧
      ("ids", "anonymous") ∈ defaultAssumptions := by
  simp [defaultAssumptions]

/-- The family ignores no axis. -/
theorem ignoredAxes_empty : ignoredAxes = [] := rfl

/-! ## The trivial instances -/

/-- The **trivial instance** of the family: all the `n` robots stand at one and the
same point `p` of the plane -- a configuration with a single point of multiplicity
-- and the pattern is the `n` copies of `p`, which is the configuration itself. -/
def allAt (p : P) : Config n := fun _ => p

/-- The **trivial pattern**: the `n` copies of one point `p`. -/
def trivialPattern (p : P) (n : ℕ) : Multiset P := Multiset.replicate n p

/-- The run in which every robot stands at `p` for ever. -/
def stayAt (p : P) : ℕ → Config n := fun _ _ => p

/-- The multiset of the positions of the `n` robots that all stand at `p` is the
`n` copies of `p`. -/
theorem strongSnapshot_allAt {n : ℕ} (p : P) :
    strongSnapshot (allAt p : Config n) = Multiset.replicate n p := by
  have hmap : (Finset.univ : Finset (Fin n)).val.map (fun _ => p)
      = Multiset.replicate ((Finset.univ : Finset (Fin n)).val.card) p :=
    Multiset.map_const' _ _
  have hcard : ((Finset.univ : Finset (Fin n)).val.card) = n := by simp
  show strongSnapshot (fun _ => p) = Multiset.replicate n p
  rw [strongSnapshot, hmap, hcard]

/-- The `n` robots that all stand at `p` form the pattern of the `n` copies of `p`:
the identity is the similarity that does it. -/
theorem similar_allAt {n : ℕ} (p : P) : SimilarTo (allAt p : Config n) (trivialPattern p n) :=
  ⟨id, ⟨1, by norm_num, by intro x y; simp⟩, by
    rw [strongSnapshot_allAt, trivialPattern, Multiset.map_replicate]
    simp⟩

/-! ## Sanity: the goals can be met -/

/-- **The goal of an instance is satisfiable**: the `n` robots that stand at one
point form the pattern of the `n` copies of that point, and keep it. -/
theorem instanceGoal_satisfiable {n : ℕ} (p : P) :
    InstanceGoal (allAt p : Config n) (trivialPattern p n) (stayAt p : ℕ → Config n) := by
  refine ⟨rfl, ⟨0, fun _ _ => ?_⟩⟩
  exact similar_allAt p

/-- **The goal of an instance, read as termination, is satisfiable**: the same
trivial instance -- the robots stand still at the pattern from the start. -/
theorem instanceGoalTerminating_satisfiable {n : ℕ} (p : P) :
    InstanceGoalTerminating (allAt p : Config n) (trivialPattern p n) (stayAt p : ℕ → Config n) := by
  refine ⟨rfl, ⟨0, fun _ _ => rfl, ?_⟩⟩
  exact similar_allAt p

/-- **The instance goal `InstanceGoalNonGathering` is satisfiable** by the trivial
instance (a pattern of `n ≥ 2` copies of one point -- the gathering pattern, which
this multiset reading does not exclude; see `InstanceGoalUPFStar` for the paper's
`UPF*`). -/
theorem instanceGoalNonGathering_satisfiable {n : ℕ} (p : P) (hn : 2 ≤ n) :
    InstanceGoalNonGathering (allAt p : Config n) (trivialPattern p n)
      (stayAt p : ℕ → Config n) := by
  refine ⟨rfl, ?_, ⟨0, fun _ _ => ?_⟩⟩
  · simp [trivialPattern]
    omega
  · exact similar_allAt p

/-- **The goal of an instance is satisfiable on a non-degenerate instance**: the
two robots at `p` and at `q` form the pattern `{p, q}` and keep it. -/
theorem instanceGoal_twoRobots {p q : P} :
    InstanceGoal (n := 2) (PatternFormation.twoRobots p q) (p ::ₘ q ::ₘ 0)
      (constRun (PatternFormation.twoRobots p q)) :=
  ⟨rfl, ⟨0, fun _ _ => PatternFormation.similar_twoRobots⟩⟩

/-! ## Sanity: the goals are not trivial -/

/-- **The goal of the family is not met by every family of runs**: the runs in
which every robot stands at one and the same point never form the pattern of two
distinct points, because a similarity scales the distance between the two points
by a positive factor. -/
theorem goal_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ Goal (n := 2) (fun _ _ _ => fun _ => p) := by
  intro h
  have hF : (p ::ₘ q ::ₘ 0).card = 2 := by simp
  have h' := h (fun _ => p) (p ::ₘ q ::ₘ 0) hF
  obtain ⟨T, hT⟩ := h'
  exact PatternFormation.not_similar_const hpq (hT T le_rfl)

/-- **The goal of the family, read as termination, is not met by every family of
runs**: the same family of runs does not stop at the pattern of two distinct
points. -/
theorem goalTerminating_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ GoalTerminating (n := 2) (fun _ _ _ => fun _ => p) := by
  intro h
  have hF : (p ::ₘ q ::ₘ 0).card = 2 := by simp
  obtain ⟨T, hT⟩ := h (fun _ => p) (p ::ₘ q ::ₘ 0) hF
  exact PatternFormation.not_similar_const hpq hT.2

/-- **The goal of the family in the case `UPF*` is not met by every family of
runs**: the pattern `{p, q}` has more than one point, and the same family of runs
does not form it. -/
theorem goalNonGathering_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ GoalNonGathering (n := 2) (fun _ _ _ => fun _ => p) := by
  intro h
  have hF : (p ::ₘ q ::ₘ 0).card = 2 := by simp
  have hF1 : 1 < (p ::ₘ q ::ₘ 0).card := by simp
  have h' := h (fun _ => p) (p ::ₘ q ::ₘ 0) hF hF1
  obtain ⟨T, hT⟩ := h'
  exact PatternFormation.not_similar_const hpq (hT T le_rfl)

/-- **The goal of an instance is not trivial**: the two robots that stand at one
point never form the pattern of two distinct points. -/
theorem instanceGoal_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ InstanceGoal (n := 2) (allAt p : Config 2) (p ::ₘ q ::ₘ 0) (stayAt p : ℕ → Config 2) := by
  rintro ⟨-, h⟩
  obtain ⟨T, hT⟩ := h
  exact PatternFormation.not_similar_const hpq (hT T le_rfl)

/-- **The goal of an instance, read as termination, is not trivial**: the same two
robots never stop at the pattern of two distinct points. -/
theorem instanceGoalTerminating_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ InstanceGoalTerminating (n := 2) (allAt p : Config 2) (p ::ₘ q ::ₘ 0)
      (stayAt p : ℕ → Config 2) := by
  rintro ⟨-, h⟩
  obtain ⟨T, hT⟩ := h
  exact PatternFormation.not_similar_const hpq hT.2

/-- **The goal of an instance of the case `UPF*` is not trivial**: the pattern
`{p, q}` has more than one point, and the same two robots never form it. -/
theorem instanceGoalNonGathering_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ InstanceGoalNonGathering (n := 2) (allAt p : Config 2) (p ::ₘ q ::ₘ 0)
      (stayAt p : ℕ → Config 2) := by
  rintro ⟨-, -, h⟩
  obtain ⟨T, hT⟩ := h
  exact PatternFormation.not_similar_const hpq (hT T le_rfl)

/-! ## Sanity: the goals on set patterns -/

/-- A similarity is injective (its ratio is positive). -/
theorem isSimilarity_injective {σ : P → P} (h : IsSimilarity σ) : Function.Injective σ := by
  obtain ⟨r, hr, hd⟩ := h
  intro x y hxy
  have h0 : r * dist x y = 0 := by rw [← hd, hxy, dist_self]
  have : dist x y = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hr.ne'
    · exact h
  exact dist_eq_zero.1 this

/-- A configuration that forms the set pattern `S` occupies exactly `S.card` points. -/
theorem similarToSet_card {c : Config n} {S : Finset P} (h : SimilarToSet c S) :
    (Occupied c).card = S.card := by
  obtain ⟨σ, hσ, he⟩ := h
  rw [he, Finset.card_image_of_injective _ (isSimilarity_injective hσ)]

/-- The robots that all stand at `p` occupy the single point `p`. -/
theorem occupied_allAt (p : P) (hn : 0 < n) : Occupied (allAt p : Config n) = {p} := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.image_const hne p

/-- The two robots at `p` and `q` occupy `{p, q}`. -/
theorem occupied_twoRobots (p q : P) :
    Occupied (PatternFormation.twoRobots p q) = {p, q} := by
  ext x
  simp [Occupied, Fin.exists_fin_two, PatternFormation.twoRobots, eq_comm]

/-- **Sanity (S1): UPF\* can be met.**  Two robots at distinct points `p` and `q`
that stand still form the set pattern `{p, q}` and stop there. -/
theorem instanceGoalUPFStar_satisfiable {p q : P} (hpq : p ≠ q) :
    InstanceGoalUPFStar (n := 2) (PatternFormation.twoRobots p q) {p, q}
      (constRun (PatternFormation.twoRobots p q)) := by
  have hc : ({p, q} : Finset P).card = 2 := Finset.card_pair hpq
  refine ⟨rfl, by omega, by omega, 0, fun _ _ => rfl, id, ⟨1, by norm_num, by intro x y; simp⟩, ?_⟩
  rw [Finset.image_id]
  exact occupied_twoRobots p q

/-- **UPF can be met on the gathering pattern**: robots that all stand at `p` form
the set pattern `{p}`. -/
theorem instanceGoalUPF_gathering {n : ℕ} (p : P) (hn : 0 < n) :
    InstanceGoalUPF (allAt p : Config n) {p} (stayAt p : ℕ → Config n) := by
  refine ⟨rfl, by simp, by rw [Finset.card_singleton]; exact hn, 0, fun _ _ => rfl, id,
    ⟨1, by norm_num, by intro x y; simp⟩, ?_⟩
  rw [Finset.image_id]
  exact occupied_allAt p hn

/-- Two robots at one point do not form the set pattern of two distinct points. -/
theorem not_similarToSet_allAt_pair {p q : P} (hpq : p ≠ q) :
    ¬ SimilarToSet (allAt p : Config 2) {p, q} := by
  intro h
  have h1 := similarToSet_card h
  rw [occupied_allAt p (by norm_num), Finset.card_pair hpq] at h1
  simp at h1

/-- **Sanity (S2): UPF\* is not met by every run.**  Two robots that stand at one
point never form `{p, q}`. -/
theorem instanceGoalUPFStar_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ InstanceGoalUPFStar (n := 2) (allAt p : Config 2) {p, q} (stayAt p : ℕ → Config 2) := by
  rintro ⟨-, -, -, T, -, hT⟩
  exact not_similarToSet_allAt_pair hpq hT

/-- The same for an instance of UPF. -/
theorem instanceGoalUPF_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ InstanceGoalUPF (n := 2) (allAt p : Config 2) {p, q} (stayAt p : ℕ → Config 2) := by
  rintro ⟨-, -, -, T, -, hT⟩
  exact not_similarToSet_allAt_pair hpq hT

/-- **UPF\* is not met by every family of runs.** -/
theorem goalUPFStar_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ GoalUPFStar (n := 2) (fun _ _ _ => allAt p) := by
  intro h
  obtain ⟨T, -, hT⟩ := h (allAt p) {p, q} (by rw [Finset.card_pair hpq]; norm_num)
    (by rw [Finset.card_pair hpq])
  exact not_similarToSet_allAt_pair hpq hT

/-- **UPF is not met by every family of runs.** -/
theorem goalUPF_not_trivial {p q : P} (hpq : p ≠ q) :
    ¬ GoalUPF (n := 2) (fun _ _ _ => allAt p) :=
  fun h => goalUPFStar_not_trivial hpq (goalUPF_imp_goalUPFStar h)

end MobilityMatters.Survey.UniversalPatternFormation
