module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Problems.Other
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/Gathering/Models.lean`.
-/

/-!
# Gathering: the goal of the family, and its measures

The survey's family `gathering` asks for the simplest possible pattern: **all the
robots meet at one point, and stay there**.  The survey's statement is: "$n$ robots
start at distinct points and must all reach the same point in finite time and remain
there"; the meeting point is *not* fixed in advance.  For `n = 2` the task is called
*rendezvous*, and it is the special case that separates the two schedulers: Suzuki and
Yamashita proved that two oblivious robots cannot meet in SSYNC [Suzuki1999Formation],
Theorem 3.1, while the task is trivial in FSYNC.

This file writes the goal **once**, for the whole family, together with the two
measures the survey records for it (`time` and `colours`, in `gathering.json`), and
records which Lean component realises each assumption of each of the 26 variants of
the family.  It is built on

* `MobilityMatters.Common.Goals`, the temporal vocabulary shared by every model
  (`EventuallyForever`, `Terminating`, `FirstTime`, `StopTime`);
* `MobilityMatters.Common.Round`, the Look–Compute–Move engine, whose executions are
  the runs the goals are stated about;
* the **spec predicate** of the family, `Specs.GathersPlane`
  (`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: gathering`), which is
  reused rather than restated.

## The goals

The family has one goal in five readings, one per **goal variant** of the family:

| goal | statement | Lean |
|---|---|---|
| gathering | all the robots meet at one point and stay there | `Gathers` |
| gathering with faults | the *correct* robots meet at one point and stay there | `CorrectGathers` |
| fat gathering | the discs form a connected configuration in which every robot sees every other one | `FatGathers` |
| fat gathering, transparent | the discs form a connected configuration | `FatGathersTransparent` |
| stand-up indulgent rendezvous | the correct robot reaches the point where the other one crashed | `ReachesCrashed` |

The first is the goal of the point-robot variants of the family; the second is the goal
of the variants with crash or Byzantine faults ([Agmon2006Fault], [Pattanayak2019Crash]);
the third and fourth are the goals of the fat-robot variants ([Czyzowicz2009Fat],
[Agathangelou2013Fat], [GanChaudhuri2015Leader]); the fifth is the goal of the variant
`two-lights-crash` ([Bramas2023Indulgent]).

## The measures

* **Time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done".  For the
  round-based schedulers this is `GatherTime`, the time of first success of
  `Common/Goals.lean`.  The **epoch** measure of the asynchronous scheduler is PENDING:
  it belongs to `MobilityMatters/Common/Goals.lean`, next to `FirstTime` and `StopTime`.
* **Colours**: "colours of the light per robot (0 for oblivious robots)".  This is the
  measure `colours` of `MobilityMatters/Common/Memory.lean`: the number of colours of
  the light a robot carries, `card Light`.  (The survey counts *no* colour for an
  oblivious robot, whose light is the unit type, so the two counts differ by one in
  that case; `Common/Memory.lean` counts the colours of the light type.)  The four
  *light models* of the plane (`Plane.OBLOT`, `Plane.FSTA`, `Plane.FCOM`,
  `Plane.LUMI`) are there, and `Plane.LightModel.Subsumes` already orders them.

## The variants of the family, and the Lean component of each assumption

The second column is what the survey's data records for the variant
(`data/problems/gathering.json`); the axes it does not mention take the level-0 value
of the axis, namely `body = fat`, `scheduler = async`, `memory = oblivious`,
`frames = none`, `movement = non-rigid`, `multiplicity = none`, `visibility = limited`,
`opacity = opaque`, `faults = byzantine`, `algorithm = deterministic`, `ids = anonymous`,
`team = any`.  The last column gives, for every axis, the Lean component that realises
the value: an existing definition of `Common`, `Plane`, `Problems` or `Specs`, or
PENDING with the layer file it will come from.  The parameters that a component needs
are written next to it: `Plane.NonRigidMove` needs the minimum move `δ > 0`,
`Plane.SeesLimited` needs the visibility radius `V`, and `Plane.HomonymousRobots`
needs the number of identifiers.

| variant | assumptions recorded by the survey | goal | Lean components |
|---|---|---|---|
| `async-weak` | body=point; faults=none; multiplicity=weak; opacity=transparent; team=three-plus; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=weak→`Common.Multiplicity.weak`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `no-multiplicity` | body=point; faults=none; opacity=transparent; scheduler=ssync; team=three-plus; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `two-ssync` | body=point; faults=none; opacity=transparent; scheduler=ssync; team=two; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=two→`Problems.GatherTwo` |
| `homonymous` | body=point; faults=none; ids=homonymous; opacity=transparent; scheduler=ssync; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=homonymous→`Plane.HomonymousRobots` (ℓ); team=any→`Problems.GatherAny` |
| `crash` | body=point; faults=crash; multiplicity=weak; opacity=transparent; scheduler=ssync; team=three-plus; visibility=unlimited | `CorrectGathers` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=weak→`Common.Multiplicity.weak`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=crash→`Plane.PlaneCrash` (f); algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `byzantine-ssync` | body=point; opacity=transparent; scheduler=ssync; team=three-plus; visibility=unlimited | `CorrectGathers` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=byzantine→`Plane.PlaneByzantine` (f); algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `byzantine-fsync` | body=point; opacity=transparent; scheduler=fsync; team=three-plus; visibility=unlimited | `CorrectGathers` | body=point→`Plane.PointConfig`; scheduler=fsync→`Schedule.IsFSync`; memory=oblivious→`Plane.OBLOT`; frames=chirality→`Plane.CommonChirality` (fixed by the source, [Agmon2006Fault] §2 p. 59, **not recorded** by the survey; hub task 254); movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=strong→`Common.Multiplicity.strong` (fixed by the source, a Look returns a multiset, [Agmon2006Fault] §2 p. 59; **not recorded** by the survey); visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=byzantine→`Plane.PlaneByzantine` (f); algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `limited-compass` | body=point; faults=none; frames=compass; opacity=transparent | `Gathers` | body=point→`Plane.PointConfig`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=compass→`Plane.Compass`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=limited→`Plane.SeesLimited` (V); opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=any→`Problems.GatherAny` |
| `limited-one-axis` | body=point; faults=none; frames=one-axis; opacity=transparent | `Gathers` | body=point→`Plane.PointConfig`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=one-axis→`Plane.OneAxis`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=limited→`Plane.SeesLimited` (V); opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=any→`Problems.GatherAny` |
| `limited-fsync` | body=point; faults=none; opacity=transparent; scheduler=fsync | `Gathers` | body=point→`Plane.PointConfig`; scheduler=fsync→`Schedule.IsFSync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=limited→`Plane.SeesLimited` (V); opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=any→`Problems.GatherAny` |
| `two-lights` | body=point; faults=none; memory=lights; opacity=transparent; team=two; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=async→`Schedule.IsAsync`; memory=lights→`Plane.LUMI`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=two→`Problems.GatherTwo` |
| `two-fcom-ssync` | body=point; faults=none; memory=fcom; opacity=transparent; scheduler=ssync; team=two; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=fcom→`Plane.FCOM`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=two→`Problems.GatherTwo` |
| `two-fcom` | body=point; faults=none; memory=fcom; opacity=transparent; team=two; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=async→`Schedule.IsAsync`; memory=fcom→`Plane.FCOM`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=two→`Problems.GatherTwo` |
| `two-fcom-rigid` | body=point; faults=none; memory=fcom; movement=rigid; opacity=transparent; team=two; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=async→`Schedule.IsAsync`; memory=fcom→`Plane.FCOM`; frames=none→`Plane.NoAgreement`; movement=rigid→`Plane.RigidMove`; multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=two→`Problems.GatherTwo` |
| `two-fsta` | body=point; faults=none; memory=fsta; opacity=transparent; scheduler=ssync; team=two; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=fsta→`Plane.FSTA`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=two→`Problems.GatherTwo` |
| `two-fsta-rigid` | body=point; faults=none; memory=fsta; movement=rigid; opacity=transparent; scheduler=ssync; team=two; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=fsta→`Plane.FSTA`; frames=none→`Plane.NoAgreement`; movement=rigid→`Plane.RigidMove`; multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=two→`Problems.GatherTwo` |
| `two-fsta-async` | body=point; faults=none; memory=fsta; opacity=transparent; team=two; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=async→`Schedule.IsAsync`; memory=fsta→`Plane.FSTA`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=two→`Problems.GatherTwo` |
| `two-lights-crash` | body=point; faults=crash; frames=compass; memory=lights; movement=rigid; opacity=transparent; scheduler=ssync; team=two; visibility=unlimited | `ReachesCrashed` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=lights→`Plane.LUMI`; frames=compass→`Plane.Compass`; movement=rigid→`Plane.RigidMove`; multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=crash→`Plane.PlaneCrash` (f); algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=two→`Problems.GatherTwo` |
| `lights-ssync` | body=point; faults=none; frames=chirality; memory=lights; opacity=transparent; scheduler=ssync; team=three-plus; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=lights→`Plane.LUMI`; frames=chirality→`Plane.CommonChirality`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `lights-async` | body=point; faults=none; frames=chirality; memory=lights; opacity=transparent; team=three-plus; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=async→`Schedule.IsAsync`; memory=lights→`Plane.LUMI`; frames=chirality→`Plane.CommonChirality`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `fcom-ssync` | body=point; faults=none; frames=chirality; memory=fcom; movement=rigid; opacity=transparent; scheduler=ssync; team=three-plus; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=fcom→`Plane.FCOM`; frames=chirality→`Plane.CommonChirality`; movement=rigid→`Plane.RigidMove`; multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `fsta-ssync` | body=point; faults=none; frames=chirality; memory=fsta; opacity=transparent; scheduler=ssync; team=three-plus; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=ssync→`Schedule.IsSSync`; memory=fsta→`Plane.FSTA`; frames=chirality→`Plane.CommonChirality`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `fcom-sequential` | body=point; faults=none; memory=fcom; opacity=transparent; scheduler=sequential; team=three-plus; visibility=unlimited | `Gathers` | body=point→`Plane.PointConfig`; scheduler=sequential→`Schedule.IsSequential`; memory=fcom→`Plane.FCOM`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `fat-few` | body=fat; faults=none; team=three-plus; visibility=unlimited | `FatGathers` | body=fat→`Plane.FatConfig`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=opaque→`Plane.SeesOpaque`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `fat` | body=fat; faults=none; frames=chirality; team=three-plus; visibility=unlimited | `FatGathers` | body=fat→`Plane.FatConfig`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=chirality→`Plane.CommonChirality`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=opaque→`Plane.SeesOpaque`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |
| `fat-transparent` | body=fat; faults=none; opacity=transparent; team=three-plus; visibility=unlimited | `FatGathersTransparent` | body=fat→`Plane.FatConfig`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; team=three-plus→`Problems.GatherThreePlus` |

Two components of the family are still missing and are marked **PENDING**:

* the **layered pattern** of the transparent fat robots -- the goal of the variant
  `fat-transparent` is a pattern around the centre of the smallest enclosing circle,
  with a unique robot at the centre ([GanChaudhuri2015Leader], Theorem 6), and not
  mere connectedness: PENDING, `MobilityMatters/Specs/Plane.lean`;
* the **epoch measure** of the asynchronous scheduler, next to `FirstTime` and
  `StopTime` in `MobilityMatters/Common/Goals.lean`.

The **look–compute–move system of the plane** is `Plane.planeSystem`
(`MobilityMatters/Plane/LCM.lean`); the goal of the family is stated here over the
generic engine of `Common/Round.lean`, and the plane's executions are read off with
`ExecutionGathers` and `executionGathers_iff_gathersAt`.

[Suzuki1999Formation]: https://arxiv.org/abs/9908137
[Agmon2006Fault]: https://www.cs.cornell.edu/courses/cs674/2005fa/papers/AgmonBGLW.pdf
[Pattanayak2019Crash]: https://arxiv.org/abs/1904.01431
[Czyzowicz2009Fat]: https://arxiv.org/abs/0807.4618
[Agathangelou2013Fat]: https://arxiv.org/abs/1209.3904
[GanChaudhuri2015Leader]: https://arxiv.org/abs/1208.4484
[Bramas2023Indulgent]: https://arxiv.org/abs/2301.10187
-/

namespace MobilityMatters.Survey.Gathering

open MobilityMatters.Common
open MobilityMatters.Plane (Config P FatGathered SeesOpaque)
open MobilityMatters.Specs
open MobilityMatters.Problems
open MobilityMatters.Goals

variable {n : ℕ}

/-! ## The goal of the family -/

/-- **Gathering**: from some round `T` on, every robot stands at the same point of the
plane, and they all stay there for ever.

This is the goal of the survey's family `gathering`, written once.  It is the spec
predicate `Specs.GathersPlane` of `MobilityMatters/Specs/Plane.lean` (tagged
`-- problem: gathering`), which the survey's statement fixes: "$n$ robots start at
distinct points and must all reach the same point in finite time and remain there".
The meeting point is not fixed in advance: it is the existential `p` below. -/
def Gathers (c : ℕ → Config n) : Prop := Specs.GathersPlane c

/-- A configuration is **gathered** when every robot stands at one and the same point
of the plane. -/
def IsGathered (cfg : Config n) : Prop := ∃ p, ∀ i, cfg i = p

/-- **Gathering**, for a run of entities whose positions are points of a type with
decidable equality: from some round on, every entity stands at the same position, and
they all stay there.  This is the form of the family's goal that the Look–Compute–Move
engine of `Common/Round.lean` produces, and it does not mention the plane. -/
def GathersAt {ι α : Type*} [DecidableEq α] (c : ℕ → ι → α) : Prop :=
  ∃ T p, ∀ t ≥ T, ∀ i, c t i = p

/-- **Gathering with faults**: the *correct* robots meet at one point and stay there;
the faulty ones -- crashed, or Byzantine -- may be anywhere.  This is the goal of the
variants `crash` ("the correct robots gather despite up to `n-1` crashes"),
`byzantine-ssync` and `byzantine-fsync` ("in FSYNC, gathering tolerates `f` Byzantine
robots when `n ≥ 3f+1`"). -/
def CorrectGathers (correct : Finset (Fin n)) (c : ℕ → Config n) : Prop :=
  ∃ T p, ∀ t ≥ T, ∀ i ∈ correct, c t i = p

/-- **Fat gathering**: the union of the discs is connected -- the graph of touching
discs is connected -- and every robot sees every other one.  Fat robots cannot share a
point, so this is the goal of the variants with `body = fat`
([Agathangelou2013Fat], Definition 1; [Czyzowicz2009Fat], Section 3).  The connectivity
part is `Plane.FatGathered`; the visibility part is the opacity's `Plane.SeesOpaque`. -/
def FatGathers (c : Config n) : Prop :=
  FatGathered c ∧ (∀ i j, i ≠ j → SeesOpaque c i j)

/-- **Fat gathering of transparent fat robots**: the discs do not block each other's
sight, so only the connectedness of the union of the discs is asked for.  (The goal of
the variant `fat-transparent` is stronger: a layered pattern around the centre of the
smallest enclosing circle, with a unique robot at the centre
([GanChaudhuri2015Leader], Theorem 6).  That pattern is PENDING, in
`MobilityMatters/Specs/Plane.lean`.) -/
def FatGathersTransparent (c : Config n) : Prop := FatGathered c

/-- **Stand-up indulgent rendezvous**: if the other robot crashes at the point `q`, the
correct robot must reach `q` ([Bramas2023Indulgent]).  This is the goal of the variant
`two-lights-crash`. -/
def ReachesCrashed (i : Fin n) (q : P) (c : ℕ → Config n) : Prop :=
  ∃ T, ∀ t ≥ T, c t i = q

/-! ## The goal variants of the family -/

/-- The **goal variants** of the family `gathering`: which of the goals above a
variant of the survey asks for. -/
inductive GoalKind (n : ℕ) where
  /-- All the robots meet at one point and stay there. -/
  | gather : GoalKind n
  /-- The correct robots meet at one point and stay there (with faults). -/
  | correctGather (correct : Finset (Fin n)) : GoalKind n
  /-- The fat robots form a connected configuration in which every robot sees every
  other one. -/
  | fatGather : GoalKind n
  /-- The transparent fat robots form a connected configuration. -/
  | fatGatherTransparent : GoalKind n
  /-- The correct robot reaches the point where the other one crashed. -/
  | reachesCrashed (i : Fin n) (q : P) : GoalKind n

/-- The goal of a variant of the family, as a predicate on a run of the robots.  The
fat goals are about a *configuration*: the robots stop when they have formed it, so the
run has to be constant from that round on. -/
def GoalKind.holds {n : ℕ} : GoalKind n → (ℕ → Config n) → Prop
  | .gather, c => Gathers c
  | .correctGather correct, c => CorrectGathers correct c
  | .fatGather, c => ∃ T, FatGathers (c T) ∧ ∀ t ≥ T, c t = c T
  | .fatGatherTransparent, c => ∃ T, FatGathersTransparent (c T) ∧ ∀ t ≥ T, c t = c T
  | .reachesCrashed i q, c => ReachesCrashed i q c

/-- A goal of the family is **non-vacuous** when it asks for something that can fail:
gathering needs two robots, gathering with faults needs two correct robots, and the fat
goals need two fat robots.  (With one robot, or with one correct robot, the goal holds
whatever the robots do.) -/
def GoalKind.nonVacuous {n : ℕ} : GoalKind n → Prop
  | .gather => 2 ≤ n
  | .correctGather correct => 2 ≤ correct.card
  | .fatGather => 2 ≤ n
  | .fatGatherTransparent => 2 ≤ n
  | .reachesCrashed _ _ => True

/-- A goal of the family has a **trivial instance** for any number of robots when it is
a goal about point robots, or the goal about transparent fat robots.  The goal about
opaque fat robots does not: with three fat robots the discs have to be arranged in
convex position for every robot to see every other one, so its trivial instances are
one fat robot (`fatGathers_of_oneFat`) and two touching fat robots
(`fatGathers_of_touchingFat`). -/
def GoalKind.trivialInstance {n : ℕ} : GoalKind n → Prop
  | .gather | .correctGather _ | .reachesCrashed _ _ | .fatGatherTransparent => True
  | .fatGather => False

/-! ## The goal in the vocabulary of `Common/Goals.lean` -/

/-- **Gathering is a terminating goal**: the robots come to the meeting point and
stop there for good.  This is the reading of the family's goal in the temporal
vocabulary of `Common/Goals.lean`, which is shared by every model of the survey. -/
theorem gathers_iff_terminating {c : ℕ → Config n} :
    Gathers c ↔ ∃ p, Goals.Terminating c (fun cfg i => cfg i = p) (fun _ => True) := by
  constructor
  · rintro ⟨T, p, hp⟩
    exact ⟨p, ⟨T, fun t ht i => hp t ht i, trivial⟩⟩
  · rintro ⟨p, ⟨T, hT, _⟩⟩
    exact ⟨T, p, fun t ht i => hT t ht i⟩

/-- The goal of the family, for a run of `n` robots in the plane, is the goal for a run
of entities at points of any type. -/
theorem gathers_iff_gathersAt {c : ℕ → Config n} : Gathers c ↔ GathersAt c := by
  constructor
  · rintro ⟨T, p, hp⟩
    exact ⟨T, p, fun t ht i => hp t ht i⟩
  · rintro ⟨T, p, hp⟩
    exact ⟨T, p, fun t ht i => hp t ht i⟩

/-- A gathering run is eventually constant: from the round at which the robots have
gathered, the configuration does not change any more. -/
theorem gathers_eventuallyConstant {c : ℕ → Config n} (h : Gathers c) :
    ∃ T, ∀ t ≥ T, c t = c T := by
  obtain ⟨T, p, hp⟩ := h
  refine ⟨T, fun t ht => funext fun i => (hp t ht i).trans (hp T le_rfl i).symm⟩

/-- Gathering implies convergence: the robots get arbitrarily close to the meeting
point. -/
theorem gathers_converges {c : ℕ → Config n} (h : Gathers c) : Specs.Converges c :=
  Specs.GathersPlane.converges h

/-- Gathering is `k`-grouping with `k = 1`: the robots occupy exactly one point, and
stay there.  This is how the survey derives the family from `k-grouping`
("Gathering is `k`-grouping with `k = 1`, a single group of all `n` robots, that is,
point formation"). -/
theorem formsGroups_one_imp_gathers {c : ℕ → Config n} [NeZero n]
    (h : Specs.FormsGroups 1 c) : Gathers c :=
  Specs.formsGroups_one_iff_gathers c h

/-! ## The goal in an execution of the Look–Compute–Move engine -/

/-- **Gathering** in an execution of a Look–Compute–Move system: from some round on,
every entity stands at the same position, and they all stay there. -/
def ExecutionGathers {ι : Type*} {sys : System ι} {S : Type*}
    (alg : Algorithm sys S) (e : Execution sys alg) (inst : DecidableEq sys.Pos) : Prop :=
  @GathersAt ι sys.Pos inst (fun t i => (e.conf t i).1.1)

/-- The goal of an execution, read off the positions of its configurations. -/
theorem executionGathers_iff_gathersAt {ι : Type*} {sys : System ι} {S : Type*}
    (alg : Algorithm sys S) (e : Execution sys alg) (inst : DecidableEq sys.Pos) :
    ExecutionGathers alg e inst ↔ GathersAt (fun t i => (e.conf t i).1.1) := Iff.rfl

/-- The positions of the entities over the rounds of the toy execution of
`Common/Round.lean`. -/
def lineExecPositions : ℕ → Fin 2 → ℕ := fun t i => (lineExec.conf t i).1.1

/-- The toy execution of `Common/Round.lean` does **not** gather: the two robots walk
to the right for ever, so they are never *staying* at one point.  This is the reason
why the goal of the family asks the robots to stay at the meeting point. -/
theorem lineExec_not_gathers : ¬ GathersAt lineExecPositions := by
  rintro ⟨T, p, hp⟩
  have h0 : lineExecPositions T 0 = p := hp T le_rfl 0
  have h1 : lineExecPositions (T + 1) 0 = p := hp (T + 1) (by omega) 0
  have : T = T + 1 := by
    simp only [lineExecPositions] at h0 h1
    rw [lineExec_position] at h0 h1
    exact h0.trans h1.symm
  omega

/-- The same, for the goal of an execution: the toy execution does not gather. -/
theorem lineExec_not_executionGathers (inst : DecidableEq ℕ) :
    ¬ ExecutionGathers lineAlg lineExec inst :=
  lineExec_not_gathers

/-! ## The measures -/

/-- The promise of the time measure: at some round all the robots stand at one point. -/
theorem exists_isGathered {n : ℕ} {c : ℕ → Config n} (h : Gathers c) :
    ∃ t, IsGathered (c t) := by
  obtain ⟨T, p, hp⟩ := h
  exact ⟨T, ⟨p, fun i => hp T le_rfl i⟩⟩

/-- The **gathering time**: the first round in which all the robots stand at one point.
The survey's time measure is "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task
is done" (`gathering.json`, `measures`); for the round-based schedulers this is the
time of first success of `Common/Goals.lean`.  Since a gathering run keeps the robots
together from some round on, this is the round at which the task is done, and it is at
most the round from which the robots stay together (`gatherTime_le`). -/
noncomputable abbrev GatherTime {n : ℕ} (c : ℕ → Config n) (h : Gathers c) : ℕ :=
  Measures.firstTime (P := IsGathered) (c := c) (exists_isGathered h)

/-- In the round of the gathering time all the robots stand at one point. -/
theorem gatherTime_spec {n : ℕ} {c : ℕ → Config n} (h : Gathers c) :
    IsGathered (c (GatherTime c h)) :=
  Measures.firstTime_spec (P := IsGathered) (c := c) (h := exists_isGathered h)

/-- The gathering time is no later than any round from which the robots stand at one
point: the task is done by then. -/
theorem gatherTime_le {n : ℕ} {c : ℕ → Config n} (h : Gathers c) {T p}
    (hp : ∀ t ≥ T, ∀ i, c t i = p) : GatherTime c h ≤ T :=
  Measures.firstTime_le (P := IsGathered) (c := c) (h := exists_isGathered h)
    ⟨p, hp T le_rfl⟩

/-- The gathering time of a run that is already gathered in round `0` is `0`. -/
theorem gatherTime_eq_zero {n : ℕ} {c : ℕ → Config n} (h : Gathers c) (h0 : IsGathered (c 0)) :
    GatherTime c h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := IsGathered) (c := c)
    (h := exists_isGathered h)).2 h0

/-! ## Trivial instances -/

/-- The **origin** of the plane. -/
def origin : P := !₂[0, 0]

/-- The point one unit to the east of the origin. -/
def eastOne : P := !₂[1, 0]

/-- The point two units to the east of the origin: the centre of a fat robot whose
disc touches the disc at the origin. -/
def eastTwo : P := !₂[2, 0]

/-- The point four units to the east of the origin: too far for two fat robots to
touch. -/
def eastFour : P := !₂[4, 0]

/-- A run in which every robot stands at `p` for ever. -/
def stayAt (p : P) : ℕ → Config n := fun _ _ => p

/-- A run of two robots that stay one unit apart for ever: they never meet. -/
def apartRun : ℕ → Config 2 := fun _ i => if i.val = 0 then origin else eastOne

/-- Two fat robots that touch each other. -/
def touchingFat : Config 2 := fun i => if i.val = 0 then origin else eastTwo

/-- Two fat robots that do not touch each other. -/
def farFat : Config 2 := fun i => if i.val = 0 then origin else eastFour

/-- One fat robot, alone: the trivial fat instance. -/
def oneFat : Config 1 := fun _ => origin

/-- A configuration of `n` robots in which robot `0` is at the origin and every other
robot four units to the east: robot `0` is alone in the graph of touching discs. -/
def splitFat : Config n := fun i => if i.val = 0 then origin else eastFour

/-- The **graph of touching discs** of a configuration of fat robots: two robots are
adjacent when their discs touch.  This is the graph that `Plane.FatGathered` uses. -/
def touchGraph (c : Config n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => dist (c i) (c j) ≤ 2)

/-- The graph of touching discs is the one `Plane.FatGathered` uses. -/
theorem touchGraph_eq : touchGraph c = SimpleGraph.fromRel (fun i j => dist (c i) (c j) ≤ 2) :=
  rfl

/-- The distance between the origin and the point `d` units to the east of it. -/
theorem dist_origin_east (d : ℝ) : dist (!₂[0, 0] : P) (!₂[d, 0] : P) = |d| := by
  have h2 : dist (!₂[0, 0] : P) (!₂[d, 0] : P) ^ 2 = (d : ℝ) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h0 : 0 ≤ dist (!₂[0, 0] : P) (!₂[d, 0] : P) := dist_nonneg
  nlinarith [sq_abs d, abs_nonneg d,
    sq_nonneg (dist (!₂[0, 0] : P) (!₂[d, 0] : P) - |d|)]

/-- The distance between the origin and the point one unit to the east of it. -/
theorem dist_origin_eastOne : dist origin eastOne = 1 := by
  show dist (!₂[0, 0] : P) (!₂[1, 0] : P) = 1
  rw [dist_origin_east, abs_of_nonneg (by norm_num)]

/-- The distance between the origin and the point two units to the east of it: the
touching distance of two fat robots. -/
theorem dist_origin_eastTwo : dist origin eastTwo = 2 := by
  show dist (!₂[0, 0] : P) (!₂[2, 0] : P) = 2
  rw [dist_origin_east, abs_of_nonneg (by norm_num)]

/-- The distance between the origin and the point four units to the east of it: too
far for two fat robots to touch. -/
theorem dist_origin_eastFour : dist origin eastFour = 4 := by
  show dist (!₂[0, 0] : P) (!₂[4, 0] : P) = 4
  rw [dist_origin_east, abs_of_nonneg (by norm_num)]

/-- The origin and the point one unit to the east of it are two different points. -/
theorem origin_ne_eastOne : origin ≠ eastOne := by
  intro h
  have hd : dist origin eastOne = 0 := by rw [h, dist_self]
  rw [dist_origin_eastOne] at hd
  norm_num at hd

/-- The origin and the point four units to the east of it are two different points. -/
theorem origin_ne_eastFour : origin ≠ eastFour := by
  intro h
  have hd : dist origin eastFour = 0 := by rw [h, dist_self]
  rw [dist_origin_eastFour] at hd
  norm_num at hd

/-- The distance between a point `q` and the point one unit to its east. -/
theorem dist_add_eastOne (q : P) : dist (q + (!₂[1, 0] : P)) q = 1 := by
  rw [dist_eq_norm, add_sub_cancel_left]
  have h2 : ‖(!₂[1, 0] : P)‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  nlinarith [sq_nonneg (‖(!₂[1, 0] : P)‖ - 1), norm_nonneg (!₂[1, 0] : P)]

/-- A point and the point one unit to its east are two different points. -/
theorem add_eastOne_ne (q : P) : q + (!₂[1, 0] : P) ≠ q := by
  intro h
  have hd : dist (q + (!₂[1, 0] : P)) q = 0 := by rw [h, dist_self]
  rw [dist_add_eastOne] at hd
  norm_num at hd

/-! ## Sanity: the goals can be met, and they are not vacuous -/

/-- **Gathering is satisfiable**: all the robots at one point for ever is a gathering
run. -/
theorem gathers_of_stayAt (p : P) : Gathers (stayAt (n := n) p) :=
  ⟨0, p, fun _ _ _ => rfl⟩

/-- **Gathering is satisfiable** on a constant run of a gathered configuration. -/
theorem gathers_of_constRun {cfg : Config n} (h : IsGathered cfg) :
    Gathers (Goals.constRun cfg) :=
  ⟨0, h.choose, fun _ _ i => h.choose_spec i⟩

/-- **Gathering is not trivial**: two robots that stay apart never gather. -/
theorem not_gathers_of_apartRun : ¬ Gathers apartRun := by
  rintro ⟨T, p, hp⟩
  have h0 : origin = p := by simpa [apartRun] using hp T le_rfl 0
  have h1 : eastOne = p := by simpa [apartRun] using hp T le_rfl 1
  exact origin_ne_eastOne (h0.trans h1.symm)

/-- **Gathering with faults is satisfiable**: if the correct robots are together, they
gather. -/
theorem correctGathers_of_stayAt (correct : Finset (Fin n)) (p : P) :
    CorrectGathers correct (stayAt (n := n) p) :=
  ⟨0, p, fun _ _ _ _ => rfl⟩

/-- **Gathering with faults is not trivial**: two correct robots that stay apart never
gather. -/
theorem not_correctGathers_of_apartRun :
    ¬ CorrectGathers ({0, 1} : Finset (Fin 2)) apartRun := by
  rintro ⟨T, p, hp⟩
  have h0 : origin = p := by simpa [apartRun] using hp T le_rfl 0 (by simp)
  have h1 : eastOne = p := by simpa [apartRun] using hp T le_rfl 1 (by simp)
  exact origin_ne_eastOne (h0.trans h1.symm)

/-- The goal with faults is **vacuous** when no robot is correct: the model of the
family must therefore require a non-empty set of correct robots. -/
theorem correctGathers_of_empty (c : ℕ → Config n) : CorrectGathers ∅ c :=
  ⟨0, origin, fun _ _ _ hi => absurd hi (by simp)⟩

/-- **Fat gathering is satisfiable**: one fat robot alone is a connected configuration
in which every robot sees every other one. -/
theorem fatGathers_of_oneFat : FatGathers oneFat := by
  constructor
  · refine { preconnected := ?_, nonempty := ⟨⟨0, by decide⟩⟩ }
    intro u v
    fin_cases u; fin_cases v
    exact SimpleGraph.Reachable.refl _
  · intro i j hij
    exact absurd hij (by fin_cases i; fin_cases j; simp)

/-- **Fat gathering is satisfiable** on two fat robots that touch each other. -/
theorem fatGathers_of_touchingFat : FatGathers touchingFat := by
  constructor
  · refine { preconnected := ?_, nonempty := ⟨⟨0, by decide⟩⟩ }
    intro u v
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by
        rw [SimpleGraph.fromRel_adj]
        refine ⟨by decide, Or.inl ?_⟩
        simp [touchingFat, dist_origin_eastTwo])
    · exact SimpleGraph.Adj.reachable (by
        rw [SimpleGraph.fromRel_adj]
        refine ⟨by decide, Or.inr ?_⟩
        simp [touchingFat, dist_origin_eastTwo])
    · exact SimpleGraph.Reachable.refl 1
  · intro i j hij
    fin_cases i <;> fin_cases j <;> intro l hl1 hl2 <;> fin_cases l <;> simp_all

/-- In the configuration `splitFat` robot `0` is alone in the graph of touching discs:
no other robot touches it. -/
theorem splitFat_isolated {n : ℕ} (hn : 0 < n) :
    (touchGraph (splitFat (n := n))).IsIsolated ⟨0, by omega⟩ := by
  intro w hw
  simp only [touchGraph] at hw
  rw [SimpleGraph.fromRel_adj] at hw
  have hne : (⟨0, by omega⟩ : Fin n) ≠ w := hw.1
  have hw0 : w.val ≠ 0 := by
    intro hwval
    apply hne
    exact Fin.ext hwval.symm
  rcases hw.2 with h | h
  · have hd : dist origin eastFour ≤ 2 := by
      have h0 : splitFat ⟨0, by omega⟩ = origin := by simp [splitFat]
      have h1 : splitFat w = eastFour := by simp [splitFat, hw0]
      rw [h0, h1] at h
      exact h
    rw [dist_origin_eastFour] at hd
    norm_num at hd
  · have hd : dist eastFour origin ≤ 2 := by
      have h0 : splitFat ⟨0, by omega⟩ = origin := by simp [splitFat]
      have h1 : splitFat w = eastFour := by simp [splitFat, hw0]
      rw [h0, h1] at h
      exact h
    rw [dist_comm, dist_origin_eastFour] at hd
    norm_num at hd

/-- **Fat gathering is not trivial**: in a configuration whose discs are not connected,
the fat goal fails. -/
theorem not_fatGathers_of_splitFat {n : ℕ} (hn : 2 ≤ n) :
    ¬ FatGathers (splitFat (n := n)) := by
  intro h
  have hnot : ¬ SimpleGraph.Reachable (touchGraph (splitFat (n := n))) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    intro hr
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro hval
      cases hval
    have hns : (SimpleGraph.neighborSet (touchGraph (splitFat (n := n))) ⟨0, by omega⟩).Nonempty :=
      SimpleGraph.Reachable.nonempty_neighborSet_left hne hr
    exact (SimpleGraph.neighborSet_nonempty (touchGraph (splitFat (n := n)))).1 hns
      (splitFat_isolated (by omega))
  exact hnot (h.1.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩)

/-- **Fat gathering of transparent fat robots is satisfiable**: one fat robot alone is
a connected configuration. -/
theorem fatGathersTransparent_of_oneFat : FatGathersTransparent oneFat :=
  { preconnected := fun u v => by fin_cases u; fin_cases v; exact SimpleGraph.Reachable.refl _,
    nonempty := ⟨⟨0, by decide⟩⟩ }

/-- **Fat gathering of transparent fat robots is not trivial**: in a configuration
whose discs are not connected, the fat goal fails. -/
theorem not_fatGathersTransparent_of_splitFat {n : ℕ} (hn : 2 ≤ n) :
    ¬ FatGathersTransparent (splitFat (n := n)) := by
  intro h
  have hnot : ¬ SimpleGraph.Reachable (touchGraph (splitFat (n := n))) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    intro hr
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro hval
      cases hval
    have hns : (SimpleGraph.neighborSet (touchGraph (splitFat (n := n))) ⟨0, by omega⟩).Nonempty :=
      SimpleGraph.Reachable.nonempty_neighborSet_left hne hr
    exact (SimpleGraph.neighborSet_nonempty (touchGraph (splitFat (n := n)))).1 hns
      (splitFat_isolated (by omega))
  exact hnot (h.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩)

/-- **Stand-up indulgent rendezvous is satisfiable**: the correct robot that already
stands where the other one crashed has reached it. -/
theorem reachesCrashed_of_stayAt : ReachesCrashed 0 origin (stayAt (n := 1) origin) :=
  ⟨0, fun _ _ => rfl⟩

/-- **Stand-up indulgent rendezvous is not trivial**: a robot that stays far away never
reaches the point where the other one crashed. -/
theorem not_reachesCrashed_of_stayAt :
    ¬ ReachesCrashed 0 origin (stayAt (n := 1) eastFour) := by
  rintro ⟨T, hT⟩
  have h : eastFour = origin := hT T le_rfl
  exact origin_ne_eastFour h.symm

/-! ## The goal variants, once more, as a table of instances -/

/-- **Fat gathering of transparent fat robots is satisfiable**: all the robots at the
same point form a connected configuration -- every pair of discs touches. -/
theorem fatGathersTransparent_of_samePoint {n : ℕ} (hn : 0 < n) (p : P) :
    FatGathersTransparent (fun (_ : Fin n) => p) := by
  refine { preconnected := ?_, nonempty := ⟨⟨0, by omega⟩⟩ }
  intro u v
  by_cases huv : u = v
  · subst huv
    exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable (by
      rw [SimpleGraph.fromRel_adj]
      refine ⟨huv, Or.inl ?_⟩
      show dist p p ≤ 2
      simp [dist_self])

/-- **Every goal of the family is satisfiable on a trivial instance**, as long as the
goal has one (`GoalKind.trivialInstance`). -/
theorem goalKind_satisfiable {n : ℕ} (hn : 0 < n) (g : GoalKind n) (ht : g.trivialInstance) :
    ∃ c : ℕ → Config n, g.holds c := by
  cases g with
  | gather => exact ⟨stayAt origin, gathers_of_stayAt origin⟩
  | correctGather correct =>
      exact ⟨stayAt origin, correctGathers_of_stayAt correct origin⟩
  | fatGather => exact absurd ht (by simp [GoalKind.trivialInstance])
  | fatGatherTransparent =>
      refine ⟨fun _ => fun _ => origin, ?_⟩
      refine ⟨0, fatGathersTransparent_of_samePoint (by omega) origin, ?_⟩
      intro t ht
      rfl
  | reachesCrashed i q => exact ⟨stayAt q, ⟨0, fun _ _ => rfl⟩⟩

/-- **No goal of the family is trivially true**, as long as the goal is not vacuous by
its very statement (`GoalKind.nonVacuous`). -/
theorem goalKind_not_trivial {n : ℕ} (g : GoalKind n) (hv : g.nonVacuous) :
    ∃ c : ℕ → Config n, ¬ g.holds c := by
  cases g with
  | gather =>
      have hn2 : 2 ≤ n := hv
      have hpos : 0 < n := by omega
      have hpos1 : 1 < n := by omega
      have hne : (⟨0, hpos⟩ : Fin n) ≠ ⟨1, hpos1⟩ := by
        intro hval
        have hval' := congrArg Fin.val hval
        simp at hval'
      refine ⟨fun _ => fun i => if i = ⟨1, hpos1⟩ then eastOne else origin, ?_⟩
      rintro ⟨T, p, hp⟩
      have h0 : origin = p := by
        have h := hp T le_rfl ⟨0, hpos⟩
        simp [hne] at h
        exact h
      have h1 : eastOne = p := by
        have h := hp T le_rfl ⟨1, hpos1⟩
        simp at h
        exact h
      exact origin_ne_eastOne (h0.trans h1.symm)
  | correctGather correct =>
      have hn2 : 2 ≤ correct.card := hv
      have hex : ∃ a b : Fin n, a ∈ correct ∧ b ∈ correct ∧ a ≠ b := by
        by_contra hcon
        have hall : ∀ a b : Fin n, a ∈ correct → b ∈ correct → a = b := by
          intro a b ha hb
          by_contra hne
          exact hcon ⟨a, b, ha, hb, hne⟩
        have h1 := Finset.card_le_one_iff.mpr (fun {a b} ha hb => hall a b ha hb)
        omega
      obtain ⟨a, b, ha, hb, hab⟩ := hex
      refine ⟨fun _ => fun i => if i = b then eastOne else origin, ?_⟩
      rintro ⟨T, p, hp⟩
      have h0 : origin = p := by
        have h := hp T le_rfl a ha
        simp [hab] at h
        exact h
      have h1 : eastOne = p := by
        have h := hp T le_rfl b hb
        simp at h
        exact h
      exact origin_ne_eastOne (h0.trans h1.symm)
  | fatGather =>
      have hn2 : 2 ≤ n := hv
      refine ⟨fun _ => splitFat, ?_⟩
      rintro ⟨T, hFat, _⟩
      exact not_fatGathers_of_splitFat (by omega) hFat
  | fatGatherTransparent =>
      have hn2 : 2 ≤ n := hv
      refine ⟨fun _ => splitFat, ?_⟩
      rintro ⟨T, hFat, _⟩
      exact not_fatGathersTransparent_of_splitFat (by omega) hFat
  | reachesCrashed i q =>
      refine ⟨stayAt (q + (!₂[1, 0] : P)), ?_⟩
      rintro ⟨T, hT⟩
      have h : q + (!₂[1, 0] : P) = q := hT T le_rfl
      exact add_eastOne_ne q h

end MobilityMatters.Survey.Gathering
