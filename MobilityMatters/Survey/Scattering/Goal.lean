module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Multiplicity
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Lights
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/Scattering/Models.lean`.
-/

/-!
# Scattering: the goal of the family, and its measures

The survey's family `scattering` (`data/problems/scattering.json`) asks `n` **robots**
in the **plane** to reach a configuration in which every robot stands at a **point of
its own** -- to remove every **multiplicity** -- and to stay there.  The survey's
statement is: "$n$ robots start at points of the plane, several possibly at the same
point (a **multiplicity**). They must reach a configuration in which all positions are
distinct, and stay there."

Scattering is the opposite of **gathering** (the family `gathering`): "Scattering is
the opposite task: gathering creates a multiplicity point, scattering removes all of
them" (`scattering.json`, §related).  The family was posed as a **feasibility**
question: Dieudonné and Petit showed that it "cannot be deterministically solved"
([Dieudonne2009Scatter], §3.1, Lemma 1: "There exists no deterministic algorithm that
solves the Scatter Problem in SSM, even if the robots have the localization knowledge
or are able to detect the multiplicity"), so **randomness is needed**, and their
randomized algorithm -- each robot flips a coin and, on heads, moves to a point of its
own **Voronoi cell** -- solves the problem with probability 1 ([Dieudonne2009Scatter],
§3.2, Theorem 5).

This file gives the goal of the family **once**, in the temporal vocabulary of
`MobilityMatters.Common.Goals`, over the Look–Compute–Move engine of
`MobilityMatters.Common.Round`, together with the **measures** the survey records for
it, and the **defaults** and the **ignored axes** of the family.  The spec predicate
of the family is the one already written down in `MobilityMatters.Specs` and tagged
`-- problem: scattering`: `Specs.Scatters`, "all positions become distinct, and stay";
the goals below are built on that predicate, not on a second copy of it.

## The model

An **instance** of the family is `n` robots and the configuration they start in.  The
robots may start **at the same point**: the family is about the *multiplicities* of
the initial configuration.  A **run** of the family is the sequence `c : ℕ → Config n`
of the positions of the robots, one configuration per round.

The family is a **round** model: under FSYNC and SSYNC the robots perform one atomic
Look–Compute–Move cycle per round, and under ASYNC the cycles are interleaved.  The
robots are **oblivious** (nothing survives from one cycle to the next), **anonymous**
(one algorithm for all of them), **silent** (no messages), **transparent** (nobody
obstructs anybody's sight) and they have **no faults**.  They see every other robot
(`visibility = unlimited`) except in the variant `limited`, which restricts the
visibility to a radius `V`.  They may or may not **detect multiplicities**: the
variant `ssync-randomized` lets a robot "see how many robots are at each point"
(`multiplicity = strong`), the variant `weak-multiplicity` only lets it see "whether a
point holds more than one robot" (`multiplicity = weak`), and the variants `async` and
`limited` do not detect multiplicities at all (`multiplicity = none`).

The **randomization** is the axis that the family is about: the robots "may flip coins
in Compute", and the guarantees of the randomized results hold "with probability 1 or
in expectation" (`data/models/mobile-robots-in-the-plane.json`, §algorithm).

## The goals

The family has two goals, one per **goal variant**: the **scattering** of the
statement, and the **connectivity-preserving scattering** of the variant `limited`.

| goal | the survey's words | the Lean definition |
|---|---|---|
| scattering | "They must reach a configuration in which all positions are distinct, and stay there" | `Scatters`, the spec predicate `Specs.Scatters` (tagged `-- problem: scattering`) |
| connectivity-preserving scattering | "Robots with limited visibility scatter without ever disconnecting their visibility graph" (the variant `limited`) | `ScattersPreservingVisibility` |

The spec predicate of the family is the conjunction of the two properties of the
paper's specification ([Dieudonne2009Scatter], §2, "Specification"): **Convergence**
("no two robots are eventually located at the same position") and **Closure** ("no two
robots are located at the same position thereafter").  The two halves are the
lemmas `scatters_converges` and `scatters_closes` below.

The measures of the family are the **time** ("rounds (FSYNC, SSYNC) or epochs (ASYNC)
until the task is done; 'finite' when only solvability is known") and the **colours**
("colours of the light per robot (0 for oblivious robots)").

## The variants, their assumptions, and their Lean components

Every value of every axis is defined **once**, at the most general layer it makes
sense at, and the table below says where it lives.  `PENDING` means that the component
does not exist yet and names the layer file it will come from.  The axes the JSON does
not mention are the **defaults** of the family: they take the level-0 value of the
axis, that is, the most hostile one (`defaultsFor` below).

| variant | its assumptions (`data/problems/scattering.json`) | the Lean component of each |
|---|---|---|
| `ssync-randomized` (the **standard** variant) | body = point; visibility = unlimited; opacity = transparent; faults = none; scheduler = ssync; algorithm = randomized; multiplicity = strong | goal `Scatters`; body → `Plane.PointConfig`; visibility → `Plane.SeesUnlimited`; opacity → `Plane.SeesTransparent`; faults → `Plane.PlaneNoFaults`; scheduler → `Schedule.IsSSync`; algorithm → `Plane.RandomizedCompute`; multiplicity → `Common.Multiplicity.strong`; the axes the variant leaves out: memory → `Plane.OBLOT`; frames → `Plane.NoAgreement`; movement → `Plane.NonRigidMove` (δ); ids → `Plane.AnonymousRobots`; the model → **PENDING** `MobilityMatters/Survey/Scattering/SsyncRandomized.lean` |
| `weak-multiplicity` | body = point; visibility = unlimited; opacity = transparent; faults = none; scheduler = ssync; algorithm = randomized; multiplicity = weak | goal `Scatters`; multiplicity → `Common.Multiplicity.weak`; the rest as in `ssync-randomized`; the model → **PENDING** `MobilityMatters/Survey/Scattering/WeakMultiplicity.lean` |
| `async` | body = point; visibility = unlimited; opacity = transparent; faults = none; algorithm = randomized | goal `Scatters`; scheduler → `Schedule.IsAsync` (the default); multiplicity → `Common.Multiplicity.none` (the default); the rest as in `ssync-randomized`; the **epoch** measure → **PENDING** `MobilityMatters/Common/Goals.lean`; the model → **PENDING** `MobilityMatters/Survey/Scattering/Async.lean` |
| `limited` | body = point; opacity = transparent; faults = none; scheduler = ssync; algorithm = randomized | goal `ScattersPreservingVisibility`; visibility → `Plane.SeesLimited` (V) (the default); multiplicity → `Common.Multiplicity.none` (the default); the rest as in `ssync-randomized`; the model → **PENDING** `MobilityMatters/Survey/Scattering/Limited.lean` |

The survey's data records **no** ignored axis for this family (`ignore_axes` is empty):
every axis of the model *mobile robots in the plane* means something for a scattering.

Three components of the family are still missing, and they are marked **PENDING**:

* the **randomized engine**: the guarantees of the randomized variants hold "with
  probability 1 or in expectation", but the engine of `Common/Round.lean` is
  deterministic and has no coins: PENDING, `MobilityMatters/Common/Round.lean`;
* the **epoch measure** of the asynchronous scheduler, next to `FirstTime` and
  `StopTime`: PENDING, `MobilityMatters/Common/Goals.lean`;
* the **assembler of the plane**, from which the model of every variant is built
  (`Formalization.Model`): PENDING, `MobilityMatters/Assemble/Plane.lean`.

The claims of the family are stated over a model of it, in the namespace
`MobilityMatters.Formalization.Claims.scattering`; the model of each variant is to be
written in a sibling file `MobilityMatters/Survey/Scattering/<Variant>.lean`, and the
status of every obligation is in `verify/survey/scattering.md`.

## The measures

* the **time** (the survey's `time` measure): "rounds (FSYNC, SSYNC) or epochs
  (ASYNC) until the task is done; 'finite' when only solvability is known".  For the
  round-based schedulers this is `ScatteringTime`, the time of first success of
  `Common/Goals.lean`.  The **epoch** measure of the asynchronous scheduler is
  **PENDING**, `MobilityMatters/Common/Goals.lean`: the engine of `Common/Round.lean`
  leaves the relation between an asynchronous schedule and the rounds it induces to
  the domain layer;
* the **colours** (the survey's `colours` measure): "colours of the light per robot
  (0 for oblivious robots)".  This is the measure `colours` of
  `MobilityMatters/Common/Memory.lean`: the number of colours of the light a robot
  carries, `card Light`.  (The survey counts *no* colour for an oblivious robot,
  whose light is the unit type, so the two counts differ by one in that case;
  `Colours` below follows the survey's count.)  Every variant of the family has
  oblivious robots, and the survey records `0` colours for each of them.

## What is proved here

* the goal of the family **is** the specification `Specs.Scatters`, and its two
  halves -- **convergence** and **closure**, the two properties of the paper's
  specification ([Dieudonne2009Scatter], §2) -- are the lemmas `scatters_converges`
  and `scatters_closes`;
* the goal is a **terminating** one: the configuration does not change any more from
  the round at which the robots are scattered (`scatters_eventuallyConstant`), and it
  is "eventually forever" injective (`scatters_eventuallyForever`);
* the **time** measure is the first success and the least one (`scatteringTime_spec`,
  `scatteringTime_le`);
* the **inclusions** between the values of the axes the family uses: the strong
  multiplicity detection determines the weak one, which determines the absence of
  detection (`multiplicity_strong_determines_weak`, `multiplicity_weak_determines_none`),
  and the unlimited visibility determines the limited one
  (`seesUnlimited_determines_limited`);
* **sanity**: every goal of the family is met on a trivial instance -- the `n`
  robots at the `n` distinct points of the `x`-axis, standing still -- and no goal
  is met by every run: two robots that stand at the same point for ever never
  scatter, and two robots two units apart never scatter *while preserving* the
  visibility graph.

[Dieudonne2009Scatter]: https://arxiv.org/abs/cs/0701179
[Clement2010Cost]: https://arxiv.org/abs/0807.1753
[Bramas2017RandomBit]: https://doi.org/10.1142/S0129054117500083
[Izumi2018Connectivity]: https://doi.org/10.1016/j.tcs.2018.04.047
-/

namespace MobilityMatters.Survey.Scattering

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Schedule

variable {n : ℕ}

noncomputable section

/-! ## The multiplicity of a configuration -/

/-- A configuration of the robots is **scattered** when the robots stand at pairwise
distinct points of the plane: no two robots share a point, that is, there is no
**multiplicity** left.  This is the configuration-level form of the goal of the
family. -/
def IsScattered (cfg : Config n) : Prop := Function.Injective cfg

/-! ## The goals of the family -/

/-- **The goal of the family `scattering`**: the robots reach a configuration in which
all the positions are distinct, and they stay there.  This is the specification of the
family, `MobilityMatters.Specs.Scatters` (tagged `-- problem: scattering`); it is
reused, not restated.  It is the conjunction of the two properties of the paper's
specification ([Dieudonne2009Scatter], §2): **Convergence** ("no two robots are
eventually located at the same position") and **Closure** ("no two robots are located
at the same position thereafter"). -/
def Scatters (c : ℕ → Config n) : Prop := Specs.Scatters c

/-- The goal of the family **is** the specification of the family: nothing is
restated, the spec predicate is reused. -/
theorem scatters_iff_specs {c : ℕ → Config n} : Scatters c ↔ Specs.Scatters c := Iff.rfl

/-- The **visibility graph** of a configuration of the robots, with the visibility
radius `V`: two robots are adjacent when they see each other, that is, when they are
at distance at most `V`.  [Izumi2018Connectivity] study the *connectivity-preserving*
scattering of robots with limited visibility; the diameter of this graph, in hops, is
the `g` of their bounds.

Two properties of a run are defined over this graph in [Izumi2018Connectivity] §2.2
(p.45), and they are **different**: a run is *connectivity-preserving* when the graph
`G(t)` is connected for every `t ≥ 0` (`ScattersPreservingVisibility` asks this), while an
algorithm is *conservative* when in every execution its edge sets grow, `E(t) ⊆ E(t+1)`
for every `t ≥ 0` ("a more stronger requirement"; `Assemble/Plane/Conservative.lean`,
`Conservative`).  Conservative implies connectivity-preserving from a connected start, not
conversely (hub task 95). -/
def visibilityGraph (V : ℝ) (c : Config n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => SeesLimited V c i j

/-- **Scattering that preserves the visibility graph**: the goal of the variant
`limited`.  The robots reach pairwise distinct positions and stay there, and the
visibility graph of the configuration is connected in **every** round: the swarm never
disconnects: the run is *connectivity-preserving* in the sense of
[Izumi2018Connectivity] §2.2 (p.45).  It is **not** *conservative*: the paper calls an
algorithm conservative when no visibility edge is ever lost, `E(t) ⊆ E(t+1)` for every
`t ≥ 0`, a strictly stronger requirement (p.45), and the lower bound of `Ω(g²)` rounds
(Thm 4, p.51) is "only for conservative algorithms" (`scattering.json`, the variant
`limited`).  That class is `Assemble/Plane/Conservative.lean`, `Conservative`; no statement
reads this predicate as conservativeness (hub task 95).

The positions are frozen from round `T` on (`Scatters`); the paper's scattering (§2.3,
p.45) only asks that no point holds two robots from some round on, and robots may keep
moving: that reading is `EventuallyScatteredPreservingVisibility` below, which this goal
implies (`scattersPreservingVisibility_imp_eventuallyScattered`). -/
def ScattersPreservingVisibility (V : ℝ) (c : ℕ → Config n) : Prop :=
  Scatters c ∧ ∀ t, (visibilityGraph V (c t)).Connected

/-- The connectivity-preserving goal **implies** the goal of the family: the robots
scatter, and the extra condition is on the visibility graph. -/
theorem scattersPreservingVisibility_imp_scatters {V : ℝ} {c : ℕ → Config n}
    (h : ScattersPreservingVisibility V c) : Scatters c := h.1

/-! ## The halves of the goal: convergence and closure -/

/-- **Convergence**: from some round on, the robots stand at pairwise distinct points
-- the first half of the paper's specification ([Dieudonne2009Scatter], §2). -/
theorem scatters_converges {c : ℕ → Config n} (h : Scatters c) :
    ∃ T, IsScattered (c T) := by
  obtain ⟨T, hinj, -⟩ := h
  exact ⟨T, hinj⟩

/-- **Closure**: from some round on, the robots stay at pairwise distinct points -- the
second half of the paper's specification ([Dieudonne2009Scatter], §2). -/
theorem scatters_closes {c : ℕ → Config n} (h : Scatters c) :
    ∃ T, ∀ t ≥ T, IsScattered (c t) := by
  obtain ⟨T, hinj, hstay⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  intro i j hij
  have h1 : c t i = c T i := congrFun (hstay t ht) i
  have h2 : c t j = c T j := congrFun (hstay t ht) j
  exact hinj (h1.symm.trans (hij.trans h2))

/-- **Connectivity-preserving scattering without the freeze** ([Izumi2018Connectivity] §2.3,
p.45, with §2.2): from some round on no point holds two robots (the robots may keep moving),
and the visibility graph of radius `V` is connected in every round.  This is the source's
goal of the variant `limited`; the generated model still reads the frozen goal
`ScattersPreservingVisibility` (finding D5 of hub task 886, routed by hub task 95 to the
generator). -/
def EventuallyScatteredPreservingVisibility (V : ℝ) (c : ℕ → Config n) : Prop :=
  (∃ T, ∀ t ≥ T, IsScattered (c t)) ∧ ∀ t, (visibilityGraph V (c t)).Connected

/-- The frozen connectivity-preserving goal implies the source's reading without the freeze:
the library's goal is the stronger one. -/
theorem scattersPreservingVisibility_imp_eventuallyScattered {V : ℝ} {c : ℕ → Config n}
    (h : ScattersPreservingVisibility V c) : EventuallyScatteredPreservingVisibility V c :=
  ⟨scatters_closes h.1, h.2⟩

/-! ## The goal in the vocabulary of `Common/Goals.lean` -/

/-- **Scattering is an "eventually forever" goal**: from some round on, the positions
of the robots are pairwise distinct. -/
theorem scatters_eventuallyForever {c : ℕ → Config n} (h : Scatters c) :
    EventuallyForever c (fun cfg => Function.Injective cfg) := by
  obtain ⟨T, hinj, hstay⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  intro i j hij
  have h1 : c t i = c T i := congrFun (hstay t ht) i
  have h2 : c t j = c T j := congrFun (hstay t ht) j
  exact hinj (h1.symm.trans (hij.trans h2))

/-- A scattering run is eventually constant: from the round at which the robots are
scattered, the configuration does not change any more.  This is the "terminating"
reading of the goal: the robots have nothing left to do. -/
theorem scatters_eventuallyConstant {c : ℕ → Config n} (h : Scatters c) :
    ∃ T, ∀ t ≥ T, c t = c T := by
  obtain ⟨T, -, hstay⟩ := h
  exact ⟨T, hstay⟩

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **positions** of the entities of an execution of the Look–Compute–Move engine:
the first component of their state.  The goals of the family are stated on such a
position function. -/
def positions {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-- An execution of the Look–Compute–Move engine **scatters** the entities: they
reach pairwise distinct positions, and they stay there. -/
def ExecutionScatters {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) : Prop :=
  ∃ T, Function.Injective (positions e T) ∧ ∀ t ≥ T, positions e t = positions e T

/-- The goal of the family, read on the positions of the robots in an execution of a
Look–Compute–Move system whose positions are points of the plane.  The hypothesis
`hpos` says that the positions of the system are points of the plane; for the plane's
own system (`Plane.planeSystem`, in `Plane/LCM.lean`) it holds by definition, and the
goal layer does not depend on that file. -/
def ExecGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (hpos : sys.Pos = P) : Prop :=
  Scatters (fun t i => Eq.mpr hpos.symm ((e.conf t i).1.1))

/-! ## The measures -/

/-- The **scattering time**: the first round in which the robots stand at pairwise
distinct points.  This is the survey's `time` measure for the round-based schedulers
("rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done",
`data/problems/scattering.json`, §measures). -/
noncomputable abbrev ScatteringTime {n : ℕ} (c : ℕ → Config n)
    (h : ∃ t, IsScattered (c t)) : ℕ :=
  Measures.firstTime (P := IsScattered) (c := c) h

/-- In the round of the scattering time the robots stand at pairwise distinct points. -/
theorem scatteringTime_spec {n : ℕ} {c : ℕ → Config n} {h : ∃ t, IsScattered (c t)} :
    IsScattered (c (ScatteringTime c h)) :=
  Measures.firstTime_spec (P := IsScattered) (c := c) (h := h)

/-- The scattering time is the *least* round in which the robots stand at pairwise
distinct points. -/
theorem scatteringTime_le {n : ℕ} {c : ℕ → Config n} {h : ∃ t, IsScattered (c t)}
    {t : ℕ} (ht : IsScattered (c t)) : ScatteringTime c h ≤ t :=
  Measures.firstTime_le (P := IsScattered) (c := c) (h := h) ht

/-- The scattering time of a run whose robots are already scattered in round `0` is
`0`. -/
theorem scatteringTime_eq_zero {n : ℕ} {c : ℕ → Config n} (h : ∃ t, IsScattered (c t))
    (h0 : IsScattered (c 0)) : ScatteringTime c h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := IsScattered) (c := c) (h := h)).2 h0

/-- The scattering time of a scattering run is no later than the round at which the
robots are scattered: the task is done by then. -/
theorem scatteringTime_le_of_scatters {n : ℕ} {c : ℕ → Config n} (h : Scatters c)
    {T : ℕ} (hT : IsScattered (c T)) : ScatteringTime c (scatters_converges h) ≤ T :=
  scatteringTime_le (h := scatters_converges h) hT

/-- The **colour measure** of the family: the number of colours of the light of a
robot.  The survey counts *no* colour for an oblivious robot ("0 colours"), whose
light is the unit type; `Colours` follows the survey's count, while the general
measure of the shared layer, `Common.Memory.colours`, counts the colours of the light
type (and so counts one colour for the unit type). -/
abbrev Colours (m : LightModel) (c : ℕ) : ℕ :=
  Common.Lights.colours (Common.LightAccess.ofPlane m) c

/-- The oblivious robots of every variant of the family carry no light: the colour
measure is `0`, which is what the survey records for the four variants. -/
theorem colours_oblivious (c : ℕ) : Colours OBLOT c = 0 := by
  rw [Colours]
  exact Common.Lights.colours_ofPlane_oblivious c

/-- A robot that carries a light has one colour for each colour of the light. -/
theorem colours_of_light {c : ℕ} {m : LightModel} (hm : m.own || m.others) :
    Colours m c = c := by
  rw [Colours, Common.Lights.colours_ofPlane]
  simp [hm]

/-! ## The inclusions between the values of the axes the family uses -/
/-- The **multiplicity-detection** axis of the family: the strong detection of the
standard variant `ssync-randomized` determines the weak detection of the variant
`weak-multiplicity`.  This is what lets the algorithm of the standard variant run in
the weaker one; the inclusion is the one of the shared layer,
`Common.Multiplicity.strongDeterminesWeak`. -/
theorem multiplicity_strong_determines_weak :
    MobilityMatters.Common.Multiplicity.Determines (α := P) .strong .weak :=
  MobilityMatters.Common.Multiplicity.strongDeterminesWeak

/-- The weak detection determines the absence of detection, which is the level of the
variants `async` and `limited`. -/
theorem multiplicity_weak_determines_none :
    MobilityMatters.Common.Multiplicity.Determines (α := P) .weak .none :=
  MobilityMatters.Common.Multiplicity.weakDeterminesNone

/-- The **visibility** axis of the family: the unlimited visibility of the variants
`ssync-randomized`, `weak-multiplicity` and `async` determines the limited visibility
of the variant `limited`: what a robot sees within the radius `V`, a robot with
unlimited visibility sees as well. -/
theorem seesUnlimited_determines_limited (V : ℝ) (c : Config n) (i j : Fin n) :
    SeesLimited V c i j → SeesUnlimited c i j :=
  fun h => ((seesLimited_of_unlimited V c i j).mp h).1

/-! ## The defaults of the family -/

/-- The assumptions the survey records for the four variants of the family
(`data/problems/scattering.json`).  The list of a variant is the one the generated
file `Claims.scattering` records, in the same order. -/
def surveyAssumptions : String → Formalization.Assumptions
  | "ssync-randomized" => [("algorithm", "randomized"), ("body", "point"),
      ("faults", "none"), ("multiplicity", "strong"), ("opacity", "transparent"),
      ("scheduler", "ssync"), ("visibility", "unlimited")]
  | "weak-multiplicity" => [("algorithm", "randomized"), ("body", "point"),
      ("faults", "none"), ("multiplicity", "weak"), ("opacity", "transparent"),
      ("scheduler", "ssync"), ("visibility", "unlimited")]
  | "async" => [("algorithm", "randomized"), ("body", "point"), ("faults", "none"),
      ("opacity", "transparent"), ("visibility", "unlimited")]
  | "limited" => [("algorithm", "randomized"), ("body", "point"), ("faults", "none"),
      ("opacity", "transparent"), ("scheduler", "ssync")]
  | _ => []

/-- The **defaults** of the family: the value of every axis that a variant of the
family does not record.  They are the level-`0` values of the axes of the model
*mobile robots in the plane* (`data/models/mobile-robots-in-the-plane.json`): the
robots are oblivious, they agree on no local coordinate system, their moves are
non-rigid, they are anonymous, and -- for the variants that do not say otherwise --
the scheduler is asynchronous, the visibility is limited, and the robots do not
detect multiplicities.

The family **ignores no axis**: the `ignore_axes` of `scattering.json` is the empty
list, so every axis of the model is read by the model of a variant. -/
def defaultsFor : String → Formalization.Assumptions
  | "ssync-randomized" | "weak-multiplicity" =>
      [("frames", "none"), ("ids", "anonymous"), ("memory", "oblivious"),
        ("movement", "non-rigid")]
  | "async" => [("frames", "none"), ("ids", "anonymous"), ("memory", "oblivious"),
      ("movement", "non-rigid"), ("multiplicity", "none"), ("scheduler", "async")]
  | "limited" => [("frames", "none"), ("ids", "anonymous"), ("memory", "oblivious"),
      ("movement", "non-rigid"), ("multiplicity", "none"), ("visibility", "limited")]
  | _ => []

/-- The **assumptions of a variant**: the ones the survey records, together with the
defaults of the axes it does not record. -/
def variantAssumptions (v : String) : Formalization.Assumptions :=
  surveyAssumptions v ++ defaultsFor v

/-- The **standard values** of the family: the assumptions of the survey's standard
variant `ssync-randomized`, together with the defaults of the axes it does not
mention. -/
def standardAssumptions : Formalization.Assumptions := variantAssumptions "ssync-randomized"

/-- The **standard values** of the family are the assumptions of the standard variant
`ssync-randomized`: the point robots of the plane, the unlimited visibility, the
transparent robots, the absence of faults, the SSYNC scheduler, the randomized
algorithm and the strong multiplicity detection, together with the defaults of the
axes the variant does not mention (oblivious, disoriented, non-rigid, anonymous). -/
theorem standardAssumptions_agree :
    ("algorithm", "randomized") ∈ standardAssumptions ∧
      ("body", "point") ∈ standardAssumptions ∧
      ("visibility", "unlimited") ∈ standardAssumptions ∧
      ("opacity", "transparent") ∈ standardAssumptions ∧
      ("faults", "none") ∈ standardAssumptions ∧
      ("scheduler", "ssync") ∈ standardAssumptions ∧
      ("multiplicity", "strong") ∈ standardAssumptions ∧
      ("memory", "oblivious") ∈ standardAssumptions ∧
      ("frames", "none") ∈ standardAssumptions ∧
      ("movement", "non-rigid") ∈ standardAssumptions ∧
      ("ids", "anonymous") ∈ standardAssumptions := by
  simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor]

/-! ## Trivial instances -/

/-- The **origin** of the plane. -/
def origin : P := !₂[0, 0]

/-- The point two units to the east of the origin. -/
def east2 : P := !₂[2, 0]

/-- The distance between two points of the `x`-axis. -/
private theorem dist_onXAxis (x y : ℝ) : dist (!₂[x, 0] : P) (!₂[y, 0] : P) = |x - y| := by
  have h2 : dist (!₂[x, 0] : P) (!₂[y, 0] : P) ^ 2 = (x - y) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h0 : 0 ≤ dist (!₂[x, 0] : P) (!₂[y, 0] : P) := dist_nonneg
  nlinarith [sq_abs (x - y), abs_nonneg (x - y),
    sq_nonneg (dist (!₂[x, 0] : P) (!₂[y, 0] : P) - |x - y|)]

/-- The distance between the origin and the point two units to the east of it. -/
theorem dist_origin_east2 : dist origin east2 = 2 := by
  show dist (!₂[0, 0] : P) (!₂[2, 0] : P) = 2
  rw [dist_onXAxis, abs_of_nonpos (by norm_num)]
  norm_num

/-- The origin and the point two units to the east of it are two different points. -/
theorem origin_ne_east2 : origin ≠ east2 := by
  intro h
  have hd : dist origin east2 = 0 := by rw [h, dist_self]
  rw [dist_origin_east2] at hd
  norm_num at hd

/-- The **trivial instance** of the goal of the family: the `n` robots stand at the
`n` distinct points `(i, 0)` of the `x`-axis, one robot at each, and nobody moves. -/
def distinctRun (n : ℕ) : ℕ → Config n := fun _ i => !₂[(i.val : ℝ), 0]

/-- The robots of the trivial instance stand at pairwise distinct points. -/
theorem distinctRun_injective (n : ℕ) : Function.Injective (distinctRun n 0) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg (fun p : P => p 0) hij
  change (i.val : ℝ) = (j.val : ℝ) at h
  exact_mod_cast h

/-- The robots of the trivial instance do not move. -/
theorem distinctRun_const (n : ℕ) (t : ℕ) : distinctRun n t = distinctRun n 0 := by
  funext i
  rfl

/-- The **trivial failure**: every robot stands at the same point of the plane -- a
**multiplicity** -- and nobody moves.  This is the configuration the impossibility of
[Dieudonne2009Scatter], §3.1, Lemma 1, starts from. -/
def togetherRun (n : ℕ) (p : P) : ℕ → Config n := fun _ _ => p

/-- Two robots two units apart, standing still: they are at distinct points, but they
do not see each other. -/
def farRun : ℕ → Config 2 := fun _ i => if i.val = 0 then origin else east2

/-- The two robots of the run `farRun` stand at distinct points. -/
theorem farRun_injective : Function.Injective (farRun 0) := by
  intro i j hij
  apply Fin.ext
  fin_cases i <;> fin_cases j
  · rfl
  · have h : origin = east2 := by simpa [farRun] using hij
    exact (origin_ne_east2 h).elim
  · have h : east2 = origin := by simpa [farRun] using hij
    exact (origin_ne_east2.symm h).elim
  · rfl

/-! ## The visibility graph of a configuration -/

/-- The visibility graph of a configuration in which every robot sees every other one
is the complete graph. -/
theorem visibilityGraph_eq_top {n : ℕ} {V : ℝ} {c : Config n}
    (h : ∀ i j, dist (c i) (c j) ≤ V) : visibilityGraph V c = ⊤ := by
  apply SimpleGraph.ext
  funext i j
  apply propext
  simp only [visibilityGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj,
    SeesLimited]
  constructor
  · rintro ⟨hne, hvis | hvis⟩
    · exact hne
    · exact hne
  · intro hne
    exact ⟨hne, Or.inl (h i j)⟩

/-- The visibility graph of a configuration in which no robot sees another one is the
edgeless graph. -/
theorem visibilityGraph_eq_bot {n : ℕ} {V : ℝ} {c : Config n}
    (h : ∀ i j, i ≠ j → ¬ SeesLimited V c i j) : visibilityGraph V c = ⊥ := by
  apply SimpleGraph.ext
  funext i j
  apply propext
  simp only [visibilityGraph, SimpleGraph.fromRel_adj, SimpleGraph.bot_adj,
    SeesLimited]
  constructor
  · rintro ⟨hne, hvis | hvis⟩
    · exact absurd hvis (h i j hne)
    · exact absurd hvis (h j i (Ne.symm hne))
  · intro h
    exact absurd h (by simp)

/-- Every robot of the trivial instance sees every other one: the visibility graph of
the trivial instance, with the visibility radius `n`, is the complete graph. -/
theorem visibilityGraph_distinctRun (n : ℕ) (t : ℕ) :
    visibilityGraph (n : ℝ) (distinctRun n t) = ⊤ := by
  apply visibilityGraph_eq_top
  intro i j
  have hd : dist (distinctRun n t i) (distinctRun n t j)
      = |(i.val : ℝ) - (j.val : ℝ)| := by
    simp only [distinctRun]
    exact dist_onXAxis _ _
  have hi : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
  rw [hd, abs_le]
  constructor <;> linarith

/-! ## Sanity: the goals can be met, and they are not met by every run -/

/-- **Scattering is satisfiable**: in the trivial instance the robots stand at pairwise
distinct points, and they stay there. -/
theorem scatters_of_distinctRun (n : ℕ) : Scatters (distinctRun n) := by
  refine ⟨0, distinctRun_injective n, fun t _ => ?_⟩
  exact distinctRun_const n t

/-- **Scattering is not trivial**: two robots that stand at the same point for ever
never scatter: this is the multiplicity the family is about. -/
theorem not_scatters_of_togetherRun : ¬ Scatters (togetherRun 2 origin) := by
  rintro ⟨T, hinj, -⟩
  have h0 : togetherRun 2 origin T (⟨0, by decide⟩ : Fin 2) = origin := rfl
  have h1 : togetherRun 2 origin T (⟨1, by decide⟩ : Fin 2) = origin := rfl
  have h : (⟨0, by decide⟩ : Fin 2) = (⟨1, by decide⟩ : Fin 2) := hinj (h0.trans h1.symm)
  exact absurd h (by decide)

/-- **Scattering that preserves the visibility graph is satisfiable**: in the trivial
instance the robots stand at pairwise distinct points, they stay there, and every
robot sees every other one, so the visibility graph is connected in every round. -/
theorem scattersPreservingVisibility_of_distinctRun {n : ℕ} (hn : 0 < n) :
    ScattersPreservingVisibility (n : ℝ) (distinctRun n) := by
  refine ⟨scatters_of_distinctRun n, fun t => ?_⟩
  have htop : visibilityGraph (n : ℝ) (distinctRun n t) = ⊤ :=
    visibilityGraph_distinctRun n t
  rw [htop]
  exact SimpleGraph.connected_top_iff.mpr ⟨⟨0, hn⟩⟩

/-- The two robots of the run `farRun` scatter: they stand at distinct points, and
they stay there. -/
theorem scatters_of_farRun : Scatters farRun := by
  refine ⟨0, farRun_injective, fun t _ => ?_⟩
  funext i
  rfl

/-- **Scattering that preserves the visibility graph is not trivial**: two robots two
units apart do scatter, but they do not see each other, so their visibility graph is
disconnected and the goal of the variant `limited` fails. -/
theorem not_scattersPreservingVisibility_of_farRun :
    ¬ ScattersPreservingVisibility 1 farRun := by
  rintro ⟨-, hconn⟩
  have hbot : visibilityGraph 1 (farRun 0) = ⊥ := by
    apply visibilityGraph_eq_bot
    intro i j hne
    fin_cases i <;> fin_cases j
    · exact False.elim (absurd hne (by decide))
    · simp [farRun, SeesLimited, dist_origin_east2]
    · have h2 : dist east2 origin = 2 := by rw [dist_comm]; exact dist_origin_east2
      simp [farRun, SeesLimited, h2]
    · exact False.elim (absurd hne (by decide))
  have h0 := hconn 0
  rw [hbot] at h0
  exact SimpleGraph.not_connected_bot h0

end

end MobilityMatters.Survey.Scattering
