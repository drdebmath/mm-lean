module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Matter.Amoebots
public import MobilityMatters.Matter.LCM
public import MobilityMatters.Specs.Matter
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/EnergyDistributionAmoebots/Models.lean`.
-/

/-!
# Energy distribution: the goal of the family, its measures and its defaults

The survey's family `energy-distribution-amoebots` (`data/problems/energy-distribution-amoebots.json`,
model `programmable-matter`) is the problem Daymude, Richa and Weber posed as the
**energy distribution problem** ([Daymude2021Energy], §1.3): a system of `n`
**particles** on the **triangular lattice** has to share the energy that only the
`s` **sources** of the system can harvest from outside, so that every particle can
keep acting.  Each particle has a **battery** of fixed capacity `κ`; every
**action** of a particle costs energy, and a particle is **stressed** when its
battery holds less than the cost of its next action.

The paper's own statement of the goal is worth quoting, because it is what the
definitions below formalise ([Daymude2021Energy], §1.3):

> "A local, distributed algorithm `A` solves a valid instance of the energy
> distribution problem in time `t` if, when each particle executes `A` individually,
> no particle remains stressed for more than `t` asynchronous rounds and at least one
> particle performs an enabled action every `t` asynchronous rounds."

The family has **one** variant, `unfair` (the survey's **standard** one), which
adds the **unfair adversary** of [Weber2023Energy]: the adversary chooses the
order of the activations, and may starve a particle for many rounds.

This file gives the family its **goal**, its **measures** and its **defaults**,
once; the variants differ in their *assumptions*, and the *readings* of the goal
differ in the *temporal form* they use.

| reading | the goal | the variants that use it |
|---|---|---|
| `Goal` | the **specification** of the family: every action is paid for from the battery of the acting particle, energy enters only at the sources, energy is conserved, and every particle acts again and again -- this is `Specs.DistributesEnergy` (tagged `-- problem: energy-distribution-amoebots`) | every variant |
| `GoalUnfair` | the goal of the variant `unfair`: the same specification | `unfair` (**standard**) |
| `GoalTemporal` | the goal in the temporal vocabulary of `Common/Goals.lean`: from the beginning on, every particle that acts can pay for its action, and the particles act in arbitrarily late rounds | every variant |
| `GoalStressed` | the goal in the paper's own words: no particle stays stressed for more than `k` consecutive rounds, and the particles keep acting | every variant |

The spec predicate of the family is **reused**, not restated:
`MobilityMatters.Specs.DistributesEnergy` (`MobilityMatters/Specs/Matter.lean`).

## The model

An **instance** of the family is a connected system of `n` particles on the
triangular lattice, the capacity `κ` of every battery, the energy **demand** `δ`
(the cost of one action), the set of the `s` **sources**, and the initial
configuration.  A **run** of the family is the sequence of rounds of that system:
in each round every particle has a **battery** level, may **harvest** energy from
outside (only a source may), and may perform an **action** (an *activation* of
the scheduler, [Daymude2021Energy], §1.2).

The particles are **anonymous** and have **constant memory** with **local
communication** ([Derakhshandeh2014Amoebot], §2); the adversary activates them
one at a time (**sequential** scheduler) and may choose the order unfairly
([Weber2023Energy], §2).  The **triangular lattice** is the model of
[Derakhshandeh2014Amoebot]; its Look–Compute–Move system is
`Matter.amoebaSystem` (`MobilityMatters/Matter/LCM.lean`).

## The variants, their assumptions, and their Lean components

Every value of every axis is defined **once**, at the most general layer it makes
sense at, and the table below says where it lives.  `PENDING` means that the
component does not exist yet and names the layer file it will come from.

| variant | its assumptions (`data/problems/energy-distribution-amoebots.json`) | the Lean component of each |
|---|---|---|
| `unfair` (the **standard** variant) | memory = constant; scheduler = sequential | goal → `GoalUnfair`; memory → `Matter.ConstantMemoryRule` (`MobilityMatters/Matter/Amoebots.lean`); scheduler → `Matter.SequentialScheduler` (`MobilityMatters/Matter/Amoebots.lean`); the axes the variant leaves out: orientation → `Matter.NoOrientation`; algorithm → `Matter.DeterministicRule`; shape → `Matter.ConnectedShape`; connectivity → `Matter.StaysConnected` (all four in `MobilityMatters/Matter/Amoebots.lean`); the model → **PENDING** `MobilityMatters/Survey/EnergyDistributionAmoebots/Unfair.lean` |

The axes the variant does not record take the **level-0** value of the axis -- the
model's "nothing is assumed" value -- and those values are `defaultsFor` below.
The survey's data records **no** ignored axis for this family (`ignore_axes` is
absent, that is, empty): every axis of the model *programmable matter* means
something for an energy distribution.

**PENDING** -- the parts that do not exist yet:

* the **model** of the variant, `model_unfair : MobilityMatters.Formalization.Model`,
  in `MobilityMatters/Survey/EnergyDistributionAmoebots/Unfair.lean`;
* the **amoebot system with a battery**: the system `Matter.amoebaSystem` has
  `Light := Unit` and its state is free, but the *battery* of a particle -- its
  energy level -- is part of the particle's own constant-size memory, and the
  energy a particle passes to a neighbour is not modelled at all: PENDING in
  `MobilityMatters/Matter/LCM.lean`;
* the **assembler of programmable matter**, from which the model of the variant is
  built: PENDING, `MobilityMatters/Assemble/Matter.lean`.

The claims of the family are stated over a model of it, in the namespace
`MobilityMatters.Formalization.Claims.energy_distribution_amoebots`; the status of
every obligation is in `verify/survey/energy-distribution-amoebots.md`.

## The measures

The family records one measure (`data/problems/energy-distribution-amoebots.json`,
§measures):

* the **time**: "asynchronous rounds" -- "Time is in rounds"
  (§statement).  Two readings of it are given: `EnergyTime`, the **time of first
  success** of `Common/Goals.lean` (the first round in which every particle can
  pay for its next action), and `StressFreeTime`, the least round from which on
  no particle is stressed any more -- the paper's "no particle remains stressed
  for more than `t` asynchronous rounds", with `t` the measure.

The **rounds** of the family are the *asynchronous rounds* of
[Daymude2021Energy], §1.2 ("an asynchronous round is complete once every particle
has been activated at least once"); the engine of `Common/Round.lean` relates them
to the *rounds* of the Look–Compute–Move engine, and the relation between the two
is the domain layer's business (`MobilityMatters/Matter/LCM.lean`).

## What is proved here

* the goal of the family **is** the specification `Specs.DistributesEnergy`
  (`goal_iff_specs`), and the goal of the variant `unfair` is the goal of the
  family (`goalUnfair_iff_goal`);
* the **halves** of the specification: every action is paid for (`goal_pays`),
  energy enters only at the sources (`goal_harvest_only_at_sources`), energy is
  conserved (`goal_conserves_energy`), and every particle acts again and again
  (`goal_acts_forever`);
* the **temporal readings**: the specification implies the temporal goal
  (`goal_imp_goalTemporal`), and the goal of the paper in its own words is
  `GoalStressed`;
* the goal **on an execution** of the Look–Compute–Move engine (`ExecGoal`): the
  battery is read from the internal state of the particle and the actions are the
  activations of the scheduler; under the **sequential** scheduler every particle
  is activated again and again, so the liveness half of the goal holds for every
  execution (`execGoal_acts_forever`);
* the **measures**: `EnergyTime` and `StressFreeTime` are the time of first
  success and the least stress-free round (`energyTime_spec`, `energyTime_le`,
  `stressFreeTime_spec`, `stressFreeTime_le`);
* the **inclusions** between the values of the axes the family uses: the
  sequential scheduler is the strong one, which is the weak one
  (`sequential_is_strong`, `strong_is_weak`); a full common orientation gives a
  common direction, and a common direction together with common chirality gives a
  full common orientation (`full_imp_commonDirection`,
  `commonDirection_chirality_imp_full`); an oblivious rule is a constant-memory
  rule (`obliviousAsConstant`); a deterministic rule is a randomized rule
  (`deterministicAsRandomized`); a simply connected shape is a connected one
  (`simplyConnected_imp_connected`); a system that stays connected is connected at
  the ends (`staysConnected_imp_connectedAtEnds`);
* **sanity**: every reading of the goal is met on a trivial instance -- one
  particle, which is a source, with a full battery, harvesting and acting in
  every round -- and no reading is met by every run: a particle that acts with an
  empty battery, and a battery that fills out of nothing, both fail the goal
  (`trivialRun_goal`, `trivialRun_goalUnfair`, `trivialRun_goalTemporal`,
  `trivialRun_goalStressed`, `not_goal_of_emptyRun`, `not_goalUnfair_of_emptyRun`,
  `not_goal_of_freeEnergyRun`, `not_goalStressed_of_emptyRun`,
  `not_goalTemporal_of_emptyRun`, `goal_not_trivial`, `goalUnfair_not_trivial`,
  `goalTemporal_not_trivial`, `goalStressed_not_trivial`);
* the **defaults**: the assumptions this file records for the variant `unfair` are
  the ones the survey records (`surveyAssumptions_agree`), the standard values fix
  a value on every axis of the model (`standardAssumptions_agree`,
  `standardAssumptions_has_every_axis`), and the family ignores no axis
  (`ignoredAxes_empty`).

[Daymude2021Energy]: https://arxiv.org/abs/2007.04377
[Weber2023Energy]: https://arxiv.org/abs/2309.04898
[Derakhshandeh2014Amoebot]: https://doi.org/10.1145/2612669.2612712
[Daymude2023Canonical]: https://arxiv.org/abs/2105.02420
[DiLuna2020Shape]: https://arxiv.org/abs/1705.03538
-/

namespace MobilityMatters.Survey.EnergyDistributionAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Schedule
open MobilityMatters.Specs

variable {ι : Type*}

noncomputable section

/-! ## The run of the family -/

/-- The **state** of the system in one round: the energy stored in the **battery**
of every particle, the energy every particle **harvests** from outside, and the
particles that perform an **action**. -/
structure State (ι : Type*) where
  /-- the energy in the battery of each particle -/
  energy : ι → ℕ
  /-- the energy each particle harvests from outside -/
  harvest : ι → ℕ
  /-- the particles that perform an action -/
  acts : ι → Prop

/-- A **run** of the family `energy-distribution-amoebots`: what the particles of
the system do, round by round -- the energy each of them stores in its **battery**,
the energy it **harvests** from outside, and the particles that perform an
**action** (an *activation* of the scheduler, [Daymude2021Energy], §1.2). -/
structure Run (ι : Type*) where
  /-- the energy stored in the battery of each particle, round by round -/
  energy : ℕ → ι → ℕ
  /-- the energy each particle harvests from outside, round by round -/
  harvest : ℕ → ι → ℕ
  /-- the particles that perform an action, round by round -/
  acts : ℕ → ι → Prop

/-- The **states** of a run, round by round: the configuration of the system at the
beginning of every round. -/
def Run.states (r : Run ι) : ℕ → State ι :=
  fun t => ⟨r.energy t, r.harvest t, r.acts t⟩

/-- The particle `p` is **stressed** in the round `t`: its battery holds less energy
than its next action costs ([Daymude2021Energy], §1.3: "A particle `P` is stressed
if the energy level of its battery is strictly less than the demand for its next
action"). -/
def Stressed {ι : Type*} (r : Run ι) (cost : ℕ) (t : ℕ) (p : ι) : Prop :=
  r.energy t p < cost

/-- The particle `p` **stays stressed** for the `k` rounds from `t` on: it is
stressed in every one of them. -/
def StaysStressed {ι : Type*} (r : Run ι) (cost : ℕ) (p : ι) (t k : ℕ) : Prop :=
  ∀ j < k, Stressed r cost (t + j) p

/-! ## The goals of the family -/

/-- **The goal of the family `energy-distribution-amoebots`**: the energy of the
system is distributed, so that every particle can act again and again.

This is the **specification** of the family, `MobilityMatters.Specs.DistributesEnergy`
(tagged `-- problem: energy-distribution-amoebots`); it is reused, not restated.
Its four halves are, in the words of the survey's `glossary`:

* every **action** is paid for from the **battery** of the acting particle: a
  particle that acts is never stressed;
* energy enters the system only at the **sources**;
* energy is **conserved**: what the batteries hold in the next round, plus what
  the actions of the round cost, is at most what the batteries held, plus what
  was harvested;
* every particle acts again and again. -/
def Goal {ι : Type*} [Fintype ι] (sources : Set ι) (cost : ℕ) (r : Run ι) : Prop :=
  DistributesEnergy sources cost r.energy r.harvest r.acts

/-- **The goal of the variant `unfair`** ([Weber2023Energy], §2): the energy of the
system is distributed, so that every particle can act again and again, against an
**unfair adversary** that chooses the order of the activations.  The unfairness is
a property of the *adversary*, not of the goal: the goal of the variant is the
goal of the family. -/
def GoalUnfair {ι : Type*} [Fintype ι] (sources : Set ι) (cost : ℕ) (r : Run ι) : Prop :=
  Goal sources cost r

/-- The goal of the family **is** the specification of the family: nothing is
restated, the spec predicate is reused. -/
theorem goal_iff_specs {ι : Type*} [Fintype ι] {sources : Set ι} {cost : ℕ}
    {r : Run ι} : Goal sources cost r ↔ DistributesEnergy sources cost r.energy r.harvest
      r.acts := Iff.rfl

/-- The goal of the variant `unfair` is the goal of the family. -/
theorem goalUnfair_iff_goal {ι : Type*} [Fintype ι] {sources : Set ι} {cost : ℕ}
    {r : Run ι} : GoalUnfair sources cost r ↔ Goal sources cost r := Iff.rfl

/-- **Every action is paid for**: a particle that performs an action has enough
energy in its battery to pay for it.  This is the first half of the specification,
and the rule "an action that cannot be paid for is not enabled". -/
theorem goal_pays {ι : Type*} [Fintype ι] {sources : Set ι} {cost : ℕ} {r : Run ι}
    (h : Goal sources cost r) (t : ℕ) (p : ι) (hacts : r.acts t p) : cost ≤ r.energy t p :=
  h.1 t p hacts

/-- **Energy enters only at the sources**: a particle that is not a source harvests
nothing.  This is the second half of the specification, and the reason why the
energy of the system has to be *shared*. -/
theorem goal_harvest_only_at_sources {ι : Type*} [Fintype ι] {sources : Set ι} {cost : ℕ}
    {r : Run ι} (h : Goal sources cost r) (t : ℕ) (p : ι) (hnos : p ∉ sources) :
    r.harvest t p = 0 :=
  h.2.1 t p hnos

/-- **Energy is conserved**: what the batteries hold in the next round, plus what
the actions of the round cost, is at most what the batteries held in this round,
plus what was harvested in it.  This is the third half of the specification. -/
theorem goal_conserves_energy {ι : Type*} [Fintype ι] {sources : Set ι} {cost : ℕ}
    {r : Run ι} (h : Goal sources cost r) (t : ℕ) :
    (∑ p, r.energy (t + 1) p) + cost * (Finset.univ.filter (r.acts t)).card ≤
      (∑ p, r.energy t p) + ∑ p, r.harvest t p :=
  h.2.2.1 t

/-- **Every particle acts again and again**: the fourth half of the specification,
and the liveness of the family. -/
theorem goal_acts_forever {ι : Type*} [Fintype ι] {sources : Set ι} {cost : ℕ}
    {r : Run ι} (h : Goal sources cost r) (p : ι) (t : ℕ) : ∃ t' ≥ t, r.acts t' p :=
  h.2.2.2 p t

/-! ## The temporal readings of the goal -/

/-- **The goal of the family in the temporal vocabulary of `Common/Goals.lean`**:
from the beginning on, every particle that performs an action has the energy to
pay for it, and the particles perform actions in arbitrarily late rounds.

This is the *safety* and the *liveness* of the specification, read with the
temporal operators of `MobilityMatters.Common.Goals`. -/
def GoalTemporal {ι : Type*} (cost : ℕ) (r : Run ι) : Prop :=
  EventuallyForever (r.states) (fun s => ∀ p, s.acts p → cost ≤ s.energy p) ∧
    InfinitelyOften (r.states) (fun s => ∃ p, s.acts p)

/-- **The goal of the family in the paper's own words**: no particle stays stressed
for more than `k` consecutive rounds, and the particles keep performing actions
([Daymude2021Energy], §1.3: "no particle remains stressed for more than `t`
asynchronous rounds and at least one particle performs an enabled action every `t`
asynchronous rounds"). -/
def GoalStressed {ι : Type*} (cost : ℕ) (r : Run ι) : Prop :=
  ∃ k, (∀ p t, ¬ StaysStressed r cost p t (k + 1)) ∧
    InfinitelyOften (r.states) (fun s => ∃ p, s.acts p)

/-- The specification of the family implies its temporal reading: every action is
paid for, from the beginning on, and the particles keep acting. -/
theorem goal_imp_goalTemporal {ι : Type*} [Fintype ι] [Nonempty ι] {sources : Set ι}
    {cost : ℕ} {r : Run ι} (h : Goal sources cost r) : GoalTemporal cost r := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty ι)
  refine ⟨?_, ?_⟩
  · refine ⟨0, fun t _ => ?_⟩
    intro p hp
    show cost ≤ r.energy t p
    exact h.1 t p hp
  · intro t
    obtain ⟨t', ht', hp⟩ := h.2.2.2 p₀ t
    refine ⟨t', ht', ?_⟩
    show ∃ q, r.acts t' q
    exact ⟨p₀, hp⟩

/-- The **liveness** of the goal: some particle performs an action in arbitrarily
late rounds. -/
theorem goalTemporal_actions {ι : Type*} {cost : ℕ} {r : Run ι}
    (h : GoalTemporal cost r) : InfinitelyOften (r.states) (fun s => ∃ p, s.acts p) :=
  h.2

/-- A particle that is never stressed stays stressed for no round at all. -/
theorem not_staysStressed_of_not_stressed {ι : Type*} {r : Run ι} {cost : ℕ}
    (hne : ∀ t p, ¬ Stressed r cost t p) (p : ι) (t : ℕ) :
    ¬ StaysStressed r cost p t 1 := by
  intro h
  have hz : Stressed r cost (t + 0) p := h 0 (by omega)
  have hz' : Stressed r cost t p := by simpa using hz
  exact hne t p hz'

/-- The specification of the family implies the goal of the paper in its own
words: the trivial bound `k = 0` holds when no particle is ever stressed, and the
particles keep acting. -/
theorem goal_imp_goalStressed {ι : Type*} [Fintype ι] [Nonempty ι] {sources : Set ι}
    {cost : ℕ} {r : Run ι} (h : Goal sources cost r) (hne : ∀ t p, ¬ Stressed r cost t p) :
    GoalStressed cost r := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty ι)
  refine ⟨0, ?_, ?_⟩
  · intro p t hst
    exact (not_staysStressed_of_not_stressed hne p t) hst
  · intro t
    obtain ⟨t', ht', hp⟩ := h.2.2.2 p₀ t
    refine ⟨t', ht', ?_⟩
    show ∃ q, r.acts t' q
    exact ⟨p₀, hp⟩

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- **The goal of the family**, read on an **execution** of the Look–Compute–Move
engine: the **battery** of a particle is read from its internal state, the
particles that perform an **action** are the ones the **scheduler** activates in
the round, and the energy a particle harvests is given.

For the amoebot system of `MobilityMatters/Matter/LCM.lean` the internal state
of a particle is where its battery lives, since the battery is part of the
particle's own constant-size memory. -/
def ExecGoal {ι : Type*} [Fintype ι] {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) (sources : Set ι) (cost : ℕ)
    (battery : ι → S → ℕ) (harvest : ℕ → ι → ℕ) : Prop :=
  Goal sources cost
    { energy := fun t p => battery p (e.conf t p).2
      harvest := harvest
      acts := fun t p => p ∈ e.sched t }

/-- Under the **sequential** scheduler of the variant `unfair`, exactly one particle
is activated in every round and every particle is activated again and again: the
liveness half of the goal of the family holds for every execution of the engine. -/
theorem execGoal_acts_forever {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) (hs : IsSequential e.sched)
    (p : ι) (t : ℕ) : ∃ t' ≥ t, p ∈ e.sched t' :=
  hs.2 p t

/-- The **safety** of the goal, read on an execution: a particle that is activated in
a round has the energy to pay for its action. -/
theorem execGoal_pays {ι : Type*} [Fintype ι] {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) (sources : Set ι) (cost : ℕ)
    (battery : ι → S → ℕ) (harvest : ℕ → ι → ℕ)
    (h : ExecGoal e sources cost battery harvest) (t : ℕ) (p : ι) (hacts : p ∈ e.sched t) :
    cost ≤ battery p (e.conf t p).2 :=
  h.1 t p hacts

/-! ## The measures -/

/-- The **energy time**: the first round in which every particle has enough energy
in its battery to pay for its next action.  This is the survey's `time` measure
("asynchronous rounds", `data/problems/energy-distribution-amoebots.json`,
§measures), read as the time of first success of `Common/Goals.lean`. -/
noncomputable abbrev EnergyTime {ι : Type*} (cost : ℕ) (r : Run ι)
    (h : ∃ t, ∀ p, cost ≤ r.energy t p) : ℕ :=
  Measures.firstTime (P := fun s : State ι => ∀ p, cost ≤ s.energy p) (c := r.states) h

/-- In the round of the energy time every particle can pay for its next action. -/
theorem energyTime_spec {ι : Type*} {cost : ℕ} {r : Run ι}
    {h : ∃ t, ∀ p, cost ≤ r.energy t p} :
    ∀ p, cost ≤ r.energy (EnergyTime cost r h) p := by
  have h' : ∀ p, cost ≤ (r.states (EnergyTime cost r h)).energy p :=
    Measures.firstTime_spec (P := fun s : State ι => ∀ p, cost ≤ s.energy p) (c := r.states) (h := h)
  simpa [Run.states] using h'

/-- The energy time is the *least* round in which every particle can pay for its
next action. -/
theorem energyTime_le {ι : Type*} {cost : ℕ} {r : Run ι}
    {h : ∃ t, ∀ p, cost ≤ r.energy t p} {t : ℕ} (ht : ∀ p, cost ≤ r.energy t p) :
    EnergyTime cost r h ≤ t :=
  Measures.firstTime_le (P := fun s : State ι => ∀ p, cost ≤ s.energy p) (c := r.states) (h := h) ht

/-- The **stress-free time**: the least round from which on no particle is stressed
any more.  This is the paper's own measure -- "no particle remains stressed for
more than `t` asynchronous rounds" ([Daymude2021Energy], §1.3) -- with `t` the
number of the rounds the system needs. -/
noncomputable abbrev StressFreeTime {ι : Type*} (cost : ℕ) (r : Run ι)
    (h : ∃ T, ∀ t ≥ T, ∀ p, ¬ Stressed r cost t p) : ℕ :=
  Measures.firstTime (P := fun t => ∀ t' ≥ t, ∀ p, ¬ Stressed r cost t' p)
    (c := fun t => t) h

/-- From the round of the stress-free time on, no particle is stressed. -/
theorem stressFreeTime_spec {ι : Type*} {cost : ℕ} {r : Run ι}
    {h : ∃ T, ∀ t ≥ T, ∀ p, ¬ Stressed r cost t p} :
    ∀ t ≥ StressFreeTime cost r h, ∀ p, ¬ Stressed r cost t p := by
  exact Measures.firstTime_spec (P := fun t => ∀ t' ≥ t, ∀ p, ¬ Stressed r cost t' p)
    (c := fun t => t) (h := h)

/-- The stress-free time is the *least* round from which on no particle is stressed. -/
theorem stressFreeTime_le {ι : Type*} {cost : ℕ} {r : Run ι}
    {h : ∃ T, ∀ t ≥ T, ∀ p, ¬ Stressed r cost t p} {T : ℕ}
    (hT : ∀ t ≥ T, ∀ p, ¬ Stressed r cost t p) : StressFreeTime cost r h ≤ T :=
  Measures.firstTime_le (P := fun t => ∀ t' ≥ t, ∀ p, ¬ Stressed r cost t' p)
    (c := fun t => t) (h := h) hT

/-! ## The defaults of the family -/

/-- The assumptions the survey records for the variant `unfair`
(`data/problems/energy-distribution-amoebots.json`): **constant memory** and the
**sequential** scheduler. -/
def surveyAssumptions : String → Formalization.Assumptions
  | "unfair" => [("memory", "constant"), ("scheduler", "sequential")]
  | _ => []

/-- The **axes the variant does not record**, with the value each of them takes in
an energy distribution.  They are the level-`0` values of the axes of the model
*programmable matter* (`data/models/programmable-matter.json`): no common
orientation, a deterministic algorithm, a connected shape with holes allowed, and a
system that stays connected. -/
def defaultsFor : String → Formalization.Assumptions
  | "unfair" => [("orientation", "none"), ("algorithm", "deterministic"),
      ("shape", "holes"), ("connectivity", "connected")]
  | _ => []

/-- The **assumptions of a variant**: the ones the survey records, together with the
defaults of the axes it does not record. -/
def variantAssumptions (v : String) : Formalization.Assumptions :=
  surveyAssumptions v ++ defaultsFor v

/-- The **standard values** of the family: the assumptions of the survey's standard
variant `unfair`, together with the defaults of the axes it does not mention. -/
def standardAssumptions : Formalization.Assumptions := variantAssumptions "unfair"

/-- The **ignored axes** of the family: the survey's data records **no** ignored
axis for `energy-distribution-amoebots` (`ignore_axes` is absent from the problem
file, that is, empty), so every axis of the model *programmable matter* means
something for an energy distribution. -/
def ignoredAxes : Formalization.Assumptions := []

/-- The family ignores no axis. -/
theorem ignoredAxes_empty : ignoredAxes = [] := rfl

/-- The **standard values** of the family are the assumptions of the standard
variant `unfair`: constant memory and the sequential scheduler, together with the
defaults of the axes the variant does not mention (no common orientation, a
deterministic algorithm, a connected shape with holes allowed, and a system that
stays connected). -/
theorem standardAssumptions_agree :
    ("memory", "constant") ∈ standardAssumptions ∧
      ("scheduler", "sequential") ∈ standardAssumptions ∧
      ("orientation", "none") ∈ standardAssumptions ∧
      ("algorithm", "deterministic") ∈ standardAssumptions ∧
      ("shape", "holes") ∈ standardAssumptions ∧
      ("connectivity", "connected") ∈ standardAssumptions := by
  simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor]

/-- The standard values fix a value on **every** axis of the model *programmable
matter* (`data/models/programmable-matter.json`). -/
theorem standardAssumptions_has_every_axis :
    (∃ b, ("memory", b) ∈ standardAssumptions) ∧
      (∃ b, ("scheduler", b) ∈ standardAssumptions) ∧
      (∃ b, ("orientation", b) ∈ standardAssumptions) ∧
      (∃ b, ("algorithm", b) ∈ standardAssumptions) ∧
      (∃ b, ("shape", b) ∈ standardAssumptions) ∧
      (∃ b, ("connectivity", b) ∈ standardAssumptions) := by
  refine ⟨⟨"constant", ?_⟩, ⟨"sequential", ?_⟩, ⟨"none", ?_⟩, ⟨"deterministic", ?_⟩,
    ⟨"holes", ?_⟩, ⟨"connected", ?_⟩⟩
  all_goals simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor]

/-! ## The inclusions between the values of the axes the family uses -/

/-- The **scheduler** axis: the sequential scheduler of the variant `unfair` is the
strong scheduler of [DiLuna2020Shape] -- atomic activations under a fair
adversary -- which is the weak one. -/
theorem sequential_is_strong {ι : Type*} {r : Matter.Run ι}
    (h : Matter.SequentialScheduler r) : Matter.StrongScheduler r :=
  Matter.sequential_is_strong h

/-- ... and the strong scheduler is the weak one, the level-`0` value of the axis. -/
theorem strong_is_weak {ι : Type*} {r : Matter.Run ι}
    (h : Matter.StrongScheduler r) : Matter.WeakScheduler r :=
  Matter.strong_is_weak h

/-- The **orientation** axis: a full common orientation (a compass) gives a common
direction. -/
theorem full_imp_commonDirection {ι : Type*} {o : ι → Matter.LocalOrientation}
    (h : Matter.FullOrientation o) : Matter.CommonDirection o :=
  Matter.FullOrientation.commonDirection h

/-- ... and a common direction together with common chirality gives a full common
orientation. -/
theorem commonDirection_chirality_imp_full {ι : Type*} {o : ι → Matter.LocalOrientation}
    (hd : Matter.CommonDirection o) (hc : Matter.CommonChirality o) :
    Matter.FullOrientation o :=
  Matter.CommonDirection.full_of_chirality hd hc

/-- The **memory** axis: an **oblivious** rule -- the level-`0` value -- is a
**constant-memory** rule with a one-element memory: the level-`1` value of the axis
contains the level-`0` one. -/
def obliviousAsConstant {View Act : Type*} (f : Matter.ObliviousRule View Act) :
    Matter.ConstantMemoryRule View Act (Fin 1) :=
  fun view _ _ => (f view, 0, fun _ => none)

/-- The constant-memory rule of an oblivious rule performs the action of the
oblivious rule, whatever the state and whatever the neighbours write. -/
theorem obliviousAsConstant_compute {View Act : Type*} (f : Matter.ObliviousRule View Act)
    (view : View) (q : Fin 1) (w : ZMod 6 → Option (Fin 1)) :
    (obliviousAsConstant f view q w).1 = f view := rfl

/-- The **randomness** axis: a **deterministic** rule -- the level-`0` value -- is a
**randomized** rule that ignores the coin: the level-`1` value of the axis contains
the level-`0` one. -/
def deterministicAsRandomized {I O : Type*} (f : Matter.DeterministicRule I O) :
    Matter.RandomizedRule I O :=
  fun i _ => f i

/-- The randomized rule of a deterministic rule ignores the coin. -/
theorem deterministicAsRandomized_coin {I O : Type*} (f : Matter.DeterministicRule I O)
    (i : I) (b : Bool) : deterministicAsRandomized f i b = f i := rfl

/-- The **shape** axis: a **simply connected** shape -- the level-`1` value -- is a
**connected** one, the level-`0` value of the axis. -/
theorem simplyConnected_imp_connected {S : Set Matter.Node}
    (h : Matter.SimplyConnectedShape S) : Matter.ConnectedShape S := h.1

/-- The **connectivity** axis: a system that **stays connected** -- the level-`0`
value -- is connected at the ends. -/
theorem staysConnected_imp_connectedAtEnds {S : ℕ → Set Matter.Node}
    (h : Matter.StaysConnected S) (T : ℕ) : Matter.ConnectedAtEnds T S :=
  h.connectedAtEnds T

/-! ## Sanity: the goals can be met -/

/-- The single particle of the trivial instance. -/
def soleParticle : Fin 1 := ⟨0, by decide⟩

/-- The **trivial instance** of the family: a single particle, which is a **source**,
with a full battery, harvesting one unit of energy in every round and performing an
action in every round.  It is the smallest system of [Daymude2021Energy], §1.3:
"a finite connected particle system" with "at least one 'root' particle with access
to an external energy source". -/
def trivialRun : Run (Fin 1) where
  energy := fun _ _ => 1
  harvest := fun _ _ => 1
  acts := fun _ _ => True

/-- The single particle of the trivial instance is the only **source** of the
system. -/
def trivialSources : Set (Fin 1) := Set.univ

/-- The trivial instance meets the specification of the family: the particle pays
for its action from its full battery, it is the only source, the energy is
conserved, and it acts in every round. -/
theorem trivialRun_goal : Goal trivialSources 1 trivialRun := by
  constructor
  · intro t p _
    show 1 ≤ trivialRun.energy t p
    simp [trivialRun]
  · constructor
    · intro t p hp
      have hmem : p ∈ trivialSources := Set.mem_univ p
      exact (hp hmem).elim
    · constructor
      · intro t
        simp [trivialRun]
      · intro p t
        exact ⟨t, le_rfl, trivial⟩

/-- The trivial instance meets the goal of the variant `unfair`. -/
theorem trivialRun_goalUnfair : GoalUnfair trivialSources 1 trivialRun :=
  trivialRun_goal

/-- The trivial instance meets the temporal reading of the goal. -/
theorem trivialRun_goalTemporal : GoalTemporal 1 trivialRun :=
  goal_imp_goalTemporal trivialRun_goal

/-- The trivial instance meets the goal of the paper in its own words: the particle
is never stressed, so it stays stressed for no round at all, and it acts in every
round. -/
theorem trivialRun_goalStressed : GoalStressed 1 trivialRun := by
  have hne : ∀ t p, ¬ Stressed trivialRun 1 t p := by
    intro t p
    show ¬ trivialRun.energy t p < 1
    simp [trivialRun]
  exact goal_imp_goalStressed trivialRun_goal hne

/-- The energy time of the trivial instance is `0`: every particle can pay for its
action from the beginning on. -/
theorem trivialRun_energyTime (h : ∃ t, ∀ p, 1 ≤ trivialRun.energy t p) :
    EnergyTime 1 trivialRun h = 0 := by
  have h0 : ∀ p, 1 ≤ trivialRun.energy 0 p := by
    intro p
    simp [trivialRun]
  exact (Measures.firstTime_eq_zero_iff (P := fun s : State (Fin 1) => ∀ p, 1 ≤ s.energy p)
    (c := trivialRun.states) (h := h)).mpr h0

/-! ## Sanity: the goals are not trivially true -/

/-- A run in which the particle acts with an **empty battery**: it is stressed and
acts all the same.  This is the failure the family is about -- a particle that
cannot pay for its action. -/
def emptyRun : Run (Fin 1) where
  energy := fun _ _ => 0
  harvest := fun _ _ => 0
  acts := fun _ _ => True

/-- **The goal of the family is not trivial**: a particle that acts with an empty
battery does not pay for its action. -/
theorem not_goal_of_emptyRun : ¬ Goal trivialSources 1 emptyRun := by
  rintro ⟨hpay, -, -, -⟩
  have h := hpay 0 soleParticle trivial
  have h' : 1 ≤ emptyRun.energy 0 soleParticle := h
  simp [emptyRun] at h'

/-- **The goal of the variant `unfair` is not trivial**. -/
theorem not_goalUnfair_of_emptyRun : ¬ GoalUnfair trivialSources 1 emptyRun :=
  not_goal_of_emptyRun

/-- A run in which the **battery fills out of nothing**: the energy of the system
grows although nothing is harvested.  This is the failure of the conservation
condition. -/
def freeEnergyRun : Run (Fin 1) where
  energy := fun t _ => t + 1
  harvest := fun _ _ => 0
  acts := fun _ _ => True

/-- **The goal of the family is not trivial**: energy that appears out of nothing is
not conserved. -/
theorem not_goal_of_freeEnergyRun : ¬ Goal trivialSources 1 freeEnergyRun := by
  rintro ⟨-, -, hcons, -⟩
  have h := hcons 0
  have h' : (∑ p, freeEnergyRun.energy 1 p) + 1 * (Finset.univ.filter (freeEnergyRun.acts 0)).card
      ≤ (∑ p, freeEnergyRun.energy 0 p) + ∑ p, freeEnergyRun.harvest 0 p := h
  norm_num [freeEnergyRun] at h'

/-- The particle of `emptyRun` is stressed in every round, so the goal of the paper
in its own words fails on it. -/
theorem not_goalStressed_of_emptyRun : ¬ GoalStressed 1 emptyRun := by
  rintro ⟨k, hk, -⟩
  have h := hk soleParticle 0
  have hst : StaysStressed emptyRun 1 soleParticle 0 (k + 1) := by
    intro j hj
    show emptyRun.energy (0 + j) soleParticle < 1
    simp [emptyRun]
  exact h hst

/-- The **temporal reading** of the goal is not met by every run either: a particle
that acts with an empty battery does not pay for its action. -/
theorem not_goalTemporal_of_emptyRun : ¬ GoalTemporal 1 emptyRun := by
  rintro ⟨hpay, -⟩
  obtain ⟨t₀, ht₀⟩ := hpay
  have h := ht₀ t₀ le_rfl
  have h' := h soleParticle trivial
  simp [emptyRun, Run.states] at h'

/-- **The goal of the family is not met by every run**. -/
theorem goal_not_trivial : ¬ (∀ r : Run (Fin 1), Goal trivialSources 1 r) :=
  fun h => not_goal_of_emptyRun (h emptyRun)

/-- **The goal of the variant `unfair` is not met by every run**. -/
theorem goalUnfair_not_trivial : ¬ (∀ r : Run (Fin 1), GoalUnfair trivialSources 1 r) :=
  fun h => not_goalUnfair_of_emptyRun (h emptyRun)

/-- **The temporal reading of the goal is not met by every run**. -/
theorem goalTemporal_not_trivial : ¬ (∀ r : Run (Fin 1), GoalTemporal 1 r) :=
  fun h => not_goalTemporal_of_emptyRun (h emptyRun)

/-- **The goal of the paper in its own words is not met by every run**. -/
theorem goalStressed_not_trivial : ¬ (∀ r : Run (Fin 1), GoalStressed 1 r) :=
  fun h => not_goalStressed_of_emptyRun (h emptyRun)

end
end MobilityMatters.Survey.EnergyDistributionAmoebots
