module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Matter.Amoebots
public import MobilityMatters.Matter.LCM
public import MobilityMatters.Specs.Matter
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/ScatteringAmoebots/Models.lean`.
-/

/-!
# Scattering of particles: the goal of the family, its measures and its defaults

The survey's family `scattering-amoebots` (`data/problems/scattering-amoebots.json`,
model *programmable-matter*) is the problem of **scattering** a crowd of
**particles** on the **triangular lattice**.  Its statement: "From any initial
**configuration** of `n` **contracted** particles (each occupying one node of the
triangular lattice), the particles must reach a configuration in which no two
occupy neighbouring nodes (a **scattered** configuration), and stop."

The particles are **oblivious** and **silent** (SILBOT, [DAngelo2020Silent]): a
particle keeps no state between two **activations** and sends no message, so it
decides from its **view** -- the state of the six **neighbouring** nodes -- alone.
The scheduler of the variant is the **weak** one: an activation's look, compute and
move need not be atomic, and concurrent activations may interfere.

This file gives the family its **goal**, its **measures** and its **defaults**,
once; the variants of a family differ in their *assumptions*, and this family has
two variants, `silbot` (adversarial activation, [Navarra2025Scattering] Thm 4) and
`event-driven` (event-driven activation, [Navarra2025Scattering] Thm 6).

## The model

A **particle** is an anonymous computing unit of constant size that occupies one
node of the triangular lattice (**contracted**) or two neighbouring nodes
(**expanded**) ([Derakhshandeh2014Amoebot], §2).  A **configuration** is the set
of the nodes the particles occupy; a **run** is the sequence of the configurations,
one per round.  The particles are anonymous and the goal is about the
configuration, so an **instance** of the family is exactly its initial
configuration: "from *any* initial configuration" is what the family's statement
says, and it is the *instances* of the model that range over the configurations.

The goal of the family is the **spec predicate** `MobilityMatters.Specs.ScattersParticles`
(`MobilityMatters/Specs/Matter.lean`, tagged `-- problem: scattering-amoebots`);
it is *reused* here and not restated.  It says two things at once: the
configuration is **scattered** at some round -- no two of the nodes it occupies are
neighbouring -- and the configuration does not change any more from that round on,
that is, the particles **stop**.

The family has **one** goal, `Scatters`, and both variants ask for it;
`InstanceGoal` and `ExecGoal` are two *readings* of that same goal -- on an
instance of the family, and on an execution of the Look–Compute–Move engine --
and not a second goal.

Two remarks on the specification, both of them facts about the model rather than
choices:

* it is stated over the **nodes**, so an **expanded** particle at the final round
  would violate it: an expanded particle occupies two *neighbouring* nodes, and the
  goal of the family therefore requires the particles to be **contracted** when
  they stop (`not_scattered_of_expanded` below);
* the second half -- the configuration does not change any more -- is what makes
  the goal a **terminating** one: the particles have nothing left to do.

## The measures

The family records two measures (`data/problems/scattering-amoebots.json`,
§measures):

* the **time**: "asynchronous rounds".  A **round** is "an interval of time in
  which every particle is activated at least once" ([DAngelo2020Silent], §I); the
  engine of `Common/Round.lean` counts its own rounds, and the relation between
  the two is **PENDING**, `MobilityMatters/Matter/LCM.lean`.  The round-based
  reading of the measure is `ScatteringTime`, the time of first success of
  `Common/Goals.lean`;
* the **moves**: "total expansions and contractions (work)".  This is `Moves`, the
  work the particles do in the rounds before they are scattered
  (`ScatteringMoves`).

The generator of `MobilityMatters/Formalization/Claims.lean` maps the survey's two
time-like measures (`time` and `moves`) onto the **one** time measure of
`Formalization.Model` (`scripts/formalize.py`, §measures); the model of the variant
has to say which of the two it carries.  For the amoebot model the **moves** are
the natural one, since the rounds of the weak scheduler are not the rounds of the
engine.

## The variants, their assumptions, and their Lean components

The table below records the Lean reading of the variants. The axes the survey does
not mention take the family's defaults (`defaultsFor` below).

| variant | its assumptions (`data/problems/scattering-amoebots.json`) | the Lean component of each |
|---|---|---|
| `silbot` (the **standard** variant) | memory = oblivious; scheduler = weak | the goal → `Scatters`, the spec predicate `Specs.ScattersParticles` (tagged `-- problem: scattering-amoebots`); memory → `Matter.ObliviousRule` (`MobilityMatters/Matter/Amoebots.lean`); scheduler → `Matter.WeakScheduler` (same file); the axes the variant leaves out: orientation → `Matter.NoOrientation`; algorithm → `Matter.DeterministicRule`; shape → `Shape/Any`; connectivity → `Connectivity/Free`; the model → `model_silbot` (`Survey/ScatteringAmoebots/Models/Silbot.lean`) |
| `event-driven` | activation = event-driven; memory = oblivious; scheduler = weak | as `silbot`, with activation → `Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.EventDriven`; the model → `model_event_driven` (`Survey/ScatteringAmoebots/Models/EventDriven.lean`) |

The survey's data records **no** ignored axis for this family (the JSON has no
`ignore_axes`): every axis of the model *programmable-matter* is read by the model
of a variant.

The models of both variants exist (generated, `Survey/ScatteringAmoebots/Models/`),
assembled by the amoebot assembler (`Assemble/Matter/Amoebot.lean`); the event-driven
activation of [Navarra2025Scattering] (ED-Async, pp. 5-6) is the activation value
`Activation/EventDriven` of the family.  **PENDING**: the relation between the engine's
epochs and the survey's asynchronous rounds (`MobilityMatters/Matter/LCM.lean`).

## The audit of hub task 134 (contract of 17 Nov 2026, approved)

The generated models against [Navarra2025Scattering]; the paper assumptions and their
Lean reading are listed in the docstrings of the two models.

* **D1** (fixed by hub task 147): connectivity `free` imposes no connectivity condition on
  admitted runs. A scattered placement of two or more particles is disconnected (Def. 4, p. 2).
* **D2** (fixed by hub task 147): shape `any` permits disconnected starts, as in "any placement
  of n contracted particles over any n nodes" (§4.1.2, p. 6).
* **D3** (fixed by hub task 147): the family input requires `ContractedInit` (Def. 2, p. 2).
* **D4-D7** (recorded, no fix): expansion semantics (revocation allowed), the fair
  round-atomic weak scheduler, the event-driven fairness "later" for "as soon as", and
  the orientation `none` chosen per round.  **D8** (engine follow-up): no library lemma
  yet that the admitted runs of these schedulers keep the particles on distinct nodes.

The audit describes the old engine.  Both variants now use the SILBOT engine
(`Assemble/Matter/Silbot.lean`), which settles D4, D5 and D8; the variant `event-driven` reads
"as soon as" (`Silbot.EDAtOnce`, epochs `Silbot.EDAtOnceEpoch`; coordinator ruling of
30 Dec 2026).

The other precondition of the survey's result, the **1-hop view**, is the view of
the amoebot model itself: `Matter.lookFrom` reads the state of the six
**neighbouring** nodes and nothing else
(`MobilityMatters/Matter/LCM.lean`).

The survey's claims of the family are stated over a model of it, in the namespace
`MobilityMatters.Formalization.Claims.scattering_amoebots`; the status of every
obligation is in `verify/survey/scattering-amoebots.md`.

## What is proved here

* the goal of the family **is** the specification `Specs.ScattersParticles`
  (`scatters_iff_specs`), and it holds exactly when the particles are scattered
  at some round and stop there (`scatters_iff`);
* the two halves of the goal: the particles **are scattered** at some round
  (`scatters_scattered`) and they **stop** (`scatters_stable`), and the goal is an
  "eventually forever" goal in the vocabulary of `MobilityMatters.Common.Goals`
  (`scatters_eventuallyForever`);
* the goal on an execution of the Look–Compute–Move engine of the amoebot model
  (`ExecutionConfig`, `ExecGoal`), and the fact that a scattered configuration
  contains no expanded particle (`not_scattered_of_expanded`);
* the **measures**: the scattering time is the time of first success of
  `Common/Goals.lean` (`scatteringTime_spec`, `scatteringTime_le`,
  `scatteringTime_eq_zero`), and the work is the number of expansions and
  contractions (`actionWork`, `roundMoves`, `Moves`, `ScatteringMoves`); the
  measure is not vacuous: the idle execution, in which no particle is ever
  activated, does `0` moves (`Moves_of_idle`);
* the **inclusions** between the values of the axes the family uses: the weak
  scheduler is the weakest value of the axis, so an execution under the strong
  scheduler -- and hence under the sequential one -- is an execution under it
  (`weakScheduler_of_strong`, `weakScheduler_of_sequential`);
* the **defaults** of the family: the assumptions the survey records for the
  variant `silbot` (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the family defaults of the axes the variant does not
  record (`defaultsFor`), the **standard values** of the family
  (`standardAssumptions`, checked by `standardAssumptions_agree`), and the fact
  that every axis of the model has a value in them
  (`standardAssumptions_has_every_axis`);
* **sanity**: the goal of the family is met on a trivial instance -- the two
  particles at the nodes `(0,0)` and `(3,0)`, which are not neighbouring nodes,
  standing still (`farRun_scatters`) -- and it is not met by every run: the two
  particles at the neighbouring nodes `(0,0)` and `(1,0)`, standing still, are
  never scattered (`nearRun_not_scatters`, `scatters_not_trivial`).

No result of the survey is proved here: the results of the family are statements
about *algorithms*, and the model of the variant -- with its schedule, its views
and its actions -- is built in the layer above this one
(`MobilityMatters/Survey/ScatteringAmoebots/Models/`).

[Derakhshandeh2014Amoebot]: https://doi.org/10.1145/2612669.2612712
[Derakhshandeh2015Leader]: https://doi.org/10.1007/978-3-319-21999-8_8
[DAngelo2020Silent]: https://doi.org/10.1109/ACCESS.2020.3038174
[Navarra2023Line]: https://arxiv.org/abs/2307.16731
[Navarra2025Scattering]: https://doi.org/10.1016/j.jpdc.2025.105129
[Suzuki1999Formation]: https://doi.org/10.1137/S009753979628292X
-/

namespace MobilityMatters.Survey.ScatteringAmoebots

open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Specs
open MobilityMatters.Formalization

/-! ## The model -/

/-- A **configuration** of the particles: the set of the **nodes** of the triangular
lattice that they occupy.  A particle is **contracted** when it occupies one node
and **expanded** when it occupies two neighbouring ones
([Derakhshandeh2014Amoebot], §2). -/
abbrev ParticleConfig : Type := Set Node

/-- An **instance** of the family: the initial **configuration** of the particles.
The particles are anonymous and the goal is about the configuration, so an
instance is exactly the set of the nodes the particles occupy at the start; the
family's statement asks for the goal to be met from *every* instance. -/
abbrev Instance : Type := ParticleConfig

/-- A **contracted start** ([Navarra2025Scattering] Def. 2, p. 2; §4.1.2, p. 6: "any
placement of n contracted particles over any n nodes"): every particle starts
contracted, its shape has no tail.  The input condition of the family's instances
approved in the audit of hub task 134 (D3); the family goal's `input`
(`Assemble/Matter/Assumptions/Goal/ScatteringAmoebots.lean`) reads it (wired by hub
task 147, 25 Nov 2026). -/
def ContractedInit {ι : Type*} (init : ι → Amp) : Prop :=
  ∀ i, (init i).tail = none

/-- Particles placed contracted at any nodes form a contracted start. -/
theorem contractedInit_of_heads {ι : Type*} (h : ι → Node) :
    ContractedInit (fun i => ({ head := h i, tail := none } : Amp)) :=
  fun _ => rfl

/-- A start with an expanded particle is not a contracted start: the condition is
not vacuous. -/
theorem not_contractedInit_of_tail {ι : Type*} {init : ι → Amp} {i : ι} {t : Node}
    (h : (init i).tail = some t) : ¬ ContractedInit init := fun hc => by
  simp [hc i] at h

/-! ## The goal of the family -/

/-- A configuration is **scattered** when no two of the nodes it occupies are
**neighbouring** nodes of the triangular lattice: no two particles occupy
neighbouring nodes. -/
def Scattered (cfg : ParticleConfig) : Prop :=
  ∀ x ∈ cfg, ∀ y ∈ cfg, ¬ lattice.Adj x y

/-- **The goal of the family `scattering-amoebots`**: the particles reach a
**scattered** configuration -- no two particles occupy neighbouring nodes -- and
they stop there.

This is the specification of the family, `MobilityMatters.Specs.ScattersParticles`
(`MobilityMatters/Specs/Matter.lean`, tagged `-- problem: scattering-amoebots`);
it is reused, not restated. -/
def Scatters (S : ℕ → ParticleConfig) : Prop := Specs.ScattersParticles S

/-- The goal of the family **is** the specification of the family: nothing is
restated, the spec predicate is reused. -/
theorem scatters_iff_specs {S : ℕ → ParticleConfig} :
    Scatters S ↔ Specs.ScattersParticles S := Iff.rfl

/-- The goal of the family, on an instance: the run starts in the configuration of
the instance, the particles reach a **scattered** configuration, and they stop
there. -/
def InstanceGoal (inst : Instance) (S : ℕ → ParticleConfig) : Prop :=
  S 0 = inst ∧ Scatters S

/-- The goal of the family, read on the configurations: the particles are
**scattered** at some round, and the configuration does not change any more from
that round on -- that is, the particles **stop**. -/
theorem scatters_iff {S : ℕ → ParticleConfig} :
    Scatters S ↔ ∃ T, Scattered (S T) ∧ ∀ t ≥ T, S t = S T := by
  constructor
  · rintro ⟨T, h, hstay⟩
    exact ⟨T, h, hstay⟩
  · rintro ⟨T, h, hstay⟩
    exact ⟨T, h, hstay⟩

/-- The first half of the goal: the particles **are scattered** at some round. -/
theorem scatters_scattered {S : ℕ → ParticleConfig} (h : Scatters S) :
    ∃ T, Scattered (S T) := by
  obtain ⟨T, hscattered, -⟩ := h
  exact ⟨T, hscattered⟩

/-- The second half of the goal: the particles **stop** -- from some round on the
configuration does not change any more. -/
theorem scatters_stable {S : ℕ → ParticleConfig} (h : Scatters S) :
    ∃ T, ∀ t ≥ T, S t = S T := by
  obtain ⟨T, -, hstay⟩ := h
  exact ⟨T, hstay⟩

/-- The goal of the family is an **"eventually forever"** goal, in the vocabulary
of `MobilityMatters.Common.Goals`: from some round on, the configuration is
scattered. -/
theorem scatters_eventuallyForever {S : ℕ → ParticleConfig} (h : Scatters S) :
    EventuallyForever S Scattered := by
  obtain ⟨T, hscattered, hstay⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  have h' : S t = S T := hstay t ht
  intro x hx y hy
  rw [h'] at hx hy
  exact hscattered x hx y hy

/-- A scattering run is **eventually constant**: from the round at which the
particles are scattered, the configuration does not change any more.  This is the
"terminating" reading of the goal. -/
theorem scatters_eventuallyConstant {S : ℕ → ParticleConfig} (h : Scatters S) :
    ∃ T, ∀ t ≥ T, S t = S T := scatters_stable h

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **configuration** of the particles in an execution of the Look–Compute–Move
engine of the amoebot model: the set of the nodes they occupy. -/
def ExecutionConfig {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) : ℕ → ParticleConfig :=
  fun t => occupiedNodes (fun i => (e.conf t i).1.1)

/-- The goal of the family, read on an execution of the Look–Compute–Move engine of
the amoebot model: the particles reach a scattered configuration and stop there. -/
def ExecGoal {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) : Prop :=
  Scatters (ExecutionConfig e)

/-- A **scattered** configuration contains no two neighbouring nodes, so a particle
that is still **expanded** at the final round -- occupying two neighbouring nodes
-- makes it impossible.  The goal of the family therefore requires the particles
to be **contracted** when they stop. -/
theorem not_scattered_of_expanded {ι : Type*} {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S} {e : Execution (amoebaSystem ι) alg} {T : ℕ} {i : ι}
    (hwf : (e.conf T i).1.1.WellFormed) (hexp : (e.conf T i).1.1.expanded) :
    ¬ Scattered (ExecutionConfig e T) := by
  obtain ⟨t, ht⟩ := hexp
  have htail : (e.conf T i).1.1.tail = some t := ht
  have hadj : lattice.Adj (e.conf T i).1.1.head t := by
    simp only [Amp.WellFormed, htail] at hwf
    exact hwf
  intro hscattered
  exact hscattered _ ⟨i, Amp.mem_occupied_head (e.conf T i).1.1⟩ _
    ⟨i, Amp.mem_occupied_tail (e.conf T i).1.1 t htail⟩ hadj

/-! ## The measures -/

/-- The **scattering time**: the first round in which the configuration is
scattered.  This is the round-based reading of the survey's `time` measure
("asynchronous rounds", `data/problems/scattering-amoebots.json`, §measures); the
asynchronous round itself is **PENDING**, `MobilityMatters/Matter/LCM.lean`. -/
noncomputable abbrev ScatteringTime (S : ℕ → ParticleConfig)
    (h : ∃ t, Scattered (S t)) : ℕ :=
  Measures.firstTime (P := Scattered) (c := S) h

/-- In the round of the scattering time the configuration is scattered. -/
theorem scatteringTime_spec {S : ℕ → ParticleConfig} {h : ∃ t, Scattered (S t)} :
    Scattered (S (ScatteringTime S h)) :=
  Measures.firstTime_spec (h := h)

/-- The scattering time is the *least* round in which the configuration is
scattered. -/
theorem scatteringTime_le {S : ℕ → ParticleConfig} {h : ∃ t, Scattered (S t)} {t : ℕ}
    (ht : Scattered (S t)) : ScatteringTime S h ≤ t :=
  Measures.firstTime_le (h := h) ht

/-- The scattering time of a run whose configuration is already scattered in round
`0` is `0`. -/
theorem scatteringTime_eq_zero {S : ℕ → ParticleConfig} (h : ∃ t, Scattered (S t))
    (h0 : Scattered (S 0)) : ScatteringTime S h = 0 :=
  (Measures.firstTime_eq_zero_iff (h := h)).2 h0

/-- The **work** of an action: an **expansion** or a **contraction** costs one
**move**; a particle that stays put costs nothing.  The **handover** is the
contraction half of the handover of [Derakhshandeh2015Leader], §2 -- the
neighbour's expansion into the freed node is that particle's own action, and is
counted in its own round. -/
abbrev actionWork : AmpAction → ℕ := Matter.actionWork

/-- The number of **moves** the particle `i` makes in the round `t` of an
execution: nothing when it is not activated in that round, and the work of its
action otherwise.

An action that is not **enabled** -- an expansion into a node that another
particle occupies, say -- is still counted: the particle performed the action, and
the engine leaves it where it is ([Derakhshandeh2014Amoebot], §2: "if a movement
is not executable, the respective action is not enabled").  This is the usual
reading of the **work** of the amoebot model, where every step of the algorithm
costs one step. -/
noncomputable abbrev roundMoves {ι : Type*} {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S} (e : Execution (amoebaSystem ι) alg)
    (t : ℕ) (i : ι) : ℕ :=
  Matter.roundMoves e t i

/-- The number of **moves** -- total expansions and contractions, that is, the
**work** -- the particles of the execution make in the first `T` rounds.  This is
the survey's measure `moves` ("total expansions and contractions (work)",
`data/problems/scattering-amoebots.json`, §measures). -/
noncomputable abbrev Moves {ι : Type*} [DecidableEq ι] {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S} (e : Execution (amoebaSystem ι) alg)
    (particles : Finset ι) (T : ℕ) : ℕ :=
  Matter.MovesOf e particles T

/-- The **work** done up to the round in which the particles are scattered: the
survey's measure `moves`, read on the round at which the goal is met. -/
noncomputable def ScatteringMoves {ι : Type*} [DecidableEq ι] {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S} (e : Execution (amoebaSystem ι) alg)
    (particles : Finset ι) (h : ∃ t, Scattered (ExecutionConfig e t)) : ℕ :=
  Moves e particles (ScatteringTime (ExecutionConfig e) h)

/-- The **idle** execution of the amoebot model: no particle is ever activated, so
nothing happens at all ([Suzuki1999Formation], §2: a particle that is not in the
set of active particles keeps its position). -/
noncomputable def idleExec {ι : Type*} (alg : Algorithm (amoebaSystem ι) Unit)
    (c : Configuration (amoebaSystem ι) Unit) : Execution (amoebaSystem ι) alg where
  conf := fun _ => c
  sched := fun _ => ∅
  adv := fun _ => fun _ => ⟨0, false⟩
  step_eq := by
    intro t
    have h : step (amoebaSystem ι) alg ∅ (fun _ => ⟨0, false⟩) c = c :=
      step_of_no_active (amoebaSystem ι) alg (fun _ => ⟨0, false⟩) c
    exact h.symm

/-- The **moves** measure of the idle execution is `0`: a particle that is not
activated does not move.  The measure is therefore not vacuous. -/
theorem Moves_of_idle {ι : Type*} [DecidableEq ι] {alg : Algorithm (amoebaSystem ι) Unit}
    (c : Configuration (amoebaSystem ι) Unit) (particles : Finset ι) (T : ℕ) :
    Moves (idleExec alg c) particles T = 0 := by
  simp [Moves, Matter.MovesOf, Matter.roundMoves, idleExec]

/-! ## The inclusions between the values of the axes the family uses -/

/-- The **weak** scheduler is the weakest value of the axis: an execution under
the strong scheduler -- in which every activation is atomic and the adversary
orders them fairly -- is an execution under the weak one.  This is the inclusion
of the shared layer, `Matter.strong_is_weak`. -/
theorem weakScheduler_of_strong {r : Run ι} (h : StrongScheduler r) : WeakScheduler r :=
  Matter.strong_is_weak h

/-- The **sequential** scheduler -- one particle active at a time -- is in
particular a strong one, and hence a weak one.  An algorithm proved under the
sequential scheduler of the amoebot model ([Derakhshandeh2015Leader], §2) therefore
runs under the weak scheduler of the variant `silbot`. -/
theorem weakScheduler_of_sequential {r : Run ι} (h : SequentialScheduler r) :
    WeakScheduler r :=
  weakScheduler_of_strong (Matter.sequential_is_strong h)

/-! ## The defaults of the family -/

/-- The assumptions the survey records for the variants
(`data/problems/scattering-amoebots.json`): `silbot`: memory = oblivious, scheduler =
weak; `event-driven`: activation = event-driven, memory = oblivious, scheduler = weak. -/
def surveyAssumptions : String → Assumptions
  | "silbot" => [("memory", "oblivious"), ("scheduler", "weak")]
  | "event-driven" => [("activation", "event-driven"), ("memory", "oblivious"),
      ("scheduler", "weak")]
  | _ => []

/-- The unrecorded axes of the scattering family. Shape and connectivity use
the family-specific readings approved for [Navarra2025Scattering] in hub task 147. -/
def matterDefaults : Assumptions :=
  [("algorithm", "deterministic"), ("connectivity", "free"),
    ("orientation", "none"), ("shape", "any")]

/-- The values of the axes this family does not record for either variant. -/
def defaultsFor : Assumptions := matterDefaults

/-- The **assumptions of a variant**: the ones the survey records, together with
the defaults of the axes it does not record. -/
def variantAssumptions (v : String) : Assumptions :=
  surveyAssumptions v ++ defaultsFor

/-- The **standard values** of the family: the assumptions of the standard variant
`silbot`, together with the defaults of the axes it does not mention. -/
def standardAssumptions : Assumptions := variantAssumptions "silbot"

/-- The **axes** of the model `programmable-matter`, in the order the survey
records them (`data/problems/scattering-amoebots.json`, §axis_order). -/
def matterAxes : List String :=
  ["memory", "scheduler", "orientation", "algorithm", "shape", "connectivity"]

/-- The **axes the family ignores**: none.  The survey's data records no ignored
axis for this family (`data/problems/scattering-amoebots.json` has no
`ignore_axes`): every axis of the model is read by the model of a variant. -/
def ignoredAxes : List String := []

/-- The **standard values** of the family are the assumptions of the standard
variant `silbot`: the oblivious, silent particles of SILBOT under the weak
scheduler, together with the defaults of the axes the variant does not mention
(no orientation, a deterministic algorithm, an unrestricted initial shape,
and no connectivity condition). -/
theorem standardAssumptions_agree :
    ("memory", "oblivious") ∈ standardAssumptions ∧
      ("scheduler", "weak") ∈ standardAssumptions ∧
      ("orientation", "none") ∈ standardAssumptions ∧
      ("algorithm", "deterministic") ∈ standardAssumptions ∧
      ("shape", "any") ∈ standardAssumptions ∧
      ("connectivity", "free") ∈ standardAssumptions := by
  simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor, matterDefaults]

/-- **Every axis of the model has a value** in the standard assumptions of the
family: the ones the survey records keep their value, and the others take the
family's default value. -/
theorem standardAssumptions_has_every_axis :
    ∀ a ∈ matterAxes, ∃ v, (a, v) ∈ standardAssumptions := by
  intro a ha
  simp only [matterAxes, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"oblivious", by
      simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor, matterDefaults]⟩
  · exact ⟨"weak", by
      simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor, matterDefaults]⟩
  · exact ⟨"none", by
      simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor, matterDefaults]⟩
  · exact ⟨"deterministic", by
      simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor, matterDefaults]⟩
  · exact ⟨"any", by
      simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor, matterDefaults]⟩
  · exact ⟨"free", by
      simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor, matterDefaults]⟩

/-- The standard assumptions of the family record nothing on the axes the family
ignores: those are fixed by the family's statement, not by the variant. -/
theorem standardAssumptions_no_ignored_axis :
    ∀ p ∈ standardAssumptions, p.1 ∉ ignoredAxes := by
  simp [standardAssumptions, ignoredAxes, variantAssumptions, surveyAssumptions, defaultsFor,
    matterDefaults]

/-- The axes the family ignores are not among the axes of the model: the family
ignores no axis at all. -/
theorem ignoredAxes_no_axis : ∀ a ∈ ignoredAxes, a ∉ matterAxes := by
  simp [ignoredAxes, matterAxes]

/-! ## The trivial instances -/

/-- The node `(1,0)` is a **neighbour** of the node `(0,0)`: it is the node in the
direction `0` of the lattice. -/
theorem adj_origin_one : lattice.Adj (0, 0) (1, 0) := by
  refine ⟨0, ?_⟩
  simp [dirVec]

/-- The node `(3,0)` is **not** a neighbour of the node `(0,0)`: it is three steps
away on the lattice, and not one. -/
theorem not_adj_origin_three : ¬ lattice.Adj (0, 0) (3, 0) := by
  rintro ⟨d, hd⟩
  have hd' : (3 : ℤ) = (0 : ℤ) + (dirVec d).1 := by
    have h := congrArg Prod.fst hd
    simpa [Prod.ext_iff] using h
  fin_cases d <;> simp [dirVec] at hd'

/-- The node `(0,0)` is **not** a neighbour of the node `(3,0)`: the neighbourship
of the triangular lattice is symmetric ([Derakhshandeh2014Amoebot], §2). -/
theorem not_adj_three_origin : ¬ lattice.Adj (3, 0) (0, 0) := by
  intro h
  exact not_adj_origin_three h.symm

/-- The **trivial instance** of the family: two particles, one at the node `(0,0)`
and one at the node `(3,0)`.  The two nodes are not neighbouring, so the
configuration is already scattered. -/
def farNodes : ParticleConfig := {(0, 0), (3, 0)}

/-- The run of the trivial instance: the two particles stand still. -/
def farRun : ℕ → ParticleConfig := fun _ => farNodes

/-- The configuration of the trivial instance is **scattered**: the two particles
occupy two nodes that are not neighbouring. -/
theorem farNodes_scattered : Scattered farNodes := by
  intro x hx y hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact lattice.loopless.irrefl (0, 0)
  · exact not_adj_origin_three
  · exact not_adj_three_origin
  · exact lattice.loopless.irrefl (3, 0)

/-- The **crowded instance** of the family: two particles, one at the node `(0,0)`
and one at the **neighbouring** node `(1,0)`. -/
def nearNodes : ParticleConfig := {(0, 0), (1, 0)}

/-- The run of the crowded instance: the two particles stand still. -/
def nearRun : ℕ → ParticleConfig := fun _ => nearNodes

/-- The configuration of the crowded instance is **not scattered**: the two
particles occupy two neighbouring nodes. -/
theorem nearNodes_not_scattered : ¬ Scattered nearNodes := by
  intro h
  exact h (0, 0) (by simp [nearNodes]) (1, 0) (by simp [nearNodes]) adj_origin_one

/-! ## Sanity: the goal can be met, and it is not met by every run -/

/-- **The goal of the family is satisfiable**: on the trivial instance the two
particles stand on two nodes that are not neighbouring, and they stay there: the
configuration is scattered from the start and never changes. -/
theorem farRun_scatters : Scatters farRun := by
  refine ⟨0, farNodes_scattered, fun t _ => ?_⟩
  rfl

/-- **The goal of the family is not trivial**: the two particles of the crowded
instance stand on neighbouring nodes and never move, so the configuration is
never scattered. -/
theorem nearRun_not_scatters : ¬ Scatters nearRun := by
  rintro ⟨T, hscattered, -⟩
  have h : Scattered nearNodes := hscattered
  exact nearNodes_not_scattered h

/-- **The goal of the family is not met by every run**: the run of the crowded
instance is a counterexample. -/
theorem scatters_not_trivial : ¬ (∀ S : ℕ → ParticleConfig, Scatters S) :=
  fun h => nearRun_not_scatters (h nearRun)

/-- The goal of the family, on the trivial instance: the run starts in the
configuration of the instance, the particles are scattered, and they stop. -/
theorem farRun_goal : InstanceGoal farNodes farRun :=
  ⟨rfl, farRun_scatters⟩

/-- The goal of the family is not met on the crowded instance by a run that does
not move: the particles standing still never scatter. -/
theorem nearRun_goal_fails : ¬ InstanceGoal nearNodes nearRun := by
  rintro ⟨-, h⟩
  exact nearRun_not_scatters h

end MobilityMatters.Survey.ScatteringAmoebots
