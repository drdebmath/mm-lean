module

public import MobilityMatters.Common.Goals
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
`MobilityMatters/Survey/AlignmentAmoebots/Models.lean`.
-/

/-!
# Alignment: the goal of the family, and its measures

The survey's family `alignment-amoebots` (`data/problems/alignment-amoebots.json`)
is a family of **programmable matter**.  Every **particle** occupies a **node** of
the **triangular lattice** and carries one of `q ≥ 2` **orientations**: a *spin*, a
state of the particle and not a sense of direction on the lattice ("the state of a
particle, one of `q ≥ 2` values (a spin, drawn as an arrow or a colour)",
`alignment-amoebots.json`, §glossary).  The particles run a local **Markov chain**:
one particle is activated at a time, and it either **steps** (it moves to a
neighbouring node) or **turns** (it changes its orientation), with equal
probability; a step is accepted with a probability that grows with the gain in
**neighbours** (the bias `λ`) and in **agreeing neighbours** (the bias `γ`), and a
turn with a probability that grows with the gain in agreeing neighbours
([Kedia2022Alignment], §3, "Compression and Alignment in Connected SOPS").

The goal of the family is **not** a temporal goal over a run: it is a statement
about the **stationary distribution** of that Markov chain.  The system should be
**aligned** -- one orientation carried by most of the particles -- with high
probability in the stationary distribution when the bias is large
([Kedia2022Alignment], §3.2, Definition 10: "there exists an orientation
`θ ∈ {0, …, q − 1}`, such that the number of particles of orientation `θ` is at
least `(1 − δ)n`"; Theorem 11), and **not aligned** -- the orientations about
equally common -- when the bias is small (§3.3, Theorem 20).  The same chain is
used in the setting in which the system may **disconnect** (§4).

This file gives the goal of the family **once**, the **measures** the survey
records for it, and the **defaults** and the **ignored axes** of the family.  The
specification of the family is the one already written down in
`MobilityMatters.Specs` and tagged `-- problem: alignment-amoebots`:
`Specs.Aligns`, "one of the `q` orientations is carried by at least a `1 - δ`
fraction of the particles, with probability at least `1 - ε`"; the goal below is
built on that predicate, not on a second copy of it.

## The model

An **instance** of the family is `q` and a distribution `π` over the
configurations of the particles: the **nodes** that are occupied, together with the
**orientation** of the particle that occupies each of them.  A **run** of the
family is the trajectory of the Markov chain, one configuration per round; the
**stationary distribution** `π` is the distribution the chain converges to, and
the goal is a statement about `π`.

The particles are **anonymous** (one algorithm for all of them), they have
**constant memory** and communicate only with their **neighbours**, and the
**scheduler** of the standard variant is **sequential**: at most one particle is
active at a time ([Derakhshandeh2015Leader], §2: "only one particle can be active
at a time").  The **algorithm** is **randomized**: the chain is a product of fair
coins.  The **orientation** axis of the model is at its weakest value: the
particles share no common orientation and no chirality, each labelling the six
directions of the lattice in its own order.  The initial **shape** is connected
and may have holes, and the system must stay **connected** during the execution.

Two different things are called an *orientation* in this family, and the survey
uses the word for both.  The **orientation of the axis** is the local frame of a
particle -- which of the six directions it calls `0` -- and it is the thing the
axis `orientation` of the model *programmable matter* is about.  The
**orientation of a particle** is its **spin**, the state of the family, drawn as
an arrow or as a colour.  The two are independent: a particle labels the
directions of the lattice as it likes, and carries a spin that its neighbours can
read.

The particles of this family carry an extra piece of state that the classical
amoebot model does not have: their **orientation** is visible to their
neighbours, since a particle compares its orientation with the orientations of the
neighbours it sees.  In the Look–Compute–Move engine of `Common/Round.lean` that
state is the **light** of the particle, so the family needs an *oriented* amoebot
system; the system of `Matter/LCM.lean` has a trivial light (the particles of the
amoebot model are **silent**, [DAngelo2020Silent]), and the oriented one is
**PENDING**, with the randomised engine (hub task 143).

## The goals

The family has **one** goal variant, and so **one** goal.

| goal | the survey's words | the Lean definition |
|---|---|---|
| alignment (the variant `stochastic`) | "the system should be **aligned** (most particles share an orientation) or not, depending on the **bias**, with high probability in the stationary distribution" | `Aligns`, the spec predicate `Specs.Aligns` (tagged `-- problem: alignment-amoebots`) |

The **non-alignment** half of the statement ("or not, depending on the bias") is
the same predicate read with a different `δ`: the configuration is *not* aligned
when no orientation is carried by more than a `1/q` fraction of the particles
([Kedia2022Alignment], §3.3, Theorem 20).  It is the *complement* of the goal,
and it is what the `δ` of the goal measures.

## The variants, their assumptions, and their Lean components

Every value of every axis is defined **once**, at the most general layer it makes
sense at, and the table below says where it lives.  `PENDING` means that the
component does not exist yet and names the layer file it will come from.  The axes
the JSON does not mention are the **defaults** of the family: they take the
level-`0` value of the axis, that is, the most hostile one (`defaultsFor` below).

| variant | its assumptions (`data/problems/alignment-amoebots.json`) | the Lean component of each |
|---|---|---|
| `stochastic` (the **standard** variant) | memory = constant; scheduler = sequential; algorithm = randomized | goal → `Aligns`; memory → `Matter.ConstantMemoryRule`; scheduler → `Matter.SequentialScheduler` and `Schedule.IsSequential`; algorithm → `Matter.RandomizedRule`; the axes the variant leaves out: orientation → `Matter.NoOrientation`; shape → `Matter.ConnectedShape`; connectivity → `Matter.StaysConnected`; the **oriented amoebot system** (the orientation as the light of the particle, readable by the neighbours) → **PENDING**, the randomised engine (hub task 143); the **Markov chain and its stationary distribution** → **PENDING**, the randomised engine (hub task 143); the **assembler of programmable matter** → `Assemble.Matter.Amoebot.assembleT` (`MobilityMatters/Assemble/Matter/Amoebot.lean`); the model → `model_stochastic` (`MobilityMatters/Survey/AlignmentAmoebots/Models/Stochastic.lean`): the generated model reads the deterministic `AlignmentTask` (`Assemble/Matter/Assumptions/Goal/AlignmentAmoebots.lean`), trivially met at round 0, and not `Aligns` (hub tasks 131, 167); the variant's result is NOT STATED (hub tasks 131, 167) |

The survey's data records **no** ignored axis for this family (`ignore_axes` is
empty): every axis of the model *programmable matter* means something for an
alignment.

The claims of the family are stated over a model of it, in the namespace
`MobilityMatters.Formalization.Claims.alignment_amoebots`; the model of the
variant is `model_stochastic`, generated by `scripts/generate_models.py` into
`MobilityMatters/Survey/AlignmentAmoebots/Models/Stochastic.lean`, and the status
of every obligation is in `verify/survey/alignment-amoebots.md`.

## The measures

* the **time** (the survey's `time` measure): "asynchronous rounds".  For the
  round-based schedulers this is `AlignmentTime`, the time of first success of
  `Common/Goals.lean`: the first round of the chain at which the system is
  aligned.  The survey records the time of the result of [Kedia2022Alignment] as
  "eventually" and its optimality note says "Mixing time not bounded", so the
  measure is not bounded by the survey.  The **epoch** measure of the asynchronous
  scheduler -- the "rounds" of the amoebot model, the intervals of time in which
  every particle is activated at least once -- is read by the amoebot engine as
  `Assemble.Matter.MatterEpoch` and `Assemble.Matter.MatterEpochs`
  (`MobilityMatters/Assemble/Matter/Amoebot/Base.lean`): a block of steps of the
  round schedule in which every particle is activated;
* the **moves** (the survey's `moves` measure): "total expansions and
  contractions (work)".  This is `Moves`, the work of the particles of an
  execution, counted action by action on the engine of `Common/Round.lean` with the
  amoebot system of `Matter/LCM.lean`.  The survey records no bound at all on
  this measure for the family ("the moves are not recorded at all"), and its
  optimality note for `moves` is "unknown".

  This measure is the one of the amoebot families in general, and it belongs at the
  **Matter** layer: the sibling family `shape-formation-amoebots` has a version of
  it too (`Survey.ShapeFormationAmoebots.roundMoves`, `Survey.ShapeFormationAmoebots.movesUpTo`),
  and the two are to be merged into one (PENDING).  The amoebot engine reads the
  work of a run as `Assemble.Matter.Amoebot.roundMoves` and
  `Assemble.Matter.Amoebot.movesUpTo` (`MobilityMatters/Assemble/Matter/Amoebot.lean`,
  hub task 113).

The **colours** of the model -- the field `Model.colours` of the framework -- are
the number of **orientations** `q` that a particle may carry: the survey's
glossary draws the orientation as "an arrow or a colour".

## What is proved here

* the goal of the family **is** the specification `Specs.Aligns`
  (`aligns_iff_specs`), and it is "the property holds with probability at least
  `1 - ε` under `π`" (`aligns_iff_holdsWithProb`);
* the goal is **monotone**: a larger failure probability `ε` is a weaker
  requirement (`aligns_mono_eps`), and a smaller `δ` -- a lower bar for the
  fraction of the particles that must agree -- is a stronger requirement
  (`aligns_mono_delta`);
* the **time** measure is the time of first success and the least one
  (`alignmentTime_spec`, `alignmentTime_le`);
* the **inclusions** between the values of the axes the family uses: the
  sequential scheduler is the strong one (`scheduler_sequential_is_strong`), which
  is the weak one (`scheduler_strong_is_weak`); a common direction together with
  a common chirality is a full common orientation
  (`orientation_commonDirection_is_full`); a system that stays connected is
  connected at the two ends (`connectivity_staysConnected_is_connectedAtEnds`);
* the **defaults** of the family: the assumptions the survey records for the
  variant (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-`0` values of the axes the variant does
  not record (`defaultsFor`, with `defaultsFor_are_defaults` and
  `defaultsFor_disjoint`), and the **standard values** of the family
  (`standardAssumptions`, checked by `standardAssumptions_agree`);
* **sanity**: the goal of the family is met on a trivial instance -- the `n`
  particles all carrying the same orientation (`aligns_of_alignedConfig`), and the
  **moves** measure is `0` when no particle ever acts (`moves_idle`) -- and the
  goal is not met by every distribution: two particles carrying two different
  orientations are not aligned (`not_aligned_splitConfig`,
  `not_aligns_of_not_aligned`).

[Kedia2022Alignment]: https://arxiv.org/abs/2207.07956
[Derakhshandeh2015Leader]: https://arxiv.org/abs/1503.07991
[DAngelo2020Silent]: https://doi.org/10.1109/ACCESS.2020.3038174
[Chalopin2026Stationary]: https://arxiv.org/abs/2402.10582
-/

namespace MobilityMatters.Survey.AlignmentAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Schedule

noncomputable section

/-! ## The configuration of the family -/

/-- A **configuration** of the alignment family: the **nodes** of the triangular
lattice that the particles occupy, and the **orientation** of the particle that
occupies each of them -- one of `q` values.

This is the configuration of the **Markov chain** the particles run: the chain is
on the configurations of the system, not on the positions of the particles alone,
because the orientation is part of the state of the chain. -/
abbrev AlignmentConfig (q : ℕ) : Type := Finset Node × (Node → Fin q)

/-- A **run** of the alignment family: the trajectory of the Markov chain, one
configuration per round.

The chain itself -- the local rule of the particles, with its coins -- is
**PENDING**, `MobilityMatters/Common/Round.lean`: the engine of the shared layer
is deterministic and has no randomness, and the stationary distribution of the
chain, which the goal is about, is what the family needs. -/
abbrev AlignmentRun (q : ℕ) : Type := ℕ → AlignmentConfig q

/-- The number of particles of the configuration `c` that carry the orientation
`o`. -/
def OrientationCount {q : ℕ} (c : AlignmentConfig q) (o : Fin q) : ℕ :=
  (c.1.filter fun x => c.2 x = o).card

/-! ## The goal of the family -/

/-- A configuration of the alignment family is **δ-aligned** when one of the `q`
orientations is carried by at least a `1 - δ` fraction of the particles.

This is the definition of alignment of [Kedia2022Alignment], §3.2, Definition 10:
"We say a configuration of `n` particles with `q` orientations is δ-aligned if there
exists an orientation `θ ∈ {0, 1, …, q − 1}`, such that the number of particles of
orientation `θ` is at least `(1 − δ)n`." -/
def Aligned {q : ℕ} (δ : ℝ) (c : AlignmentConfig q) : Prop :=
  ∃ o : Fin q, (1 - δ) * c.1.card ≤ ((c.1.filter fun x => c.2 x = o).card : ℝ)

/-- **The goal of the family `alignment-amoebots`**: in the stationary distribution
`π` of the particles' Markov chain, the system is **aligned** with probability at
least `1 - ε`: the configurations that are not aligned carry a total weight of at
most `ε`.

This is the specification of the family, `MobilityMatters.Specs.Aligns` (tagged
`-- problem: alignment-amoebots`); it is reused, not restated.  The measure of
the failure is the survey's `ε`, and the measure of the agreement of the
orientations is the survey's `δ`. -/
def Aligns (q : ℕ) (δ ε : ℝ) (π : AlignmentConfig q →₀ ℝ) : Prop :=
  Specs.Aligns q δ ε π

/-- The goal of the family **is** the specification of the family: nothing is
restated, the spec predicate is reused. -/
theorem aligns_iff_specs {q : ℕ} {δ ε : ℝ} {π : AlignmentConfig q →₀ ℝ} :
    Aligns q δ ε π ↔ Specs.Aligns q δ ε π := Iff.rfl

/-- The goal of the family is "the property holds with probability at least
`1 - ε` under `π`", and the property is the alignment of the configuration. -/
theorem aligns_iff_holdsWithProb {q : ℕ} {δ ε : ℝ} {π : AlignmentConfig q →₀ ℝ} :
    Aligns q δ ε π ↔ Specs.HoldsWithProb π (Aligned δ) ε := Iff.rfl

/-- **Monotonicity in `ε`**: a larger failure probability is a weaker requirement,
so the goal holds with `ε` whenever it holds with a smaller one. -/
theorem aligns_mono_eps {q : ℕ} {δ ε ε' : ℝ} {π : AlignmentConfig q →₀ ℝ}
    (h : Aligns q δ ε π) (hε : ε ≤ ε') : Aligns q δ ε' π := by
  rw [aligns_iff_holdsWithProb] at h ⊢
  exact h.trans hε

/-- **Monotonicity in `δ`**: a smaller `δ` asks for a smaller fraction of the
particles to agree, which is a stronger requirement.  So a distribution with
non-negative weights that meets the goal with `δ` meets it with every larger `δ`.

The hypothesis on the weights is the one that makes `π` a distribution: the
weights of a distribution are non-negative. -/
theorem aligns_mono_delta {q : ℕ} {δ δ' ε : ℝ} {π : AlignmentConfig q →₀ ℝ}
    (h : Aligns q δ ε π) (hδ : δ ≤ δ') (hw : ∀ x, 0 ≤ π x) : Aligns q δ' ε π := by
  rw [aligns_iff_holdsWithProb] at h ⊢
  have hweak : ∀ c : AlignmentConfig q, Aligned δ c → Aligned δ' c := by
    intro c hc
    obtain ⟨o, ho⟩ := hc
    refine ⟨o, ?_⟩
    have h1 : 1 - δ' ≤ 1 - δ := by linarith
    calc (1 - δ') * c.1.card ≤ (1 - δ) * c.1.card :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ((c.1.filter fun x => c.2 x = o).card : ℝ) := ho
  have hsub : π.support.filter (fun x => ¬ Aligned δ' x)
      ⊆ π.support.filter (fun x => ¬ Aligned δ x) := by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, fun h => hx.2 (hweak x h)⟩
  have hnonneg : ∀ x ∈ π.support.filter (fun x => ¬ Aligned δ x),
      x ∉ π.support.filter (fun x => ¬ Aligned δ' x) → 0 ≤ π x := by
    intro x _ _
    exact hw x
  calc (∑ x ∈ π.support.filter (fun x => ¬ Aligned δ' x), π x)
      ≤ ∑ x ∈ π.support.filter (fun x => ¬ Aligned δ x), π x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ ≤ ε := h

/-! ## The goal on a run of the chain -/

/-- The system is **eventually aligned**: at some round of the run the
configuration is aligned.  This is the "eventually" that the survey records for the
time of the result of [Kedia2022Alignment] (`time \\text{eventually}`). -/
def EventuallyAligned {q : ℕ} (δ : ℝ) (c : AlignmentRun q) : Prop :=
  ∃ t, Aligned δ (c t)

/-! ## The measures -/

/-- The **alignment time**: the first round of the run at which the system is
aligned.  This is the survey's `time` measure for the family ("asynchronous
rounds", `data/problems/alignment-amoebots.json`, §measures), read on the rounds
of the chain. -/
noncomputable abbrev AlignmentTime {q : ℕ} (δ : ℝ) (c : AlignmentRun q)
    (h : EventuallyAligned δ c) : ℕ :=
  Measures.firstTime (P := Aligned δ) (c := c) h

/-- In the round of the alignment time the system is aligned. -/
theorem alignmentTime_spec {q : ℕ} {δ : ℝ} {c : AlignmentRun q}
    {h : EventuallyAligned δ c} : Aligned δ (c (AlignmentTime δ c h)) :=
  Measures.firstTime_spec (P := Aligned δ) (c := c) (h := h)

/-- The alignment time is the *least* round at which the system is aligned. -/
theorem alignmentTime_le {q : ℕ} {δ : ℝ} {c : AlignmentRun q}
    {h : EventuallyAligned δ c} {t : ℕ} (ht : Aligned δ (c t)) :
    AlignmentTime δ c h ≤ t :=
  Measures.firstTime_le (P := Aligned δ) (c := c) (h := h) ht

/-- The **work** of an action of a particle: an **expansion**, a **contraction**
or a **handover** costs one unit of work, staying put costs none.  A handover is
the contraction of the acting particle; the expansion of the neighbour is counted
when that neighbour acts.

This is the survey's `moves` measure -- "total expansions and contractions
(work)" -- read on the actions of the Look–Compute–Move engine. -/
abbrev ampWork : AmpAction → ℕ := Matter.actionWork

/-- The **action** that the entity `i` performs in round `t` of an execution of the
Look–Compute–Move engine: the action its *Compute* outputs, computed from the
configuration at the beginning of the round. -/
noncomputable abbrev actionOf {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) (t : ℕ) (i : ι) : sys.Act :=
  Matter.actionOf e t i

/-- The **work** done by the particles in round `t` of an execution of the amoebot
system: the number of expansions and contractions of the particles that act in
that round. -/
noncomputable abbrev roundWork {n : ℕ} {S : Type*}
    (alg : Algorithm (amoebaSystem (Fin n)) S)
    (e : Execution (amoebaSystem (Fin n)) alg) (t : ℕ) : ℕ :=
  Matter.roundWork alg e t

/-- The **work** done by the particles in the first `T` rounds: the survey's
`moves` measure, "total expansions and contractions (work)". -/
noncomputable abbrev Moves {n : ℕ} {S : Type*}
    (alg : Algorithm (amoebaSystem (Fin n)) S)
    (e : Execution (amoebaSystem (Fin n)) alg) (T : ℕ) : ℕ :=
  Matter.Moves alg e T

/-- The **number of colours** of the model of the family: the number of
**orientations** `q` that a particle may carry.  The survey does not record a
`colours` measure for this family -- its measures are the `time` and the `moves`
-- but the framework's model has a field for it, and the survey's glossary draws
the orientation as "an arrow or a colour". -/
def Colours (q : ℕ) : ℕ := q

/-! ## The defaults of the family -/

/-- The assumptions the survey records for the variant `stochastic` of the family
(`data/problems/alignment-amoebots.json`): algorithm = randomized, memory =
constant, scheduler = sequential.  The list is the one the generated file
`Claims.alignment_amoebots` records, in the same order. -/
def surveyAssumptions : String → Formalization.Assumptions
  | "stochastic" => [("algorithm", "randomized"), ("memory", "constant"),
      ("scheduler", "sequential")]
  | _ => []

/-- The **defaults** of the family: the value of every axis that the variant does
not record.  They are the level-`0` values of the axes of the model *programmable
matter* (`data/models/programmable-matter.json`): the particles share no common
orientation and no chirality, the initial shape is connected and may have holes,
and the system must stay connected.

The family **ignores no axis**: the `ignore_axes` of `alignment-amoebots.json` is
the empty list, so every axis of the model is read by the model of the variant. -/
def defaultsFor : String → Formalization.Assumptions
  | "stochastic" => [("connectivity", "connected"), ("orientation", "none"),
      ("shape", "holes")]
  | _ => []

/-- The **assumptions of a variant**: the ones the survey records, together with
the defaults of the axes it does not record. -/
def variantAssumptions (v : String) : Formalization.Assumptions :=
  surveyAssumptions v ++ defaultsFor v

/-- The **standard values** of the family: the assumptions of the survey's standard
variant `stochastic`, together with the defaults of the axes it does not mention. -/
def standardAssumptions : Formalization.Assumptions := variantAssumptions "stochastic"

/-- The **standard values** of the family are the assumptions of the standard
variant `stochastic`: the constant-memory particles, the sequential scheduler and
the randomized algorithm, together with the defaults of the axes the variant does
not mention (no common orientation, a connected shape with holes allowed, and a
system that stays connected). -/
theorem standardAssumptions_agree :
    ("algorithm", "randomized") ∈ standardAssumptions ∧
      ("memory", "constant") ∈ standardAssumptions ∧
      ("scheduler", "sequential") ∈ standardAssumptions ∧
      ("connectivity", "connected") ∈ standardAssumptions ∧
      ("orientation", "none") ∈ standardAssumptions ∧
      ("shape", "holes") ∈ standardAssumptions := by
  simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor]

/-- The **defaults** of the family are exactly the three level-`0` values of the
axes of the model *programmable matter* that the variant does not record. -/
theorem defaultsFor_are_defaults :
    ∀ (a : String × String), a ∈ defaultsFor "stochastic" →
      a = ("connectivity", "connected") ∨ a = ("orientation", "none") ∨
        a = ("shape", "holes") := by
  intro a ha
  simp [defaultsFor] at ha
  rcases ha with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The **defaults** of the family are not among the assumptions the survey
records for the variant: the two lists are disjoint, so the assumptions of the
variant say exactly what the survey says they say. -/
theorem defaultsFor_disjoint :
    ∀ a ∈ defaultsFor "stochastic", a ∉ surveyAssumptions "stochastic" := by
  intro a ha hmem
  simp [defaultsFor, surveyAssumptions] at ha hmem
  rcases ha with rfl | rfl | rfl <;> simp at hmem

/-! ## The inclusions between the values of the axes the family uses -/

/-- The **scheduler** axis: the sequential scheduler of the standard variant is the
strong one -- the activations are atomic and the adversary orders them fairly
([Derakhshandeh2015Leader], §2) -- and the strong one is the weak one, which puts
no constraint at all on the activations. -/
theorem scheduler_sequential_is_strong {ι : Type*} {r : Run ι}
    (h : SequentialScheduler r) : StrongScheduler r :=
  h.strong

/-- The strong scheduler is the weak one. -/
theorem scheduler_strong_is_weak {ι : Type*} {r : Run ι}
    (h : StrongScheduler r) : WeakScheduler r :=
  Matter.strong_is_weak h

/-- The **orientation** axis: a common direction together with a common chirality
is a full common orientation -- the *compass* of the model
([Chalopin2026Stationary]). -/
theorem orientation_commonDirection_is_full {ι : Type*} {o : ι → LocalOrientation}
    (hd : CommonDirection o) (hc : CommonChirality o) : FullOrientation o :=
  CommonDirection.full_of_chirality hd hc

/-- The **connectivity** axis: a system that stays connected is connected at the
two ends of the execution. -/
theorem connectivity_staysConnected_is_connectedAtEnds {S : ℕ → Set Node}
    (h : StaysConnected S) (T : ℕ) : ConnectedAtEnds T S :=
  h.connectedAtEnds T

/-! ## Trivial instances -/

/-- The **trivial instance** of the goal: `n` particles, one on each of the `n`
nodes `(0,0), (1,0), …, (n−1,0)` of the triangular lattice, all of them carrying
the same orientation.  It is the configuration of the survey's figure at the end
of the run: "Final: compressed, one orientation shared". -/
def alignedConfig (n : ℕ) (q : ℕ) (hq : 0 < q) : AlignmentConfig q :=
  ((Finset.range n).image (fun i => (Int.ofNat i, (0 : ℤ))), fun _ => ⟨0, hq⟩)

/-- The trivial instance is **aligned**: all the `n` particles carry the same
orientation, so that orientation is carried by the whole system. -/
theorem alignedConfig_aligned {n q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 ≤ δ) :
    Aligned δ (alignedConfig n q hq) := by
  refine ⟨⟨0, hq⟩, ?_⟩
  have hfilter : (alignedConfig n q hq).1.filter
      (fun x => (alignedConfig n q hq).2 x = ⟨0, hq⟩) = (alignedConfig n q hq).1 := by
    ext x
    simp [alignedConfig]
  have hcard : (alignedConfig n q hq).1.card = n := by
    have hinj : Function.Injective (fun i : ℕ => (Int.ofNat i, (0 : ℤ))) := by
      intro a b hab
      have h2 : Int.ofNat a = Int.ofNat b := congrArg Prod.fst hab
      exact Int.ofNat_inj.1 h2
    have h := Finset.card_image_of_injective (Finset.range n) hinj
    simpa [alignedConfig] using h
  rw [hfilter, hcard]
  have h1 : 1 - δ ≤ 1 := by linarith
  calc (1 - δ) * (n : ℝ) ≤ 1 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
    _ = (n : ℝ) := by ring

/-- The **trivial failure**: two particles on two neighbouring nodes of the
lattice, carrying two *different* orientations.  Neither of the two orientations
is carried by more than one of the two particles, so the system is not aligned as
soon as `δ < 1/2`. -/
def splitConfig : AlignmentConfig 2 :=
  (insert ((0 : ℤ), 0) (singleton ((1 : ℤ), 0)),
    fun x => if x = ((0 : ℤ), 0) then 0 else 1)

/-- The number of particles of the trivial failure that carry the orientation `o`
is `1`, for either of the two orientations. -/
theorem OrientationCount_splitConfig (o : Fin 2) :
    OrientationCount splitConfig o = 1 := by
  fin_cases o <;>
    simp [OrientationCount, splitConfig, Finset.filter_insert, Finset.filter_singleton]

/-- The trivial failure is **not aligned**: no orientation is carried by a
`1 - δ` fraction of the two particles, as soon as `δ < 1/2`. -/
theorem not_aligned_splitConfig {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬ Aligned δ splitConfig := by
  rintro ⟨o, ho⟩
  have hcard : splitConfig.1.card = 2 := by
    simp [splitConfig]
  have hcount : (splitConfig.1.filter fun x => splitConfig.2 x = o).card = 1 :=
    OrientationCount_splitConfig o
  rw [hcard, hcount] at ho
  norm_num at ho
  have hgt : (1 - δ) * 2 > 1 := by linarith
  linarith

/-- The distribution concentrated on one configuration. -/
def pointMass {q : ℕ} (c : AlignmentConfig q) : AlignmentConfig q →₀ ℝ :=
  Finsupp.single c 1

/-! ## Sanity: the goal can be met, and it is not met by every distribution -/

/-- **The goal of the family is satisfiable**: in the trivial instance, where all
the particles carry the same orientation, the stationary distribution is the one
concentrated on that configuration, and the configurations that fail the goal
carry no weight at all. -/
theorem aligns_of_aligned {q : ℕ} {δ ε : ℝ} {c : AlignmentConfig q}
    (hc : Aligned δ c) (hε : 0 ≤ ε) : Aligns q δ ε (pointMass c) := by
  rw [aligns_iff_holdsWithProb]
  unfold Specs.HoldsWithProb
  have hsup : (pointMass c).support = {c} := by
    simp [pointMass]
  have hfilter : (pointMass c).support.filter (fun x => ¬ Aligned δ x) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx
    rw [hsup] at hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact fun h => h hc
  rw [hfilter]
  simp only [Finset.sum_empty]
  exact hε

/-- **The goal of the family is met on the trivial instance**: the `n` particles all
carrying the same orientation, with the stationary distribution concentrated on that
configuration. -/
theorem aligns_of_alignedConfig {n q : ℕ} (hq : 0 < q) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) : Aligns q δ ε (pointMass (alignedConfig n q hq)) :=
  aligns_of_aligned (alignedConfig_aligned hq hδ) hε

/-- **The goal of the family is not trivial**: the trivial failure, two particles
carrying two different orientations, is not aligned, and the distribution
concentrated on it does not meet the goal. -/
theorem not_aligns_of_not_aligned {q : ℕ} {δ ε : ℝ} {c : AlignmentConfig q}
    (hc : ¬ Aligned δ c) (hε : ε < 1) : ¬ Aligns q δ ε (pointMass c) := by
  rw [aligns_iff_holdsWithProb]
  unfold Specs.HoldsWithProb
  have hsup : (pointMass c).support = {c} := by
    simp [pointMass]
  have hfilter : (pointMass c).support.filter (fun x => ¬ Aligned δ x) = {c} := by
    rw [hsup]
    apply Finset.Subset.antisymm
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact hx'.1
    · intro x hx
      have hx' : x = c := Finset.mem_singleton.mp hx
      rw [hx']
      exact Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr rfl, fun h => hc h⟩
  rw [hfilter]
  simp only [Finset.sum_singleton]
  have hone : (pointMass c) c = 1 := by
    simp [pointMass]
  rw [hone]
  linarith

/-- **The goal of the family is not trivial**, on the trivial failure of the
family: two particles carrying two different orientations are not aligned, so the
distribution concentrated on them does not meet the goal. -/
theorem not_aligns_of_splitConfig : ¬ Aligns 2 0 0 (pointMass splitConfig) := by
  exact not_aligns_of_not_aligned (not_aligned_splitConfig (by norm_num)) (by norm_num)

/-- The **idle** execution of the amoebot system: no particle ever acts, so the
configuration never changes and no work is done. -/
noncomputable def idleExecution {n : ℕ} {S : Type*}
    (alg : Algorithm (amoebaSystem (Fin n)) S) (adv : Fin n → LocalOrientation)
    (c : Configuration (amoebaSystem (Fin n)) S) : Execution (amoebaSystem (Fin n)) alg where
  conf := fun _ => c
  sched := fun _ => (∅ : Set (Fin n))
  adv := fun _ => adv
  step_eq := by
    intro t
    exact (step_of_no_active (amoebaSystem (Fin n)) alg adv c).symm

/-- **The `moves` measure is not vacuous**: in the idle execution no particle
acts, so the total work is `0`. -/
theorem moves_idle {n : ℕ} {S : Type*} (alg : Algorithm (amoebaSystem (Fin n)) S)
    (adv : Fin n → LocalOrientation) (c : Configuration (amoebaSystem (Fin n)) S)
    (T : ℕ) : Moves alg (idleExecution alg adv c) T = 0 := by
  have hzero : ∀ t, roundWork alg (idleExecution alg adv c) t = 0 := by
    intro t
    have hfilter : (Finset.univ : Finset (Fin n)).filter
        (fun i => i ∈ (idleExecution alg adv c).sched t) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi hmem
      simp [idleExecution] at hmem
    unfold roundWork Matter.roundWork
    rw [hfilter]
    simp
  unfold Moves
  apply Finset.sum_eq_zero
  intro t ht
  exact hzero t

end

end MobilityMatters.Survey.AlignmentAmoebots
