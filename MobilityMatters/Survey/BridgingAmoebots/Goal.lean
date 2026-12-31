module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Matter.Amoebots
public import MobilityMatters.Matter.LCM
public import MobilityMatters.Specs.Matter
public import MobilityMatters.Common.Measures
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/BridgingAmoebots/Models.lean`.
-/

/-!
# Shortcut bridging by programmable matter: the goal of the family, its measures and
# its defaults

The survey's family `bridging-amoebots` (`data/problems/bridging-amoebots.json`) is the
problem of **shortcut bridging** in the model of **programmable matter**: a finite
**system** of `n` **particles** occupies the **nodes** of the **triangular lattice**
`G_Δ`, and the particles must form a **bridge** that joins two fixed **sites** across
a **gap** in the terrain, in a way that balances a short path between the two sites
against the cost of the particles that hang over the gap
([AndresArroyo2018Bridging], §1.2 and §1.3).

The model of the family, in the terms of the survey:

* a **particle** is an anonymous computing unit of constant size: it occupies one
  **node** (**contracted**) or two neighbouring nodes (**expanded**), and it moves by
  an **expansion** into an empty neighbouring node followed by a **contraction** into
  one of its two nodes ([Derakhshandeh2014Amoebot], §2);
* the **terrain**: every node of the lattice is either **land** (supported) or **gap**
  (unsupported), and a particle can tell which kind of node it stands on
  ([AndresArroyo2018Bridging], §1.2);
* the two **sites** are fixed locations at the two ends of the path; the system must
  stay connected to them;
* one randomly chosen particle acts at a time (the **sequential** scheduler), the
  particles have **constant memory** and no compass, and they flip **fair coins**
  ([AndresArroyo2018Bridging], §2; [Derakhshandeh2015Leader], §2);
* the **algorithm** is a **Markov chain** on the configurations of the system.  The
  particle that acts picks a random empty neighbour, refuses the move if it would
  split the system or enclose a **hole**, and moves with a probability that rewards a
  short **perimeter** (the bias `λ`) and a short perimeter over the gap (the bias `γ`)
  ([AndresArroyo2018Bridging], §3.1 and §3.2);
* the **goal** is a statement about the **stationary distribution** of that chain: the
  configurations that form a bridge carry a total weight of at least `1 - ε`.

The **weighted perimeter** `p(σ, c)` of a configuration `σ` is the length of the walk
around the outside of the system, in which an edge of the walk over the gap costs `c > 1`
times an edge over the land ([AndresArroyo2018Bridging], §1.2).  It is the trade-off of
the paper: with `g(σ)` the **gap perimeter** -- the number of boundary edges in the
gap, an edge with one endpoint on land and one in the gap counting as half an edge --
one has `p(σ, c) = p(σ) + (c - 1) g(σ)`, so that minimising the weighted perimeter
minimises the perimeter and the gap perimeter at the same time
([AndresArroyo2018Bridging], §3).  The weighted perimeter and the gap perimeter are
**PENDING**, in `MobilityMatters/Specs/Matter.lean`, where the *unweighted* perimeter
and its minimum already live (`Specs.perimeter`, `Specs.minPerimeter`): the boundary
walk of a configuration has not been formalised, and the weighted perimeter is a
statement about it.

## The goal, once

| goal variant | the survey's words | the Lean definition |
|---|---|---|
| `stochastic` (the **standard** variant) | "The system should form a shortcut **bridge** whose length and cost are balanced, with high probability in the stationary distribution" | `GoalStochastic` (= `Specs.Bridges`, the **specification of the family**) |

The family has **one** variant, and so **one** goal definition.  The goal of the
variant is the **specification of the family**, `MobilityMatters.Specs.Bridges`
(`MobilityMatters/Specs/Matter.lean`, tagged `-- problem: bridging-amoebots`), which is
**reused** and not restated: the configurations that contain both fixed sites and are
connected carry a total weight of at least `1 - ε` in the stationary distribution of
the particles' Markov chain.

Two remarks on the specification:

* the specification reads the **sites** as two nodes of the configuration of the system.
  The paper reads them as **objects** -- static particles that the system must stay
  connected to, and that are *not* part of the configuration `σ` of the system
  ([AndresArroyo2018Bridging], §1.2 and §1.3).  The difference is one of the
  **preconditions** of the results, and the model layer has to say how an object is
  represented; the goal layer states the goal in the reading of the survey.
* the specification does not mention the **weighted perimeter**, which is the objective
  function the paper's Markov chain favours (the stationary distribution is
  `π(σ) ∝ λ^{-p(σ)} γ^{-g(σ)}`, with `γ = λ^{c-1}`
  ([AndresArroyo2018Bridging], §3.1)).  The *α-factor* balance of the paper -- "any
  `σ ∈ Σ*` has weighted perimeter `p(σ, c)` within an `α`-factor of its minimum
  possible value" ([AndresArroyo2018Bridging], §1.3) -- is the part of the goal that
  is still **PENDING**, in `MobilityMatters/Specs/Matter.lean`, for the reason given
  above.

## The temporal reading of the goal

The goal of the family is a statement about a **distribution**, and the vocabulary of
`MobilityMatters.Common.Goals` is a vocabulary about **runs**.  The two readings are
given side by side:

* `BridgeGoal` is the goal read on a **run** of configurations: from some round on,
  the configuration of the particles is a **bridge**.  This is the "reaches and remains
  in a set of configurations `Σ*`" of [AndresArroyo2018Bridging] (§1.3);
* `GoalStochastic` is the goal read on the **stationary distribution** of the
  Markov chain: the bridges carry a total weight of at least `1 - ε`.  This is the
  reading of the specification of the family.

## The variants, their assumptions, and the Lean component of each

The second column is what the survey's data records for the variant
(`data/problems/bridging-amoebots.json`); the axes the variant does not mention are
the **defaults** of the family, at the level-0 value of the axis.  The last column
gives, for every axis, the Lean component that realises the value: an existing
definition of `Common`, `Matter` or `Specs`, or **PENDING** with the file it will come
from.

| variant | assumptions (JSON) | Lean component or PENDING (with the layer file) |
|---|---|---|
| `stochastic` (the **standard** variant) | `memory = constant`; `scheduler = sequential`; `algorithm = randomized` | goal→`GoalStochastic` (= `Specs.Bridges`); memory=constant→`Matter.ConstantMemoryRule` (`Matter/Amoebots.lean`); scheduler=sequential→`Matter.SequentialScheduler` (`Matter/Amoebots.lean`) and `Schedule.IsSequential` (`Common/Schedule.lean`); algorithm=randomized→`Matter.RandomizedRule` (`Matter/Amoebots.lean`); the axes the variant leaves out: orientation→`Matter.NoOrientation`, shape→`Matter.ConnectedShape`, connectivity→`Matter.StaysConnected` (`Matter/Amoebots.lean`); measures→`BridgingTime`, `asyncRounds`, `totalMoves`; the **model** of the variant→`model_stochastic` in `MobilityMatters/Survey/BridgingAmoebots/Models/Stochastic.lean` (deterministic, assembled by `Assemble.Matter.Amoebot.assembleT`; it reads the temporal `ExecBridgeGoal`, not `GoalStochastic`) |

The **PENDING** parts, and the layer each belongs to:

* the **model** of the variant exists: `model_stochastic` in
  `MobilityMatters/Survey/BridgingAmoebots/Models/Stochastic.lean`, assembled by the
  deterministic amoebot engine `Assemble.Matter.Amoebot.assembleT`
  (`MobilityMatters/Assemble/Matter/Amoebot.lean`). The generated model reads the
  temporal goal `ExecBridgeGoal` (one goal per family), not `GoalStochastic`; what is
  pending is the probabilistic reading below, and with it the results of the variant,
  which are recorded as NOT STATED (hub tasks 131 and 174);
* the **randomized engine**: the coins of the particles, and the probability semantics
  of the guarantees ("with high probability", i.e. with probability at least `1 - ε`),
  in `MobilityMatters/Common/Round.lean` (the engine there is deterministic);
* the **Markov chain** of the paper, the **stationary distribution** `π`, and the
  relation between the steps of the chain and the rounds of the Look–Compute–Move
  engine, in `MobilityMatters/Matter/LCM.lean`;
* the **weighted perimeter** `p(σ, c)`, the **gap perimeter** `g(σ)` and the
  **α-factor** balance, in `MobilityMatters/Specs/Matter.lean`;
* the **biases** `λ` and `γ` of the algorithm -- the survey's result is the statement
  that for `λ > 2 + √2` and `γ > 1` the weighted perimeter is within a constant factor
  of its minimum with all but exponentially small probability
  ([AndresArroyo2018Bridging], §4) -- and the **refusals** of a move that would split
  the system or enclose a hole, in `MobilityMatters/Matter/LCM.lean`: they are
  properties of the *algorithm*, and so they belong to the obligations, not to the
  model.

## The measures

The family records **two** measures (`data/problems/bridging-amoebots.json`,
`measures`):

* the **time**: "asynchronous rounds".  This is the time measure of the model
  *programmable matter*: an asynchronous round is an interval of time in which every
  particle has been activated at least once
  (`data/models/programmable-matter.json`, §description).  Under the **sequential**
  scheduler of the family, one round of the Look–Compute–Move engine is one
  activation, so the measure is read in two steps: `BridgingTime` is the round at
  which the bridge appears, and `asyncRounds` converts a number of activations into
  asynchronous rounds.  The survey records the optimality of this measure as
  **unknown** -- "Mixing time not bounded" -- so the mixing time of the chain is not
  part of the goal;
* the **moves**: "total expansions and contractions (work)".  This is `totalMoves`,
  the number of expansions and contractions the particles perform; a **handover** is a
  contraction of one particle together with an expansion of another, and counts as
  two moves ([Derakhshandeh2014Amoebot], §2).

## The defaults of the family

The **standard variant** is `stochastic`, the one the survey marks `standard`.  The
family **ignores no axis** (`data/problems/bridging-amoebots.json` records no
`ignore_axes`): every axis of the model is read by the model of a variant, and the
axes the variant does not record take the level-0 value of the axis, which is the
**defaults** of the family.

## What is proved here

* the goal of the variant **is** the specification of the family, `Specs.Bridges`
  (`goalStochastic_iff_specs`), and the specification is the concentration of the
  stationary distribution on the **bridges** (`goalStochastic_iff_holdsWithProb`);
* the **bridge** of a configuration is the conjunction of the two sites being
  occupied and of the configuration being **connected** (`isBridge_iff`);
* the **temporal reading** of the goal: a run whose configuration is a bridge in
  every round meets it (`bridgeGoal_of_const`), and a run whose configuration is
  never a bridge does not (`not_bridgeGoal_single`); the goal on an execution of the
  Look–Compute–Move engine is `ExecBridgeGoal`, the configuration of the particles
  being `amoebaConfig`;
* the **terrain**: a location is over the gap exactly when it is not on the land
  (`overGap_iff_not_land`);
* the **measures**: the bridging time is the time of first success of
  `MobilityMatters.Common.Goals` (`bridgingTime_spec`, `bridgingTime_min`); the
  number of asynchronous rounds that `k` activations span is `⌈k / n⌉`
  (`le_asyncRounds_mul`, `asyncRounds_mul_lt`); the moves of a run are counted
  round by round (`totalMoves_zero`, `totalMoves_succ`);
* the **defaults**: the assumptions of the variant agree with the ones the generated
  file records (`stochasticAssumptions_agrees_with_claims`), every axis of the model
  has a value in them (`stochasticAssumptions_has_every_axis`), and the family
  ignores no axis (`ignoredAxes_no_axis`);
* **sanity**: the goal of the family is **satisfiable** on a trivial instance -- two
  particles on two neighbouring nodes, the two sites being those two nodes
  (`trivialConfig_isBridge`, `goalStochastic_satisfiable`,
  `bridgeGoal_trivial`) -- and it is **not** met by every distribution
  (`goalStochastic_not_trivial`, `goalStochastic_not_trivial_of_all`,
  `not_bridgeGoal_single`): a system that stands on one node only is never a bridge.

No result of the survey is proved here: the results of the family are statements
about *algorithms* -- the Markov chain of [AndresArroyo2018Bridging] and the
single-bridge chain of [Oh2024Bridge] -- and the model of the variant is built in the
layer above this one.

[AndresArroyo2018Bridging]: https://arxiv.org/abs/1709.02425
[Oh2024Bridge]: https://arxiv.org/abs/2408.10830
[Cannon2016Compression]: https://arxiv.org/abs/1603.07991
[Derakhshandeh2014Amoebot]: https://doi.org/10.1145/2612669.2612712
[Derakhshandeh2015Leader]: https://arxiv.org/abs/1502.05441
-/

namespace MobilityMatters.Survey.BridgingAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Specs

open MobilityMatters.Formalization (Assumptions)

/-! ## The terrain: land and gap -/

/-- The **gap** of an instance: the set of lattice locations that lie over empty
space.  The locations that are not in the gap are the **land**.  A particle can tell
whether its location is a gap location or a land location
([AndresArroyo2018Bridging], §1.2: "the locations of `G_Δ` are either gap
(unsupported) or land (supported)"). -/
abbrev Gap := Set Node

/-- The **land** of an instance: the locations that are not in the gap. -/
def Land (gap : Gap) : Set Node := gapᶜ

/-- A particle that stands on the node `x` is **over the gap** when `x` is a gap
location. -/
def OverGap (gap : Gap) (x : Node) : Prop := x ∈ gap

/-- A location is over the gap exactly when it is not on the land. -/
theorem overGap_iff_not_land {gap : Gap} {x : Node} :
    OverGap gap x ↔ x ∉ Land gap := by
  simp [OverGap, Land]

/-! ## The bridge -/

/-- A configuration `S` of the particles is a **bridge** when it **contains both fixed
sites** and is **connected**: the particles form one structure that joins the two
sites ([AndresArroyo2018Bridging], §1.2: "Two particles are connected if there exists
a path between them, and a configuration is connected if all pairs of particles
are").

This is the configuration-level form of the goal of the family; it is what the
specification `Specs.Bridges` speaks about. -/
def IsBridge (s₁ s₂ : Node) (S : Finset Node) : Prop :=
  s₁ ∈ S ∧ s₂ ∈ S ∧ ConnectedShape (S : Set Node)

/-- The configuration `S` is a bridge exactly when it contains both sites and is
connected: the two halves of the specification, in the order of the paper. -/
theorem isBridge_iff {s₁ s₂ : Node} {S : Finset Node} :
    IsBridge s₁ s₂ S ↔ s₁ ∈ S ∧ s₂ ∈ S ∧ ConnectedShape (S : Set Node) := Iff.rfl

/-! ## The goal of the family, once -/

/-- **The goal of the variant `stochastic`** -- "Markov chain, sequential": the
stationary distribution `π` of the particles' Markov chain is concentrated on the
**bridges** with probability at least `1 - ε`.

This is the **specification of the family**, `MobilityMatters.Specs.Bridges`
(`MobilityMatters/Specs/Matter.lean`, tagged `-- problem: bridging-amoebots`),
*reused* and not restated. -/
def GoalStochastic (s₁ s₂ : Node) (ε : ℝ) (π : Finset Node →₀ ℝ) : Prop :=
  Specs.Bridges s₁ s₂ ε π

/-- The goal of the variant **is** the specification of the family. -/
theorem goalStochastic_iff_specs {s₁ s₂ : Node} {ε : ℝ} {π : Finset Node →₀ ℝ} :
    GoalStochastic s₁ s₂ ε π ↔ Specs.Bridges s₁ s₂ ε π := Iff.rfl

/-- The goal of the family is the concentration of the stationary distribution on the
**bridges**: the configurations that contain both sites and are connected carry a
total weight of at least `1 - ε`. -/
theorem goalStochastic_iff_holdsWithProb {s₁ s₂ : Node} {ε : ℝ} {π : Finset Node →₀ ℝ} :
    GoalStochastic s₁ s₂ ε π ↔ HoldsWithProb π (fun S => IsBridge s₁ s₂ S) ε := Iff.rfl

/-! ## The temporal reading of the goal -/

/-- The **temporal reading** of the goal of the family: from some round on, the
configuration of the particles is a **bridge**.  This is the "reaches and remains in a
set of configurations `Σ*`" of [AndresArroyo2018Bridging] (§1.3), written in the
vocabulary of `MobilityMatters.Common.Goals`. -/
def BridgeGoal (s₁ s₂ : Node) (c : ℕ → Finset Node) : Prop :=
  EventuallyForever c (fun S => IsBridge s₁ s₂ S)

/-- The temporal reading of the goal **is** an "eventually forever" goal. -/
theorem bridgeGoal_iff {s₁ s₂ : Node} {c : ℕ → Finset Node} :
    BridgeGoal s₁ s₂ c ↔ EventuallyForever c (fun S => IsBridge s₁ s₂ S) := Iff.rfl

/-- A run whose configuration is a bridge in every round meets the temporal goal. -/
theorem bridgeGoal_of_const {s₁ s₂ : Node} {S : Finset Node} (h : IsBridge s₁ s₂ S) :
    BridgeGoal s₁ s₂ (constRun S) :=
  EventuallyForever.of_const S h

/-! ## The instances of the family -/

/-- An **instance** of shortcut bridging: the two fixed **sites** the bridge joins, the
**gap** (the locations over empty space), the number of particles, the initial
configuration of the system, the weight `c > 1` of a boundary edge over the gap, and
the tolerance `α > 1` of the paper ([AndresArroyo2018Bridging], §1.3: "we consider an
instance `(L, O, σ₀, c, α)`"). -/
structure Instance where
  /-- the first fixed site -/
  site₁ : Node
  /-- the second fixed site -/
  site₂ : Node
  /-- the gap: the locations over empty space; the rest of the lattice is land -/
  gap : Gap
  /-- the number of particles of the system -/
  particles : ℕ
  /-- the initial configuration of the system -/
  start : Finset Node
  /-- the weight `c > 1` of a boundary edge over the gap -/
  weight : ℝ
  /-- the tolerance `α > 1`: the factor by which the weighted perimeter of the bridge
  may exceed its minimum -/
  tolerance : ℝ

/-- An instance is **valid** when the two sites and the initial configuration lie on
the **land**, when the initial configuration is **connected**, and when it contains
the two sites ([AndresArroyo2018Bridging], §1.3: an instance is valid if "(i) the
objects of `O` and particles of `σ₀` all occupy locations in `L`, (ii) `σ₀` connects
the objects, and (iii) `σ₀` is connected").

The second condition of the paper -- that the configuration *connects* the two
objects -- is read here in the sense of the specification of the family, in which the
two sites are nodes of the configuration. -/
def Instance.Valid (inst : Instance) : Prop :=
  inst.site₁ ∈ Land inst.gap ∧ inst.site₂ ∈ Land inst.gap ∧
    (∀ x ∈ inst.start, x ∈ Land inst.gap) ∧
    ConnectedShape (inst.start : Set Node) ∧
    inst.site₁ ∈ inst.start ∧ inst.site₂ ∈ inst.start

/-- The goal of an **instance**, in the temporal reading: the run starts at the
initial configuration of the instance, and the particles bridge the two sites. -/
def Instance.goal (inst : Instance) (c : ℕ → Finset Node) : Prop :=
  c 0 = inst.start ∧ BridgeGoal inst.site₁ inst.site₂ c

/-- The goal of an **instance**, in the probabilistic reading: the run starts at the
initial configuration of the instance, and the stationary distribution of the chain is
concentrated on the bridges. -/
def Instance.goalStochastic (inst : Instance) (c : ℕ → Finset Node) (ε : ℝ)
    (π : Finset Node →₀ ℝ) : Prop :=
  c 0 = inst.start ∧ GoalStochastic inst.site₁ inst.site₂ ε π

/-! ## The measures -/

/-- The **bridging time**: the first round in which the configuration of the particles
is a bridge.  This is the survey's measure `time` for this family, read in the rounds
of the Look–Compute–Move engine; it is the time of first success of
`MobilityMatters.Common.Goals`. -/
noncomputable abbrev BridgingTime (s₁ s₂ : Node) (c : ℕ → Finset Node)
    (h : ∃ t, IsBridge s₁ s₂ (c t)) : ℕ :=
  Measures.firstTime (P := IsBridge s₁ s₂) (c := c) h

/-- In the round of the **bridging time** the configuration of the particles is a
bridge. -/
theorem bridgingTime_spec {s₁ s₂ : Node} {c : ℕ → Finset Node}
    {h : ∃ t, IsBridge s₁ s₂ (c t)} :
    IsBridge s₁ s₂ (c (BridgingTime s₁ s₂ c h)) :=
  Measures.firstTime_spec (P := IsBridge s₁ s₂) (c := c) (h := h)

/-- The **bridging time** is the least round in which the configuration of the
particles is a bridge. -/
theorem bridgingTime_min {s₁ s₂ : Node} {c : ℕ → Finset Node}
    {h : ∃ t, IsBridge s₁ s₂ (c t)} {t : ℕ} (ht : IsBridge s₁ s₂ (c t)) :
    BridgingTime s₁ s₂ c h ≤ t :=
  Measures.firstTime_le (P := IsBridge s₁ s₂) (c := c) (h := h) ht

/-- The number of **asynchronous rounds** -- the intervals of time in which every
particle has been activated at least once -- that the first `k` activations of a
sequential run of `n` particles span.  This is the **time measure of the model**
*programmable matter* ("time is measured in asynchronous rounds",
`data/models/programmable-matter.json`, §description); under the **sequential**
scheduler, one round of the engine is one activation, and `k` activations of `n`
particles span `⌈k / n⌉` asynchronous rounds.

The measure belongs to the model layer, next to `Matter.sequentialRun` in
`MobilityMatters/Matter/LCM.lean`; it is stated here, in the goal layer, because the
family is the first one to need it. -/
def asyncRounds (n k : ℕ) : ℕ :=
  if n = 0 then 0 else k / n + (if k % n = 0 then 0 else 1)

/-- No activation at all takes no asynchronous round. -/
theorem asyncRounds_zero (n : ℕ) : asyncRounds n 0 = 0 := by
  by_cases h : n = 0 <;> simp [asyncRounds, h]

/-- The `k` activations of `n` particles span **at least** `⌈k / n⌉` asynchronous
rounds: `k ≤ n * asyncRounds n k`. -/
theorem le_asyncRounds_mul (n k : ℕ) (hn : 0 < n) : k ≤ n * asyncRounds n k := by
  have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
  have hmod : k % n < n := Nat.mod_lt _ hn
  by_cases hrem : k % n = 0
  · have hk : n * (k / n) = k := by omega
    have h : asyncRounds n k = k / n := by simp [asyncRounds, hn.ne', hrem]
    rw [h]
    omega
  · have h : asyncRounds n k = k / n + 1 := by simp [asyncRounds, hn.ne', hrem]
    have h2 : n * (k / n + 1) = n * (k / n) + n := by rw [Nat.mul_add, Nat.mul_one]
    rw [h, h2]
    omega

/-- The `k` activations of `n` particles span **at most** `⌈k / n⌉` asynchronous
rounds: `n * asyncRounds n k < k + n`. -/
theorem asyncRounds_mul_lt (n k : ℕ) (hn : 0 < n) : n * asyncRounds n k < k + n := by
  have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
  have hmod : k % n < n := Nat.mod_lt _ hn
  by_cases hrem : k % n = 0
  · have hk : n * (k / n) = k := by omega
    have h : asyncRounds n k = k / n := by simp [asyncRounds, hn.ne', hrem]
    rw [h]
    omega
  · have h : asyncRounds n k = k / n + 1 := by simp [asyncRounds, hn.ne', hrem]
    have h2 : n * (k / n + 1) = n * (k / n) + n := by rw [Nat.mul_add, Nat.mul_one]
    rw [h, h2]
    omega

/-- The number of **moves** -- expansions and contractions -- that one action of a
particle performs.  A **handover** is a contraction of one particle together with an
expansion of another, so it counts as two moves ([Derakhshandeh2014Amoebot], §2).

This is *not* the shared measure `Matter.actionWork` of
`MobilityMatters/Matter/LCM.lean`, which counts a handover as one move: the two
readings are different, so the two measures are kept apart. -/
def moveCount : AmpAction → ℕ
  | .expand _ => 1
  | .contractHead => 1
  | .contractTail => 1
  | .handover _ => 2
  | .stay => 0

/-- The number of moves performed by the particles in the round `t` of a **sequential**
execution: the expansions and contractions of the one particle that acts. -/
noncomputable def roundMoves {ι : Type*} {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S)
    (e : Execution (amoebaSystem ι) alg)
    (h : ExecUnder Schedule.IsSequential e) (t : ℕ) : ℕ :=
  let a := sequentialActor e.sched h t
  moveCount ((alg.compute (e.conf t a).2
    ((amoebaSystem ι).look (e.adv t) (fun j => (e.conf t j).1) a)).2.2)

/-- The **total number of moves** -- expansions and contractions -- performed by the
particles in the first `k` rounds of a sequential execution.  This is the survey's
measure `moves` for this family ("total expansions and contractions (work)"). -/
noncomputable def totalMoves {ι : Type*} {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S)
    (e : Execution (amoebaSystem ι) alg)
    (h : ExecUnder Schedule.IsSequential e) (k : ℕ) : ℕ :=
  ∑ t < k, roundMoves alg e h t

/-- A run of no rounds performs no move. -/
theorem totalMoves_zero {ι : Type*} {S : Type*} (alg : Algorithm (amoebaSystem ι) S)
    (e : Execution (amoebaSystem ι) alg) (h : ExecUnder Schedule.IsSequential e) :
    totalMoves alg e h 0 = 0 := by
  simp [totalMoves]

/-- The moves of a run are counted round by round: the total of the first `k + 1`
rounds is the total of the first `k` rounds plus the moves of round `k`. -/
theorem totalMoves_succ {ι : Type*} {S : Type*} (alg : Algorithm (amoebaSystem ι) S)
    (e : Execution (amoebaSystem ι) alg) (h : ExecUnder Schedule.IsSequential e) (k : ℕ) :
    totalMoves alg e h (k + 1) = totalMoves alg e h k + roundMoves alg e h k := by
  simp [totalMoves]

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **configuration of the system** in an execution of the Look–Compute–Move
engine: the set of lattice nodes the particles occupy, round by round.  Only the
**tails** of the particles count, as in the configurations of [Cannon2016Compression]
(§2.2) and [AndresArroyo2018Bridging] (§1.2): a location occupied by the head of an
expanded particle is not part of the configuration. -/
def amoebaConfig {ι : Type*} [Fintype ι] {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) : ℕ → Finset Node :=
  fun t => (Finset.univ : Finset ι).biUnion (fun i => {(e.conf t i).1.1.tailNode})

/-- The goal of the family, read on an **execution** of the Look–Compute–Move engine:
from some round on, the configuration of the particles is a bridge. -/
def ExecBridgeGoal {ι : Type*} [Fintype ι] {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (s₁ s₂ : Node) : Prop :=
  BridgeGoal s₁ s₂ (amoebaConfig e)

/-! ## The defaults of the family -/

/-- The **axes of the model** *programmable matter* that the family reads, in the
order the survey records them for this family (`data/problems/bridging-amoebots.json`,
`axis_order`). -/
def matterAxes : List String :=
  ["memory", "scheduler", "orientation", "algorithm", "shape", "connectivity"]

/-- The **axes the family ignores**: none.  The survey's data records no ignored axis
for this family, so every axis of the model is read by the model of a variant; the
axes a variant does not record take the level-0 value of the axis, and those values
are the **defaults** of the family. -/
def ignoredAxes : List String := []

/-- The **defaults** of the family: the value of every axis the variant `stochastic`
does not record, at the level-0 value of the axis.

* `orientation = none`: every particle labels the six directions in its own order
  ([Derakhshandeh2014Amoebot], §2);
* `shape = holes`: the initial configuration is connected, and it may have holes
  ([Derakhshandeh2014Amoebot], §2);
* `connectivity = connected`: the occupied nodes induce a connected subgraph at every
  time ([Derakhshandeh2015Leader], §2). -/
def defaults : Assumptions :=
  [("orientation", "none"), ("shape", "holes"), ("connectivity", "connected")]

/-- The **assumptions of the variant `stochastic`**: the ones the survey records for
it, together with the defaults of the axes it does not record. -/
def stochasticAssumptions : Assumptions :=
  [("memory", "constant"), ("scheduler", "sequential"), ("orientation", "none"),
    ("algorithm", "randomized"), ("shape", "holes"), ("connectivity", "connected")]

/-- The **standard variant** of the family: `stochastic`, the one the survey marks
`standard` (`data/problems/bridging-amoebots.json`). -/
def standardVariant : String := "stochastic"

/-- The **standard values** of the family: the assumptions of the standard variant. -/
def standardAssumptions : Assumptions := stochasticAssumptions

/-- Every axis of the model has a value in a list of assumptions whose axes are the
axes of the model: the value is the one the list gives to that axis. -/
theorem exists_value_of_same_axes {l : Assumptions} (hkeys : l.map Prod.fst = matterAxes)
    {a : String} (ha : a ∈ matterAxes) : ∃ v, (a, v) ∈ l := by
  obtain ⟨p, hp, hpa⟩ := List.mem_map.mp (hkeys ▸ ha)
  rcases p with ⟨k, v⟩
  have hka : k = a := hpa
  subst k
  exact ⟨v, hp⟩

/-- **Every axis of the model has a value** in the assumptions of the variant
`stochastic`: the ones the survey records keep their value, and the others take the
level-0 value of the axis. -/
theorem stochasticAssumptions_has_every_axis :
    ∀ a ∈ matterAxes, ∃ v, (a, v) ∈ stochasticAssumptions := by
  intro a ha
  exact exists_value_of_same_axes (l := stochasticAssumptions) (by rfl) ha

/-- The family ignores no axis: the axes it ignores are not among the axes of the
model. -/
theorem ignoredAxes_no_axis : ∀ a ∈ ignoredAxes, a ∉ matterAxes := by
  simp [ignoredAxes, matterAxes]

/-- The default assumptions of the family record nothing on the axes the family
ignores: those are fixed by the family's statement, not by the variant. -/
theorem standardAssumptions_no_ignored_axis :
    ∀ p ∈ standardAssumptions, p.1 ∉ ignoredAxes := by
  simp [standardAssumptions, ignoredAxes, stochasticAssumptions]

/-! ## The trivial instance -/

/-- The first **site** of the trivial instance: a node of the lattice. -/
def trivialSite₁ : Node := (0, 0)

/-- The second **site** of the trivial instance: the neighbour of the first one. -/
def trivialSite₂ : Node := (1, 0)

/-- The **trivial configuration**: two particles on the two neighbouring nodes that are
the two sites. -/
def trivialConfig : Finset Node := {(0, 0), (1, 0)}

/-- The two nodes of the trivial configuration are **neighbours** of the lattice. -/
theorem trivialConfig_adj : lattice.Adj trivialSite₁ trivialSite₂ := ⟨0, rfl⟩

/-- The trivial configuration is **connected**: it is the configuration induced by two
neighbouring nodes. -/
theorem trivialConfig_connected : ConnectedShape (trivialConfig : Set Node) := by
  have hset : (trivialConfig : Set Node) = ({trivialSite₁, trivialSite₂} : Set Node) := by
    ext x
    simp [trivialConfig, trivialSite₁, trivialSite₂]
  rw [hset]
  show (lattice.induce _).Connected
  exact SimpleGraph.induce_pair_connected_of_adj (G := lattice) trivialConfig_adj

/-- The trivial configuration is a **bridge**: it contains both sites and it is
connected. -/
theorem trivialConfig_isBridge :
    IsBridge trivialSite₁ trivialSite₂ trivialConfig :=
  ⟨by simp [trivialConfig, trivialSite₁], by simp [trivialConfig, trivialSite₂],
    trivialConfig_connected⟩

/-- The **trivial instance** of the family: two particles on two neighbouring nodes,
the two sites being those two nodes, no gap, and the weight `c` and the tolerance `α`
of the paper set to `2`. -/
def trivialInstance : Instance where
  site₁ := trivialSite₁
  site₂ := trivialSite₂
  gap := ∅
  particles := 2
  start := trivialConfig
  weight := 2
  tolerance := 2

/-- The trivial instance is **valid**: the two sites and the two particles are on the
land, the initial configuration is connected, and it contains the two sites. -/
theorem trivialInstance_valid : trivialInstance.Valid := by
  refine ⟨?_, ?_, ?_, trivialConfig_connected, ?_, ?_⟩
  · simp [trivialInstance, Land, trivialSite₁]
  · simp [trivialInstance, Land, trivialSite₂]
  · intro x _
    simp [trivialInstance, Land]
  · simp [trivialInstance, trivialConfig, trivialSite₁]
  · simp [trivialInstance, trivialConfig, trivialSite₂]

/-! ## Sanity: the goal can be met, and it is not met by every distribution -/

/-- **The goal of the family is satisfiable**: the stationary distribution that is
concentrated on the trivial configuration -- a bridge -- meets the goal with
probability `1`. -/
theorem goalStochastic_satisfiable (ε : ℝ) (hε : 0 ≤ ε) :
    GoalStochastic trivialSite₁ trivialSite₂ ε (Finsupp.single trivialConfig 1) := by
  show HoldsWithProb (Finsupp.single trivialConfig 1)
    (fun S => IsBridge trivialSite₁ trivialSite₂ S) ε
  unfold HoldsWithProb
  have hfilter : (Finsupp.single trivialConfig 1 : Finset Node →₀ ℝ).support.filter
      (fun x => ¬ IsBridge trivialSite₁ trivialSite₂ x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx hxB
    have hxs : x = trivialConfig := by simpa using hx
    subst hxs
    exact hxB trivialConfig_isBridge
  rw [hfilter, Finset.sum_empty]
  exact hε

/-- **The goal of the family is not met by every distribution**: the stationary
distribution that is concentrated on a configuration that does not contain the second
site is not a bridge, and the goal fails for it. -/
theorem not_holdsWithProb_single :
    ¬ HoldsWithProb (Finsupp.single {(0, 0)} 1 : Finset Node →₀ ℝ)
      (fun S => IsBridge trivialSite₁ trivialSite₂ S) 0 := by
  intro h
  unfold HoldsWithProb at h
  have hmem : {(0, 0)} ∈ (Finsupp.single {(0, 0)} 1 : Finset Node →₀ ℝ).support.filter
      (fun x => ¬ IsBridge trivialSite₁ trivialSite₂ x) := by
    rw [Finset.mem_filter]
    constructor
    · simp
    · intro hB
      have h2 : trivialSite₂ ∈ ({(0, 0)} : Finset Node) := hB.2.1
      simp [trivialSite₂] at h2
  have hzero : ∀ b ∈ (Finsupp.single {(0, 0)} 1 : Finset Node →₀ ℝ).support.filter
      (fun x => ¬ IsBridge trivialSite₁ trivialSite₂ x), b ≠ {(0, 0)} →
      (Finsupp.single {(0, 0)} 1 : Finset Node →₀ ℝ) b = 0 := by
    intro b hb1 hb2
    have hb1' := Finset.mem_filter.mp hb1
    have hbs : b = {(0, 0)} := by simpa using hb1'.1
    exact False.elim (absurd hbs hb2)
  have hsum : ∑ x ∈ (Finsupp.single {(0, 0)} 1 : Finset Node →₀ ℝ).support.filter
      (fun x => ¬ IsBridge trivialSite₁ trivialSite₂ x),
      (Finsupp.single {(0, 0)} 1 : Finset Node →₀ ℝ) x = 1 := by
    have h := Finset.sum_eq_single_of_mem {(0, 0)} hmem hzero
    rw [h]
    simp
  linarith

/-- **The goal of the family is not met by every distribution**: the stationary
distribution that is concentrated on a configuration that does not contain the second
site is not a bridge, and the goal fails for it. -/
theorem goalStochastic_not_trivial :
    ¬ GoalStochastic trivialSite₁ trivialSite₂ 0 (Finsupp.single {(0, 0)} 1) :=
  not_holdsWithProb_single

/-- **The goal of the family is not met by every distribution**: it fails for the
stationary distribution of the single-particle system above. -/
theorem goalStochastic_not_trivial_of_all :
    ¬ (∀ π : Finset Node →₀ ℝ, GoalStochastic trivialSite₁ trivialSite₂ 0 π) := by
  intro h
  exact not_holdsWithProb_single (h (Finsupp.single {(0, 0)} 1))

/-- The temporal reading of the goal is met by the trivial instance: the
configuration of the particles is a bridge in every round. -/
theorem bridgeGoal_trivial : BridgeGoal trivialSite₁ trivialSite₂ (constRun trivialConfig) :=
  bridgeGoal_of_const trivialConfig_isBridge

/-- The goal of the **trivial instance** is met by the run that stands still: the
configuration of the particles is a bridge in every round. -/
theorem trivialInstance_goal :
    Instance.goal trivialInstance (constRun trivialConfig) :=
  ⟨rfl, bridgeGoal_trivial⟩

/-- The temporal reading of the goal is **not** met by every run: a system that
stands on one node only is never a bridge. -/
theorem not_bridgeGoal_single :
    ¬ BridgeGoal trivialSite₁ trivialSite₂ (constRun ({(0, 0)} : Finset Node)) := by
  intro h
  obtain ⟨t₀, ht₀⟩ := h
  have h0 := ht₀ t₀ le_rfl
  have hmem : trivialSite₂ ∉ (constRun ({(0, 0)} : Finset Node)) t₀ := by
    simp [trivialSite₂, constRun]
  exact hmem h0.2.1

end MobilityMatters.Survey.BridgingAmoebots
