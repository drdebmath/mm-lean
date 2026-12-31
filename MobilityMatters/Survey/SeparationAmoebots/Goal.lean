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
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/SeparationAmoebots/Models.lean`.
-/

/-!
# Separation of coloured particles: the goal of the family, its measures and its defaults

The survey's family `separation-amoebots` (`data/problems/separation-amoebots.json`,
model `programmable-matter`) is the problem Cannon, Daymude, Gökmen, Randall and
Richa posed as the **separation** of a heterogeneous particle system
([Cannon2019Separation], §3): `n` **particles** occupy the **nodes** of the
**triangular lattice**, each of them carries one of two **colours** `c₁`, `c₂`,
and the particles run a local **Markov chain** -- the *rule* of Algorithm 1 of
the paper -- in which one particle at a time is activated and moves.

The rule has **two biases** ([Cannon2019Separation], §3):

* `λ > 1` rewards a particle for gaining a **neighbour**;
* When `γ > 1`, the colour bias rewards a particle for gaining a neighbour
  **of its own colour**.

For an empty neighbouring node, the particle expands and then contracts to the
new node if its original neighbour count is different from five, the two
locations satisfy Property 1 or 2, and `q < λ^{Δe} · γ^{Δh}`. Here `Δe` and
`Δh` are the changes in its total and same-colour neighbour counts. If a test
fails, the particle contracts back to its original node. For an occupied node,
it swaps with the particle there if `q < γ^{Δh}`, with `Δh` now the sum of the
two particles' changes in same-colour neighbour count, excluding their
mutual contribution ([Cannon2019Separation], §3 and Algorithm 1, pp. 7–8).

The goal of the family is **not** a temporal goal over a run: it is a statement
about the **stationary distribution** `π` of the chain.  The system should be
**compressed** (its **perimeter** at most a constant times the smallest
possible) and either **separated** (few pairs of neighbours of different
colours) or **integrated** (the colours mixed), with high probability in `π`
([Cannon2019Separation], §1.1 and §9).

This file gives the goal of the family **once**, the **measures** the survey
records for it, and the **defaults** and the **ignored axes** of the family.
The specification of the family is the one already written down in
`MobilityMatters.Specs` and tagged `-- problem: separation-amoebots`:
`Specs.SeparatesColours`, "the configuration is `α`-compressed and has at most
`h` neighbouring pairs of different colours, with probability at least `1 - ε`";
the goal below is built on that predicate, not on a second copy of it.

## The model

An **instance** of the family is the number `n` of particles, the two **biases**
`λ`, `γ` of the rule, and the initial configuration of the system: the **nodes**
that are occupied, together with the **colour** of the particle on each of them.
A **run** of the family is the trajectory of the Markov chain, one configuration
per round; the **stationary distribution** `π` is the distribution the chain
converges to, and the goal is a statement about `π`.

The particles are **anonymous** (one rule for all of them), they have **constant
memory** and communicate only with their **neighbours**, and the scheduler of
the standard variant is **sequential**: at most one particle is active at a time
([Derakhshandeh2015Leader], §2: "only one particle can be active at a time").
The **algorithm** is **randomized**. Each iteration samples a particle, a
neighbouring location and a threshold `q ∈ (0, 1)` uniformly (Algorithm 1,
p. 8). The **orientation** axis of the model is at its weakest value. The particles share
no common orientation and no chirality, each labelling the six directions of the
lattice in its own order.  The initial **shape** is connected and may have
holes, and the system must stay **connected** during the execution
([Cannon2019Separation], Lemma 3.1: the system stays connected and eventually
loses its holes).

The particles of this family carry an extra piece of state that the classical
amoebot model does not have: their **colour** is visible to their neighbours,
since a particle compares the colours of the neighbours it sees.  In the
Look–Compute–Move engine of `Common/Round.lean` that state is the **light** of
the particle, so the family needs a *coloured* amoebot system; the system of
`Matter/LCM.lean` has a trivial light (the particles of the amoebot model are
**silent**, [DAngelo2020Silent]), and the coloured one is **PENDING**.

## The goals

The family has **one** variant, `stochastic` (the survey's **standard** one),
and so **one** goal.

| goal | the survey's words | the Lean definition |
|---|---|---|
| **separation**: the system is compressed and separated in the stationary distribution | "the system should be **compressed** and **separated** (few pairs of neighbours of different colours) ... with high probability in the stationary distribution" | `Separates`, the spec predicate `Specs.SeparatesColours` (tagged `-- problem: separation-amoebots`) |
| **integration**: the system is compressed and the colours are mixed | "... or **integrated** (colours mixed) ..." | `Integrates` |
| the goal of the variant `stochastic`: separation in the separation regime, integration in the integration regime | "One local algorithm separates or integrates the colours depending on a single global parameter." | `GoalStochastic` |

The rule of the paper has **two outcomes**, and the goal of the variant has
therefore **two readings**, one for each outcome, selected by the **regime** of
the biases:

* the **separation regime**: `λ > 1`, `γ > 4^{5/4} = 4√2 ≈ 5.66` and
  `λγ > 2(2+√2)e^{0.0003} ≈ 6.83`; in it the system is compressed and
  **separated** ([Cannon2019Separation], Corollary 7.11);
* the **integration regime**: `λ > 1`, `79/81 < γ < 81/79` and
  `λ(γ+1) > 2(2+√2)e^{0.00003} ≈ 6.83`; in it the system is compressed and
  **integrated**, that is, the colours are mixed ([Cannon2019Separation],
  Corollaries 8.7 and 9.6).

The two regimes are **disjoint**: a colour bias that is strong enough to
separate the colours is not a bias that is close to one
(`regimes_disjoint`).

The survey's *specification* uses a global bound on mixed-colour neighbouring
pairs. The two readings here use thresholds on those pairs. The paper's
integration result, Corollary 9.6, gives high stationary probability to the
complement of its `(β, δ)`-separation event.

## The variants, their assumptions, and their Lean components

Every value of every axis is defined **once**, at the most general layer it
makes sense at, and the table below says where it lives.  `PENDING` means that
the component does not exist yet and names the layer file it will come from.
The axes the JSON does not mention are the **defaults** of the family: they
take the level-`0` value of the axis, that is, the most hostile one
(`defaultsFor` below).

| variant | its assumptions (`data/problems/separation-amoebots.json`) | the Lean component of each |
|---|---|---|
| `stochastic` (the **standard** variant) | memory = constant; scheduler = sequential; algorithm = randomized | survey goal → `GoalStochastic` (this file); generated goal → `Assemble.Matter.SeparationTask`; memory = constant → `Matter.ConstantMemoryRule` (`MobilityMatters/Matter/Amoebots.lean`); scheduler = sequential → `Matter.SequentialScheduler` (`MobilityMatters/Matter/Amoebots.lean`) and `Schedule.IsSequential` (`MobilityMatters/Common/Schedule.lean`); algorithm = randomized → `Matter.RandomizedRule` (`MobilityMatters/Matter/Amoebots.lean`); the axes the variant leaves out: orientation → `Matter.NoOrientation`; shape → `Matter.ConnectedShape`; connectivity → `Matter.StaysConnected` (all three in `MobilityMatters/Matter/Amoebots.lean`); the **coloured amoebot system** (the colour as the light of the particle) → **PENDING** `MobilityMatters/Matter/LCM.lean`; the **rule of the paper** (Algorithm 1: the step, the swap and the two biases) → **PENDING** `MobilityMatters/Matter/LCM.lean`; the **Markov chain and its stationary distribution** → **PENDING** `MobilityMatters/Common/Round.lean`; the **assembler of programmable matter** → `Assemble.Matter.Amoebot.assembleT` (`MobilityMatters/Assemble/Matter/Amoebot.lean`); the model → `model_stochastic` (`MobilityMatters/Survey/SeparationAmoebots/Models/Stochastic.lean`) |

The survey's data records **no** ignored axis for this family (`ignore_axes` is
absent, that is, empty): every axis of the model *programmable matter* means
something for a separation.

The generated `model_stochastic` reads the deterministic `SeparationTask`
through `Assemble.Matter.Assumptions.Goal.SeparationAmoebots.meaning`. It asks
for some round with compression and at most `h` mixed-colour neighbouring
pairs. `GoalStochastic` describes a distribution-level specification. The result
of [Cannon2019Separation] is NOT STATED in
`MobilityMatters/Formalization/Claims/SeparationAmoebots/Stochastic.lean`
(hub tasks 131 and 315). The status of the records is tracked in
`verify/survey/separation-amoebots.md`.

## The measures

* the **time** (the survey's `time` measure): "asynchronous rounds".  This is
  `SeparationTime`, the time of first success of `Common/Goals.lean`: the first
  round of the chain at which the system is separated.  The survey records the
  time of the result of [Cannon2019Separation] as "eventually" and its
  optimality note says "Mixing time not bounded", so the measure is not bounded
  by the survey.  The **epoch** measure of the asynchronous scheduler -- the
  "rounds" of the amoebot model, the intervals of time in which every particle
  is activated at least once -- is **PENDING**,
  `MobilityMatters/Common/Goals.lean`: the engine of `Common/Round.lean` leaves
  the relation between an asynchronous schedule and the rounds it induces to the
  domain layer;
* the **moves** (the survey's `moves` measure): "total expansions and
  contractions (work)".  This is `Moves`, the work of the particles of an
  execution, counted action by action on the engine of `Common/Round.lean` with
  the amoebot system of `Matter/LCM.lean`.  The survey records no bound at all
  on this measure for the family ("the moves are not recorded at all"), and its
  optimality note for `moves` is "unknown".  The measure is written here, in the
  family that needs it, and it *belongs* in `MobilityMatters/Matter/LCM.lean`,
  where it is **PENDING**: the other amoebot families count the same work.

The **colours** of the model -- the field `Model.colours` of the framework -- are
the number of **colours** of the particles: the family is the *bichromatic* one,
`c₁` and `c₂` ([Cannon2019Separation], §2.3: "In this paper, we study
heterogeneous systems with `k = 2` color classes").

## What is proved here

* the goal of the family **is** the specification `Specs.SeparatesColours`
  (`separates_iff_specs`), and the goal of the variant is the goal of the
  family read with the two regimes (`goalStochastic_iff`);
* the two readings of the goal are what they are meant to be: a configuration
  of two neighbouring particles of two different colours has a **mixed pair**
  (`heteroPairs_of_adj_diff`, `heteroPairs_pair_ge`), and a configuration of one
  particle has none (`heteroPairs_eq_zero_of_no_adj`, `heteroPairs_singleton`);
  the two regimes of the biases are **disjoint** (`regimes_disjoint`);
* the goal is **monotone**: a larger failure probability `ε` is a weaker
  requirement (`separates_mono_eps`), and a larger number `h` of tolerated
  mixed pairs is a weaker one as well (`separatedAt_mono_h`, `separates_mono_h`);
* the **time** measure is the time of first success and the least one
  (`separationTime_spec`, `separationTime_min`);
* the **moves** measure is not vacuous: an execution in which no particle ever
  acts does no work (`moves_idle`);
* the **inclusions** between the values of the axes the family uses: the
  sequential scheduler is the strong one (`scheduler_sequential_is_strong`),
  which is the weak one (`scheduler_strong_is_weak`); a common direction
  together with a common chirality is a full common orientation
  (`orientation_commonDirection_is_full`); a simply connected shape is a
  connected one (`shape_simplyConnected_is_connected`); a system that stays
  connected is connected at the two ends
  (`connectivity_staysConnected_is_connectedAtEnds`);
* the **defaults** of the family: the assumptions the survey records for the
  variant (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-`0` values of the axes the variant does
  not record (`defaultsFor`), and the **standard values** of the family
  (`standardAssumptions`, checked by `standardAssumptions_agree`);
* **sanity**: the goal of the family is met on a trivial instance -- one
  particle, of the colour `c₁`, which is compressed and has no mixed pair at all
  (`singletonConfig_separated`, `separates_of_separated`,
  `goalStochastic_singleton`) -- and the goal is not met by every distribution:
  two particles of two different colours on two neighbouring nodes have one
  mixed pair, and are not separated (`pairConfig_not_separated`,
  `not_separates_of_not_separated`, `goalStochastic_not_trivial`); the same for
  the integration reading (`pairConfig_integrated`, `integrates_of_integrated`,
  `not_integrates_of_not_integrated`).

[Cannon2019Separation]: https://arxiv.org/abs/1805.04599
[Derakhshandeh2015Leader]: https://arxiv.org/abs/1507.03744
[DAngelo2020Silent]: https://arxiv.org/abs/2005.11538
-/

namespace MobilityMatters.Survey.SeparationAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Schedule
open MobilityMatters.Specs

noncomputable section

/-! ## The configuration of the family -/

/-- A **configuration** of the separation family: the **nodes** of the
triangular lattice that the particles occupy, and the **colour** of the particle
on each of them -- `false` is the colour `c₁` and `true` the colour `c₂`.

This is the configuration of the **Markov chain** the particles run: the chain is
on the configurations of the system, not on the positions of the particles alone,
because the colour is part of the state of the chain. -/
abbrev SeparationConfig : Type := Finset Node × (Node → Bool)

/-- A **run** of the separation family: the trajectory of the Markov chain, one
configuration per round. -/
abbrev SeparationRun : Type := ℕ → SeparationConfig

/-- The **colours** of the family: `c₁` and `c₂`.  A configuration gives the
colour of every node of the lattice; only the colours of the **occupied** nodes
are the colours of the particles. -/
def colourOf (c : SeparationConfig) (x : Node) : Bool := c.2 x

/-! ## The biases of the rule -/

/-- The **biases** of the rule of [Cannon2019Separation], §3: `λ` rewards a
particle for gaining a **neighbour**, `γ` for gaining a neighbour **of its own
colour**.  The rule takes the two biases as its input. -/
structure Biases where
  /-- `λ`: the bias towards having more neighbours. -/
  lambda : ℝ
  /-- `γ`: the bias towards having more neighbours of the same colour. -/
  gamma : ℝ

/-- The **threshold of the colour bias**: `4^{5/4} = 4√2 ≈ 5.657`, the value of
`γ` above which the system separates ([Cannon2019Separation], §1.1: "for any
`λ > 1` and `γ > 4^{5/4} ∼ 5.66`"). -/
def colourBiasThreshold : ℝ := 4 * Real.sqrt 2

/-- The **separation regime** of the biases: the parameters are strong enough
for the system to separate, that is, `λ > 1`, `γ > 4^{5/4}` and
`λγ > 2(2+√2)e^{0.0003} ≈ 6.83` ([Cannon2019Separation], Corollary 7.11). -/
def SeparationRegime (b : Biases) : Prop :=
  1 < b.lambda ∧ colourBiasThreshold < b.gamma ∧
    2 * (2 + Real.sqrt 2) * Real.exp 0.0003 < b.lambda * b.gamma

/-- The **integration regime** of the biases: `γ` is very close to one -- between
`79/81` and `81/79` -- and `λ` is large enough, that is,
`λ(γ+1) > 2(2+√2)e^{0.00003} ≈ 6.83` ([Cannon2019Separation], Corollaries 8.7 and 9.6).
Corollary 8.7 gives compression and Corollary 9.6 bounds the stationary
probability of `(β, δ)`-separation in this regime. -/
def IntegrationRegime (b : Biases) : Prop :=
  1 < b.lambda ∧ (79 / 81 : ℝ) < b.gamma ∧ b.gamma < 81 / 79 ∧
    2 * (2 + Real.sqrt 2) * Real.exp 0.00003 < b.lambda * (b.gamma + 1)

/-- The two regimes are **disjoint**: a colour bias that is strong enough to
separate the colours is not a bias that is close to one.  This is why the rule
of the paper does one job or the other, and never both. -/
theorem regimes_disjoint {b : Biases} :
    ¬ (SeparationRegime b ∧ IntegrationRegime b) := by
  rintro ⟨⟨_, hγ, _⟩, ⟨_, _, hγ', _⟩⟩
  have h1 : (1:ℝ) < Real.sqrt 2 := by
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have h3 : (81 / 79 : ℝ) < 4 * Real.sqrt 2 := by
    have hlt : (81 / 79 : ℝ) < 2 := by norm_num
    nlinarith
  simp only [colourBiasThreshold] at hγ
  linarith

/-! ## The goal of the family -/

/-- A configuration of the separation family is **separated** when it is
`α`-compressed -- its **perimeter** is at most `α` times the smallest possible
one -- and it has at most `h` pairs of neighbouring particles of **different**
colours.

This is the property of the survey's specification
`MobilityMatters.Specs.SeparatesColours` (tagged `-- problem:
separation-amoebots`), read on a single configuration. The bound `h` counts
mixed-colour pairs over the whole configuration. Definition 7.1 of
[Cannon2019Separation] asks for a region with a short boundary and colour
densities controlled by `δ`. -/
def SeparatedAt (α : ℝ) (h : ℕ) (c : SeparationConfig) : Prop :=
  (perimeter c.1 : ℝ) ≤ α * minPerimeter c.1.card ∧ heteroPairs c.1 c.2 ≤ h

/-- A configuration of the separation family is **integrated** when it is
`α`-compressed and the colours are **mixed**: it has at least `h` pairs of
neighbouring particles of different colours. The global count gives the
survey's integration reading. Corollary 9.6 of [Cannon2019Separation] bounds
the probability of the paper's `(β, δ)`-separation event. -/
def IntegratedAt (α : ℝ) (h : ℕ) (c : SeparationConfig) : Prop :=
  (perimeter c.1 : ℝ) ≤ α * minPerimeter c.1.card ∧ h ≤ heteroPairs c.1 c.2

/-- **The goal of the family `separation-amoebots`**: in the stationary
distribution `π` of the particles' Markov chain, the system is **compressed and
separated** with probability at least `1 - ε`: the configurations that fail the
goal carry a total weight of at most `ε`.

This is the specification of the family, `MobilityMatters.Specs.SeparatesColours`
(tagged `-- problem: separation-amoebots`); it is reused, not restated. -/
def Separates (α ε : ℝ) (h : ℕ) (π : SeparationConfig →₀ ℝ) : Prop :=
  Specs.SeparatesColours α ε h π

/-- **The integration reading of the goal**: in the stationary distribution `π`,
the system is **compressed and integrated** with probability at least `1 - ε`:
the mixed-colour pair count meets the threshold `h`. For a colour bias close to
one, [Cannon2019Separation], Corollary 9.6 formulates integration using the
complement of its `(β, δ)`-separation event. -/
def Integrates (α ε : ℝ) (h : ℕ) (π : SeparationConfig →₀ ℝ) : Prop :=
  HoldsWithProb π (IntegratedAt α h) ε

/-- **The goal of the variant `stochastic`** ([Cannon2019Separation], §3): the
Markov chain of the particles **separates** the colours when the biases are in
the separation regime, and **integrates** them when they are in the integration
regime.

This is the goal of the family read with the two regimes of the biases: the
first reading is the specification of the family, `Specs.SeparatesColours`, and
the second is its complement for a small colour bias.  The two regimes are
disjoint (`regimes_disjoint`), so the goal asks for one behaviour or the other,
never both. -/
def GoalStochastic (b : Biases) (α ε : ℝ) (h : ℕ) (π : SeparationConfig →₀ ℝ) : Prop :=
  (SeparationRegime b → Separates α ε h π) ∧
    (IntegrationRegime b → Integrates α ε h π)

/-- The goal of the variant **is** the goal of the family, read with the two
regimes of the biases. -/
theorem goalStochastic_iff {b : Biases} {α ε : ℝ} {h : ℕ} {π : SeparationConfig →₀ ℝ} :
    GoalStochastic b α ε h π ↔
      (SeparationRegime b → Separates α ε h π) ∧
        (IntegrationRegime b → Integrates α ε h π) := Iff.rfl

/-- The goal of the family **is** the specification of the family: nothing is
restated, the spec predicate is reused. -/
theorem separates_iff_specs {α ε : ℝ} {h : ℕ} {π : SeparationConfig →₀ ℝ} :
    Separates α ε h π ↔ Specs.SeparatesColours α ε h π := Iff.rfl

/-- The goal of the family is "the property holds with probability at least
`1 - ε` under `π`", and the property is the separation of the configuration. -/
theorem separates_iff_holdsWithProb {α ε : ℝ} {h : ℕ} {π : SeparationConfig →₀ ℝ} :
    Separates α ε h π ↔ HoldsWithProb π (SeparatedAt α h) ε := Iff.rfl

/-- **Monotonicity in `ε`**: a larger failure probability is a weaker
requirement, so the goal holds with `ε` whenever it holds with a smaller one. -/
theorem separates_mono_eps {α ε ε' : ℝ} {h : ℕ} {π : SeparationConfig →₀ ℝ}
    (hgoal : Separates α ε h π) (hε : ε ≤ ε') : Separates α ε' h π := by
  rw [separates_iff_holdsWithProb] at hgoal ⊢
  exact hgoal.trans hε

/-- **Monotonicity of the property in `h`**: tolerating more mixed pairs is a
weaker requirement, so a configuration that is separated with `h` mixed pairs
allowed is separated with `h'` allowed whenever `h ≤ h'`. -/
theorem separatedAt_mono_h {α : ℝ} {h h' : ℕ} {c : SeparationConfig}
    (hh : h ≤ h') (hc : SeparatedAt α h c) : SeparatedAt α h' c :=
  ⟨hc.1, hc.2.trans hh⟩

/-- A **probability distribution**: the weights are nonnegative and they add up
to `1`.  The stationary distribution of the chain of the family is one. -/
def IsProbability (π : SeparationConfig →₀ ℝ) : Prop :=
  (∀ x ∈ π.support, 0 ≤ π x) ∧ (∑ x ∈ π.support, π x = 1)

/-- **Monotonicity in `h`**: tolerating more mixed pairs is a weaker
requirement, so the goal holds with `h'` whenever it holds with a smaller one. -/
theorem separates_mono_h {α ε : ℝ} {h h' : ℕ} {π : SeparationConfig →₀ ℝ}
    (hprob : IsProbability π) (hgoal : Separates α ε h π) (hh : h ≤ h') :
    Separates α ε h' π := by
  rw [separates_iff_holdsWithProb] at hgoal ⊢
  have hstrong : ∀ c : SeparationConfig, SeparatedAt α h c → SeparatedAt α h' c := by
    intro c hc
    exact separatedAt_mono_h hh hc
  have hsub : π.support.filter (fun x => ¬ SeparatedAt α h' x)
      ⊆ π.support.filter (fun x => ¬ SeparatedAt α h x) := by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, fun hcontra => hx.2 (hstrong x hcontra)⟩
  have hnonneg : ∀ i ∈ π.support.filter (fun x => ¬ SeparatedAt α h x),
      i ∉ π.support.filter (fun x => ¬ SeparatedAt α h' x) → 0 ≤ π i := by
    intro i hi _
    have hi' : i ∈ π.support := (Finset.mem_filter.mp hi).1
    exact hprob.1 i hi'
  calc (∑ x ∈ π.support.filter (fun x => ¬ SeparatedAt α h' x), π x)
      ≤ ∑ x ∈ π.support.filter (fun x => ¬ SeparatedAt α h x), π x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ ≤ ε := hgoal

/-! ## The measures -/

/-- The system is **eventually separated**: at some round of the run the
configuration is separated.  This is the "eventually" that the survey records for
the time of the result of [Cannon2019Separation] (`time \text{eventually}`). -/
def EventuallySeparated (α : ℝ) (h : ℕ) (c : SeparationRun) : Prop :=
  ∃ t, SeparatedAt α h (c t)

/-- The **separation time**: the first round of the run at which the system is
separated.  This is the survey's `time` measure for the family ("asynchronous
rounds", `data/problems/separation-amoebots.json`, §measures), read on the
rounds of the chain. -/
noncomputable abbrev SeparationTime (α : ℝ) (h : ℕ) (c : SeparationRun)
    (hsep : EventuallySeparated α h c) : ℕ :=
  Measures.firstTime (P := SeparatedAt α h) (c := c) hsep

/-- In the round of the separation time the system is separated. -/
theorem separationTime_spec {α : ℝ} {h : ℕ} {c : SeparationRun}
    {hsep : EventuallySeparated α h c} : SeparatedAt α h (c (SeparationTime α h c hsep)) :=
  Measures.firstTime_spec (P := SeparatedAt α h) (c := c) (h := hsep)

/-- The separation time is the *least* round at which the system is separated. -/
theorem separationTime_min {α : ℝ} {h : ℕ} {c : SeparationRun}
    {hsep : EventuallySeparated α h c} {t : ℕ} (ht : SeparatedAt α h (c t)) :
    SeparationTime α h c hsep ≤ t :=
  Measures.firstTime_le (P := SeparatedAt α h) (c := c) (h := hsep) ht

/-- The **work** of an action of a particle: an **expansion**, a **contraction**
or a **handover** costs one unit of work, staying put costs none.

This is the survey's `moves` measure -- "total expansions and contractions
(work)" -- read on the actions of the Look–Compute–Move engine. -/
abbrev actionWork : AmpAction → ℕ := Matter.actionWork

/-- The **action** that the entity `i` performs in round `t` of an execution of
the Look–Compute–Move engine: the action its *Compute* outputs, computed from
the configuration at the beginning of the round. -/
noncomputable abbrev actionOf {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) (t : ℕ) (i : ι) : sys.Act :=
  Matter.actionOf e t i

/-- The **work** done by the particles in round `t` of an execution of the
amoebot system: the number of expansions and contractions of the particles that
act in that round. -/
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

/-- The **idle** execution of the amoebot system: no particle ever acts, so
the configuration never changes and no work is done. -/
noncomputable def idleExecution {n : ℕ} {S : Type*}
    (alg : Algorithm (amoebaSystem (Fin n)) S) (o : Fin n → LocalOrientation)
    (c : Configuration (amoebaSystem (Fin n)) S) : Execution (amoebaSystem (Fin n)) alg where
  conf := fun _ => c
  sched := fun _ => ∅
  adv := fun _ => o
  step_eq := by
    intro t
    exact (step_of_no_active (amoebaSystem (Fin n)) alg o c).symm

/-- The **moves** measure is not vacuous: in the idle execution no particle
acts, so the total work is `0`. -/
theorem moves_idle {n : ℕ} {S : Type*} (alg : Algorithm (amoebaSystem (Fin n)) S)
    (o : Fin n → LocalOrientation) (c : Configuration (amoebaSystem (Fin n)) S)
    (T : ℕ) : Moves alg (idleExecution alg o c) T = 0 := by
  have hfilter : ∀ t, (Finset.univ : Finset (Fin n)).filter
      (fun i => i ∈ (idleExecution alg o c).sched t) = ∅ := by
    intro t
    apply Finset.filter_eq_empty_iff.mpr
    intro i hi
    show ¬ (i ∈ (idleExecution alg o c).sched t)
    simp [idleExecution]
  unfold Moves Matter.Moves
  apply Finset.sum_eq_zero
  intro t ht
  unfold Matter.roundWork
  rw [hfilter t]
  simp

/-- The **number of colour classes** of the model of the family: the two colours
`c₁` and `c₂` of the bichromatic system of [Cannon2019Separation], §2.3.

This is **not** the number of colours of a *light* (the measure of the plane
families, `Common.Lights.colours`): it counts the colour classes of the
*input*. -/
def ColourClasses : ℕ := 2

/-- **Deprecated**: the measure is now called `ColourClasses`; it counts the
colour classes of the *input*, and not the colours of a light. -/
@[deprecated ColourClasses (since := "2026-10-22")]
abbrev Colours := ColourClasses

/-- The colour classes of the family are the two colours `c₁` and `c₂`. -/
theorem colours_eq : ColourClasses = 2 := rfl

/-! ## The defaults of the family -/

/-- The assumptions the survey records for the variant `stochastic` of the family
(`data/problems/separation-amoebots.json`): algorithm = randomized, memory =
constant, scheduler = sequential.  The list is the one the generated file
`Claims.separation_amoebots` records, in the same order. -/
def surveyAssumptions : String → Formalization.Assumptions
  | "stochastic" => [("algorithm", "randomized"), ("memory", "constant"),
      ("scheduler", "sequential")]
  | _ => []

/-- The **defaults** of the family: the value of every axis that the variant does
not record.  They are the level-`0` values of the axes of the model *programmable
matter* (`data/models/programmable-matter.json`): the particles share no common
orientation and no chirality, the initial shape is connected and may have holes,
and the system must stay connected.

The family **ignores no axis**: the `ignore_axes` of `separation-amoebots.json`
is the empty list, so every axis of the model is read by the model of the
variant. -/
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

/-- The **standard variant** of the family: `stochastic`, the one the survey marks
`standard` (`data/problems/separation-amoebots.json`). -/
def standardVariant : String := "stochastic"

/-- The **axes the family ignores**: none.  The survey's data records no ignored
axis for this family, so every axis of the model *programmable matter* is read by
the model of the variant. -/
def ignoredAxes : List String := []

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

/-- The standard values fix a value on **every** axis of the model *programmable
matter* (`data/models/programmable-matter.json`). -/
theorem standardAssumptions_has_every_axis :
    (∃ b, ("algorithm", b) ∈ standardAssumptions) ∧
      (∃ b, ("memory", b) ∈ standardAssumptions) ∧
      (∃ b, ("scheduler", b) ∈ standardAssumptions) ∧
      (∃ b, ("orientation", b) ∈ standardAssumptions) ∧
      (∃ b, ("shape", b) ∈ standardAssumptions) ∧
      (∃ b, ("connectivity", b) ∈ standardAssumptions) := by
  refine ⟨⟨"randomized", ?_⟩, ⟨"constant", ?_⟩, ⟨"sequential", ?_⟩, ⟨"none", ?_⟩,
    ⟨"holes", ?_⟩, ⟨"connected", ?_⟩⟩
  all_goals simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor]

/-- The **defaults** of the family are the level-`0` values of the axes of the
model *programmable matter*, and none of them is one of the values the survey
records for the variant. -/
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

/-- The family **ignores no axis**: the list of ignored axes is empty. -/
theorem ignoredAxes_empty : ignoredAxes = [] := rfl

/-! ## The inclusions between the values of the axes the family uses -/

/-- The **scheduler** axis: the sequential scheduler of the standard variant is
the strong one -- the activations are atomic and the adversary orders them fairly
([Derakhshandeh2015Leader], §2) -- and the strong one is the weak one, which puts
no constraint at all on the activations. -/
theorem scheduler_sequential_is_strong {ι : Type*} {r : Run ι}
    (h : SequentialScheduler r) : StrongScheduler r :=
  h.strong

/-- The strong scheduler is the weak one. -/
theorem scheduler_strong_is_weak {ι : Type*} {r : Run ι}
    (_h : StrongScheduler r) : WeakScheduler r :=
  trivial

/-- The **orientation** axis: a common direction together with a common chirality
is a full common orientation -- the *compass* of the model
([Chalopin2026Stationary]). -/
theorem orientation_commonDirection_is_full {ι : Type*} {o : ι → LocalOrientation}
    (hd : CommonDirection o) (hc : CommonChirality o) : FullOrientation o :=
  CommonDirection.full_of_chirality hd hc

/-- The **shape** axis: a simply connected shape -- the level-`1` value -- is a
connected one, the level-`0` value of the axis. -/
theorem shape_simplyConnected_is_connected {S : Set Node}
    (h : SimplyConnectedShape S) : ConnectedShape S := h.1

/-- The **connectivity** axis: a system that stays connected is connected at the
two ends of the execution. -/
theorem connectivity_staysConnected_is_connectedAtEnds {S : ℕ → Set Node}
    (h : StaysConnected S) (T : ℕ) : ConnectedAtEnds T S :=
  h.connectedAtEnds T

/-! ## The lattice, the perimeter and the mixed pairs -/

/-- The **six directions** of the lattice are never the zero vector. -/
theorem dirVec_ne_zero (d : ZMod 6) : dirVec d ≠ (0, 0) := by
  fin_cases d <;> simp [dirVec]

/-- A node of the lattice is never adjacent to itself: the lattice has no loop
([Derakhshandeh2014Amoebot], §2). -/
theorem not_adj_self (x : Node) : ¬ lattice.Adj x x := by
  rintro ⟨d, hd⟩
  have h1 : dirVec d = 0 := by
    have h2 : dirVec d = x + dirVec d - x := (add_sub_cancel_left x (dirVec d)).symm
    rw [h2, hd.symm, sub_self]
  exact dirVec_ne_zero d h1

/-- The two nodes `(0,0)` and `(1,0)` are neighbours on the triangular lattice. -/
theorem adj_zero_one : lattice.Adj (0, 0) (1, 0) := ⟨0, rfl⟩

/-- ... and so are `(1,0)` and `(0,0)`. -/
theorem adj_one_zero : lattice.Adj (1, 0) (0, 0) := ⟨3, by simp [dirVec]⟩

/-- The **ordered pairs** of neighbouring particles of a configuration: the
**edges** of the configuration, one for each direction. -/
def edgesOf (S : Finset Node) : Finset (Node × Node) :=
  (S ×ˢ S).filter fun xy => lattice.Adj xy.1 xy.2

/-- The number of **edges** between the particles of a configuration is the
number of the ordered pairs of neighbouring particles, counted once per
unordered pair. -/
theorem edgeCount_eq (S : Finset Node) : edgeCount S = (edgesOf S).card / 2 := rfl

/-- The number of **edges** between the particles of a configuration of one
particle is `0`: the particle is not its own neighbour. -/
theorem edgeCount_singleton (x : Node) : edgeCount {x} = 0 := by
  rw [edgeCount_eq]
  have hfilter : (edgesOf {x} : Finset (Node × Node)) = ∅ := by
    ext a
    constructor
    · intro ha
      have ha' := Finset.mem_filter.mp ha
      have hmem : a = (x, x) := Finset.mem_singleton.mp ha'.1
      subst hmem
      exact absurd ha'.2 (not_adj_self x)
    · intro ha
      exact absurd ha (by simp)
  rw [hfilter]
  simp

/-- The **perimeter** of a configuration of one particle is `0`: the walk around
the outside of a single particle has no edge. -/
theorem perimeter_singleton (x : Node) : perimeter {x} = 0 := by
  rw [perimeter, edgeCount_singleton]
  simp

/-- A configuration of one particle is **connected**: the single particle is
connected to itself. -/
theorem connectedShape_singleton (x : Node) :
    ConnectedShape (({x} : Finset Node) : Set Node) := by
  rw [ConnectedShape, induced, SimpleGraph.connected_iff]
  constructor
  · intro u v
    have hu : u.1 = x := Finset.mem_singleton.mp (Finset.mem_coe.mp u.2)
    have hv : v.1 = x := Finset.mem_singleton.mp (Finset.mem_coe.mp v.2)
    have huv : u = v := Subtype.ext (hu.trans hv.symm)
    rw [huv]
  · exact ⟨⟨x, by simp⟩⟩

/-- The **minimum perimeter** of a configuration of one particle is `0`: the
perimeter of the single particle is `0`, and every connected configuration of
one particle has perimeter `0`. -/
theorem minPerimeter_one : minPerimeter 1 = 0 := by
  rw [minPerimeter]
  have hmem : (0 : ℤ) ∈
      {p : ℤ | ∃ S : Finset Node, S.card = 1 ∧ ConnectedShape (S : Set Node) ∧ perimeter S = p} :=
    ⟨{(0, 0)}, rfl, connectedShape_singleton (0, 0), perimeter_singleton (0, 0)⟩
  have hnonneg : ∀ b ∈ {p : ℤ | ∃ S : Finset Node, S.card = 1 ∧
      ConnectedShape (S : Set Node) ∧ perimeter S = p}, 0 ≤ b := by
    rintro b ⟨S, hcard, _, hperim⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [← hperim, perimeter_singleton]
  have hne : {p : ℤ | ∃ S : Finset Node, S.card = 1 ∧
      ConnectedShape (S : Set Node) ∧ perimeter S = p}.Nonempty := ⟨0, hmem⟩
  have hbdd : BddBelow {p : ℤ | ∃ S : Finset Node, S.card = 1 ∧
      ConnectedShape (S : Set Node) ∧ perimeter S = p} := ⟨0, hnonneg⟩
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf hne hnonneg)

/-- The **minimum perimeter** of a configuration of one particle is `0`. -/
theorem minPerimeter_one_lower : (0 : ℤ) ≤ minPerimeter 1 := by
  rw [minPerimeter_one]

/-- Two particles on two neighbouring nodes are **connected**: the two are
neighbours, so each of them reaches the other. -/
theorem connectedShape_pair {x y : Node} (hxy : lattice.Adj x y) :
    ConnectedShape (({x, y} : Finset Node) : Set Node) := by
  rw [ConnectedShape, induced, SimpleGraph.connected_iff]
  constructor
  · intro u v
    have hu : u.1 = x ∨ u.1 = y := by
      have hu' : u.1 ∈ ({x, y} : Finset Node) := Finset.mem_coe.mp u.2
      rcases Finset.mem_insert.mp hu' with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp h)
    have hv : v.1 = x ∨ v.1 = y := by
      have hv' : v.1 ∈ ({x, y} : Finset Node) := Finset.mem_coe.mp v.2
      rcases Finset.mem_insert.mp hv' with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp h)
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · have huv : u = v := Subtype.ext (hu.trans hv.symm)
      rw [huv]
    · have hadj : (induced (({x, y} : Finset Node) : Set Node)).Adj u v := by
        show lattice.Adj u.1 v.1
        rw [hu, hv]
        exact hxy
      exact hadj.reachable
    · have hadj : (induced (({x, y} : Finset Node) : Set Node)).Adj u v := by
        show lattice.Adj u.1 v.1
        rw [hu, hv]
        exact hxy.symm
      exact hadj.reachable
    · have huv : u = v := Subtype.ext (hu.trans hv.symm)
      rw [huv]
  · exact ⟨⟨x, by simp⟩⟩

/-- A configuration of two particles has at most one **edge**: the two particles
are neighbours or they are not, and a node is never its own neighbour. -/
theorem edgeCount_le_one_of_card_two {S : Finset Node} (hcard : S.card = 2) :
    edgeCount S ≤ 1 := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  rw [edgeCount_eq]
  have hsub : (edgesOf ({x, y} : Finset Node)) ⊆ ({(x, y), (y, x)} : Finset (Node × Node)) := by
    intro a ha
    have hmem : a ∈ ({x, y} : Finset Node) ×ˢ ({x, y} : Finset Node) :=
      (Finset.mem_filter.mp ha).1
    have hadj : lattice.Adj a.1 a.2 := (Finset.mem_filter.mp ha).2
    have hne : a.1 ≠ a.2 := fun h => not_adj_self a.1 (h ▸ hadj)
    have ha1 : a.1 = x ∨ a.1 = y := by
      rcases Finset.mem_insert.mp (Finset.mem_product.mp hmem).1 with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp h)
    have ha2 : a.2 = x ∨ a.2 = y := by
      rcases Finset.mem_insert.mp (Finset.mem_product.mp hmem).2 with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp h)
    rcases ha1 with ha1 | ha1 <;> rcases ha2 with ha2 | ha2
    · exact absurd (ha1.trans ha2.symm) hne
    · have : a = (x, y) := Prod.ext_iff.mpr ⟨ha1, ha2⟩
      rw [this]
      simp
    · have : a = (y, x) := Prod.ext_iff.mpr ⟨ha1, ha2⟩
      rw [this]
      simp
    · exact absurd (ha1.trans ha2.symm) hne
  have hcard' : ({(x, y), (y, x)} : Finset (Node × Node)).card = 2 := by
    rw [Finset.card_insert_of_notMem]
    · simp
    · intro hcon
      simp only [Finset.mem_singleton] at hcon
      have hxy' : x = y := (Prod.ext_iff.mp hcon).1
      exact hxy hxy'
  have hle : (edgesOf ({x, y} : Finset Node)).card ≤ 2 := by
    calc _ ≤ ({(x, y), (y, x)} : Finset (Node × Node)).card := Finset.card_le_card hsub
      _ = 2 := hcard'
  rw [Nat.div_le_iff_le_mul (by norm_num)]
  omega

/-- The **minimum perimeter** of a configuration of two particles is at least `2`:
a configuration of two particles has at most one edge, so its perimeter is at
least `3·2 − 1 − 3 = 2`. -/
theorem minPerimeter_two_lower : (2 : ℤ) ≤ minPerimeter 2 := by
  rw [minPerimeter]
  have hne : {p : ℤ | ∃ S : Finset Node, S.card = 2 ∧
      ConnectedShape (S : Set Node) ∧ perimeter S = p}.Nonempty := by
    refine ⟨perimeter ({(0, 0), (1, 0)} : Finset Node), ?_⟩
    refine ⟨({(0, 0), (1, 0)} : Finset Node), ?_⟩
    exact ⟨rfl, connectedShape_pair adj_zero_one, rfl⟩
  have hnonneg : ∀ b ∈ {p : ℤ | ∃ S : Finset Node, S.card = 2 ∧
      ConnectedShape (S : Set Node) ∧ perimeter S = p}, 2 ≤ b := by
    rintro b ⟨S, hcard, _, hperim⟩
    have hle := edgeCount_le_one_of_card_two hcard
    rw [← hperim, perimeter]
    have hcard' : S.card = 2 := hcard
    omega
  exact le_csInf hne hnonneg

/-! ## The trivial instances -/

/-- The **colours** of the pair configuration: the particle on `(0,0)` has the
colour `c₁` and the one on `(1,0)` has the colour `c₂`. -/
def pairColour : Node → Bool := fun x => if x = (0, 0) then false else true

/-- The **singleton** configuration: one particle, on the node `(0,0)`, of the
colour `c₁`. -/
def singletonConfig : SeparationConfig := (({(0, 0)} : Finset Node), fun _ => false)

/-- The **pair** configuration: two particles, on the two neighbouring nodes
`(0,0)` and `(1,0)`, of two different colours. -/
def pairConfig : SeparationConfig := (({(0, 0), (1, 0)} : Finset Node), pairColour)

/-- The number of **mixed pairs** of a configuration in which two neighbouring
particles carry different colours is at least `1`: the two orders of the pair
are both there, and the count is divided by two. -/
theorem heteroPairs_of_adj_diff {C : Type*} {S : Finset Node} {col : Node → C} {x y : Node}
    (hxy : lattice.Adj x y) (hcol : col x ≠ col y) (hx : x ∈ S) (hy : y ∈ S) :
    1 ≤ heteroPairs S col := by
  rw [heteroPairs]
  have hmem1 : ((x, y) : Node × Node) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hx, hy⟩
  have hmem2 : ((y, x) : Node × Node) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hy, hx⟩
  have hfil1 : ((x, y) : Node × Node) ∈ (S ×ˢ S).filter
      (fun xy => lattice.Adj xy.1 xy.2 ∧ col xy.1 ≠ col xy.2) :=
    Finset.mem_filter.mpr ⟨hmem1, ⟨hxy, hcol⟩⟩
  have hfil2 : ((y, x) : Node × Node) ∈ (S ×ˢ S).filter
      (fun xy => lattice.Adj xy.1 xy.2 ∧ col xy.1 ≠ col xy.2) :=
    Finset.mem_filter.mpr ⟨hmem2, ⟨hxy.symm, Ne.symm hcol⟩⟩
  have hcard2 : ({(x, y), (y, x)} : Finset (Node × Node)).card = 2 := by
    rw [Finset.card_insert_of_notMem]
    · simp
    · intro hcon
      simp only [Finset.mem_singleton] at hcon
      have hxy' : x = y := (Prod.ext_iff.mp hcon).1
      exact (lattice.loopless.irrefl x) (hxy' ▸ hxy)
  have hsub : ({(x, y), (y, x)} : Finset (Node × Node)) ⊆
      ((S ×ˢ S).filter (fun xy => lattice.Adj xy.1 xy.2 ∧ col xy.1 ≠ col xy.2)) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with h | h
    · rw [h]
      exact hfil1
    · have h2 : a = (y, x) := Finset.mem_singleton.mp h
      rw [h2]
      exact hfil2
  have hcard : 2 ≤ ((S ×ˢ S).filter
      (fun xy => lattice.Adj xy.1 xy.2 ∧ col xy.1 ≠ col xy.2)).card := by
    calc 2 ≤ ({(x, y), (y, x)} : Finset (Node × Node)).card := by rw [hcard2]
      _ ≤ ((S ×ˢ S).filter (fun xy => lattice.Adj xy.1 xy.2 ∧ col xy.1 ≠ col xy.2)).card :=
        Finset.card_le_card hsub
  have h2 : 1 * 2 ≤ ((S ×ˢ S).filter
      (fun xy => lattice.Adj xy.1 xy.2 ∧ col xy.1 ≠ col xy.2)).card :=
    Nat.le_trans (by norm_num) hcard
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 h2

/-- The number of **mixed pairs** of a configuration in which no two distinct
nodes are neighbours is `0`: there is no pair of neighbouring particles at all. -/
theorem heteroPairs_eq_zero_of_no_adj {C : Type*} {S : Finset Node} {col : Node → C}
    (h : ∀ x y, x ∈ S → y ∈ S → x ≠ y → ¬ lattice.Adj x y) : heteroPairs S col = 0 := by
  rw [heteroPairs]
  have hcard : ((S ×ˢ S).filter fun xy => lattice.Adj xy.1 xy.2 ∧ col xy.1 ≠ col xy.2).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext a
    constructor
    · intro ha
      have ha' := Finset.mem_filter.mp ha
      have hmem := Finset.mem_product.mp ha'.1
      have hxy : lattice.Adj a.1 a.2 := ha'.2.1
      have hne : a.1 ≠ a.2 := by
        intro heq
        exact (lattice.loopless.irrefl a.1) (heq ▸ hxy)
      exact absurd hxy (h a.1 a.2 hmem.1 hmem.2 hne)
    · intro ha
      exact absurd ha (by simp)
  rw [hcard]

/-- The number of **mixed pairs** of the singleton configuration: `0`, the single
particle has no neighbour at all. -/
theorem heteroPairs_singleton : heteroPairs {(0, 0)} (fun _ => false) = 0 := by
  refine heteroPairs_eq_zero_of_no_adj (S := ({(0, 0)} : Finset Node)) (col := fun _ => false) ?_
  intro x y hx hy hne
  have hx' : x = (0, 0) := Finset.mem_singleton.mp hx
  have hy' : y = (0, 0) := Finset.mem_singleton.mp hy
  rw [hx', hy']
  exact not_adj_self _

/-- The number of **mixed pairs** of the pair configuration is at least `1`: the
two particles are neighbours and their colours differ. -/
theorem heteroPairs_pair_ge : 1 ≤ heteroPairs {(0, 0), (1, 0)} pairColour := by
  refine heteroPairs_of_adj_diff (S := ({(0, 0), (1, 0)} : Finset Node))
    (x := (0, 0)) (y := (1, 0)) ?_ ?_ ?_ ?_
  · exact ⟨0, rfl⟩
  · simp [pairColour]
  · simp
  · simp

/-- The distribution concentrated on a configuration. -/
def pointMass (c : SeparationConfig) : SeparationConfig →₀ ℝ := Finsupp.single c 1

/-- The distribution concentrated on a configuration is a **probability
distribution**. -/
theorem pointMass_isProbability (c : SeparationConfig) : IsProbability (pointMass c) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx' : x = c := by
      have : (pointMass c).support = {c} := by simp [pointMass]
      rw [this] at hx
      simpa using hx
    subst hx'
    simp [pointMass]
  · have hsup : (pointMass c).support = {c} := by simp [pointMass]
    rw [hsup]
    simp [pointMass]

/-- The singleton configuration is **separated**: it is compressed -- its
perimeter is `0`, the smallest possible -- and it has no mixed pair at all. -/
theorem singletonConfig_separated : SeparatedAt 1 0 singletonConfig := by
  have hcard : ({(0, 0)} : Finset Node).card = 1 := by simp
  have hmin : (0 : ℤ) ≤ minPerimeter ({(0, 0)} : Finset Node).card := by
    rw [hcard]
    exact minPerimeter_one_lower
  have hper : (perimeter ({(0, 0)} : Finset Node) : ℝ) = 0 := by
    rw [perimeter_singleton]
    norm_num
  have hcast : (0 : ℝ) ≤ (minPerimeter ({(0, 0)} : Finset Node).card : ℝ) := by
    exact_mod_cast hmin
  refine ⟨?_, ?_⟩
  · -- the singleton configuration is compressed
    simp only [singletonConfig]
    rw [hper]
    have : (0 : ℝ) ≤ (1 : ℝ) * (minPerimeter ({(0, 0)} : Finset Node).card : ℝ) := by
      nlinarith
    exact this
  · -- the singleton configuration has no mixed pair
    simp only [singletonConfig]
    rw [heteroPairs_singleton]

/-- The pair configuration is **not separated** when no mixed pair is tolerated:
the two particles are neighbours and their colours differ. -/
theorem pairConfig_not_separated : ¬ SeparatedAt 1 0 pairConfig := by
  intro h
  change ((perimeter ({(0, 0), (1, 0)} : Finset Node) : ℝ) ≤
      1 * minPerimeter ({(0, 0), (1, 0)} : Finset Node).card ∧
      heteroPairs ({(0, 0), (1, 0)} : Finset Node) pairColour ≤ 0) at h
  have h1 : heteroPairs ({(0, 0), (1, 0)} : Finset Node) pairColour ≤ 0 := h.2
  have h2 : 1 ≤ heteroPairs ({(0, 0), (1, 0)} : Finset Node) pairColour :=
    heteroPairs_pair_ge
  omega

/-- The pair configuration is **integrated** when one mixed pair is tolerated:
it is compressed, and the colours are mixed. -/
theorem pairConfig_integrated : IntegratedAt 2 1 pairConfig := by
  have hcard : ({(0, 0), (1, 0)} : Finset Node).card = 2 := by decide
  have hmin : (2 : ℤ) ≤ minPerimeter ({(0, 0), (1, 0)} : Finset Node).card := by
    rw [hcard]
    exact minPerimeter_two_lower
  have hed : (0 : ℤ) ≤ (edgeCount ({(0, 0), (1, 0)} : Finset Node) : ℤ) := by
    exact_mod_cast (Nat.zero_le (edgeCount ({(0, 0), (1, 0)} : Finset Node)))
  have hper : (perimeter ({(0, 0), (1, 0)} : Finset Node) : ℝ) ≤ 3 := by
    rw [perimeter, hcard]
    norm_num
  have hcast : (4 : ℝ) ≤ 2 * (minPerimeter ({(0, 0), (1, 0)} : Finset Node).card : ℝ) := by
    have h2 : (2 : ℝ) ≤ (minPerimeter ({(0, 0), (1, 0)} : Finset Node).card : ℝ) := by
      exact_mod_cast hmin
    nlinarith
  refine ⟨?_, ?_⟩
  · -- the pair configuration is compressed
    simp only [pairConfig]
    show (perimeter ({(0, 0), (1, 0)} : Finset Node) : ℝ)
        ≤ 2 * (minPerimeter ({(0, 0), (1, 0)} : Finset Node).card : ℝ)
    linarith
  · -- the colours of the pair configuration are mixed
    simp only [pairConfig]
    exact heteroPairs_pair_ge

/-! ## Sanity: the goal can be met, and it is not met by every distribution -/

/-- **The separation reading of the goal is satisfiable**: in the trivial
instance -- one particle, of the colour `c₁` -- the stationary distribution is
the one concentrated on the separated configuration, and the configurations that
fail the goal carry no weight at all. -/
theorem separates_of_separated {α ε : ℝ} {h : ℕ} {c : SeparationConfig}
    (hc : SeparatedAt α h c) (hε : 0 ≤ ε) : Separates α ε h (pointMass c) := by
  rw [separates_iff_holdsWithProb, HoldsWithProb]
  have hsup : (pointMass c).support = {c} := by simp [pointMass]
  have hfilter : (pointMass c).support.filter (fun x => ¬ SeparatedAt α h x) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx
    rw [hsup] at hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact not_not_intro hc
  rw [hfilter]
  simp [hε]

/-- **The separation reading of the goal is not trivial**: the trivial failure,
two particles of two different colours on two neighbouring nodes, is not
separated, so the distribution concentrated on it does not meet the goal. -/
theorem not_separates_of_not_separated {α ε : ℝ} {h : ℕ} {c : SeparationConfig}
    (hc : ¬ SeparatedAt α h c) (hε : ε < 1) : ¬ Separates α ε h (pointMass c) := by
  rw [separates_iff_holdsWithProb, HoldsWithProb]
  have hsup : (pointMass c).support = {c} := by simp [pointMass]
  have hfilter : (pointMass c).support.filter (fun x => ¬ SeparatedAt α h x) = {c} := by
    rw [hsup]
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hx
      exact hx.1
    · intro hx
      subst hx
      exact ⟨rfl, hc⟩
  rw [hfilter]
  simp only [Finset.sum_singleton]
  have hone : (pointMass c) c = 1 := by simp [pointMass]
  rw [hone]
  linarith

/-- **The integration reading of the goal is satisfiable**: the pair of
particles of two different colours is integrated, and the distribution
concentrated on it meets the goal. -/
theorem integrates_of_integrated {α ε : ℝ} {h : ℕ} {c : SeparationConfig}
    (hc : IntegratedAt α h c) (hε : 0 ≤ ε) : Integrates α ε h (pointMass c) := by
  rw [Integrates, HoldsWithProb]
  have hsup : (pointMass c).support = {c} := by simp [pointMass]
  have hfilter : (pointMass c).support.filter (fun x => ¬ IntegratedAt α h x) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx
    rw [hsup] at hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact not_not_intro hc
  rw [hfilter]
  simp [hε]

/-- **The integration reading of the goal is not trivial**: the singleton
configuration has no mixed pair at all, so it is not integrated when a mixed
pair is required. -/
theorem not_integrates_of_not_integrated {α ε : ℝ} {h : ℕ} {c : SeparationConfig}
    (hc : ¬ IntegratedAt α h c) (hε : ε < 1) : ¬ Integrates α ε h (pointMass c) := by
  rw [Integrates, HoldsWithProb]
  have hsup : (pointMass c).support = {c} := by simp [pointMass]
  have hfilter : (pointMass c).support.filter (fun x => ¬ IntegratedAt α h x) = {c} := by
    rw [hsup]
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hx
      exact hx.1
    · intro hx
      subst hx
      exact ⟨rfl, hc⟩
  rw [hfilter]
  simp only [Finset.sum_singleton]
  have hone : (pointMass c) c = 1 := by simp [pointMass]
  rw [hone]
  linarith

/-- **The goal of the variant `stochastic` is satisfiable**: the trivial
instance, one particle of the colour `c₁`, is separated, and the biases are in
the separation regime. -/
theorem goalStochastic_singleton {b : Biases} (hb : SeparationRegime b) :
    GoalStochastic b 1 0 0 (pointMass singletonConfig) := by
  refine ⟨fun _ => ?_, ?_⟩
  · exact separates_of_separated (singletonConfig_separated) (by norm_num)
  · -- the integration regime is not the separation regime
    intro hcontra
    exact (regimes_disjoint ⟨hb, hcontra⟩).elim

/-- **The goal of the variant `stochastic` is not trivial**: the trivial
failure, two particles of two different colours on two neighbouring nodes, is
not separated, so the distribution concentrated on it does not meet the goal. -/
theorem goalStochastic_not_trivial :
    ¬ (∀ π : SeparationConfig →₀ ℝ, GoalStochastic ⟨10, 10⟩ 1 0 0 π) := by
  intro h
  have h1 := h (pointMass pairConfig)
  have h2 := h1.1 (by
    refine ⟨by norm_num, ?_, ?_⟩
    · simp only [colourBiasThreshold]
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    · have h1' : Real.exp 0.0003 < 3 := by
        have hle : Real.exp 0.0003 ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        have h2' : Real.exp 1 < 3 := by
          have := Real.exp_one_lt_d9
          linarith
        linarith
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith)
  exact not_separates_of_not_separated (pairConfig_not_separated) (by norm_num) h2

end
end MobilityMatters.Survey.SeparationAmoebots
