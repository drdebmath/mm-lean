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
`MobilityMatters/Survey/CompressionAmoebots/Models.lean`.
-/

/-!
# Compression: the goal of the family, its measures and its defaults

The survey's family `compression-amoebots` (`data/problems/compression-amoebots.json`)
is a family of **programmable matter**.  A **system** of `n` **particles** occupies
`n` **nodes** of the **triangular lattice**; a particle moves by an **expansion**
into an empty neighbouring node and then by a **contraction** into one of the two
nodes it occupies.  The particles run a **Markov chain**: at each step one particle,
chosen uniformly at random, is **activated** -- it looks at its neighbourhood,
updates its state and performs at most one expansion or contraction -- and it
accepts the move it proposes with a probability that depends only on that
neighbourhood: the **bias** `λ`, which is the parameter of the rule and is
described under *The bias of the rule* below.

The goal of the family is **not** a temporal goal over a run: it is a statement
about the **stationary distribution** `π` of that chain.  The system should be
**compressed**: its **perimeter** -- "the length of the closed walk around the
outside of the system" -- should be at most `α` times the minimum possible
perimeter of `n` particles, for a constant `α > 1`, with probability at least
`1 - ε`.  This is the definition of [Cannon2016Compression], §2.3, Definition 2.2:
"For any `α > 1`, a connected configuration `σ` is `α`-compressed if
`p(σ) ≤ α · p_min`", where `p_min` is "the minimum possible perimeter of a
configuration with `n` particles".  The result of the paper is a statement **at
stationarity**: for `α > 1`, `λ > (2 + √2)^(α/(α-1))` and `n > n*` the stationary
probability that `p(σ) ≥ α · p_min` is below `ζ^√n` for some `ζ < 1` (Theorem 4.5,
p. 28), equivalently for `λ > 2 + √2` and `α > compressionFactor λ` (Corollary 4.6,
p. 29) -- the system is `α`-compressed at stationarity "with all but exponentially
small probability"; and for `1 ≤ λ < 2.17` the system instead stays stretched out
at stationarity (Theorem 5.7, p. 35; Theorem 5.2, p. 31).  The paper gives no
bound on the time the chain takes to get there (§3.7, p. 24; §6, p. 37).

This file gives the goal of the family **once**, the **measures** the survey
records for it, and the **defaults** and the **ignored axes** of the family.  The
specification of the family is the one already written down in
`MobilityMatters.Specs` and tagged `-- problem: compression-amoebots`:
`Specs.Compresses`, "the configuration is `α`-compressed (perimeter at most `α`
times the minimum possible) with probability at least `1 - ε` in the stationary
distribution"; the goal below is built on that predicate, not on a second copy of
it.

## The model

An **instance** of the family is a distribution `π` over the **configurations**
of the particles -- the sets of **nodes** they occupy.  The **stationary
distribution** `π` is the distribution the Markov chain converges to, and the goal
is a statement about `π`.

The particles are **anonymous** (one algorithm for all of them), they have
**constant memory** and communicate only with their **neighbours**, and the
**scheduler** of the standard variant is **sequential**: at most one particle is
active at a time ([Derakhshandeh2015Leader], §2: "only one particle can be active
at a time").  The **algorithm** is **randomized**: the chain is a product of fair
coins.  The **orientation** axis of the model is at its weakest value: the
particles share no common orientation and no chirality, each labelling the six
directions of the lattice in its own order.  The initial **shape** is connected and
may have holes, and the system must stay **connected** during the execution.

The **perimeter** and the **minimum perimeter** are those of the specification,
`Specs.perimeter` and `Specs.minPerimeter`: the perimeter is computed through the
identity `e = 3n - p - 3` between the numbers of edges `e` and particles `n` of a
configuration without holes and its perimeter `p` ([Cannon2016Compression], §2.3,
Lemma 2.3).  **Caveat** (hub task 188): the identity holds only for configurations
without holes; `Specs.perimeter` (`MobilityMatters/Specs/Matter.lean`) is the value
`3n - e - 3` on every configuration, and the start shapes of the model may have holes
(`Shape/Holes`, `Matter.ConnectedShape`), so on a configuration with holes
`Specs.perimeter` is not the paper's `p(σ)`, the length of the walk around the
outside.  No row of the family reads it on such a configuration.

## The bias of the rule

The rule of the family has one parameter, the **bias** `λ`: "a move that keeps the
system connected without holes and changes the particle's number of neighbours from
`e` to `e'` is accepted with probability `min(1, λ^(e'-e))`"
(`compression-amoebots.json`, §glossary).  The bias is **not** a value of an axis
of the model *programmable matter*: it is a parameter of the Markov chain, and it
belongs to the **preconditions** of the result of the paper, not to the model
(`DESIGN.md`).

Two thresholds of [Cannon2016Compression] are recorded here, as the two numbers the
survey's summary of the family turns on:

* `biasThreshold = 2 + √2`: for `λ > 2 + √2` the chain is `α`-compressed with all
  but exponentially small probability (Corollary 4.6), and the compression factor
  the paper gives for such a bias is `compressionFactor λ`
  (`log λ / (log λ − log (2 + √2))`);
* `expansionThreshold = 2.17`: for `1 ≤ λ < 2.17` the chain *expands* instead
  (Theorem 5.7, p. 35, with `2.17 ∼ (2N50)^(1/100)`; Theorem 5.2, p. 31):
  the system stays stretched out, its perimeter a constant fraction of the largest
  possible one, "even though each particle still prefers neighbours".

The two thresholds do not meet: `expansionThreshold ≤ biasThreshold`.  So the
interval of biases `2.17 ≤ λ ≤ 2 + √2` about which the survey's open question
asks -- "Behaviour for `2.17 ≤ λ ≤ 2 + √2`, and bounds on the convergence time" --
is not empty.

## The goals

The family has **one** goal variant, and so **one** goal.

| goal | the survey's words | the Lean definition |
|---|---|---|
| compression (the variant `stochastic`) | "the system is **α-compressed** (its perimeter at most `α` times the minimum possible) with probability at least `1 - ε`" | `Compresses`, the spec predicate `Specs.Compresses` (tagged `-- problem: compression-amoebots`) |

The **non-compression** half of the statement of [Cannon2016Compression] -- "for
`λ < 2.17` it expands", the system stays stretched out -- is the *complement* of
the goal: a configuration whose perimeter is a constant fraction of the largest
possible one.  It is not a second goal of the family, and it is not stated here.

## The variants, their assumptions, and their Lean components

Every value of every axis is defined **once**, at the most general layer it makes
sense at, and the table below says where it lives.  `PENDING` means that the
component does not exist yet and names the layer file it will come from.  The axes
the JSON does not mention are the **defaults** of the family: they take the
level-`0` value of the axis, that is, the most hostile one (`defaultsFor` below).

| variant | its assumptions (`data/problems/compression-amoebots.json`) | the Lean component of each |
|---|---|---|
| `stochastic` (the **standard** variant) | memory = constant; scheduler = sequential; algorithm = randomized | goal → `Compresses` (this file, on the spec predicate `Specs.Compresses` of `MobilityMatters/Specs/Matter.lean`); memory = constant → `Matter.ConstantMemoryRule` (`MobilityMatters/Matter/Amoebots.lean`); scheduler = sequential → `Matter.SequentialScheduler` (`MobilityMatters/Matter/Amoebots.lean`) and `Schedule.IsSequential` (`MobilityMatters/Common/Schedule.lean`); algorithm = randomized → `Matter.RandomizedRule` (`MobilityMatters/Matter/Amoebots.lean`); the axes the variant leaves out: orientation = none → `Matter.NoOrientation` (`MobilityMatters/Matter/Amoebots.lean`); shape = holes → `Matter.ConnectedShape` (`MobilityMatters/Matter/Amoebots.lean`); connectivity = connected → `Matter.StaysConnected` (`MobilityMatters/Matter/Amoebots.lean`); the **Markov chain and its stationary distribution** → **PENDING** `MobilityMatters/Common/Round.lean`; the **randomized engine** (the coins of the particles and the probability semantics of the guarantees) → **PENDING** `MobilityMatters/Common/Round.lean`; the **rule of the paper** (the bias `λ`, the acceptance probability `min(1, λ^(e'-e))`) → **PENDING** `MobilityMatters/Matter/LCM.lean`; the **assembler of programmable matter** → `Assemble.Matter.Amoebot.assembleT`; the model → `model_stochastic` (`MobilityMatters/Survey/CompressionAmoebots/Models/Stochastic.lean`), whose goal is the deterministic `CompressionTask` of `MobilityMatters/Assemble/Matter/Assumptions/Goal/CompressionAmoebots.lean`, **not** `Compresses` (see *The goal the generated model reads* below) |

The survey's data records **no** ignored axis for this family (`ignore_axes` is
empty): every axis of the model *programmable matter* means something for a
compression.

The claims of the family are stated over a model of it, in the namespace
`MobilityMatters.Formalization.Claims.compression_amoebots`; the model of the
variant is `model_stochastic` in
`MobilityMatters/Survey/CompressionAmoebots/Models/Stochastic.lean` (generated by
`scripts/generate_models.py`, assembled by `Assemble.Matter.Amoebot.assembleT`), and
the status of every obligation is in `verify/survey/compression-amoebots.md`.

## The goal the generated model reads

The goal of the family, as the paper states it, is `Compresses` below: a statement
about the stationary distribution `π`.  The generated model `model_stochastic` does
**not** read it.  Its engine is deterministic (no coins, no bias `λ`, no stationary
distribution: hub task 131, finding C1), and its goal is `CompressionTask` of
`MobilityMatters/Assemble/Matter/Assumptions/Goal/CompressionAmoebots.lean`: some
round of the run at which the perimeter is at most `α · minPerimeter`, with `α > 1`
in the instance.  That deterministic reading is **not** the claim of
[Cannon2016Compression], so the result row of the paper is **NOT STATED** (reviewed
table `RESULT_NOT_STATED` of `scripts/formalize.py`, hub task 131; re-audited in hub
task 188), and the open question of the family is recorded as text only.

## The measures

* the **time** (the survey's `time` measure): "asynchronous rounds".  For the
  round-based schedulers this is `CompressionTime`, the time of first success of
  `Common/Goals.lean`: the first round of the chain at which the system is
  compressed.  The survey records the time of the result of [Cannon2016Compression]
  as "eventually" and its optimality note says "Mixing time not bounded", so the
  measure is not bounded by the survey.  The **epoch** measure of the asynchronous
  scheduler -- the "rounds" of the amoebot model, the intervals of time in which
  every particle is activated at least once -- is **PENDING**,
  `MobilityMatters/Common/Goals.lean`: the engine of `Common/Round.lean` leaves
  the relation between an asynchronous schedule and the rounds it induces to the
  domain layer;
* the **moves** (the survey's `moves` measure): "total expansions and
  contractions (work)".  This is `Moves`, the work of the particles of an
  execution, counted action by action on the engine of `Common/Round.lean` with the
  amoebot system of `Matter/LCM.lean`.  The survey records no bound at all on
  this measure for the family (the optimality note is "—"), and its optimality
  note for `moves` is "unknown".

The **colours** of the model -- the field `Model.colours` of the framework -- are
`0` for this family: the particles of the amoebot model are **silent**
([DAngelo2020Silent]), and the survey records no `colours` measure for the
family (its measures are the `time` and the `moves`).

## What is proved here

* the goal of the family **is** the specification `Specs.Compresses`
  (`compresses_iff_specs`), and it is "the property holds with probability at
  least `1 - ε` under `π`" (`compresses_iff_holdsWithProb`);
* the goal is **monotone**: a larger failure probability `ε` is a weaker
  requirement (`compresses_mono_eps`);
* the **time** measure is the time of first success and the least one
  (`compressionTime_spec`, `compressionTime_le`);
* the **perimeter** of the configurations of one and of two particles: a single
  particle has perimeter `0` (`perimeter_card_one`), two particles that are not
  neighbours have perimeter `3` and two that are have perimeter `2`
  (`perimeter_card_two_ge`, `perimeter_card_two_far`, `perimeter_card_two_near`);
  the **minimum** perimeter of one particle is `0` and of two it is `2`
  (`minPerimeter_one`, `minPerimeter_two`);
* the **thresholds of the bias**: the compression threshold `2 + √2` lies between
  `2` and `4` (`biasThreshold_bounds`), the expansion threshold `2.17` does not
  pass it (`expansionThreshold_le_biasThreshold`), and the compression factor the
  paper gives for a bias above the threshold is above `1`
  (`compressionFactor_gt_one`);
* the **inclusions** between the values of the axes the family uses: the
  sequential scheduler is the strong one (`scheduler_sequential_is_strong`), which
  is the weak one (`scheduler_strong_is_weak`); a common direction together with
  a common chirality is a full common orientation
  (`orientation_commonDirection_is_full`); a simply connected shape is a
  connected one (`shape_simplyConnected_is_connected`); a system that stays
  connected is connected at the two ends
  (`connectivity_staysConnected_is_connectedAtEnds`);
* the **defaults** of the family: the assumptions the survey records for the
  variant (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-`0` values of the axes the variant does
  not record (`defaultsFor`), and the **standard values** of the family
  (`standardAssumptions`, checked by `standardAssumptions_agree`); the family
  **ignores no axis** (`ignoredAxes`, `ignoredAxes_empty`);
* **sanity**: the goal of the family is met on a trivial instance -- the single
  particle, whose configuration has the minimum possible perimeter
  (`compresses_singleParticle`) -- and the goal is not met by every distribution:
  two particles that are not neighbours are not compressed
  (`not_compresses_farPair`, `compresses_not_trivial`); the **moves** measure is
  `0` in the idle execution (`moves_idle`).

[Cannon2016Compression]: https://arxiv.org/abs/1603.07991
[Derakhshandeh2015Leader]: https://arxiv.org/abs/1507.03744
[DAngelo2020Silent]: https://arxiv.org/abs/2005.11538
-/

namespace MobilityMatters.Survey.CompressionAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Schedule

noncomputable section

/-! ## The perimeter of the configurations of one and of two particles -/

/-- A single node of the lattice is not adjacent to itself: the lattice has no
loops. -/
theorem lattice_loopless (x : Node) : ¬ lattice.Adj x x := by
  intro h
  obtain ⟨d, hd⟩ := h
  fin_cases d <;> simp [dirVec, Prod.ext_iff] at hd

/-- Two neighbouring particles of a configuration of two particles are the two
nodes of the configuration, in one order or the other. -/
theorem adj_two_cases {x y : Node} {a b : Node}
    (ha : a ∈ ({x, y} : Finset Node)) (hb : b ∈ ({x, y} : Finset Node))
    (hadj : lattice.Adj a b) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have hne : a ≠ b := by
    intro hh
    exact lattice_loopless a (hh.symm ▸ hadj)
  rcases Finset.mem_insert.mp ha with ha | ha
  · rcases Finset.mem_insert.mp hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · exact Or.inl ⟨ha, Finset.mem_singleton.mp hb⟩
  · rcases Finset.mem_insert.mp hb with hb | hb
    · exact Or.inr ⟨Finset.mem_singleton.mp ha, hb⟩
    · exact absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hne

/-- The two nodes of a configuration of two particles are in that configuration. -/
theorem mem_two {x y : Node} :
    (x, y) ∈ ({x, y} : Finset Node) ×ˢ ({x, y} : Finset Node) :=
  Finset.mem_product.mpr
    ⟨Finset.mem_insert.mpr (Or.inl rfl),
      Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩

/-- The two nodes of a configuration of two particles are in that configuration, in
the other order as well. -/
theorem mem_two_rev {x y : Node} :
    (y, x) ∈ ({x, y} : Finset Node) ×ˢ ({x, y} : Finset Node) :=
  Finset.mem_product.mpr
    ⟨Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)),
      Finset.mem_insert.mpr (Or.inl rfl)⟩

/-- The two ordered pairs of the nodes of a configuration of two particles. -/
theorem mem_two_iff {x y : Node} {p : Node × Node} :
    p ∈ ({(x, y), (y, x)} : Finset (Node × Node)) ↔ p = (x, y) ∨ p = (y, x) := by
  simp [Finset.mem_insert]

/-- A configuration of two distinct nodes has two nodes. -/
theorem card_two_nodes {x y : Node} (hxy : x ≠ y) : ({x, y} : Finset Node).card = 2 := by
  have hnot : x ∉ ({(y)} : Finset Node) := by
    intro h
    have h' := Finset.mem_singleton.mp h
    exact hxy h'
  rw [Finset.card_insert_of_notMem hnot]
  simp

/-- A configuration of two particles has **two** ordered pairs of nodes, and the
two of them are distinct. -/
theorem card_two {x y : Node} (hxy : x ≠ y) :
    ({(x, y), (y, x)} : Finset (Node × Node)).card = 2 := by
  have hnot : (x, y) ∉ ({(y, x)} : Finset (Node × Node)) := by
    intro h
    have h' := Finset.mem_singleton.mp h
    exact hxy (Prod.ext_iff.mp h').1
  rw [Finset.card_insert_of_notMem hnot]
  simp

/-- The **perimeter** of a configuration of a single particle: the particle
occupies one node, there is no edge, and the perimeter is `3 · 1 - 0 - 3 = 0`. -/
theorem perimeter_singleton (x : Node) : Specs.perimeter {x} = 0 := by
  classical
  have hprod : ({x} : Finset Node) ×ˢ ({x} : Finset Node) = {(x, x)} :=
    Finset.singleton_product_singleton
  have hfilter : (({x} : Finset Node) ×ˢ ({x} : Finset Node)).filter
      (fun xy => lattice.Adj xy.1 xy.2) = ∅ := by
    rw [hprod]
    refine Finset.filter_false_of_mem ?_
    intro p hp
    have hp' : p = (x, x) := Finset.mem_singleton.mp hp
    subst hp'
    exact lattice_loopless x
  have hcard : ({x} : Finset Node).card = 1 := by simp
  unfold Specs.perimeter Specs.edgeCount
  rw [hcard, hfilter]
  simp

/-- The **perimeter** of a configuration of a single particle is `0`, whatever the
node the particle occupies. -/
theorem perimeter_card_one {S : Finset Node} (h : S.card = 1) : Specs.perimeter S = 0 := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  subst hx
  exact perimeter_singleton x

/-- The **number of edges** of a configuration of two particles is at most one: two
nodes of the lattice are joined by at most one edge, and the edge is counted
once. -/
theorem edgeCount_card_two_le {S : Finset Node} (h : S.card = 2) : Specs.edgeCount S ≤ 1 := by
  classical
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp h
  subst hS
  have hsub : ((({x, y} : Finset Node) ×ˢ ({x, y} : Finset Node)).filter
      (fun xy => lattice.Adj xy.1 xy.2)) ⊆ ({(x, y), (y, x)} : Finset (Node × Node)) := by
    intro p hp
    obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
    rcases adj_two_cases hp1 hp2 hadj with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exact (mem_two_iff).2 (Or.inl (Prod.ext hp1 hp2))
    · exact (mem_two_iff).2 (Or.inr (Prod.ext hp1 hp2))
  have hcard2 : ({(x, y), (y, x)} : Finset (Node × Node)).card = 2 := card_two hxy
  have hcard : ((({x, y} : Finset Node) ×ˢ ({x, y} : Finset Node)).filter
      (fun xy => lattice.Adj xy.1 xy.2)).card ≤ 2 := by
    have h := Finset.card_le_card hsub
    rwa [hcard2] at h
  unfold Specs.edgeCount
  omega

/-- The **perimeter** of a configuration of two particles is at least `2`: the two
particles are joined by at most one edge, so the perimeter is at least
`3 · 2 - 1 - 3 = 2`. -/
theorem perimeter_card_two_ge {S : Finset Node} (h : S.card = 2) : (2 : ℤ) ≤ Specs.perimeter S := by
  have hedg := edgeCount_card_two_le h
  have hedg' : (Specs.edgeCount S : ℤ) ≤ 1 := by exact_mod_cast hedg
  unfold Specs.perimeter
  rw [h]
  omega

/-- The **perimeter** of two particles that are not neighbours: there is no edge
between them, and the perimeter is `3 · 2 - 0 - 3 = 3`. -/
theorem perimeter_card_two_far {x y : Node} (hxy : x ≠ y) (hnadj : ¬ lattice.Adj x y) :
    Specs.perimeter {x, y} = 3 := by
  classical
  have hfilter : (({x, y} : Finset Node) ×ˢ ({x, y} : Finset Node)).filter
      (fun xy => lattice.Adj xy.1 xy.2) = ∅ := by
    refine Finset.filter_false_of_mem ?_
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    intro hadj
    rcases adj_two_cases hp1 hp2 hadj with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · rw [hp1, hp2] at hadj
      exact hnadj hadj
    · rw [hp1, hp2] at hadj
      exact hnadj hadj.symm
  have hcard : ({x, y} : Finset Node).card = 2 := card_two_nodes hxy
  unfold Specs.perimeter Specs.edgeCount
  rw [hcard, hfilter]
  simp

/-- The **perimeter** of two particles that are neighbours: there is one edge
between them, and the perimeter is `3 · 2 - 1 - 3 = 2`. -/
theorem perimeter_card_two_near {x y : Node} (hxy : x ≠ y) (hadj : lattice.Adj x y) :
    Specs.perimeter {x, y} = 2 := by
  classical
  have hsub : ((({x, y} : Finset Node) ×ˢ ({x, y} : Finset Node)).filter
      (fun xy => lattice.Adj xy.1 xy.2)) ⊆ ({(x, y), (y, x)} : Finset (Node × Node)) := by
    intro p hp
    obtain ⟨hmem, hadj'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
    rcases adj_two_cases hp1 hp2 hadj' with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exact (mem_two_iff).2 (Or.inl (Prod.ext hp1 hp2))
    · exact (mem_two_iff).2 (Or.inr (Prod.ext hp1 hp2))
  have hsup : ({(x, y), (y, x)} : Finset (Node × Node)) ⊆
      ((({x, y} : Finset Node) ×ˢ ({x, y} : Finset Node)).filter
        (fun xy => lattice.Adj xy.1 xy.2)) := by
    intro p hp
    rcases (mem_two_iff).1 hp with h | h
    · subst h
      exact Finset.mem_filter.mpr ⟨mem_two, hadj⟩
    · subst h
      exact Finset.mem_filter.mpr ⟨mem_two_rev, hadj.symm⟩
  have hcard2 : ({(x, y), (y, x)} : Finset (Node × Node)).card = 2 := card_two hxy
  have hcard : ((({x, y} : Finset Node) ×ˢ ({x, y} : Finset Node)).filter
      (fun xy => lattice.Adj xy.1 xy.2)).card = 2 := by
    have hle : ((({x, y} : Finset Node) ×ˢ ({x, y} : Finset Node)).filter
        (fun xy => lattice.Adj xy.1 xy.2)).card ≤ 2 := by
      have h := Finset.card_le_card hsub
      rwa [hcard2] at h
    have hge : 2 ≤ ((({x, y} : Finset Node) ×ˢ ({x, y} : Finset Node)).filter
        (fun xy => lattice.Adj xy.1 xy.2)).card := by
      have h := Finset.card_le_card hsup
      rwa [hcard2] at h
    omega
  have hcard' : ({x, y} : Finset Node).card = 2 := card_two_nodes hxy
  unfold Specs.perimeter Specs.edgeCount
  rw [hcard', hcard]
  simp

/-! ## The connected configurations -/

/-- A single node of the lattice is a **connected** configuration. -/
theorem connected_single (x : Node) : ConnectedShape {x} := by
  have hne : Nonempty ({x} : Set Node) := ⟨⟨x, Set.mem_singleton_iff.mpr rfl⟩⟩
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := hne)
  intro u v
  have huv : u = v := by
    have hu : u.1 = x := Set.mem_singleton_iff.mp u.2
    have hv : v.1 = x := Set.mem_singleton_iff.mp v.2
    exact Subtype.ext (hu.trans hv.symm)
  subst huv
  exact SimpleGraph.Reachable.refl u

/-- The configuration of a single particle, seen as a set of nodes, is the
singleton of that node. -/
theorem toSet_single (x : Node) : (({x} : Finset Node) : Set Node) = {x} := by
  ext y
  simp

/-- Two neighbouring nodes form a **connected** configuration. -/
theorem connected_two {x y : Node} (hadj : lattice.Adj x y) :
    ConnectedShape {x, y} := by
  have hne : Nonempty ({x, y} : Set Node) :=
    ⟨⟨x, Set.mem_insert_iff.mpr (Or.inl rfl)⟩⟩
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := hne)
  intro u v
  by_cases huv : u = v
  · subst huv
    exact SimpleGraph.Reachable.refl u
  · have hneuv : u.1 ≠ v.1 := by
      intro h
      apply huv
      exact Subtype.ext h
    have hu : u.1 = x ∨ u.1 = y := by
      rcases Set.mem_insert_iff.mp u.2 with h | h
      · exact Or.inl h
      · exact Or.inr (Set.mem_singleton_iff.mp h)
    have hv : v.1 = x ∨ v.1 = y := by
      rcases Set.mem_insert_iff.mp v.2 with h | h
      · exact Or.inl h
      · exact Or.inr (Set.mem_singleton_iff.mp h)
    have hxyn : lattice.Adj u.1 v.1 := by
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact absurd (hu.trans hv.symm) hneuv
      · rw [hu, hv]; exact hadj
      · rw [hu, hv]; exact hadj.symm
      · exact absurd (hu.trans hv.symm) hneuv
    exact (SimpleGraph.induce_adj).2 hxyn |>.reachable

/-- The configuration of two particles, seen as a set of nodes, is the set of those
two nodes. -/
theorem toSet_two {x y : Node} : (({x, y} : Finset Node) : Set Node) = {x, y} := by
  ext z
  simp

/-! ## The minimum possible perimeter -/

/-- The set of the perimeters of the connected configurations of `m` particles:
this is the set whose infimum is the **minimum possible perimeter** of `m`
particles. -/
def perimetersOf (m : ℕ) : Set ℤ :=
  {p | ∃ S : Finset Node, S.card = m ∧ ConnectedShape (S : Set Node) ∧ Specs.perimeter S = p}

/-- The **minimum perimeter** of the specification is the infimum of the perimeters
of the connected configurations. -/
theorem minPerimeter_eq_sInf (m : ℕ) :
    Specs.minPerimeter m = sInf (perimetersOf m) := by
  rfl

/-- Membership in the set of the perimeters of the connected configurations of
`m` particles: it is the existence of such a configuration. -/
theorem mem_perimetersOf {m : ℕ} {p : ℤ} :
    p ∈ perimetersOf m ↔ ∃ S : Finset Node, S.card = m ∧ ConnectedShape (S : Set Node) ∧
      Specs.perimeter S = p := Iff.rfl

/-- The **minimum possible perimeter** of a single particle is `0`: the particle
occupies one node and the perimeter of that configuration is `0`. -/
theorem minPerimeter_one : Specs.minPerimeter 1 = 0 := by
  have hset : perimetersOf 1 = {0} := by
    ext p
    constructor
    · rintro ⟨S, hcard, _, hper⟩
      have : Specs.perimeter S = 0 := perimeter_card_one hcard
      rw [this] at hper
      exact hper ▸ Set.mem_singleton_iff.mpr rfl
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨{(0, 0)}, by simp, by rw [toSet_single]; exact connected_single (0, 0),
        perimeter_singleton (0, 0)⟩
  rw [minPerimeter_eq_sInf, hset]
  simp

/-- The **minimum possible perimeter** of two particles is `2`: two neighbouring
particles have perimeter `2`, and no configuration of two particles has a smaller
one. -/
theorem minPerimeter_two : Specs.minPerimeter 2 = 2 := by
  have hmem : (2 : ℤ) ∈ perimetersOf 2 := by
    refine mem_perimetersOf.mpr ?_
    refine ⟨{(0, 0), (1, 0)}, ?_⟩
    refine ⟨?_, ?_⟩
    · simp
    · refine ⟨?_, ?_⟩
      · rw [toSet_two]
        exact connected_two (by exact ⟨0, rfl⟩)
      · exact perimeter_card_two_near (by decide) (by exact ⟨0, rfl⟩)
  have hlow : ∀ p ∈ perimetersOf 2, (2 : ℤ) ≤ p := by
    rintro p hp
    obtain ⟨S, hcard, _, hper⟩ := mem_perimetersOf.mp hp
    rw [← hper]
    exact perimeter_card_two_ge hcard
  have hlb : BddBelow (perimetersOf 2) := ⟨2, hlow⟩
  have hne : (perimetersOf 2).Nonempty := ⟨2, hmem⟩
  rw [minPerimeter_eq_sInf]
  exact le_antisymm (csInf_le hlb hmem) (le_csInf hne hlow)

/-! ## The goal of the family -/

/-- A configuration is **α-compressed** when its perimeter is at most `α` times the
minimum possible perimeter of a configuration of the same number of particles.

This is the `α`-compression of [Cannon2016Compression], §2.3, Definition 2.2. -/
def AlphaCompressed (α : ℝ) (S : Finset Node) : Prop :=
  (Specs.perimeter S : ℝ) ≤ α * Specs.minPerimeter S.card

/-- **The goal of the family `compression-amoebots`**: in the stationary
distribution `π` of the particles' Markov chain, the system is **α-compressed**
with probability at least `1 - ε`: the configurations that are not compressed
carry a total weight of at most `ε`.

This is the specification of the family, `MobilityMatters.Specs.Compresses`
(tagged `-- problem: compression-amoebots`); it is reused, not restated.  The
measure of the failure is the survey's `ε`, and the measure of the compression is
the survey's `α`. -/
def Compresses (α ε : ℝ) (π : Finset Node →₀ ℝ) : Prop :=
  Specs.Compresses α ε π

/-- The goal of the family **is** the specification of the family: nothing is
restated, the spec predicate is reused. -/
theorem compresses_iff_specs {α ε : ℝ} {π : Finset Node →₀ ℝ} :
    Compresses α ε π ↔ Specs.Compresses α ε π := Iff.rfl

/-- The goal of the family is "the property holds with probability at least
`1 - ε` under `π`", and the property is the `α`-compression of the
configuration. -/
theorem compresses_iff_holdsWithProb {α ε : ℝ} {π : Finset Node →₀ ℝ} :
    Compresses α ε π ↔ Specs.HoldsWithProb π (AlphaCompressed α) ε := Iff.rfl

/-- **Monotonicity in `ε`**: a larger failure probability is a weaker requirement,
so the goal holds with `ε` whenever it holds with a smaller one. -/
theorem compresses_mono_eps {α ε ε' : ℝ} {π : Finset Node →₀ ℝ}
    (h : Compresses α ε π) (hε : ε ≤ ε') : Compresses α ε' π := by
  rw [compresses_iff_holdsWithProb] at h ⊢
  exact h.trans hε

/-! ## The bias of the rule -/

/-- The **compression threshold** of the bias: for a bias `λ` above
`2 + √2` the chain is `α`-compressed with all but exponentially small
probability ([Cannon2016Compression], Corollary 4.6). -/
def biasThreshold : ℝ := 2 + Real.sqrt 2

/-- The **expansion threshold** of the bias: for a bias `λ` below `2.17` the
chain *expands* rather than compresses ([Cannon2016Compression], §5). -/
def expansionThreshold : ℝ := 2.17

/-- The square root of two is positive. -/
theorem sqrtTwo_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)

/-- The compression threshold `2 + √2` lies between `2` and `4`. -/
theorem biasThreshold_bounds : 2 < biasThreshold ∧ biasThreshold < 4 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := Real.one_lt_sqrt_two
  have h2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_two_lt_three_halves
  constructor
  · rw [biasThreshold]; linarith
  · rw [biasThreshold]; linarith

/-- The **expansion threshold does not pass the compression threshold**:
`2.17 ≤ 2 + √2`.  So the interval of biases about which the paper says nothing
-- the open question of the survey, "Behaviour for `2.17 ≤ λ ≤ 2 + √2`" -- is
not empty. -/
theorem expansionThreshold_le_biasThreshold : expansionThreshold ≤ biasThreshold := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := Real.one_lt_sqrt_two
  rw [expansionThreshold, biasThreshold]
  linarith

/-- The **compression factor** the paper gives for a bias `λ` above the
compression threshold: `log λ / (log λ − log (2 + √2))`
([Cannon2016Compression], Corollary 4.6: the system is `α`-compressed for every
`α` above this number). -/
def compressionFactor (lam : ℝ) : ℝ :=
  Real.log lam / (Real.log lam - Real.log biasThreshold)

/-- The compression factor of a bias above the compression threshold is above
`1`, as it must be: an `α`-compression needs `α > 1`. -/
theorem compressionFactor_gt_one {lam : ℝ} (hlam : biasThreshold < lam) :
    1 < compressionFactor lam := by
  have hb0 : (0 : ℝ) < biasThreshold := by
    rw [biasThreshold]; linarith [sqrtTwo_pos]
  have hb1 : (1 : ℝ) < biasThreshold := by
    rw [biasThreshold]; linarith [Real.one_lt_sqrt_two]
  have hpos : 0 < Real.log biasThreshold :=
    Real.log_pos (by rw [biasThreshold]; linarith [sqrtTwo_pos])
  have hmono : Real.log biasThreshold < Real.log lam :=
    Real.strictMonoOn_log (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hlam
  have hx : 0 < Real.log lam := Real.log_pos (by linarith)
  rw [compressionFactor]
  have hden : 0 < Real.log lam - Real.log biasThreshold := by linarith
  field_simp
  linarith

/-! ## The goal on a run of the chain -/

/-- A **run** of the compression family: the trajectory of the Markov chain, one
configuration per round. -/
abbrev CompressionRun : Type := ℕ → Finset Node

/-- The system is **eventually compressed**: at some round of the run the
configuration is `α`-compressed.  This is the "eventually" that the survey records
for the time of the result of [Cannon2016Compression] (`time \text{eventually}`). -/
def EventuallyCompressed (α : ℝ) (c : CompressionRun) : Prop :=
  ∃ t, AlphaCompressed α (c t)

/-- The **compression time**: the first round of the run at which the system is
compressed.  This is the survey's `time` measure for the family ("asynchronous
rounds", `data/problems/compression-amoebots.json`, §measures), read on the rounds
of the chain. -/
noncomputable abbrev CompressionTime (α : ℝ) (c : CompressionRun)
    (h : EventuallyCompressed α c) : ℕ :=
  Measures.firstTime (P := AlphaCompressed α) (c := c) h

/-- In the round of the compression time the system is compressed. -/
theorem compressionTime_spec {α : ℝ} {c : CompressionRun}
    {h : EventuallyCompressed α c} : AlphaCompressed α (c (CompressionTime α c h)) :=
  Measures.firstTime_spec (h := h)

/-- The compression time is the *least* round at which the system is compressed. -/
theorem compressionTime_le {α : ℝ} {c : CompressionRun}
    {h : EventuallyCompressed α c} {t : ℕ} (ht : AlphaCompressed α (c t)) :
    CompressionTime α c h ≤ t :=
  Measures.firstTime_le (h := h) ht

/-! ## The measures -/

/-- The **work** of one action of a particle: an **expansion**, a **contraction**
or a **handover** costs one unit of work, staying put costs none.  A handover is
the contraction of the acting particle; the expansion of the neighbour is counted
when that neighbour acts. -/
abbrev actionWork : AmpAction → ℕ := Matter.actionWork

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

/-- The **number of colours** of the model of the family: the particles of the
amoebot model are **silent** ([DAngelo2020Silent]), so the light of a particle is
trivial and the family uses no colour at all. -/
def Colours : ℕ := 0

/-- The number of colours of the model of the family is `0`. -/
theorem colours_eq : Colours = 0 := rfl

/-! ## The defaults of the family -/

/-- The assumptions the survey records for the variant `stochastic` of the family
(`data/problems/compression-amoebots.json`): algorithm = randomized, memory =
constant, scheduler = sequential.  The list is the one the generated file
`Claims.compression_amoebots` records, in the same order. -/
def surveyAssumptions : String → Formalization.Assumptions
  | "stochastic" => [("algorithm", "randomized"), ("memory", "constant"),
      ("scheduler", "sequential")]
  | _ => []

/-- The **defaults** of the family: the value of every axis that the variant does
not record.  They are the level-`0` values of the axes of the model *programmable
matter* (`data/models/programmable-matter.json`): the particles share no common
orientation and no chirality, the initial shape is connected and may have holes,
and the system must stay connected.

The family **ignores no axis**: the `ignore_axes` of `compression-amoebots.json`
is the empty list, so every axis of the model is read by the model of the
variant. -/
def defaultsFor : String → Formalization.Assumptions
  | "stochastic" => [("connectivity", "connected"), ("orientation", "none"),
      ("shape", "holes")]
  | _ => []

/-- The **axes the family ignores**: none.  The survey's data records no ignored
axis for this family (`ignore_axes` is the empty list). -/
def ignoredAxes : List String := []

/-- The family **ignores no axis**: the list of ignored axes is empty. -/
theorem ignoredAxes_empty : ignoredAxes = [] := rfl

/-- The **assumptions of a variant**: the ones the survey records, together with
the defaults of the axes it does not record. -/
def variantAssumptions (v : String) : Formalization.Assumptions :=
  surveyAssumptions v ++ defaultsFor v

/-- The **standard variant** of the family: `stochastic`, the one the survey marks
`standard` (`data/problems/compression-amoebots.json`, §variants). -/
def standardVariant : String := "stochastic"

/-- The **standard values** of the family: the assumptions of the survey's standard
variant `stochastic`, together with the defaults of the axes it does not mention. -/
def standardAssumptions : Formalization.Assumptions := variantAssumptions "stochastic"

/-- The standard values of the family are those of the **standard variant** of the
family, `stochastic`. -/
theorem standardAssumptions_eq :
    standardAssumptions = variantAssumptions standardVariant := rfl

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

/-- **Every axis of the model has a value** in the assumptions of the variant
`stochastic`: the ones the survey records keep their value, and the others take
the level-`0` value of the axis. -/
theorem standardAssumptions_has_every_axis :
    ∀ a ∈ ["memory", "scheduler", "orientation", "algorithm", "shape", "connectivity"],
      ∃ v, (a, v) ∈ standardAssumptions := by
  intro a ha
  have ha' : a = "memory" ∨ a = "scheduler" ∨ a = "orientation" ∨ a = "algorithm" ∨
      a = "shape" ∨ a = "connectivity" := by
    simpa [List.mem_cons, List.mem_singleton] using ha
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"constant", by simp [standardAssumptions, variantAssumptions, surveyAssumptions,
      defaultsFor]⟩
  · exact ⟨"sequential", by simp [standardAssumptions, variantAssumptions, surveyAssumptions,
      defaultsFor]⟩
  · exact ⟨"none", by simp [standardAssumptions, variantAssumptions, surveyAssumptions,
      defaultsFor]⟩
  · exact ⟨"randomized", by simp [standardAssumptions, variantAssumptions, surveyAssumptions,
      defaultsFor]⟩
  · exact ⟨"holes", by simp [standardAssumptions, variantAssumptions, surveyAssumptions,
      defaultsFor]⟩
  · exact ⟨"connected", by simp [standardAssumptions, variantAssumptions, surveyAssumptions,
      defaultsFor]⟩

/-- The default assumptions of the family record nothing on the axes the family
ignores: those are fixed by the family's statement, not by the variant. -/
theorem standardAssumptions_no_ignored_axis :
    ∀ p ∈ standardAssumptions, p.1 ∉ ignoredAxes := by
  simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor, ignoredAxes]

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

/-! ## Trivial instances -/

/-- The **trivial instance** of the goal: a single particle, on the single node
`(0,0)` of the lattice.  Its configuration has the minimum possible perimeter. -/
def singleParticle : Finset Node := {(0, 0)}

/-- The trivial instance is **α-compressed**, for every `α`: the perimeter of a
single particle is `0`, and so is the minimum possible perimeter of one
particle. -/
theorem singleParticle_alphaCompressed (α : ℝ) : AlphaCompressed α singleParticle := by
  have hper : (Specs.perimeter singleParticle : ℝ) = 0 := by
    rw [singleParticle]
    exact_mod_cast perimeter_singleton (0, 0)
  have hmin : Specs.minPerimeter singleParticle.card = 0 := by
    rw [singleParticle]
    simp only [Finset.card_singleton]
    exact minPerimeter_one
  simp only [AlphaCompressed]
  rw [hper, hmin]
  simp

/-- The **trivial failure**: two particles that are *not* neighbours, on the nodes
`(0,0)` and `(0,5)` of the lattice.  Their configuration has perimeter `3`, while
the minimum possible perimeter of two particles is `2`, so the configuration is
not compressed for any `α < 3/2`. -/
def farPair : Finset Node := {(0, 0), (0, 5)}

/-- The two nodes of the trivial failure are not neighbours of each other. -/
theorem farPair_not_adj : ¬ lattice.Adj (0, 0) (0, 5) := by
  rintro ⟨d, hd⟩
  fin_cases d <;> simp [dirVec, Prod.ext_iff] at hd

/-- The trivial failure is **not compressed**: its perimeter is `3` and the
minimum possible perimeter of two particles is `2`, so the configuration is not
`α`-compressed as soon as `α < 3/2`. -/
theorem farPair_not_alphaCompressed {α : ℝ} (hα : α < 3 / 2) :
    ¬ AlphaCompressed α farPair := by
  have hper : (Specs.perimeter farPair : ℝ) = 3 := by
    rw [farPair]
    exact_mod_cast perimeter_card_two_far (x := (0, 0)) (y := (0, 5)) (by decide)
      farPair_not_adj
  have hmin : Specs.minPerimeter farPair.card = 2 := by
    rw [farPair]
    have hcard : ({(0, 0), (0, 5)} : Finset Node).card = 2 := card_two_nodes (by decide)
    rw [hcard]
    exact minPerimeter_two
  simp only [AlphaCompressed]
  rw [hper, hmin]
  intro h
  have : (3 : ℝ) ≤ α * 2 := h
  linarith

/-! ## Sanity: the goal can be met, and it is not met by every distribution -/

/-- The distribution concentrated on one configuration. -/
def pointMass (S : Finset Node) : Finset Node →₀ ℝ :=
  Finsupp.single S 1

/-- **The goal of the family is satisfiable**: in the trivial instance, where a
single particle occupies the node `(0,0)`, the stationary distribution is the one
concentrated on that configuration, and the configurations that fail the goal
carry no weight at all. -/
theorem compresses_of_compressed {α ε : ℝ} {S : Finset Node}
    (hS : AlphaCompressed α S) (hε : 0 ≤ ε) : Compresses α ε (pointMass S) := by
  rw [compresses_iff_holdsWithProb]
  unfold Specs.HoldsWithProb
  have hsup : (pointMass S).support = {S} := by
    simp [pointMass]
  have hfilter : (pointMass S).support.filter (fun x => ¬ AlphaCompressed α x) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx
    have hx' : x = S := by
      rw [hsup] at hx
      exact Finset.mem_singleton.mp hx
    subst hx'
    exact fun h => h hS
  rw [hfilter]
  simp [hε]

/-- **The goal of the family is not trivial**: a configuration that is not
compressed, and the distribution concentrated on it, do not meet the goal. -/
theorem not_compresses_of_not_compressed {α ε : ℝ} {S : Finset Node}
    (hS : ¬ AlphaCompressed α S) (hε : ε < 1) : ¬ Compresses α ε (pointMass S) := by
  rw [compresses_iff_holdsWithProb]
  unfold Specs.HoldsWithProb
  have hsup : (pointMass S).support = {S} := by
    simp [pointMass]
  have hfilter : (pointMass S).support.filter (fun x => ¬ AlphaCompressed α x) = {S} := by
    rw [hsup]
    ext x
    constructor
    · intro hx
      have hx1 := Finset.mem_filter.mp hx
      exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp hx1.1)
    · intro hx
      have hx' : x = S := Finset.mem_singleton.mp hx
      subst hx'
      exact Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr rfl, hS⟩
  rw [hfilter]
  simp only [Finset.sum_singleton]
  have hone : (pointMass S) S = 1 := by
    simp [pointMass]
  rw [hone]
  linarith

/-- **The goal of the family is satisfiable on the trivial instance**: the single
particle of the trivial instance is compressed, and the distribution concentrated
on it meets the goal. -/
theorem compresses_singleParticle (α ε : ℝ) (hε : 0 ≤ ε) :
    Compresses α ε (pointMass singleParticle) :=
  compresses_of_compressed (singleParticle_alphaCompressed α) hε

/-- **The goal of the family is not met by every distribution**: the two particles
of the trivial failure are not compressed, so the distribution concentrated on
them does not meet the goal. -/
theorem not_compresses_farPair (α ε : ℝ) (hα : α < 3 / 2) (hε : ε < 1) :
    ¬ Compresses α ε (pointMass farPair) :=
  not_compresses_of_not_compressed (farPair_not_alphaCompressed hα) hε

/-- **The goal of the family is not true of every distribution**: with the
compression factor `α = 5/4` -- which the paper's Corollary 4.6 gives for a bias
`λ > (2 + √2)^5` -- and no failure probability at all, the two particles of the
trivial failure are a counterexample. -/
theorem compresses_not_trivial :
    ¬ (∀ π : Finset Node →₀ ℝ, Compresses (5 / 4) 0 π) :=
  fun h => not_compresses_farPair (5 / 4) 0 (by norm_num) (by norm_num)
    (h (pointMass farPair))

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

end MobilityMatters.Survey.CompressionAmoebots
