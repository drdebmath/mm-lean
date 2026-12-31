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
`MobilityMatters/Survey/CoatingAmoebots/Models.lean`.
-/

/-!
# Coating: the goal of the family, its measures and its defaults

The survey's family `coating-amoebots` (`data/problems/coating-amoebots.json`) is the
family of **programmable matter** that must **coat** a fixed **object**: the particles
have to arrange themselves into **layers** around the object, each layer filled before
the next.  The survey's statement is: "A fixed **object** (a connected set of nodes of
the triangular lattice that particles cannot enter) is surrounded by particles.  They
must arrange themselves into **layers** around the object, each layer filled before the
next.  **Time** in rounds; **work** is the number of moves (expansions and
contractions)."

The **particles** are the entities of the **amoebot model** of programmable matter
([Derakhshandeh2014Amoebot], §2; [Derakhshandeh2015Leader], §2): they live on the
**triangular lattice** `G_Δ` (here `Matter.Node = ℤ × ℤ`), they occupy one **node**
(**contracted**) or two neighbouring nodes (**expanded**), and they move by an
**expansion** into an empty neighbouring node and a **contraction** into one of the two
nodes they occupy.  The particles are **silent**: they carry no light, and they see only
their six neighbours.  The **object** is a fixed set of nodes the particles cannot
enter.

The **layers** of the object `O` are the sets of nodes at lattice distance `i` from it:
"the $i$-th layer is the set of nodes outside the object at lattice distance $i$ from
it; the first layer is the set of nodes that neighbour the object"
(`coating-amoebots.json`, §glossary).  This is the notion of layer that the
specification of the family uses, `MobilityMatters.Specs.InLayer`, and the specification
of the family itself is `MobilityMatters.Specs.Coats` (`MobilityMatters/Specs/Matter.lean`,
tagged `-- problem: coating-amoebots`):

> **Coating** the object `O`: the particles fill the layers around `O` in order: every
> node of layers `1, …, ℓ` is occupied, and no particle is beyond layer `ℓ + 1`.

The goals below **reuse** that predicate; they do not restate it.

One caveat about the specification, which the papers make explicit and the repository's
predicate does not: a coating is a *stable* configuration in the papers -- "An
algorithm solves the universal coating problem if, starting from any valid
configuration, it reaches a stable legal configuration `C` ... A configuration `C` is
said to be stable if no particle in `C` ever performs a state change or movement"
([Derakhshandeh2017Coating], §1.2) -- while `Specs.Coats` says only that at some round
the layers are filled.  The goal of the family is therefore the *shape* of the
coating, and the *stability* of the particles afterwards is a property of the
algorithms, to be recorded in the model layer (as the precondition of the obligations
that need it).

## The goals

The family has **two variants**, and they have **two different goals**.

| goal | the survey's words | the Lean definition |
|---|---|---|
| universal coating (the variant `universal`) | "Any object admitting a uniform coating is coated with optimal work, and in $\Theta(n)$ rounds with high probability" | `GoalUniversal`, the specification `Specs.Coats` (tagged `-- problem: coating-amoebots`) |
| single-layer coating with compaction of holes (the variant `silbot`) | "Single-layer coating of a **convex** object, together with compaction of holes" | `GoalSilbot`: `CoatsSingleLayer` and `Compacted` |

The goal of the variant `universal` is the **multi-layer** one: the particles fill the
layers around the object one after the other, which is what the algorithm of
[Derakhshandeh2017Coating] does -- "the general layering primitive allows the layer `ℓ`
to form only after layer `ℓ − 1` has been completed, for `ℓ ≥ 2`
([Derakhshandeh2017Coating], §1.3) -- and what [Daymude2018Coating] analyses.

The goal of the variant `silbot` is the **single-layer** one: the particles surround
the object, "by occupying all the cells adjacent to it" ([Navarra2023Coating], §1.1),
and they leave **no hole** among themselves.  A single layer is the case `ℓ = 1` of the
specification of the family, and `CoatsSingleLayer` says exactly that; the lemma
`coatsSingleLayer_imp_coats` records that the single-layer goal is the *stronger* one.

The **compaction of holes** is the second half of the goal of the variant `silbot`: the
particles, and the object they surround, enclose no empty node -- the empty region
still reaches infinity.  The notion of hole is the one of the shared layer,
`Matter.IsHoleNode`: "a *hole* node: an empty node that cannot reach infinity through
empty nodes, i.e. its component in the empty region is finite"
(`MobilityMatters/Matter/Amoebots.lean`).  The object itself is not a hole of the
particles: it is the thing they coat, and the goal of the variant `silbot` says that no
node *outside* the object is a hole.

## The measures

The family has two measures (`coating-amoebots.json`, §measures).

* **Time**: "asynchronous rounds" -- an interval of time in which every particle is
  activated at least once.  This is `CoatingTime`, the first round at which the object
  is coated, read through the time of first success of `MobilityMatters.Common.Goals`.
  The round measure is the one of the **amoebot model**: the papers measure their
  algorithms in rounds ([Daymude2018Coating], §4: "a round is complete once every
  particle has been activated at least once").
* **Moves**: "total expansions and contractions (work)" -- the *work*.  This is
  `Moves`, counted on an execution of the Look–Compute–Move engine of the amoebot
  model (`MobilityMatters/Matter/LCM.lean`): a particle that changes its shape has
  performed one **move**, and an expansion followed by a contraction is two moves, which
  is the survey's count ("one expansion and one contraction move it by one node, and
  each of them is one move", `coating-amoebots.json`, §glossary).

## The variants of the family, and the Lean component of each assumption

Every value of every axis is defined **once**, at the most general layer it makes sense
at, and the table below says where it lives.  `PENDING` means that the component does
not exist yet and names the layer file it will come from.  The axes the JSON does not
mention are the **defaults** of the family: they take the level-`0` value of the axis,
that is, the most hostile one (`defaultsFor` below).

| variant | assumptions (JSON) | Lean component or PENDING (with the layer file) |
|---|---|---|
| `universal` (the **standard** variant) | memory = constant; scheduler = strong; orientation = chirality; algorithm = randomized | goal `GoalUniversal` (= `Specs.Coats`); memory → `Matter.ConstantMemoryRule`; scheduler → `Matter.StrongScheduler`; orientation → `Matter.CommonChirality`; algorithm → `Matter.RandomizedRule`; the axes the variant leaves out: shape → `Matter.ConnectedShape` (holes allowed); connectivity → `Matter.StaysConnected`; the **assembler** of the matter model → `MobilityMatters/Assemble/Matter.lean` (`assemble`, whose task for the family is `MatterTask .coating = Specs.Coats w.object …`); the **model** → **PENDING** `MobilityMatters/Survey/CoatingAmoebots/Universal.lean` |
| `silbot` | memory = oblivious; scheduler = weak; orientation = chirality | goal `GoalSilbot`; memory → `Matter.ObliviousRule`; scheduler → `Matter.WeakScheduler`; orientation → `Matter.CommonChirality`; the axes the variant leaves out: algorithm → `Matter.DeterministicRule`; shape → `Matter.ConnectedShape`; connectivity → `Matter.StaysConnected`; the **two-hop view** and the **exterior awareness** of [Navarra2023Coating] → **PENDING** `MobilityMatters/Matter/LCM.lean` (the view of the amoebot system is one hop); the **model** → **PENDING** `MobilityMatters/Survey/CoatingAmoebots/Silbot.lean` |

The survey's data records **no** ignored axis for this family (`ignore_axes` is absent,
so the family ignores none): every axis of the model *programmable-matter* means
something for a coating.

Three components of the family are still missing, and they are marked **PENDING**:

* the **two-hop view** of the SILBOT particles ([Navarra2023Coating], §2: "particles
  can sense their surrounding up to two hops") and their **exterior awareness** ("a
  particle can tell a hole from the outside") are **PENDING**
  (`MobilityMatters/Matter/LCM.lean`; the view of the amoebot system is one hop);
* the **randomised engine**: the guarantees of the variant `universal` hold "with high
  probability" ([Daymude2018Coating], §4), but the engine of `Common/Round.lean` is
  deterministic and has no coins: **PENDING** (`MobilityMatters/Common/Round.lean`);
* the **models** of the two variants, and with them the proofs of the survey's results:
  **PENDING** (`MobilityMatters/Survey/CoatingAmoebots/Universal.lean` and
  `MobilityMatters/Survey/CoatingAmoebots/Silbot.lean`).

The **assembler** of the matter model exists
(`MobilityMatters/Assemble/Matter.lean`): it assembles a model of a variant from the
values of its axes, and it reads the goal of this family as the specification
`Specs.Coats` -- `MatterTask .coating` is
`Specs.Coats w.object (fun t => occupiedNodes (fun i => (e.conf t i).1.1))`, which is
the goal of the variant `universal` read on an execution of the amoebot system.

The claims of the family are stated over a model of it, in the namespace
`MobilityMatters.Formalization.Claims.coating_amoebots`; the status of every
obligation is in `verify/survey/coating-amoebots.md`.

## What is proved here

* the goal of the variant `universal` **is** the specification of the family,
  `Specs.Coats` (`goalUniversal_iff_specs`), and it is the same statement read at one
  round (`coats_iff_exists_coatsAt`) and in the temporal vocabulary of
  `Common/Goals.lean` (`coats_eventually`);
* the goal of the variant `silbot` is the **single-layer** goal and the **compaction**
  of holes, and the single-layer goal **implies** the specification of the family
  (`coatsSingleLayer_imp_coats`, `goalSilbot_imp_coats`);
* the **measures**: the coating time is the first success (`coatingTime_spec`,
  `coatingTime_le`, `coatingTime_eq_zero`, `coatingTime_le_of_coats`), and the work is
  the number of shape changes (`moves_zero`, `moves_mono`, `movesInRound_pos_of_moved`,
  `moves_pos_of_moved`);
* the **inclusions** between the values of the axes the family uses: the strong
  scheduler of the standard variant determines the weak scheduler of the variant
  `silbot` (`strong_is_weak_scheduler`), and the sequential scheduler of the classical
  model determines the strong one (`sequential_is_strong_scheduler`);
* the **defaults** of the family: the assumptions the survey records for the two
  variants (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-`0` values of the axes a variant does not
  record (`defaults`, `defaultsFor`), the **standard values** (`standardAssumptions`,
  `standardAssumptions_eq`, `standardAssumptions_agrees`), the **default assumptions**
  (`defaultAssumptions`, `defaultAssumptions_contains`), and the **ignored axes**
  (`ignoredAxes`, `defaults_no_ignored_axis`, empty);
* **non-vacuity**: each goal of the family is met on a trivial instance -- six
  particles on the six nodes that neighbour a one-node object, standing still
  (`goalUniversal_satisfiable`, `goalSilbot_satisfiable`);
* **non-triviality**: neither goal is met by every run -- the particles that stand on
  one node of the second layer, away from the object, never coat it
  (`goalUniversal_not_trivial`, `goalSilbot_not_trivial`).

* the **papers' readings** (hub task 132): the valid instances of the two variants
  (`ValidUniversal`, `ValidSilbot`), the legal configuration (`LegalAt`,
  `LegalPositions`) and the stable goals (`GoalUniversalStable`, `GoalSilbotStable`,
  with their `…At` forms); the lattice is connected (`lattice_reachable`); legal positions
  are exactly the survey's coatings for finitely many particles off a nonempty object
  (`coatsAt_legal`, `legal_coatsAt`), so the papers' universal goal implies
  `Specs.Coats` (`goalUniversalStable_coats`); both stable goals are satisfiable and not
  trivial (`goalUniversalStable_satisfiable`, `goalSilbotStable_satisfiable`,
  `goalUniversalStable_not_trivial`, `goalSilbotStable_not_trivial`).  The generated
  models do not read them yet (engine finding E6); the survey's rows of both variants are
  NOT STATED until the engine follow-ups (`RESULT_NOT_STATED`, hub task 132).

The survey's results themselves -- the $\Theta(n^2)$ work of [Derakhshandeh2017Coating]
(Theorem 2), the $O(n)$ rounds of [Daymude2018Coating], the $\Omega(n)$ and $\Omega(n^2)$
lower bounds, the $\Theta(n^2)$ rounds of [Navarra2023Coating] -- are **not** proved
here: they are statements about *algorithms*, and they need the models of the variants.

[Derakhshandeh2014Amoebot]: https://doi.org/10.1145/2612669.2612712
[Derakhshandeh2015Leader]: https://doi.org/10.1007/978-3-319-21999-8_8
[Derakhshandeh2017Coating]: https://doi.org/10.1016/j.tcs.2016.02.039
[Daymude2018Coating]: https://doi.org/10.1007/s11047-017-9658-6
[Navarra2023Coating]: https://doi.org/10.4230/LIPIcs.OPODIS.2023.25
-/

namespace MobilityMatters.Survey.CoatingAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Specs

/-! ## The goals -/

/-- The object `O` is **coated at round `t`** when the layers `1, …, ℓ` around it are
full and no particle is beyond the layer `ℓ + 1`.  This is the specification of the
family, `Specs.Coats`, read at one round. -/
def CoatsAt (O : Set Node) (t : ℕ) (S : ℕ → Set Node) : Prop :=
  ∃ ℓ, (∀ x i, 1 ≤ i → i ≤ ℓ → Specs.InLayer O i x → x ∈ S t) ∧
    ∀ x ∈ S t, ∃ i, 1 ≤ i ∧ i ≤ ℓ + 1 ∧ Specs.InLayer O i x

/-- **The goal of the variant `universal`** of the family `coating-amoebots`: the
particles coat the object `O`, layer by layer.

This is the specification of the family, `MobilityMatters.Specs.Coats`
(`MobilityMatters/Specs/Matter.lean`, tagged `-- problem: coating-amoebots`); it is
reused, not restated.  It says that the layers `1, …, ℓ` around the object are full --
"each layer filled before the next" (`coating-amoebots.json`, §statement) -- and that no
particle is beyond the layer `ℓ + 1`, the extra particles lying in the last layer
(`coating-amoebots.json`, §primer). -/
-- problem: coating-amoebots
def GoalUniversal (O : Set Node) (S : ℕ → Set Node) : Prop :=
  Specs.Coats O S

/-- The goal of the variant `universal` **is** the specification of the family: nothing
is restated, the spec predicate is reused. -/
theorem goalUniversal_iff_specs {O : Set Node} {S : ℕ → Set Node} :
    GoalUniversal O S ↔ Specs.Coats O S := Iff.rfl

/-- The specification of the family **is** the statement that the object is coated at
some round: `∃ T ℓ, …` is `∃ T, ∃ ℓ, …`. -/
theorem coats_iff_exists_coatsAt {O : Set Node} {S : ℕ → Set Node} :
    Specs.Coats O S ↔ ∃ t, CoatsAt O t S := Iff.rfl

/-- **The coating of the object is an "eventually" goal**: at some round the object is
coated.  This is the reading of the goal of the family in the temporal vocabulary of
`MobilityMatters.Common.Goals`. -/
theorem coats_eventually {O : Set Node} {S : ℕ → Set Node} (h : Specs.Coats O S) :
    Eventually (fun t : ℕ => t) (fun t => CoatsAt O t S) := by
  obtain ⟨T, ℓ, h1, h2⟩ := h
  exact ⟨T, ⟨ℓ, h1, h2⟩⟩

/-- **Single-layer coating**: the first layer around the object is full, and no particle
is beyond the second layer.  This is the case `ℓ = 1` of the specification of the
family, and the goal of the variant `silbot`: the SILBOT particles "surround the object
by occupying all the cells adjacent to it" ([Navarra2023Coating], §1.1). -/
def CoatsSingleLayer (O : Set Node) (S : ℕ → Set Node) : Prop :=
  ∃ T, (∀ x, Specs.InLayer O 1 x → x ∈ S T) ∧
    ∀ x ∈ S T, ∃ i, 1 ≤ i ∧ i ≤ 2 ∧ Specs.InLayer O i x

/-- **Single-layer coating implies the specification of the family**: a single layer
around the object is a coating of the object, with `ℓ = 1`.  This is the inclusion
between the two goals of the family: the goal of the variant `silbot` is the stronger
one, and the goal of the variant `universal` allows more (the extra layers). -/
theorem coatsSingleLayer_imp_coats {O : Set Node} {S : ℕ → Set Node}
    (h : CoatsSingleLayer O S) : Specs.Coats O S := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨T, 1, ?_, ?_⟩
  · intro x i hi1 hi2 hx
    have hi : i = 1 := by omega
    subst hi
    exact h1 x hx
  · intro x hx
    obtain ⟨i, hi1, hi2, hx'⟩ := h2 x hx
    exact ⟨i, hi1, by omega, hx'⟩

/-- **Compaction of holes**: no node outside the object is a hole of the particles.
The particles, and the object they surround, enclose no empty node: every empty node
outside the object can still reach infinity through empty nodes.  This is the second
half of the goal of the variant `silbot`, "single-layer coating of a convex object,
together with compaction of holes" (`coating-amoebots.json`, the variant `silbot`). -/
def Compacted (O : Set Node) (S : ℕ → Set Node) : Prop :=
  ∃ T, ∀ x, x ∉ O → ¬ Matter.IsHoleNode (S T) x

/-- **The goal of the variant `silbot`** of the family `coating-amoebots`: the
particles surround the object with a **single layer**, and they leave **no hole**
among themselves.

The SILBOT particles are **oblivious** and **silent**, they act under the **weak**
scheduler, and they share their **chirality**; the algorithm that meets this goal is
the one of [Navarra2023Coating], which solves the coating problem in $\Theta(n^2)$
rounds. -/
-- problem: coating-amoebots
def GoalSilbot (O : Set Node) (S : ℕ → Set Node) : Prop :=
  CoatsSingleLayer O S ∧ Compacted O S

/-- The goal of the variant `silbot` **implies** the specification of the family: the
single layer around the object is a coating of it. -/
theorem goalSilbot_imp_coats {O : Set Node} {S : ℕ → Set Node}
    (h : GoalSilbot O S) : Specs.Coats O S :=
  coatsSingleLayer_imp_coats h.1

/-! ## The goals on an execution of the Look–Compute–Move engine -/

/-- The **nodes occupied** by the particles of an execution of the amoebot system, at
every round.  This is the reading of a run of the family on the engine of
`MobilityMatters.Common.Round`: a run of the family is a sequence of sets of occupied
nodes, one per round. -/
def occupiedNodesOf {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) : ℕ → Set Node :=
  fun t => Matter.occupiedNodes (fun i => (e.conf t i).1.1)

/-- The goal of the variant `universal`, read on an execution of the Look–Compute–Move
engine of the amoebot model: the particles coat the object `O`. -/
def ExecGoal {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (O : Set Node) : Prop :=
  GoalUniversal O (occupiedNodesOf e)

/-- The goal of the variant `silbot`, read on an execution of the Look–Compute–Move
engine of the amoebot model. -/
def ExecGoalSilbot {ι : Type*} {S : Type*} {alg : Algorithm (amoebaSystem ι) S}
    (e : Execution (amoebaSystem ι) alg) (O : Set Node) : Prop :=
  GoalSilbot O (occupiedNodesOf e)

/-! ## The measures -/

/-- The **time** of the coating: the first round in which the object is coated.  This
is the survey's `time` measure, read in **asynchronous rounds** -- "an interval of time
in which every particle is activated at least once" (`coating-amoebots.json`,
§glossary) -- and it is the time of first success of `MobilityMatters.Common.Goals`. -/
noncomputable abbrev CoatingTime {O : Set Node} {S : ℕ → Set Node}
    (h : ∃ t, CoatsAt O t S) : ℕ :=
  Measures.firstTime (P := fun t => CoatsAt O t S) (c := fun t : ℕ => t) h

/-- In the round of the **coating time** the object is coated. -/
theorem coatingTime_spec {O : Set Node} {S : ℕ → Set Node} {h : ∃ t, CoatsAt O t S} :
    CoatsAt O (CoatingTime (O := O) (S := S) h) S :=
  Measures.firstTime_spec (P := fun t => CoatsAt O t S) (c := fun t : ℕ => t) (h := h)

/-- The **coating time** is the *least* round in which the object is coated. -/
theorem coatingTime_le {O : Set Node} {S : ℕ → Set Node} {h : ∃ t, CoatsAt O t S}
    {t : ℕ} (ht : CoatsAt O t S) : CoatingTime (O := O) (S := S) h ≤ t :=
  Measures.firstTime_le (P := fun t => CoatsAt O t S) (c := fun t : ℕ => t) (h := h) ht

/-- The **coating time** of a run whose object is already coated in round `0` is `0`. -/
theorem coatingTime_eq_zero {O : Set Node} {S : ℕ → Set Node} {h : ∃ t, CoatsAt O t S}
    (h0 : CoatsAt O 0 S) : CoatingTime (O := O) (S := S) h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := fun t => CoatsAt O t S) (c := fun t : ℕ => t) (h := h)).2 h0

/-- The **coating time** of a coating run is no later than the round at which the object
is coated: the task is done by then. -/
theorem coatingTime_le_of_coats {O : Set Node} {S : ℕ → Set Node} (h : Specs.Coats O S)
    {T : ℕ} (hT : CoatsAt O T S) :
    CoatingTime (O := O) (S := S) (coats_iff_exists_coatsAt.mp h) ≤ T := by
  refine coatingTime_le (h := coats_iff_exists_coatsAt.mp h) hT

/-- The number of **moves** the particles perform in round `t`: the number of particles
whose shape changes in that round.  A particle that expands or contracts changes its
shape, so this counts the **expansions** and the **contractions** of the round. -/
noncomputable def movesInRound {ι : Type*} [Fintype ι] {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (e : Execution (amoebaSystem ι) alg)
    (t : ℕ) : ℕ :=
  ∑ i : ι, if (e.conf (t + 1) i).1.1 ≠ (e.conf t i).1.1 then 1 else 0

/-- The **work** of an execution up to round `t`: the total number of **moves**, that
is the total number of expansions and contractions.  (The family counts the moves by
the *shapes* the particles take, not by their actions, so this measure is not the
shared `Matter.Moves` of `MobilityMatters/Matter/LCM.lean`.)  This is the survey's `moves`
measure, "total expansions and contractions (work)" (`coating-amoebots.json`,
§measures); an expansion followed by a contraction is two moves, which is the survey's
count ("one expansion and one contraction move it by one node, and each of them is one
move", `coating-amoebots.json`, §glossary). -/
noncomputable def Moves {ι : Type*} [Fintype ι] {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (e : Execution (amoebaSystem ι) alg)
    (t : ℕ) : ℕ :=
  ∑ t' ∈ Finset.range t, movesInRound alg e t'

/-- No move is done before the first round. -/
theorem moves_zero {ι : Type*} [Fintype ι] {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (e : Execution (amoebaSystem ι) alg) :
    Moves alg e 0 = 0 := by
  simp [Moves]

/-- The **work** grows with the rounds: it never decreases. -/
theorem moves_mono {ι : Type*} [Fintype ι] {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (e : Execution (amoebaSystem ι) alg) (t : ℕ) :
    Moves alg e t ≤ Moves alg e (t + 1) := by
  unfold Moves
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega)) ?_
  intro i hi hnot
  exact Finset.sum_nonneg (fun j hj => by split <;> omega)

/-- A particle that changes its shape performs a move. -/
theorem movesInRound_pos_of_moved {ι : Type*} [Fintype ι] {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (e : Execution (amoebaSystem ι) alg) (t : ℕ) (i : ι)
    (h : (e.conf (t + 1) i).1.1 ≠ (e.conf t i).1.1) : 0 < movesInRound alg e t := by
  unfold movesInRound
  refine Finset.sum_pos' (fun j hj => by split <;> omega) ⟨i, Finset.mem_univ i, by simp [h]⟩

/-- A particle that changes its shape in the round `t` has performed a move before the
end of that round: the **work** is then positive. -/
theorem moves_pos_of_moved {ι : Type*} [Fintype ι] {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (e : Execution (amoebaSystem ι) alg) (t : ℕ) (i : ι)
    (h : (e.conf (t + 1) i).1.1 ≠ (e.conf t i).1.1) : 0 < Moves alg e (t + 1) := by
  unfold Moves
  refine Finset.sum_pos' (fun j hj => Finset.sum_nonneg (fun k hk => by split <;> omega))
    ⟨t, by simp, by simpa using movesInRound_pos_of_moved alg e t i h⟩

/-! ## The inclusions between the values of the axes the family uses -/

/-- The **scheduler** axis: the **strong** scheduler of the standard variant
`universal` determines the **weak** scheduler of the variant `silbot` -- an execution
under the strong scheduler is one under the weak one.  This is the inclusion of the
shared layer, `Matter.strong_is_weak`. -/
theorem strong_is_weak_scheduler {ι : Type*} {r : Matter.Run ι}
    (_h : Matter.StrongScheduler r) : Matter.WeakScheduler r :=
  Matter.strong_is_weak _h

/-- The **scheduler** axis: the **sequential** scheduler of the classical amoebot
model ([Derakhshandeh2015Leader], §2: "only one particle can be active at a time")
determines the **strong** one. -/
theorem sequential_is_strong_scheduler {ι : Type*} {r : Matter.Run ι}
    (h : Matter.SequentialScheduler r) : Matter.StrongScheduler r :=
  Matter.sequential_is_strong h

/-! ## The defaults of the family -/

/-- The assumptions the survey records for the two variants of the family
(`data/problems/coating-amoebots.json`).  The list of a variant is the one the
generated file `Claims.coating_amoebots` records, in the same order. -/
def surveyAssumptions : String → Formalization.Assumptions
  | "universal" => [("algorithm", "randomized"), ("memory", "constant"),
      ("orientation", "chirality"), ("scheduler", "strong")]
  | "silbot" => [("memory", "oblivious"), ("orientation", "chirality"),
      ("scheduler", "weak")]
  | _ => []

/-- The **defaults** of the family: the value of each axis that **no** variant of the
family records, at the level-`0` value of the axis.

* `shape = holes`: the initial configuration is connected, and it may have holes;
* `connectivity = connected`: the structure stays connected at every moment.

The other four axes of the model *programmable-matter* (`memory`, `scheduler`,
`orientation`, `algorithm`) are recorded by at least one variant of the family. -/
def defaults : Formalization.Assumptions :=
  [("shape", "holes"), ("connectivity", "connected")]

/-- The **defaults** of a variant: the value of each axis that the variant does not
record.  These are the level-`0` values of the axes of the model
*programmable-matter* (`data/models/programmable-matter.json`): the most hostile one.
The variant `silbot` does not record the **algorithm** axis, and its algorithm is
therefore deterministic -- "Particles are required to take deterministic decisions"
([Navarra2023Coating], §2). -/
def defaultsFor : String → Formalization.Assumptions
  | "universal" => defaults
  | "silbot" => ("algorithm", "deterministic") :: defaults
  | _ => []

/-- The **assumptions of a variant**: the ones the survey records, together with the
defaults of the axes it does not record. -/
def variantAssumptions (v : String) : Formalization.Assumptions :=
  surveyAssumptions v ++ defaultsFor v

/-- The **standard values** of the family: the assumptions of the survey's standard
variant `universal`, together with the defaults of the axes it does not mention. -/
def standardAssumptions : Formalization.Assumptions := variantAssumptions "universal"

/-- The **default assumptions** of the family `coating-amoebots`: the survey's standard
values -- those of the variant `universal`, which the survey marks `standard` --
together with the value of each axis the variant does not record. -/
def defaultAssumptions : Formalization.Assumptions := standardAssumptions

/-- The **ignored axes** of the family: it ignores none.  The data records no ignored
axis for `coating-amoebots.json`, so every axis of the model *programmable-matter* is
either recorded by a variant or fixed by the defaults above. -/
def ignoredAxes : List String := []

/-- The **standard values** of the family are the assumptions of the standard variant
`universal` -- the constant-memory particles of the strong scheduler, with a common
chirality, running a randomized algorithm -- together with the defaults of the two
axes the variant does not mention. -/
theorem standardAssumptions_eq :
    standardAssumptions =
      [("algorithm", "randomized"), ("memory", "constant"), ("orientation", "chirality"),
        ("scheduler", "strong"), ("shape", "holes"), ("connectivity", "connected")] := rfl

/-- The default assumptions contain the four the survey records for the standard
variant, and fix the two axes the variant leaves out. -/
theorem defaultAssumptions_contains :
    ("algorithm", "randomized") ∈ defaultAssumptions ∧
      ("memory", "constant") ∈ defaultAssumptions ∧
      ("orientation", "chirality") ∈ defaultAssumptions ∧
      ("scheduler", "strong") ∈ defaultAssumptions ∧
      ("shape", "holes") ∈ defaultAssumptions ∧
      ("connectivity", "connected") ∈ defaultAssumptions := by
  simp [defaultAssumptions, standardAssumptions, variantAssumptions, surveyAssumptions,
    defaultsFor, defaults]

/-- The defaults of the family record **no** ignored axis: the family ignores no axis,
so the defaults are the values of the axes that a variant does not record. -/
theorem defaults_no_ignored_axis : ∀ p ∈ defaults, p.1 ∉ ignoredAxes := by
  simp [defaults, ignoredAxes]

/-- The family ignores **no** axis. -/
theorem ignoredAxes_empty : ignoredAxes = [] := rfl

/-! ## The geometry of the trivial instance

The trivial instance of the family is a **one-node object** surrounded by six
particles.  The lemmas below are the geometry of that instance: the six nodes that
neighbour the object, the **layers** around it, and the fact that the empty region
around them has no hole but the object itself. -/

/-- The **object** of the trivial instance: a single node of the triangular lattice. -/
def singleNodeObject : Set Node := {(0, 0)}

/-- The six nodes that neighbour the origin: the **first layer** around a one-node
object. -/
def firstLayer : Set Node := {x | lattice.Adj (0, 0) x}

/-- Adding the origin to a lattice direction changes nothing. -/
theorem zero_add_dirVec (d : ZMod 6) : (0, 0) + dirVec d = dirVec d := by
  simp [Prod.ext_iff]

/-- The first layer is the set of the six lattice directions around the origin. -/
theorem mem_firstLayer_iff (x : Node) : x ∈ firstLayer ↔ ∃ d : ZMod 6, x = dirVec d := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [← zero_add_dirVec d]
    exact hd
  · rintro ⟨d, rfl⟩
    exact ⟨d, by simp⟩

/-- Every lattice direction is a node of the first layer. -/
theorem firstLayer_dirVec (d : ZMod 6) : dirVec d ∈ firstLayer := by
  refine ⟨d, ?_⟩
  exact (zero_add_dirVec d).symm

/-- The origin is **not** in the first layer: the object is not one of its own
neighbours. -/
theorem origin_not_firstLayer : (0, 0) ∉ firstLayer := by
  rintro ⟨d, hd⟩
  fin_cases d <;> simp [dirVec] at hd

/-- The second coordinate of a node of the first layer is `-1`, `0` or `1`: the first
layer lies in three rows of the lattice. -/
theorem firstLayer_rows : ∀ x ∈ firstLayer, x.2 = -1 ∨ x.2 = 0 ∨ x.2 = 1 := by
  rintro x ⟨d, rfl⟩
  fin_cases d <;> simp [dirVec]

/-- In the row `0`, the first layer has the two nodes `(-1, 0)` and `(1, 0)`. -/
theorem firstLayer_row_zero : ∀ x ∈ firstLayer, x.2 = 0 → x.1 = -1 ∨ x.1 = 1 := by
  rintro x ⟨d, rfl⟩ h
  fin_cases d <;> simp [dirVec] at h ⊢

/-- In the row `1`, the first layer has the two nodes `(-1, 1)` and `(0, 1)`. -/
theorem firstLayer_row_one : ∀ x ∈ firstLayer, x.2 = 1 → x.1 = -1 ∨ x.1 = 0 := by
  rintro x ⟨d, rfl⟩ h
  fin_cases d <;> simp [dirVec] at h ⊢

/-- In the row `-1`, the first layer has the two nodes `(0, -1)` and `(1, -1)`. -/
theorem firstLayer_row_neg : ∀ x ∈ firstLayer, x.2 = -1 → x.1 = 0 ∨ x.1 = 1 := by
  rintro x ⟨d, rfl⟩ h
  fin_cases d <;> simp [dirVec] at h ⊢

/-- A node in a row that the first layer does not meet is not in the first layer. -/
theorem not_mem_firstLayer_row (a b : ℤ) (hb : 2 ≤ b ∨ b ≤ -2) : (a, b) ∉ firstLayer := by
  intro hx
  obtain (h1 | h2) := firstLayer_rows (a, b) hx
  · omega
  · omega

/-- A node of the row `0` that is left or right of the first layer is not in it. -/
theorem not_mem_firstLayer_row_zero (a : ℤ) (ha : 2 ≤ a ∨ a ≤ -2) : (a, 0) ∉ firstLayer := by
  intro hx
  obtain (h1 | h2) := firstLayer_row_zero (a, 0) hx rfl
  · omega
  · omega

/-- A node of the row `1` that is left or right of the first layer is not in it. -/
theorem not_mem_firstLayer_row_one (a : ℤ) (ha : 1 ≤ a ∨ a ≤ -2) : (a, 1) ∉ firstLayer := by
  intro hx
  obtain (h1 | h2) := firstLayer_row_one (a, 1) hx rfl
  · omega
  · omega

/-- A node of the row `-1` that is left or right of the first layer is not in it. -/
theorem not_mem_firstLayer_row_neg (a : ℤ) (ha : 2 ≤ a ∨ a ≤ -1) : (a, -1) ∉ firstLayer := by
  intro hx
  obtain (h1 | h2) := firstLayer_row_neg (a, -1) hx rfl
  · omega
  · omega

/-- The distance from the origin to a node of the first layer is `1`. -/
theorem dist_origin_firstLayer (x : Node) (hx : x ∈ firstLayer) :
    lattice.dist (0, 0) x = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr hx

/-- The distance from the origin to the node `(2, 0)` is `2`: that node is in the
second layer. -/
theorem dist_origin_two : lattice.dist (0, 0) (2, 0) = 2 := by
  have h1 : lattice.Adj (0, 0) (1, 0) := ⟨0, by simp [dirVec]⟩
  have h2 : lattice.Adj (1, 0) (2, 0) := ⟨0, by simp [dirVec]⟩
  have hw : lattice.Walk (0, 0) (2, 0) :=
    SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)
  have hle : lattice.dist (0, 0) (2, 0) ≤ 2 := by
    have h := SimpleGraph.dist_le
      (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil))
    simpa using h
  have hne1 : lattice.dist (0, 0) (2, 0) ≠ 1 := by
    intro h
    rcases SimpleGraph.dist_eq_one_iff_adj.mp h with ⟨d, hd⟩
    fin_cases d <;> simp [dirVec] at hd
  have hne0 : lattice.dist (0, 0) (2, 0) ≠ 0 := by
    intro h
    rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h with heq | hnr
    · simp at heq
    · exact hnr ⟨hw⟩
  omega

/-- The **layer** of a node around the one-node object: the node is in the layer `i`
exactly when its distance from the origin is `i`. -/
theorem inLayer_singleNode {i : ℕ} {x : Node} :
    Specs.InLayer singleNodeObject i x ↔ lattice.dist (0, 0) x = i := by
  constructor
  · rintro ⟨⟨o, ho, hd⟩, -⟩
    have ho' : o = (0, 0) := by simpa [singleNodeObject] using ho
    simpa [ho'] using hd
  · intro hd
    refine ⟨⟨(0, 0), by simp [singleNodeObject], hd⟩, ?_⟩
    rintro o ho
    have ho' : o = (0, 0) := by simpa [singleNodeObject] using ho
    simp only [ho']
    omega

/-- The **rays** of the lattice: the nodes one step further east, and the nodes one
step further west, of a node. -/
def eastRay (x : Node) (k : ℕ) : Node := (x.1 + (k : ℤ), x.2)

/-- The ray of nodes going west from `x`. -/
def westRay (x : Node) (k : ℕ) : Node := (x.1 - (k : ℤ), x.2)

/-- Two consecutive nodes of the eastern ray are **neighbours**. -/
theorem eastRay_adj (x : Node) (k : ℕ) : lattice.Adj (eastRay x k) (eastRay x (k + 1)) := by
  refine ⟨0, ?_⟩
  show eastRay x (k + 1) = eastRay x k + dirVec 0
  simp [eastRay, dirVec, Prod.ext_iff]
  abel

/-- Two consecutive nodes of the western ray are **neighbours**. -/
theorem westRay_adj (x : Node) (k : ℕ) : lattice.Adj (westRay x k) (westRay x (k + 1)) := by
  refine ⟨3, ?_⟩
  show westRay x (k + 1) = westRay x k + dirVec 3
  simp [westRay, dirVec, Prod.ext_iff]
  abel

/-- The **walk** along a ray of the lattice, in the graph induced on the nodes that are
not in `S`.  It is the walk of the empty region that leaves the object behind. -/
def rayWalk {S : Set Node} (f : ℕ → Node) (hf : ∀ k, lattice.Adj (f k) (f (k + 1)))
    (hS : ∀ k, f k ∉ S) : ∀ k, (lattice.induce Sᶜ).Walk ⟨f k, hS k⟩ ⟨f 0, hS 0⟩
  | 0 => SimpleGraph.Walk.nil
  | k + 1 => SimpleGraph.Walk.cons (by
      rw [SimpleGraph.induce_adj]
      exact (hf k).symm) (rayWalk f hf hS k)

/-- **Every node outside the first layer and outside the object sees infinity**: one of
the two horizontal rays that start at it avoids the first layer, so the node lies in an
infinite component of the empty region. -/
theorem exists_ray_free (x : Node) (hx : x ∉ firstLayer) (hx0 : x ≠ (0, 0)) :
    (∀ k, eastRay x k ∉ firstLayer) ∨ (∀ k, westRay x k ∉ firstLayer) := by
  rcases x with ⟨a, b⟩
  by_cases h2 : 2 ≤ b
  · refine Or.inl ?_
    intro k
    exact not_mem_firstLayer_row (a + (k : ℤ)) b (Or.inl h2)
  · by_cases hm2 : b ≤ -2
    · refine Or.inr ?_
      intro k
      exact not_mem_firstLayer_row (a - (k : ℤ)) b (Or.inr hm2)
    · have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
      rcases hb with hb | hb | hb
      · -- the row b = -1
        subst hb
        have ha0 : a ≠ 0 := by
          intro h
          apply hx
          subst h
          exact firstLayer_dirVec 4
        have ha1 : a ≠ 1 := by
          intro h
          apply hx
          subst h
          exact firstLayer_dirVec 5
        by_cases hge : 2 ≤ a
        · refine Or.inl ?_
          intro k
          exact not_mem_firstLayer_row_neg (a + (k : ℤ)) (Or.inl (by omega))
        · refine Or.inr ?_
          intro k
          exact not_mem_firstLayer_row_neg (a - (k : ℤ)) (Or.inr (by omega))
      · -- the row b = 0
        subst hb
        have ha0 : a ≠ 0 := by
          intro h
          apply hx0
          subst h
          rfl
        have ham1 : a ≠ -1 := by
          intro h
          apply hx
          subst h
          exact firstLayer_dirVec 3
        have hap1 : a ≠ 1 := by
          intro h
          apply hx
          subst h
          exact firstLayer_dirVec 0
        by_cases hge : 2 ≤ a
        · refine Or.inl ?_
          intro k
          exact not_mem_firstLayer_row_zero (a + (k : ℤ)) (Or.inl (by omega))
        · refine Or.inr ?_
          intro k
          exact not_mem_firstLayer_row_zero (a - (k : ℤ)) (Or.inr (by omega))
      · -- the row b = 1
        subst hb
        have ham1 : a ≠ -1 := by
          intro h
          apply hx
          subst h
          exact firstLayer_dirVec 2
        have ha0 : a ≠ 0 := by
          intro h
          apply hx
          subst h
          exact firstLayer_dirVec 1
        by_cases hge : 1 ≤ a
        · refine Or.inl ?_
          intro k
          exact not_mem_firstLayer_row_one (a + (k : ℤ)) (Or.inl (by omega))
        · refine Or.inr ?_
          intro k
          exact not_mem_firstLayer_row_one (a - (k : ℤ)) (Or.inr (by omega))

/-- The eastern ray of a node is injective. -/
theorem eastRay_injective (x : Node) : Function.Injective (eastRay x) := by
  intro a b hab
  have h1 := congrArg Prod.fst hab
  simp only [eastRay] at h1
  have : (a : ℤ) = (b : ℤ) := by simpa using h1
  exact_mod_cast this

/-- The western ray of a node is injective. -/
theorem westRay_injective (x : Node) : Function.Injective (westRay x) := by
  intro a b hab
  have h1 := congrArg Prod.fst hab
  simp only [westRay] at h1
  have : (a : ℤ) = (b : ℤ) := by simpa using h1
  exact_mod_cast this

/-- The nodes that are in the same **empty component** as `x`: the empty nodes that
`x` reaches through empty nodes. -/
def emptyComponent (S : Set Node) (x : Node) : Set Node :=
  {y | ∃ h : x ∉ S, ∃ hy : y ∉ S,
    (lattice.induce Sᶜ).Reachable ⟨x, h⟩ ⟨y, hy⟩}

/-- **No node outside the first layer and outside the object is a hole**: the empty
region around the first layer reaches infinity from every node but the object itself,
which the first layer surrounds. -/
theorem not_isHoleNode_firstLayer {x : Node} (hx : x ∉ firstLayer) (hx0 : x ≠ (0, 0)) :
    ¬ Matter.IsHoleNode firstLayer x := by
  intro h
  rcases h with ⟨-, hfin⟩
  have hinf : (emptyComponent firstLayer x).Infinite := by
    rcases exists_ray_free x hx hx0 with heast | hwest
    · have hsub : Set.range (eastRay x) ⊆ emptyComponent firstLayer x := by
        rintro y ⟨k, rfl⟩
        refine ⟨hx, heast k, ?_⟩
        have h0 : eastRay x 0 = x := by simp [eastRay]
        have heq : (⟨x, hx⟩ : (firstLayerᶜ : Set Node)) = ⟨eastRay x 0, heast 0⟩ := by
          apply Subtype.ext
          exact h0.symm
        rw [heq]
        exact ⟨(rayWalk (eastRay x) (eastRay_adj x) (heast) k).reverse⟩
      exact ((Set.infinite_range_iff (eastRay_injective x)).2 (inferInstance)).mono hsub
    · have hsub : Set.range (westRay x) ⊆ emptyComponent firstLayer x := by
        rintro y ⟨k, rfl⟩
        refine ⟨hx, hwest k, ?_⟩
        have h0 : westRay x 0 = x := by simp [westRay]
        have heq : (⟨x, hx⟩ : (firstLayerᶜ : Set Node)) = ⟨westRay x 0, hwest 0⟩ := by
          apply Subtype.ext
          exact h0.symm
        rw [heq]
        exact ⟨(rayWalk (westRay x) (westRay_adj x) (hwest) k).reverse⟩
      exact ((Set.infinite_range_iff (westRay_injective x)).2 (inferInstance)).mono hsub
  exact hinf hfin

/-! ## The trivial instance -/

/-- The run of the **trivial instance**: six particles stand on the six nodes that
neighbour the one-node object, and never move. -/
def trivialRun : ℕ → Set Node := fun _ => firstLayer

/-- The trivial instance **coats** the object: the first layer is full and no particle
is beyond the second layer. -/
theorem coatsAt_trivial : CoatsAt singleNodeObject 0 trivialRun := by
  refine ⟨1, ?_, ?_⟩
  · intro x i hi1 hi2 hx
    have hi : i = 1 := by omega
    subst hi
    have hd : lattice.dist (0, 0) x = 1 :=
      (inLayer_singleNode (i := 1) (x := x)).mp hx
    exact SimpleGraph.dist_eq_one_iff_adj.mp hd
  · intro x hx
    have hd : lattice.dist (0, 0) x = 1 := dist_origin_firstLayer x hx
    exact ⟨1, by omega, by omega, (inLayer_singleNode (i := 1) (x := x)).mpr hd⟩

/-- **The goal of the variant `universal` is satisfiable**: the trivial instance -- the
six particles on the six nodes that neighbour a one-node object -- coats the object. -/
theorem goalUniversal_satisfiable : GoalUniversal singleNodeObject trivialRun :=
  (coats_iff_exists_coatsAt).2 ⟨0, coatsAt_trivial⟩

/-- **The goal of the variant `silbot` is satisfiable**: the trivial instance coats the
object with a single layer, and leaves no hole: the only hole of the empty region is
the object itself, which the particles surround. -/
theorem goalSilbot_satisfiable : GoalSilbot singleNodeObject trivialRun := by
  refine ⟨⟨0, ?_, ?_⟩, ?_⟩
  · intro x hx
    have hd : lattice.dist (0, 0) x = 1 :=
      (inLayer_singleNode (i := 1) (x := x)).mp hx
    exact SimpleGraph.dist_eq_one_iff_adj.mp hd
  · intro x hx
    have hd : lattice.dist (0, 0) x = 1 := dist_origin_firstLayer x hx
    exact ⟨1, by omega, by omega, (inLayer_singleNode (i := 1) (x := x)).mpr hd⟩
  · refine ⟨0, ?_⟩
    intro x hx hh
    have hxn : x ∉ firstLayer := hh.1
    have hne : x ≠ (0, 0) := by
      intro h
      apply hx
      simp [singleNodeObject, h]
    exact (not_isHoleNode_firstLayer hxn hne) hh

/-! ## The trivial failure -/

/-- The **trivial failure**: all the particles stand on the node `(2, 0)`, in the
second layer, far from the object, and never move. -/
def farRun : ℕ → Set Node := fun _ => {(2, 0)}

/-- The node `(1, 0)` is in the first layer around the one-node object. -/
theorem oneInFirstLayer : (1, 0) ∈ firstLayer := by
  exact ⟨0, by simp [dirVec]⟩

/-- The node `(1, 0)` is not occupied in the trivial failure. -/
theorem one_not_farRun (t : ℕ) : (1, 0) ∉ farRun t := by
  simp [farRun]

/-- **The goal of the variant `universal` is not trivial**: the particles that stand in
the second layer, away from the object, never coat it: the first layer stays empty. -/
theorem goalUniversal_not_trivial : ¬ GoalUniversal singleNodeObject farRun := by
  rintro ⟨T, ℓ, h1, h2⟩
  obtain ⟨i, hi1, hi2, hi3⟩ := h2 (2, 0) (by simp [farRun])
  have hi : i = 2 := by
    have h := (inLayer_singleNode (i := i) (x := (2, 0))).mp hi3
    rw [dist_origin_two] at h
    exact h.symm
  have hℓ : 1 ≤ ℓ := by omega
  have h1' := h1 (1, 0) 1 (by omega) hℓ
    ((inLayer_singleNode (i := 1) (x := (1, 0))).mpr (dist_origin_firstLayer _ oneInFirstLayer))
  exact one_not_farRun T h1'

/-- **The goal of the variant `silbot` is not trivial**: the same run does not surround
the object with a single layer either. -/
theorem goalSilbot_not_trivial : ¬ GoalSilbot singleNodeObject farRun := by
  rintro ⟨⟨T, h1, -⟩, -⟩
  exact one_not_farRun T (h1 (1, 0)
    ((inLayer_singleNode (i := 1) (x := (1, 0))).mpr (dist_origin_firstLayer _ oneInFirstLayer)))


/-! ## The papers' readings: valid instances, legal and stable goals (hub task 132)

The goals above are the survey's *shape* of a coating.  The definitions below are the
papers' own readings, written for the audit of the generated models (hub task 132,
contract items D1 and D10, 17 Nov 2026).  The generated models do not read them yet
(engine finding E6: one goal per family); they are the targets of the restatement after
the engine follow-ups (object-aware view E7, neighbour memory E1).

| source | Lean |
|---|---|
| [Derakhshandeh2017Coating] §1.2 p.4-5 / [Daymude2018Coating] §1.2 p.4, valid instance (items 1-4) | `ValidUniversal` |
| the same, "legal" configuration (min/max distance condition, all contracted) | `LegalAt`, `LegalPositions` |
| the same, "reaches a stable legal configuration" | `GoalUniversalStable`, `GoalUniversalStableAt` |
| [Navarra2023Coating] §2 p.4-7, initial configuration, convex object, `n ≥ |EP|` | `ValidSilbot` |
| [Navarra2023Coating] Def. 1-2 p.7, EP and the solved problem (chcp) | `ExternalPerimeter`, `GoalSilbotStable` |

Readings: the papers' particles never stand on the object, so `LegalAt` and the valid
inputs also ask that the occupied nodes avoid the object; "convex" (Navarra p.4, not
defined in the paper) is read as geodesic convexity in the lattice; "k-connected" of
item 4 is read as: removing fewer than `k` nodes leaves the complement of the object
connected.  Proved: the lattice is connected (`lattice_reachable`); the legal positions
are the coatings of the survey for a finite particle set disjoint from a nonempty object
(`coatsAt_legal`, `legal_coatsAt`), so the stable goal implies the family's goal
(`goalUniversalStable_coats`); both stable goals are met by the six particles around a
one-node object and failed by the far particle (`goalUniversalStable_satisfiable`,
`goalSilbotStable_satisfiable`, `goalUniversalStable_not_trivial`,
`goalSilbotStable_not_trivial`). -/

/-- A step to a lattice neighbour. -/
theorem lattice_adj_add (x : Node) (d : ZMod 6) : lattice.Adj x (x + dirVec d) := ⟨d, rfl⟩

/-- Every node reaches the nodes of its row. -/
theorem lattice_reachable_row (x : Node) (n : ℤ) : lattice.Reachable x (x + (n, 0)) := by
  induction n using Int.induction_on with
  | zero =>
    convert SimpleGraph.Reachable.refl (G := lattice) x using 1
    ext <;> simp
  | succ k ih =>
    refine ih.trans ?_
    have h := (lattice_adj_add (x + ((k : ℤ), 0)) 0).reachable
    have he : x + ((k : ℤ), 0) + dirVec 0 = x + ((k : ℤ) + 1, 0) := by
      rw [show dirVec 0 = ((1 : ℤ), (0 : ℤ)) from rfl]
      ext <;> simp
      ring
    rwa [he] at h
  | pred k ih =>
    refine ih.trans ?_
    have h := (lattice_adj_add (x + (-(k : ℤ), 0)) 3).reachable
    have he : x + (-(k : ℤ), 0) + dirVec 3 = x + (-(k : ℤ) - 1, 0) := by
      rw [show dirVec 3 = ((-1 : ℤ), (0 : ℤ)) from rfl]
      ext <;> simp
      ring
    rwa [he] at h

/-- Every node reaches the nodes of its column. -/
theorem lattice_reachable_col (x : Node) (n : ℤ) : lattice.Reachable x (x + (0, n)) := by
  induction n using Int.induction_on with
  | zero =>
    convert SimpleGraph.Reachable.refl (G := lattice) x using 1
    ext <;> simp
  | succ k ih =>
    refine ih.trans ?_
    have h := (lattice_adj_add (x + (0, (k : ℤ))) 1).reachable
    have he : x + (0, (k : ℤ)) + dirVec 1 = x + (0, (k : ℤ) + 1) := by
      rw [show dirVec 1 = ((0 : ℤ), (1 : ℤ)) from rfl]
      ext <;> simp
      ring
    rwa [he] at h
  | pred k ih =>
    refine ih.trans ?_
    have h := (lattice_adj_add (x + (0, -(k : ℤ))) 4).reachable
    have he : x + (0, -(k : ℤ)) + dirVec 4 = x + (0, -(k : ℤ) - 1) := by
      rw [show dirVec 4 = ((0 : ℤ), (-1 : ℤ)) from rfl]
      ext <;> simp
      ring
    rwa [he] at h

/-- **The triangular lattice is connected.** -/
theorem lattice_reachable (x y : Node) : lattice.Reachable x y := by
  have h1 := lattice_reachable_row x (y.1 - x.1)
  have h2 := lattice_reachable_col (x + (y.1 - x.1, 0)) (y.2 - x.2)
  have he : x + (y.1 - x.1, 0) + (0, y.2 - x.2) = y := by ext <;> simp
  rw [he] at h2
  exact h1.trans h2

/-- Distinct nodes are at positive distance. -/
theorem lattice_dist_pos {x y : Node} (h : x ≠ y) : 0 < lattice.dist x y :=
  Nat.pos_of_ne_zero fun h0 =>
    (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).elim h
      (fun hn => hn (lattice_reachable x y))

/-- Every node lies in some layer of a nonempty object: its distance to the object. -/
theorem exists_inLayer {O : Set Node} (hO : O.Nonempty) (x : Node) :
    ∃ i, Specs.InLayer O i x := by
  have hex : ∃ k, ∃ o ∈ O, lattice.dist o x = k := ⟨_, hO.some, hO.some_mem, rfl⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun o ho => Nat.find_min' hex ⟨o, ho, rfl⟩⟩

/-- A node outside the object lies in a layer `i ≥ 1`. -/
theorem inLayer_pos {O : Set Node} {i : ℕ} {x : Node} (h : Specs.InLayer O i x)
    (hx : x ∉ O) : 1 ≤ i := by
  obtain ⟨⟨o, ho, hd⟩, -⟩ := h
  have hne : o ≠ x := fun h' => hx (h' ▸ ho)
  have := lattice_dist_pos hne
  omega

/-- A node of a layer `i ≥ 1` is outside the object. -/
theorem inLayer_not_mem {O : Set Node} {i : ℕ} {x : Node} (h : Specs.InLayer O i x)
    (hi : 1 ≤ i) : x ∉ O := by
  intro hx
  have := h.2 x hx
  rw [SimpleGraph.dist_self] at this
  omega

/-- `p` is **at most as far from the object** as `v`: `d(p, O) ≤ d(v, O)`, written
without the minimum: for every node `o` of the object there is a node `o'` of the
object with `d(o', p) ≤ d(o, v)`. -/
def CloserToObject (O : Set Node) (p v : Node) : Prop :=
  ∀ o ∈ O, ∃ o' ∈ O, lattice.dist o' p ≤ lattice.dist o v

/-- `CloserToObject` compares the layers. -/
theorem closerToObject_iff {O : Set Node} {p v : Node} {i j : ℕ}
    (hp : Specs.InLayer O i p) (hv : Specs.InLayer O j v) :
    CloserToObject O p v ↔ i ≤ j := by
  constructor
  · intro h
    obtain ⟨o, ho, hd⟩ := hv.1
    obtain ⟨o', ho', hd'⟩ := h o ho
    have := hp.2 o' ho'
    omega
  · intro hij o ho
    obtain ⟨o', ho', hd'⟩ := hp.1
    exact ⟨o', ho', by have := hv.2 o ho; omega⟩

/-- **Legal positions** ([Derakhshandeh2017Coating] §1.2 p.5; [Daymude2018Coating] §1.2
p.4): "min_{v ∈ V \ (V(P) ∪ V(O))} d(v, V(O)) ≥ max_{v ∈ V(P)} d(v, V(O))": every
particle node is at most as far from the object as every empty node outside it. -/
def LegalPositions (O P : Set Node) : Prop :=
  ∀ v, v ∉ P → v ∉ O → ∀ p ∈ P, CloserToObject O p v

/-- **A coating of the survey is legal**: if the object is nonempty, the positions of a
configuration coated at round `t` (`CoatsAt`) are legal. -/
theorem coatsAt_legal {O : Set Node} {t : ℕ} {S : ℕ → Set Node} (hO : O.Nonempty)
    (h : CoatsAt O t S) : LegalPositions O (S t) := by
  obtain ⟨ℓ, h1, h2⟩ := h
  intro v hv hvO p hp
  obtain ⟨j, hj1, hj2, hpj⟩ := h2 p hp
  obtain ⟨i, hvi⟩ := exists_inLayer hO v
  rw [closerToObject_iff hpj hvi]
  by_contra hlt
  have hi1 : 1 ≤ i := inLayer_pos hvi hvO
  exact hv (h1 v i hi1 (by omega) hvi)

/-- **Legal positions are a coating of the survey**: a finite set of particle nodes,
disjoint from a nonempty object, in legal positions, is coated (`CoatsAt`). -/
theorem legal_coatsAt {O : Set Node} {t : ℕ} {S : ℕ → Set Node} (hO : O.Nonempty)
    (hP : (S t).Finite) (hdisj : ∀ p ∈ S t, p ∉ O) (hL : LegalPositions O (S t)) :
    CoatsAt O t S := by
  have hl : ∀ x, ∃ i, Specs.InLayer O i x := exists_inLayer hO
  choose f hf using hl
  rcases (S t).eq_empty_or_nonempty with hE | hne
  · refine ⟨0, fun x i hi1 hi2 _ => by omega, ?_⟩
    intro x hx
    rw [hE] at hx
    exact absurd hx (Set.notMem_empty x)
  · have hne' : hP.toFinset.Nonempty := (Set.Finite.toFinset_nonempty hP).2 hne
    obtain ⟨pm, hpm, hmax⟩ := Finset.exists_max_image hP.toFinset f hne'
    rw [Set.Finite.mem_toFinset] at hpm
    have hJ : 1 ≤ f pm := inLayer_pos (hf pm) (hdisj pm hpm)
    refine ⟨f pm - 1, ?_, ?_⟩
    · intro x i hi1 hi2 hxi
      by_contra hx
      have hxO := inLayer_not_mem hxi hi1
      have hc := hL x hx hxO pm hpm
      rw [closerToObject_iff (hf pm) hxi] at hc
      omega
    · intro p hp
      have hle := hmax p ((Set.Finite.mem_toFinset hP).2 hp)
      exact ⟨f p, inLayer_pos (hf p) (hdisj p hp), by omega, hf p⟩

/-- All particles are **contracted**. -/
def AllContracted {ι : Type*} (c : ι → Amp) : Prop := ∀ i, (c i).contracted

/-- A **legal configuration** ([Derakhshandeh2017Coating] §1.2 p.5: "A configuration C
is legal if and only if all particles are contracted and" the distance condition
`LegalPositions` holds).  The particles of the papers never stand on the object; the
engine lets them (engine finding E7), so the reading also asks that they avoid it. -/
def LegalAt {ι : Type*} (O : Set Node) (c : ι → Amp) : Prop :=
  AllContracted c ∧ Disjoint (occupiedNodes c) O ∧ LegalPositions O (occupiedNodes c)

/-- The run is in a **stable legal configuration from round `T` on**: neither the
particles' states nor their positions change any more, and the configuration is legal. -/
def GoalUniversalStableAt {ι α : Type*} (O : Set Node) (state : ℕ → α)
    (shape : ℕ → ι → Amp) (T : ℕ) : Prop :=
  ∀ t ≥ T, state t = state T ∧ shape t = shape T ∧ LegalAt O (shape T)

/-- **The papers' goal of the variant `universal`** ([Derakhshandeh2017Coating] §1.2 p.5;
[Daymude2018Coating] §1.2 p.4): "An algorithm solves the universal coating problem if,
starting from any valid configuration, it reaches a stable legal configuration C ...
C is said to be stable if no particle in C ever performs a state change or movement".
`state` is the full configuration (memories included), `shape` the particles' bodies. -/
def GoalUniversalStable {ι α : Type*} (O : Set Node) (state : ℕ → α)
    (shape : ℕ → ι → Amp) : Prop :=
  ∃ T, GoalUniversalStableAt O state shape T

/-- The nodes occupied by finitely many particles are finitely many. -/
theorem occupiedNodes_finite {ι : Type*} [Finite ι] (c : ι → Amp) :
    (occupiedNodes c).Finite := by
  refine (Set.finite_iUnion fun i => (c i).occupied.finite_toSet).subset ?_
  rintro x ⟨i, hi⟩
  exact Set.mem_iUnion.2 ⟨i, Finset.mem_coe.2 hi⟩

/-- **The papers' goal implies the family's goal**: a stable legal configuration of
finitely many particles around a nonempty object is a coating (`Specs.Coats`). -/
theorem goalUniversalStable_coats {ι α : Type*} [Finite ι] {O : Set Node} {state : ℕ → α}
    {shape : ℕ → ι → Amp} (hO : O.Nonempty) (h : GoalUniversalStable O state shape) :
    Specs.Coats O (fun t => occupiedNodes (shape t)) := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨-, -, hL⟩ := hT T le_rfl
  obtain ⟨-, hdisj, hpos⟩ := hL
  exact (coats_iff_exists_coatsAt).2 ⟨T, legal_coatsAt hO (occupiedNodes_finite _)
    (fun p hp hpO => Set.disjoint_left.1 hdisj hp hpO) hpos⟩

/-- The **surface layer** of the object ([Derakhshandeh2017Coating] §1.2 p.4: "the set of
nodes in G_eqt neighboring O"), which is also the **external perimeter** `EP` of
[Navarra2023Coating] (Def. 1 p.7: "all the nodes adjacent to obj"): the layer `1`. -/
def ExternalPerimeter (O : Set Node) : Set Node := {x | Specs.InLayer O 1 x}

/-- The complement of the object is **`k`-connected**: removing fewer than `k` nodes
leaves it connected ([Derakhshandeh2017Coating] §1.2 p.4, item 4). -/
def KConnectedOutside (O : Set Node) (k : ℕ) : Prop :=
  ∀ X : Finset Node, X.card < k → ConnectedShape (Oᶜ \ (X : Set Node))

/-- **Valid instance of the variant `universal`** ([Derakhshandeh2017Coating] §1.2 p.4-5;
[Daymude2018Coating] §1.2 p.4, the same items): "1. The particles are all contracted and
start in an idle state.  2. The subgraphs of G_eqt induced by V(O) and V(P) ∪ V(O),
respectively, are connected ...  3. The subgraph of G_eqt induced by V_eqt \ V(O) is
connected, i.e., the object O does not contain any holes.  4. V_eqt \ V(O) is
2(⌈B/n⌉ + 1)-connected", with `B` the number of nodes of the surface layer and `n` the
number of particles.  The idle start is the program's one initial state; the object is
finite and nonempty, and the particles start off the object. -/
def ValidUniversal {ι : Type*} [Fintype ι] (O : Set Node) (init : ι → Amp) : Prop :=
  O.Finite ∧ O.Nonempty ∧ Disjoint (occupiedNodes init) O ∧ AllContracted init ∧
    ConnectedShape O ∧ ConnectedShape (occupiedNodes init ∪ O) ∧ ConnectedShape Oᶜ ∧
    KConnectedOutside O
      (2 * (((ExternalPerimeter O).ncard + Fintype.card ι - 1) / Fintype.card ι + 1))

/-- **Geodesic convexity** in the lattice: every node on a shortest path between two
nodes of the set is in the set.  [Navarra2023Coating] (p.4) asks for "a connected and
convex set of nodes" without defining convexity; this is the reading. -/
def GeodesicallyConvex (O : Set Node) : Prop :=
  ∀ a ∈ O, ∀ b ∈ O, ∀ x, lattice.dist a x + lattice.dist x b = lattice.dist a b → x ∈ O

/-- **Valid instance of the variant `silbot`** ([Navarra2023Coating] §2 p.4-7): "an
object occupying a connected and convex set of nodes"; "Initially ... particles are all
contracted and along with the object and possible holes, they constitute a connected set
of nodes"; Def. 2: "Given an initial configuration of n ≥ |EP| particles".  The object
is finite and nonempty, and the particles start off the object. -/
def ValidSilbot {ι : Type*} [Fintype ι] (O : Set Node) (init : ι → Amp) : Prop :=
  O.Finite ∧ O.Nonempty ∧ ConnectedShape O ∧ GeodesicallyConvex O ∧
    Disjoint (occupiedNodes init) O ∧ AllContracted init ∧
    ConnectedShape (occupiedNodes init ∪ O ∪ {x | IsHoleNode (occupiedNodes init ∪ O) x}) ∧
    (ExternalPerimeter O).ncard ≤ Fintype.card ι

/-- **No expansion** between two configurations: a contracted particle stays contracted. -/
def NoExpansion {ι : Type*} (a b : ι → Amp) : Prop :=
  ∀ i, (a i).contracted → (b i).contracted

/-- From round `T` on no expansion occurs, the configuration (particles plus object) is
simply connected and the external perimeter is fully occupied. -/
def GoalSilbotStableAt {ι : Type*} (O : Set Node) (shape : ℕ → ι → Amp) (T : ℕ) : Prop :=
  ∀ t ≥ T, NoExpansion (shape t) (shape (t + 1)) ∧
    SimplyConnectedShape (occupiedNodes (shape t) ∪ O) ∧
    ExternalPerimeter O ⊆ occupiedNodes (shape t)

/-- **The papers' goal of the variant `silbot`** ([Navarra2023Coating] Def. 2 p.7): "an
algorithm solves chcp if there exists a time t after which no expansion occurs and the
following conditions hold: i) the configuration is simply connected; ii) the external
perimeter EP is fully occupied by particles"; a configuration is simply connected if "the
subgraph of lattice G induced by the nodes occupied by particles plus the object is
simply connected" (p.7). -/
def GoalSilbotStable {ι : Type*} (O : Set Node) (shape : ℕ → ι → Amp) : Prop :=
  ∃ T, GoalSilbotStableAt O shape T

/-! ### Sanity of the papers' goals -/

/-- The six particles of the trivial instance, one on each node around the origin. -/
def ringShape : ZMod 6 → Amp := fun d => ⟨dirVec d, none⟩

/-- The ring occupies the first layer. -/
theorem occupiedNodes_ringShape : occupiedNodes ringShape = firstLayer := by
  ext x
  simp only [occupiedNodes, Set.mem_ofPred_eq, ringShape, Amp.occupied,
    Finset.mem_singleton]
  rw [mem_firstLayer_iff]

/-- The ring is legal around the one-node object. -/
theorem legalAt_ring : LegalAt singleNodeObject ringShape := by
  refine ⟨fun d => rfl, ?_, ?_⟩
  · rw [occupiedNodes_ringShape, Set.disjoint_left]
    intro x hx hxO
    have : x = (0, 0) := by simpa [singleNodeObject] using hxO
    exact origin_not_firstLayer (this ▸ hx)
  · rw [occupiedNodes_ringShape]
    intro v hv hvO p hp o ho
    have ho' : o = (0, 0) := by simpa [singleNodeObject] using ho
    have hne : (0, 0) ≠ v := fun h => hvO (by simp [singleNodeObject, ← h])
    refine ⟨(0, 0), by simp [singleNodeObject], ?_⟩
    rw [dist_origin_firstLayer p hp, ho']
    exact lattice_dist_pos hne

/-- **The papers' goal of the variant `universal` is satisfiable**: the ring standing
still is a stable legal configuration. -/
theorem goalUniversalStable_satisfiable :
    GoalUniversalStable singleNodeObject (fun _ => ()) (fun _ => ringShape) :=
  ⟨0, fun _ _ => ⟨rfl, rfl, legalAt_ring⟩⟩

/-- The east ray of a node outside the first layer that avoids the first layer avoids the
origin too. -/
theorem eastRay_ne_origin {x : Node} (hx0 : x ≠ (0, 0)) (h : ∀ k, eastRay x k ∉ firstLayer) :
    ∀ k, eastRay x k ≠ (0, 0) := by
  intro k hk
  cases k with
  | zero => exact hx0 (by simpa [eastRay] using hk)
  | succ k =>
    apply h k
    have he : eastRay x k = (-1, 0) := by
      simp only [eastRay, Prod.ext_iff] at hk ⊢
      push_cast at hk
      omega
    rw [he]
    exact firstLayer_dirVec 3

/-- The west ray of a node outside the first layer that avoids the first layer avoids the
origin too. -/
theorem westRay_ne_origin {x : Node} (hx0 : x ≠ (0, 0)) (h : ∀ k, westRay x k ∉ firstLayer) :
    ∀ k, westRay x k ≠ (0, 0) := by
  intro k hk
  cases k with
  | zero => exact hx0 (by simpa [westRay] using hk)
  | succ k =>
    apply h k
    have he : westRay x k = (1, 0) := by
      simp only [westRay, Prod.ext_iff] at hk ⊢
      push_cast at hk
      omega
    rw [he]
    exact firstLayer_dirVec 0

/-- **The ring and its object enclose no hole.** -/
theorem not_isHoleNode_ring (x : Node) : ¬ Matter.IsHoleNode (firstLayer ∪ singleNodeObject) x := by
  intro h
  rcases h with ⟨hx, hfin⟩
  have hx1 : x ∉ firstLayer := fun h' => hx (Or.inl h')
  have hx0 : x ≠ (0, 0) := fun h' => hx (Or.inr (by simp [singleNodeObject, h']))
  have hinf : (emptyComponent (firstLayer ∪ singleNodeObject) x).Infinite := by
    rcases exists_ray_free x hx1 hx0 with heast | hwest
    · have hS : ∀ k, eastRay x k ∉ firstLayer ∪ singleNodeObject := fun k h' =>
        h'.elim (heast k) (fun h0 => eastRay_ne_origin hx0 heast k (by simpa [singleNodeObject] using h0))
      have hsub : Set.range (eastRay x) ⊆ emptyComponent (firstLayer ∪ singleNodeObject) x := by
        rintro y ⟨k, rfl⟩
        refine ⟨hx, hS k, ?_⟩
        have h0 : eastRay x 0 = x := by simp [eastRay]
        have heq : (⟨x, hx⟩ : ((firstLayer ∪ singleNodeObject)ᶜ : Set Node)) =
            ⟨eastRay x 0, hS 0⟩ := Subtype.ext h0.symm
        rw [heq]
        exact ⟨(rayWalk (eastRay x) (eastRay_adj x) hS k).reverse⟩
      exact ((Set.infinite_range_iff (eastRay_injective x)).2 (inferInstance)).mono hsub
    · have hS : ∀ k, westRay x k ∉ firstLayer ∪ singleNodeObject := fun k h' =>
        h'.elim (hwest k) (fun h0 => westRay_ne_origin hx0 hwest k (by simpa [singleNodeObject] using h0))
      have hsub : Set.range (westRay x) ⊆ emptyComponent (firstLayer ∪ singleNodeObject) x := by
        rintro y ⟨k, rfl⟩
        refine ⟨hx, hS k, ?_⟩
        have h0 : westRay x 0 = x := by simp [westRay]
        have heq : (⟨x, hx⟩ : ((firstLayer ∪ singleNodeObject)ᶜ : Set Node)) =
            ⟨westRay x 0, hS 0⟩ := Subtype.ext h0.symm
        rw [heq]
        exact ⟨(rayWalk (westRay x) (westRay_adj x) hS k).reverse⟩
      exact ((Set.infinite_range_iff (westRay_injective x)).2 (inferInstance)).mono hsub
  exact hinf hfin

/-- **The ring and its object are connected**: every node of the ring neighbours the
object node. -/
theorem ring_connected : ConnectedShape (firstLayer ∪ singleNodeObject) := by
  have h0 : ((0, 0) : Node) ∈ firstLayer ∪ singleNodeObject := Or.inr rfl
  have hc : ∀ u : ↥(firstLayer ∪ singleNodeObject),
      (induced (firstLayer ∪ singleNodeObject)).Reachable u ⟨(0, 0), h0⟩ := by
    rintro ⟨u, hu | hu⟩
    · refine SimpleGraph.Adj.reachable ?_
      show (lattice.induce _).Adj _ _
      rw [SimpleGraph.induce_adj]
      exact hu.symm
    · have : u = (0, 0) := by simpa [singleNodeObject] using hu
      subst this
      exact SimpleGraph.Reachable.refl _
  have : Nonempty ↥(firstLayer ∪ singleNodeObject) := ⟨⟨(0, 0), h0⟩⟩
  exact ⟨fun u v => (hc u).trans (hc v).symm⟩

/-- **The papers' goal of the variant `silbot` is satisfiable**: the ring standing still
fills the external perimeter, and with the object it is simply connected. -/
theorem goalSilbotStable_satisfiable :
    GoalSilbotStable singleNodeObject (fun _ => ringShape) := by
  refine ⟨0, fun t _ => ⟨fun d h => h, ?_, ?_⟩⟩
  · rw [occupiedNodes_ringShape]
    exact ⟨ring_connected, not_isHoleNode_ring⟩
  · intro x hx
    rw [occupiedNodes_ringShape]
    exact SimpleGraph.dist_eq_one_iff_adj.mp ((inLayer_singleNode (i := 1) (x := x)).mp hx)

/-- One particle far from the object, standing still. -/
def farShape : Unit → Amp := fun _ => ⟨(2, 0), none⟩

/-- The far particle occupies the node `(2, 0)` only. -/
theorem occupiedNodes_farShape : occupiedNodes farShape = {(2, 0)} := by
  ext x
  simp [occupiedNodes, farShape, Amp.occupied]

/-- **The papers' goal of the variant `universal` is not trivial**: the far particle is
not in a legal position (the node `(1, 0)` is empty and closer to the object). -/
theorem goalUniversalStable_not_trivial :
    ¬ GoalUniversalStable singleNodeObject (fun _ => ()) (fun _ => farShape) := by
  rintro ⟨T, hT⟩
  obtain ⟨-, -, -, -, hL⟩ := hT T le_rfl
  rw [occupiedNodes_farShape] at hL
  have h1 : Specs.InLayer singleNodeObject 1 (1, 0) :=
    (inLayer_singleNode (i := 1) (x := (1, 0))).mpr (dist_origin_firstLayer _ oneInFirstLayer)
  have h2 : Specs.InLayer singleNodeObject 2 (2, 0) :=
    (inLayer_singleNode (i := 2) (x := (2, 0))).mpr dist_origin_two
  have hc := hL (1, 0) (by simp) (by simp [singleNodeObject]) (2, 0) (by simp)
  rw [closerToObject_iff h2 h1] at hc
  omega

/-- **The papers' goal of the variant `silbot` is not trivial**: the far particle leaves
the external perimeter empty. -/
theorem goalSilbotStable_not_trivial :
    ¬ GoalSilbotStable singleNodeObject (fun _ => farShape) := by
  rintro ⟨T, hT⟩
  obtain ⟨-, -, hEP⟩ := hT T le_rfl
  have h1 : (1, 0) ∈ ExternalPerimeter singleNodeObject :=
    (inLayer_singleNode (i := 1) (x := (1, 0))).mpr (dist_origin_firstLayer _ oneInFirstLayer)
  have := hEP h1
  rw [occupiedNodes_farShape] at this
  simp at this

end MobilityMatters.Survey.CoatingAmoebots
