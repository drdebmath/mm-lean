module

public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Proved
public import MobilityMatters.Theorems.RingObliviousHand
public import MobilityMatters.Theorems.RingCrash
public import MobilityMatters.Theorems.RingCrashTerminating
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingAsyncPerpetual
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingFsyncPerpetual
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingFsyncPerpetualCrash
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingFsyncStop
public import MobilityMatters.Formalization.Claims.ObliviousExploration.RingExclusivePerpetual

@[expose] public section

/-!
# The obligations of the survey's family `exploration-luminous`: the rings

`MobilityMatters.Formalization.Claims` states, for every variant of the survey's problem
*Exploration by luminous robots*, the results, the lower bounds, the optimality claims and the
open questions as propositions over a model of the family, each under the assumptions of its own
variant.  This file discharges some of them: the ones that the theorems of the library settle,
for the ring variants that those theorems model.

The theorems of the library that are used here are three:

* `MobilityMatters.Theorems.RingOblivious.Hand.no_perpetual_exploration`: three **oblivious** robots
  (no lights) cannot explore a ring perpetually under SSYNC, on any ring of at least ten nodes;
* `MobilityMatters.Theorems.RingCrash.no_perpetual_exploration`: `f + 2` **oblivious** robots
  cannot explore a ring perpetually under FSYNC when up to `f` of them may crash, on any ring of
  at least `10 (f + 2)` nodes;
* `MobilityMatters.Theorems.RingCrashTerminating.not_solves`: `f + 2` robots with lights cannot
  solve crash-tolerant **terminating** exploration, whatever the number of colours and the
  visibility, on all the large rings.

## The models

Five models are used, one per variant of the family that the theorems model: four of them are
defined here, and the fifth is the model `Proved.crashModel` of
`MobilityMatters.Formalization.Proved`, which is reused.  Each of them carries the **assumptions
of its variant**, so that an obligation of one variant can never be used for another.

| model | variant of the survey | the goal of the model |
|---|---|---|
| `obliviousAsyncPerpetualModel` | "Rings, ASYNC, perpetual, φ = 1" | perpetual exploration, by the oblivious algorithms |
| `fsyncPerpetualModel` | "Rings, FSYNC, perpetual, φ = 1" | perpetual exploration, by two oblivious robots |
| `Proved.crashModel` | "Rings, FSYNC, perpetual, up to `f` crashes" | perpetual exploration, by `f + 2` oblivious robots, with up to `f` crashes |
| `terminatingModel` | "Rings, FSYNC, terminating, φ = 1" | terminating exploration, by two robots with lights, without faults |
| `crashTerminatingModel` | "Rings, FSYNC, terminating, up to `f` crashes" | terminating exploration, by `f + 2` robots with lights, with up to `f` crashes |

The models of the first three variants are the models of the library: `RingOblivious.lean` (the
oblivious robots, with an adversary that chooses the activated robots and their orientations in
every round) and `RingCrash.lean` (the same robots, FSYNC, with crashes).  The models of the two
terminating variants are the model of `RingCrashTerminating.lean`: `k` robots with lights of `c`
colours on an anonymous, unoriented ring of `n` nodes, with visibility `φ = 1`, the algorithm
choosing the initial pattern, and at most `f` of the robots crashing.

## The shapes that the Framework does not have

Two of the theorems of the library are stated in a reading that the Framework's shapes do not
have, so three shapes are added here:

* `FailsOnLargeRings`: for every algorithm and every threshold `n₀`, there is an instance of size
  at least `n₀` in which the algorithm fails.  This is the shape of
  `RingCrashTerminating.not_solves`, and it is **weaker** than the Framework's `Needs`, which asks
  the algorithm to fail in *every* instance.
* `NeedsOnLargeRings`: the survey's lower bound in that reading.
* `ColourComplexityAtLeast`: the lower-bound half of the Framework's `ColourComplexityIs`, that
  is, the shape in which the lower-bound half of the survey's open question *with `f + 2` robots,
  how many colours are necessary?* is stated.

## The proof, in outline

1. **The oblivious ring, under SSYNC.**  Three oblivious robots cannot explore a ring
   perpetually (`RingOblivious.Hand.no_perpetual_exploration`); the goal of the model
   `obliviousAsyncPerpetualModel` is therefore never met, in any instance. The ASYNC-labelled
   proposition is discharged only in this SSYNC model (`oblivious_async_perpetual_answered`);
   this is not a formal source-level ASYNC transfer or a result about luminous algorithms.
2. **The oblivious ring, under FSYNC.**  Two oblivious robots (that is, one colour) cannot
   explore a ring of at least twenty nodes perpetually (`RingCrash.no_perpetual_exploration` with
   `f = 0`); this is the survey's lower bound "at least two colours" for the variant
   "Rings, FSYNC, perpetual, φ = 1" (`lb_colours_ring_fsync_perpetual_vacuous`).
3. **The crash-tolerant ring.**  The model `Proved.crashModel` is the model of the variant
   "Rings, FSYNC, perpetual, up to `f` crashes"; the colour complexity of that variant is at least
   two (`crash_colour_complexity_at_least_two_vacuous`), and the survey's claim that *one* colour suffices
   is refuted in it (`one_colour_does_not_suffice`).
4. **The terminating ring.**  Two robots cannot solve terminating exploration on all the large
   rings (`RingCrashTerminating.not_solves` with `f = 0`); this is the survey's lower bound "at
   least three agents" for the variant "Rings, FSYNC, terminating, φ = 1"
   (`lb_agents_ring_fsync_stop_vacuous`), and it also gives the lower bound "at least two colours"
   (`lb_colours_ring_fsync_stop_vacuous`).  With one crash allowed, three robots do not suffice either
   (`crash_terminating_answered`), which is the answer of the report
   `proof/crash-terminating.md` to the question left open at the end of [Ooshita2024Crash].

## The deviations from the survey's assumptions, and what is discharged

* The model `obliviousAsyncPerpetualModel` is the variant "Rings, ASYNC, perpetual, φ = 1"
  **restricted to the oblivious algorithms** — the algorithms with no lights.  This is the
  setting of the oblivious part of the survey's open question. The restricted algorithm class
  does not cover luminous algorithms, and the execution type is SSYNC despite the ASYNC label.
  No inclusion into a native ASYNC execution model is proved here.
* The model `fsyncPerpetualModel` is the variant "Rings, FSYNC, perpetual, φ = 1" restricted to
  **two robots** (the team of the survey's result for that variant) and to the **oblivious**
  algorithms.  The ring is required to have at least `20` nodes, the bound of the library's
  theorem.
* The model `terminatingModel` is the variant "Rings, FSYNC, terminating, φ = 1" restricted to
  **two robots**: the library's theorem covers two robots without faults, and three robots only
  with faults.  The survey's open question for that variant (the starts of three robots with
  `c ≥ 3` colours from which terminating exploration is solvable) is **not stated** in this
  model and reads OPEN, NOT STATED (hub task 250).  The theorem
  `open_ring_fsync_stop_answered_in_the_two_robot_sub_family` is the former generated statement
  written out, about two robots with at most two colours, and says nothing about that question;
  the crash-tolerant model does not discharge it either (its goal is *stronger* than the
  survey's).
* The survey's data has **no** variant with faults and a terminating goal: the crash-tolerant
  terminating task is the question that [Ooshita2024Crash] leaves open and that the report
  `proof/crash-terminating.md` answers.  The model `crashTerminatingModel` therefore carries the
  assumptions of the survey's variant "Rings, FSYNC, terminating, φ = 1" with the `faults` axis
  set to `crash`, and **no generated obligation has these assumptions**: the theorems over that
  model are stated in the shapes of the Framework, and they answer the question of
  [Ooshita2024Crash], which is not a question of the survey.
* The lower bounds of the terminating variants are discharged in the reading of
  `NeedsOnLargeRings`, which is the reading of the library's theorem.  The Framework's `Needs`
  is stronger — it asks the algorithm to fail in *every* instance, the small rings included.
  Since the audit of 24 Oct the generated lower bounds of the luminous family are the uniform
  `QuestionOn` (no algorithm with fewer robots, or colours, meets the goal in every instance it
  admits), which the library's theorem does give: `lb_agents_ring_fsync_stop_uniform_vacuous`.
* The library's theorems assume that the algorithm does **not** know `n` (the algorithm is the
  same on every ring) and that it starts from a **fixed pattern** on the line; the report
  `proof/crash-terminating.md` (§1) records that both are the model of [Ooshita2022Ring] and
  [Ooshita2024Crash].

What is discharged, exactly:

| survey obligation | Lean declaration | status |
|---|---|---|
| `Claims.exploration_luminous.open_ring_async_perpetual_exploration_luminous_0` (*can three oblivious robots explore a ring perpetually under SSYNC or ASYNC, or are two colours necessary?*) | `oblivious_async_perpetual_answered` | **proved only in the historical SSYNC model**; no native ASYNC bridge or luminous-algorithm result |
| `Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_async_perpetual_0` (at least 3 agents; uniform `QuestionOn` since 24 Oct) | `lb_agents_ring_async_perpetual_vacuous` | **proved, vacuously** (the goal is never met in any instance; the model fixes the team at three) |
| `Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_1` (at least 2 colours, for two robots; uniform `QuestionOn` since 24 Oct) | `lb_colours_ring_fsync_perpetual_vacuous` | **proved, vacuously** (one colour does not suffice on the rings of at least 20 nodes; no algorithm of the model meets the goal) |
| `Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_0` (at least 2 agents; uniform `QuestionOn` since 24 Oct) | `lb_agents_ring_fsync_perpetual_vacuous` | **proved, vacuously** (the model fixes the team at two) |
| `Claims.exploration_luminous.open_ring_fsync_perpetual_crash_exploration_luminous_0` (*with `f + 2` robots under FSYNC, how many colours are necessary?*) | `crash_colour_complexity_at_least_two_vacuous` | **partly**: the lower bound "at least two" is proved here in this file's model; since 12 Nov 2026 the generated question is stated for exactly three robots, and `Survey/ExplorationLuminous/RingCrashBridge.lean` (`crash_open_bounds`) proves `2 ≤ c ≤ 5` in the generated model; the exact value is open |
| `Claims.exploration_luminous.obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_1` (one colour suffices) | `one_colour_does_not_suffice` | **proved, in the negative**, in the model with `f + 2` robots; the survey's claim is about `6f + 3` robots and is **not** refuted (it is PROVED in the generated model since 12 Nov 2026, `RingCrashColors`) |
| `Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_fsync_stop_0` (at least 3 agents; uniform `QuestionOn` since 24 Oct) | `lb_agents_ring_fsync_stop_uniform_vacuous` (and `lb_agents_ring_fsync_stop_vacuous`, in the reading of `NeedsOnLargeRings`) | **proved, vacuously** (the model fixes the team at two and no algorithm of it meets the goal on all the large rings) |
| `Claims.exploration_luminous.obligation_lb_Datta2013Local_ring_fsync_stop_1` (at least 2 colours, for at most four robots; since 22 Nov 2026 over the programs with a towerless designated start and rings of at least eight nodes, hub task 250) | `lb_colours_ring_fsync_stop_vacuous` | **not discharged here**: the bound of [Datta2013Local] is about three or four oblivious robots, and the model has two; the reading of `NeedsOnLargeRings` is proved for two robots only. The generated row is proved over the generated model in `Survey/ExplorationLuminous/RingFsyncStopTowerless.lean` |
| the survey's open question of "Rings, FSYNC, terminating, φ = 1" (generated as `open_ring_fsync_stop_exploration_luminous_0` until 22 Nov 2026; not stated since, hub task 250) | `open_ring_fsync_stop_answered_in_the_two_robot_sub_family` (over the former statement, written out) | **not a result for the survey's question**: the model is restricted to two robots, so it cannot state the question (the starts of three robots with `c ≥ 3` colours, start by start); the row reads `OPEN, NOT STATED` |
| `Claims.oblivious_exploration.obligation_Blin2010Exclusive_ring_exclusive_perpetual_0` | `myopic_blin_claim_negated` (legacy alias `blin_claim_refuted`) | **STATED ONLY** as a source result: the local myopic negation is not a full-visibility protocol counterexample |
| the results of the variants (the algorithms that exist: two robots with two colours, three robots with two colours, `f + 2` robots with `3f + 2` colours, …) | — | **not discharged**: the library has no such algorithm |
| the optimality claims (`AgentComplexityIs`, `ColourComplexityIs`) | — | **not discharged**: their upper halves are the results above; only their lower halves are proved here |
| the variant "Rings, oblivious, FSYNC, terminating, φ = 1" and the grid and torus variants | — | **not discharged**: the library's ring theorems are about the models above |
-/

namespace MobilityMatters.Formalization.ObligationsRing

open MobilityMatters.Formalization

/-! ## The shapes that the Framework does not have -/

/-- **No algorithm meets the goal on all the large instances.**  For every algorithm of the model
and every threshold `n₀`, there is an instance of size at least `n₀` in which the algorithm fails
to meet the goal.

This is the shape in which the theorem `MobilityMatters.Theorems.RingCrashTerminating.not_solves`
is stated: no algorithm solves crash-tolerant terminating exploration *on all the large rings*,
that is, for every threshold there is a ring on which it fails.  The Framework's `Needs` is
stronger: it asks the algorithm to fail in *every* instance, the small rings included. -/
def FailsOnLargeRings (M : Model) : Prop :=
  ∀ alg : M.Algo, ∀ n₀ : ℕ, ∃ w : M.World, M.admits alg w ∧ M.size w ≥ n₀ ∧ ¬ M.Solves alg w

/-- **The survey's lower bound, in the reading of `FailsOnLargeRings`.**  No algorithm that uses
at most `a` agents, at most `c` colours and less than `b` of the measure `μ` meets the goal on
the large instances: for every such algorithm, and for every threshold `n₀`, there is an instance
of size at least `n₀` in which the algorithm fails.

The measure `μ` is read on the algorithm alone: the measures the survey's bounds are written in
(the number of agents, the number of colours) do not depend on the instance. -/
def NeedsOnLargeRings (M : Model) (a c : Bound M.World) (μ : M.Algo → ℕ) (b : ℕ) : Prop :=
  ∀ alg : M.Algo,
    Bound.holds a (fun _ => M.agents alg) → Bound.holds c (fun _ => M.colours alg) → μ alg < b →
    ∀ n₀ : ℕ, ∃ w : M.World, M.admits alg w ∧ M.size w ≥ n₀ ∧ ¬ M.Solves alg w

/-- **The colour complexity of a family is at least `c`.**  No algorithm that meets the goal in
every instance uses fewer than `c` colours.

This is the lower-bound half of the Framework's `ColourComplexityIs`, and the shape in which the
lower-bound half of the survey's open question *with `f + 2` robots under FSYNC, how many colours
are necessary for crash-tolerant perpetual ring exploration?* is stated. -/
def ColourComplexityAtLeast (M : Model) (c : ℕ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) → c ≤ M.colours alg

/-! ## The variant "Rings, ASYNC, perpetual, φ = 1": the oblivious robots

The model is the one of `MobilityMatters.Theorems.RingOblivious`: a ring of `n ≥ 10` nodes, three
robots with **no lights** (they are oblivious, they have no memory and no sense of direction), and
the adversary choosing, in every round, which robots move and how each of them is turned.  The
goal is perpetual exploration: every node is occupied infinitely often.

The variant is restricted to the oblivious algorithms, which is the setting of the survey's own
open question for it. -/

/-- **The model of the luminous ring family for the variant "Rings, ASYNC, perpetual, φ = 1",
restricted to the oblivious algorithms.**  A ring of `n ≥ 10` nodes with three robots that have
no lights; the adversary chooses the activated robots and their orientations in every round; the
goal is perpetual exploration.

The assumption labels are the survey's for this variant, but do not change the SSYNC execution
semantics or the restriction to oblivious robots. The measures fix three robots, one colour,
no memory, and no bound on the time.

**Why this model, and not the generated one.**  The generated model of this variant is
`MobilityMatters.Survey.ExplorationLuminous.Models.model_ring_async_perpetual`; it is the model
of the variant with the axes the survey records, and its team and its colours range over the
programs of the assembler.  It lacks the axis value **`memory = oblivious`** for this variant:
the variant records `memory = lights`, and the survey's question is about the *oblivious*
robots (`c = 1`), the value the survey records in the variants `ring-oblivious-fsync-stop` and
`ring-oblivious-async-stop` and nowhere else.  The model above restricts the algorithms to the
oblivious ones, which is the setting of the question, and the theorems of the library
(`RingOblivious.Hand.no_perpetual_exploration`) are stated over exactly these executions. -/
def obliviousAsyncPerpetualModel : Model where
  assumptions := Claims.exploration_luminous.assumptions_ring_async_perpetual
  World := Σ n : {m : ℕ // 10 ≤ m}, MobilityMatters.Theorems.RingOblivious.Config n.1
  Algo := MobilityMatters.Theorems.RingOblivious.Algo
  goal A w := ∀ e : MobilityMatters.Theorems.RingOblivious.Execution A w.2,
    MobilityMatters.Theorems.RingOblivious.ExploresPerpetually e
  Solves A w := ∀ e : MobilityMatters.Theorems.RingOblivious.Execution A w.2,
    MobilityMatters.Theorems.RingOblivious.ExploresPerpetually e
  team _ := 3
  size w := w.1.1
  edges w := w.1.1
  degree _ := 2
  agents _ := 3
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0

/-- **The assumptions of the model `obliviousAsyncPerpetualModel`**: the survey's, for the
variant "Rings, ASYNC, perpetual, φ = 1". -/
theorem obliviousAsyncPerpetualModel_assumptions :
    obliviousAsyncPerpetualModel.assumptions =
      [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"),
       ("memory", "lights"), ("network", "ring"), ("scheduler", "async")] := by
  rfl

/-- **No oblivious algorithm explores a ring perpetually**, in the model
`obliviousAsyncPerpetualModel`: on every ring of at least ten nodes, and for every starting
configuration, the adversary has a fair execution that never visits some node.

This delegates to `Proved.no_myopic_three_algorithm_solves`, the model-level corollary of the
canonical hand theorem. The two models have definitionally identical algorithm, world and
`Solves` types; their assumption labels and other metadata are not identified by this reuse. -/
theorem no_oblivious_algorithm_explores :
    ∀ alg : obliviousAsyncPerpetualModel.Algo, ∀ w : obliviousAsyncPerpetualModel.World,
      ¬ obliviousAsyncPerpetualModel.Solves alg w := by
  intro alg w
  exact Proved.no_myopic_three_algorithm_solves alg w

/-- **The ASYNC-labelled open-question proposition, discharged in the historical SSYNC model.**

The question is *can three oblivious robots (`c = 1`) with `φ = 1` explore a ring perpetually
under SSYNC or ASYNC, or are two colours necessary?*; it is stated in the `Question` shape of
the Framework, that is, as the statement that **no** algorithm with at most three agents and at
most two colours meets the goal in every instance.

In this restricted model, three oblivious robots cannot explore a ring perpetually. The
underlying result is `RingOblivious.Hand.no_perpetual_exploration`; the proposition as
instantiated here does not cover non-oblivious algorithms or a native ASYNC semantics.

**Scope.** This discharge is only in `obliviousAsyncPerpetualModel`, whose execution type is
SSYNC despite its historical ASYNC assumption labels. It does not formalize an inclusion into
an ASYNC execution model or establish the full survey claim. The model restricts algorithms to
oblivious robots and rings to at least ten nodes. -/
theorem oblivious_async_perpetual_answered :
    Claims.exploration_luminous.open_ring_async_perpetual_exploration_luminous_0
      obliviousAsyncPerpetualModel rfl := by
  intro h
  obtain ⟨A, _, _, _, _, _, hsol⟩ := h
  obtain ⟨w, hw, hnot⟩ : ∃ w : obliviousAsyncPerpetualModel.World,
      obliviousAsyncPerpetualModel.size w ≥ 0 ∧ ¬ obliviousAsyncPerpetualModel.Solves A w :=
    ⟨⟨⟨10, by decide⟩, fun _ => 0⟩, ⟨by simp, no_oblivious_algorithm_explores A _⟩⟩
  exact hnot (hsol w trivial)

/-- **The survey's lower bound on the number of agents, for the variant "Rings, ASYNC,
perpetual, φ = 1": at least three — discharged VACUOUSLY.**

The obligation is the uniform one since the audit of 24 Oct (`QuestionOn`): no algorithm that
uses at most two agents meets the goal in every instance it admits.

**The discharge is vacuous**, and the theorem is named `_vacuous` for that reason.  The model
`obliviousAsyncPerpetualModel` fixes the team at three robots, so the case of a smaller team is
empty in it, and no algorithm of the model meets the goal in any instance at all.  The *content*
of the bound is not empty — it is the theorem of the library
(`RingOblivious.Hand.no_perpetual_exploration`), that three oblivious robots cannot explore a ring
perpetually, which is `no_oblivious_algorithm_explores` above — but the *bound* is not
discharged in a model in which a smaller team exists, so the row of the obligation in
`verify/survey/exploration-luminous.md` reads `PROVED (VACUOUS)`. -/
theorem lb_agents_ring_async_perpetual_vacuous :
    Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_async_perpetual_0
      obliviousAsyncPerpetualModel rfl :=
  QuestionOn.of_never_solves no_oblivious_algorithm_explores

/-! ## The variant "Rings, FSYNC, perpetual, φ = 1": two robots, one colour

The model is the one of `MobilityMatters.Theorems.RingCrash`, with `f = 0`: a ring of `n ≥ 20`
nodes, two robots with **no lights**, FSYNC, and no crashes (the crash set is empty, since at most
zero robot may crash).  The goal is perpetual exploration. -/

/-- **The model of the luminous ring family for the variant "Rings, FSYNC, perpetual, φ = 1",
restricted to two oblivious robots.**  A ring of `n ≥ 20` nodes with two robots that have no
lights; FSYNC; the adversary chooses the orientation of each robot in every round; the goal is
perpetual exploration.

The assumptions are the survey's, for this variant.  The team is two robots, the team of the
survey's result for this variant; the robots have no lights, that is, they use a single colour.

**Why this model, and not the generated one.**  The generated model of this variant is
`MobilityMatters.Survey.ExplorationLuminous.Models.model_ring_fsync_perpetual`; it lacks the
axis value **`memory = oblivious`** for this variant (the variant records `memory = lights`, and
the theorem of the library is about the oblivious robots, with a single colour), and its
executions are the ones of the Look-Compute-Move engine of `Common/Round.lean`, not the ones of
`MobilityMatters.Theorems.RingCrash` on which `RingCrash.no_perpetual_exploration` is stated.
The model above is the one of the library, read as a model of the variant. -/
def fsyncPerpetualModel : Model where
  assumptions := Claims.exploration_luminous.assumptions_ring_fsync_perpetual
  World := Σ n : {m : ℕ // 20 ≤ m}, MobilityMatters.Theorems.RingCrash.Config n.1 0
  Algo := MobilityMatters.Theorems.RingOblivious.Algo
  goal A w := ∀ C : Finset (Fin 2), C.card ≤ 0 →
    ∀ e : MobilityMatters.Theorems.RingCrash.Execution A C w.2,
      MobilityMatters.Theorems.RingCrash.ExploresPerpetually e
  Solves A w := ∀ C : Finset (Fin 2), C.card ≤ 0 →
    ∀ e : MobilityMatters.Theorems.RingCrash.Execution A C w.2,
      MobilityMatters.Theorems.RingCrash.ExploresPerpetually e
  team _ := 2
  size w := w.1.1
  edges w := w.1.1
  degree _ := 2
  agents _ := 2
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0

/-- **The assumptions of the model `fsyncPerpetualModel`**: the survey's, for the variant
"Rings, FSYNC, perpetual, φ = 1". -/
theorem fsyncPerpetualModel_assumptions :
    fsyncPerpetualModel.assumptions =
      [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "perpetual"),
       ("memory", "lights"), ("network", "ring"), ("scheduler", "fsync")] := by
  rfl

/-- **No algorithm of two oblivious robots explores a ring perpetually**, in the model
`fsyncPerpetualModel`: on every ring of at least twenty nodes, and for every starting
configuration, the adversary has an FSYNC execution that never visits some node.

This is the theorem of the library (`RingCrash.no_perpetual_exploration`) with `f = 0`. -/
theorem no_fsync_perpetual_algorithm_solves (alg : fsyncPerpetualModel.Algo)
    (w : fsyncPerpetualModel.World) : ¬ fsyncPerpetualModel.Solves alg w := by
  intro hsol
  obtain ⟨⟨n, hn⟩, c₀⟩ := w
  obtain ⟨C, hC, e, hnot⟩ :=
    MobilityMatters.Theorems.RingCrash.no_perpetual_exploration 0 hn alg c₀
  exact hnot (hsol C hC e)

/-- **The survey's lower bound on the number of colours, for the variant "Rings, FSYNC,
perpetual, φ = 1": at least two — discharged VACUOUSLY.**

The obligation is the uniform one since the audit of 24 Oct (`QuestionOn`): no algorithm with
two robots and at most one colour meets the goal in every instance it admits.

**The discharge is vacuous**, and the theorem is named `_vacuous` for that reason: the
algorithms of the model use a single colour, and *no* algorithm of the model meets the goal in
any instance, so the bound holds for a reason that has nothing to do with the colours.

In the terms of the survey: **with two robots, one colour does not suffice** for perpetual
exploration of a ring under FSYNC; the bound of [Ooshita2022Ring] (Lemma 6).  That is the
*content* of the theorem `no_fsync_perpetual_algorithm_solves` above, which is not vacuous: it
is the impossibility of the library, read in the model.  The rings of the model have at least
twenty nodes, the bound of the library's theorem. -/
theorem lb_colours_ring_fsync_perpetual_vacuous :
    Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_1
      fsyncPerpetualModel rfl :=
  QuestionOn.of_never_solves no_fsync_perpetual_algorithm_solves

/-- **The survey's lower bound on the number of agents, for the variant "Rings, FSYNC,
perpetual, φ = 1": at least two.**

The obligation is the uniform one since the audit of 24 Oct (`QuestionOn`): no algorithm that
uses at most one agent meets the goal in every instance it admits.

**The discharge is vacuous**, and the theorem is named `_vacuous` for that reason: the model
fixes the team at two robots, so the case of a single robot is empty in it, and no algorithm of
the model meets the goal in any instance.  The content is the theorem
`no_fsync_perpetual_algorithm_solves` above. -/
theorem lb_agents_ring_fsync_perpetual_vacuous :
    Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_fsync_perpetual_0
      fsyncPerpetualModel rfl :=
  QuestionOn.of_never_solves no_fsync_perpetual_algorithm_solves

/-! ## The variant "Rings, FSYNC, perpetual, up to `f` crashes"

The model is `MobilityMatters.Formalization.Proved.crashModel`: a ring of `n ≥ 10 (f + 2)` nodes,
`f + 2` robots with **no lights**, of which up to `f` may crash (they stay where they are and are
seen like any robot), FSYNC, and the adversary choosing the orientations.  The goal is perpetual
exploration, in the presence of the crashes. -/

/-- **The colour complexity of the crash-tolerant perpetual ring family is at least two —
discharged VACUOUSLY.**

This is the lower-bound half of the survey's open question of the variant "Rings, FSYNC,
perpetual, up to `f` crashes" (*with `f + 2` robots under FSYNC, how many colours are necessary
for crash-tolerant perpetual ring exploration?*; the best algorithm uses `3f + 2` colours
[Ooshita2024Crash]).

The statement is that no algorithm that meets the goal in every instance uses fewer than two
colours; it is proved because no algorithm meets the goal in every instance at all (the theorem of
the library, `RingCrash.no_perpetual_exploration`).

**The discharge is vacuous**, and the theorem is named `_vacuous` for that reason: the model
`crashModel f` has one colour only, and no algorithm of it meets the goal in any instance, so
the bound holds for a reason that has nothing to do with the colours.  The non-vacuous form of
the same fact — no
algorithm with at most `f + 2` agents and at most one colour meets the goal, in any instance — is
`MobilityMatters.Formalization.Proved.crash_tolerant_ring_needs_two_colours`.

The upper half of the question, that the colour complexity *is* some `c`, is **not** discharged:
the library has no algorithm for the goal. -/
theorem crash_colour_complexity_at_least_two_vacuous (f : ℕ) :
    ColourComplexityAtLeast (MobilityMatters.Formalization.Proved.crashModel f) 2 := by
  intro alg hsol
  have hw : Σ n : {m : ℕ // 10 * (f + 2) ≤ m},
      MobilityMatters.Theorems.RingCrash.Config n.1 f :=
    ⟨⟨10 * (f + 2), by omega⟩, fun _ => 0⟩
  obtain ⟨⟨n, hn⟩, c₀⟩ := hw
  obtain ⟨C, hC, e, hnot⟩ :=
    MobilityMatters.Theorems.RingCrash.no_perpetual_exploration f hn alg c₀
  have hf : False := hnot (hsol ⟨⟨n, hn⟩, c₀⟩ trivial C hC e)
  exact hf.elim

/-- **With `f + 2` robots, one colour does not suffice for crash-tolerant perpetual ring
exploration.**

This refutes the survey's claim `Claims.exploration_luminous.obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_1`
(*one colour suffices*), **in the model with `f + 2` robots**.

**Fidelity.**  The survey's claim is about `6f + 3` robots, not `f + 2`; the claim is therefore
**not** refuted, and the trade-off it records (fewer colours cost more robots) is confirmed: with
only `f + 2` robots, one colour does not suffice. -/
theorem one_colour_does_not_suffice (f : ℕ) :
    ¬ Claims.exploration_luminous.obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_1
      (MobilityMatters.Formalization.Proved.crashModel f) rfl := by
  intro h
  obtain ⟨A, _, _, _, _, _, hsol⟩ := h
  have hw : Σ n : {m : ℕ // 10 * (f + 2) ≤ m},
      MobilityMatters.Theorems.RingCrash.Config n.1 f :=
    ⟨⟨10 * (f + 2), by omega⟩, fun _ => 0⟩
  obtain ⟨⟨n, hn⟩, c₀⟩ := hw
  obtain ⟨C, hC, e, hnot⟩ :=
    MobilityMatters.Theorems.RingCrash.no_perpetual_exploration f hn A c₀
  exact hnot (hsol ⟨⟨n, hn⟩, c₀⟩ trivial C hC e)

/-! ## Historical myopic negation with the exclusive-perpetual variant's labels

`Proved.ringModel` is not the full-visibility source model. See the 24 October refutation
audit: neither this negation nor the Bérard-shaped one is a source refutation. -/

/-- Negation of the Blin-shaped generated proposition **only in `Proved.ringModel`**.
This is a corollary of the shared myopic impossibility, not an algorithm-specific collision
execution for the published full-visibility protocol, nor a refutation of its corrected version. -/
theorem myopic_blin_claim_negated :
    ¬ Claims.oblivious_exploration.obligation_Blin2010Exclusive_ring_exclusive_perpetual_0
      MobilityMatters.Formalization.Proved.ringModel rfl := by
  intro h
  obtain ⟨A, C, ⟨w₀, ⟨-, hT⟩, -⟩, -, -, -, hsol⟩ := h
  exact Proved.no_myopic_three_algorithm_solves A ⟨⟨10, by decide⟩, fun _ => 0⟩
    (hsol _ ⟨⟨trivial, hT⟩, by decide⟩)

/-- Compatibility alias for `myopic_blin_claim_negated`. The historical name must not be
read as a refutation of the full-visibility source result; no independent credit is assigned. -/
alias blin_claim_refuted := myopic_blin_claim_negated

/-! ## The terminating variants

The model of `MobilityMatters.Theorems.RingCrashTerminating`: `k` robots with lights of `c`
colours on an anonymous, unoriented ring of `n` nodes, with visibility `φ = 1` and strong
multiplicity detection; the algorithm chooses the initial pattern (a fixed configuration on the
line, placed on the ring); at most `f` of the robots crash, they stay visible and look like
correct robots.

**Terminating exploration** means that every node is visited and that from some time on no
correct robot moves or changes colour.  The goal of the model below is the survey's: every
fault-free execution terminates, and every execution in which at most `f` robots crash visits
every node. -/

/-- **An algorithm for the terminating exploration of a ring.**  A team of `k` robots with lights
of `c` colours, the algorithm itself, and the initial pattern — the algorithm chooses the initial
configuration, as the survey's algorithms do.

The colours are a type `Fin c`: the measure `colours` of the model is the number `c` of them. -/
structure TerminatingAlgo (k : ℕ) where
  /-- The number of colours of the lights. -/
  colours : ℕ
  /-- The algorithm: from the robot's own colour and its view, a new colour and a move. -/
  algo : MobilityMatters.Theorems.RingCrashTerminating.Algo (Fin colours)
  /-- The initial pattern on the line, placed on the ring. -/
  pattern : MobilityMatters.Theorems.RingCrashTerminating.Config ℤ (Fin colours) k

/-- **The model of the luminous ring family for the variant "Rings, FSYNC, terminating, φ = 1",
restricted to two robots.**

A ring of `n` nodes with two robots with lights, of any number of colours, with visibility
`φ = 1`; the algorithm chooses the initial pattern; there are no faults.  The goal is terminating
exploration: every fault-free execution terminates and visits every node.

The instance of the model is the size of the ring; the degenerate ring of zero nodes is
harmless, the theorems being about the large rings.

The assumptions are the survey's, for this variant.

**Why this model, and not the generated one.**  The generated model of this variant is
`MobilityMatters.Survey.ExplorationLuminous.Models.model_ring_fsync_stop`; it lacks two things
the model above has: the **initial pattern** — in the generated model the program places its
robots itself (`GraphRobotProgram.initPos`), while the survey's algorithms of the *terminating*
variants choose the pattern and the theorems of the library are stated over the algorithms that
choose it — and the **executions** of `MobilityMatters.Theorems.RingCrashTerminating`, on which
`RingCrashTerminating.not_solves` is stated.  The axis values are the survey's, and they are the
ones of the variant; the model above is the one of the library, read as a model of the variant. -/
def terminatingModel : Model where
  assumptions := Claims.exploration_luminous.assumptions_ring_fsync_stop
  World := ℕ
  Algo := TerminatingAlgo 2
  goal A w := MobilityMatters.Theorems.RingCrashTerminating.Solves A.algo 1 0 w A.pattern
  Solves A w := MobilityMatters.Theorems.RingCrashTerminating.Solves A.algo 1 0 w A.pattern
  team _ := 2
  size w := w
  edges w := w
  degree _ := 2
  agents _ := 2
  colours A := A.colours
  bits _ _ := 0
  time _ _ := 0

/-- **The assumptions of the model `terminatingModel`**: the survey's, for the variant
"Rings, FSYNC, terminating, φ = 1". -/
theorem terminatingModel_assumptions :
    terminatingModel.assumptions =
      [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("goal", "terminating"),
       ("memory", "lights"), ("network", "ring"), ("scheduler", "fsync")] := by
  rfl

/-- **No algorithm with two robots solves terminating exploration on all the large rings**, in the
model `terminatingModel`.

This is the theorem of the library (`RingCrashTerminating.not_solves`) with `f = 0`, that is, the
case of no fault at all: whatever the number of colours, the algorithm fails on arbitrarily large
rings. -/
theorem terminating_fails_on_large_rings : FailsOnLargeRings terminatingModel := by
  intro alg n₀
  by_contra hcon
  have h1 : ∀ n : ℕ, n₀ ≤ n → terminatingModel.Solves alg n := by
    intro n hn
    by_contra hn'
    exact hcon ⟨n, trivial, hn, hn'⟩
  exact (MobilityMatters.Theorems.RingCrashTerminating.not_solves 0 1 alg.algo alg.pattern) ⟨n₀, h1⟩

/-- **The survey's lower bound on the number of agents, for the variant "Rings, FSYNC,
terminating, φ = 1": at least three — discharged VACUOUSLY.**

The bound is proved in the reading of `NeedsOnLargeRings`: no two-robot algorithm solves
terminating exploration on all the large rings, whatever the number of colours.

**The discharge is vacuous**, and the theorem is named `_vacuous` for that reason: the model
`terminatingModel` fixes the team at two robots, so the case of a smaller team is empty in it,
and no algorithm of the model solves the goal on any ring.

**Fidelity.**  Until the audit of 24 Oct the generated obligation
`Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_fsync_stop_0` had the shape of
the Framework's `Needs`, which asks the algorithm to fail in *every* instance, the small rings
included, and the library's theorem says only that it fails on arbitrarily large rings.  It is
now the uniform `QuestionOn`, discharged (vacuously) below by
`lb_agents_ring_fsync_stop_uniform_vacuous`.  The precondition of the survey's bound (*two
robots, any number of colours*, [Ooshita2022Ring], Theorem 8) is the one of the theorem. -/
theorem lb_agents_ring_fsync_stop_vacuous :
    NeedsOnLargeRings terminatingModel (Bound.atMost (fun _ => 3)) Bound.finite
      (fun alg => (terminatingModel).agents alg) 3 := by
  intro alg hag hcol hlt n₀
  obtain ⟨w, hw, hnot⟩ := terminating_fails_on_large_rings alg n₀
  exact ⟨w, hw, hnot⟩

/-- **The survey's lower bound on the number of agents, for the variant "Rings, FSYNC,
terminating, φ = 1": at least three — the generated obligation, discharged VACUOUSLY.**

Since the audit of 24 Oct the generated obligation is the uniform one (`QuestionOn`): no
algorithm with at most two robots meets the goal in every ring it admits.  That is what the
library's theorem says (`terminating_fails_on_large_rings`: every two-robot algorithm, whatever
its colours, fails on some ring).

**The discharge is vacuous**, and the theorem is named `_vacuous` for that reason: the model
`terminatingModel` fixes the team at two robots and no algorithm of it is shown to meet the goal
in an instance, so the smaller values exist but the model is not shown to be non-degenerate. -/
theorem lb_agents_ring_fsync_stop_uniform_vacuous :
    Claims.exploration_luminous.obligation_lb_Ooshita2022Ring_ring_fsync_stop_0
      terminatingModel rfl := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  obtain ⟨w, -, -, hnot⟩ := terminating_fails_on_large_rings alg 0
  exact hnot (hall w trivial trivial)

/-- **The survey's lower bound on the number of colours, for the variant "Rings, FSYNC,
terminating, φ = 1": at least two — discharged VACUOUSLY.**

The bound is proved in the reading of `NeedsOnLargeRings`: no algorithm with at most two colours
— in particular, no algorithm with a single colour — solves terminating exploration on all the
large rings.

**The discharge is vacuous**, and the theorem is named `_vacuous` for that reason: no algorithm
of the model solves the goal on any ring, so the bound holds for a reason that has nothing to do
with the colours.

**Fidelity.**  The generated obligation
`Claims.exploration_luminous.obligation_lb_Datta2013Local_ring_fsync_stop_1` is **not** discharged
here: since the audit of 24 Oct it is the uniform bound for the team of its precondition (three or
four oblivious robots; at most four in the obligation), and the model has two robots.  (Since
22 Nov 2026 the row is stated over towerless starts and proved over the generated model,
`Survey/ExplorationLuminous/RingFsyncStopTowerless.lean`.) -/
theorem lb_colours_ring_fsync_stop_vacuous :
    NeedsOnLargeRings terminatingModel (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2))
      (fun alg => (terminatingModel).colours alg) 2 := by
  intro alg hag hcol hlt n₀
  obtain ⟨w, hw, hnot⟩ := terminating_fails_on_large_rings alg n₀
  exact ⟨w, hw, hnot⟩

/-- **No two-robot algorithm of `terminatingModel` (at most two colours) solves terminating
exploration on every ring.**

What the theorem proves: the `Question` shape of the Framework,
`Question terminatingModel (atMost 3) (atMost 2) finite finite`, holds, that is, **no** algorithm
of `terminatingModel` with at most three robots and at most two colours meets the goal on every
instance (every ring size).  Since every algorithm of `terminatingModel` has exactly two robots,
this is the fault-free case `f = 0` of `RingCrashTerminating.not_solves`
(`terminating_fails_on_large_rings`) and nothing more.

**Relation to the survey.**  The statement is the former generated
`open_ring_fsync_stop_exploration_luminous_0`, written out here; that declaration is no longer
generated (hub task 250, 22 Nov 2026).  The survey's question of the variant "Rings, FSYNC,
terminating, φ = 1" is: *Characterise the initial configurations of three robots with c ≥ 3
colours from which terminating exploration of a ring is solvable under FSYNC with φ = 1*
(`data/problems/exploration/exploration-luminous.json`).  It asks for solvability start by start,
for three robots with at least three colours; this theorem is about two robots and at most two
colours and says nothing about that question.  The question is OPEN, NOT STATED in
`verify/survey/exploration-luminous.md`; the necessity direction of a characterisation (separated
starts, `n ≥ 9`) is `Theorems.RingStarts.not_solvable_separated`, in that file's own model. -/
theorem open_ring_fsync_stop_answered_in_the_two_robot_sub_family :
    Question terminatingModel (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2))
      Bound.finite Bound.finite := by
  intro h
  obtain ⟨A, _, _, _, _, _, hsol⟩ := h
  obtain ⟨w, _, _, hnot⟩ := terminating_fails_on_large_rings A 0
  exact hnot (hsol w trivial)

/-! ## The crash-tolerant terminating exploration of a ring -/

/-- **The model of the crash-tolerant terminating exploration of a ring.**  A ring of `n` nodes
with `f + 2` robots with lights, of any number of colours, with visibility `φ = 1`; the algorithm
chooses the initial pattern; at most `f` of the robots crash.  The goal is crash-tolerant
terminating exploration: every fault-free execution terminates, and every execution in which at
most `f` robots crash visits every node.

The instance of the model is the size of the ring; the degenerate ring of zero nodes is
harmless, the theorems being about the large rings.

**Fidelity.**  The survey's data has **no** variant with faults and a terminating goal: this
task is the question left open at the end of [Ooshita2024Crash] (*what is the minimum number of
robots and colours to achieve terminating exploration?*) and answered in the report
`proof/crash-terminating.md`.  The assumptions of the model are therefore the survey's, for the
variant "Rings, FSYNC, terminating, φ = 1", with the `faults` axis set to `crash`; **no
generated obligation of `Claims` has these assumptions**, and the theorems over this model are
stated in the shapes of the Framework.

**Why this model, and not the generated one.**  The axis value the generated models lack is
exactly this one: **no variant of the survey has `faults = crash` together with the goal
`terminating`**, so no `MobilityMatters/Survey/ExplorationLuminous/Models.lean` has a model of
it.  (The generated model of the variant "Rings, FSYNC, perpetual, up to `f` crashes" is
`model_ring_fsync_perpetual_crash`, and its goal is the *perpetual* one.)  The model above adds
the crash set and the initial pattern, as the question of [Ooshita2024Crash] needs them. -/
def crashTerminatingModel (f : ℕ) : Model where
  assumptions := (Claims.exploration_luminous.assumptions_ring_fsync_stop.map fun p =>
    if p.1 = "faults" then ("faults", "crash") else p)
  World := ℕ
  Algo := TerminatingAlgo (f + 2)
  goal A w := MobilityMatters.Theorems.RingCrashTerminating.Solves A.algo 1 f w A.pattern
  Solves A w := MobilityMatters.Theorems.RingCrashTerminating.Solves A.algo 1 f w A.pattern
  team _ := f + 2
  size w := w
  edges w := w
  degree _ := 2
  agents _ := f + 2
  colours A := A.colours
  bits _ _ := 0
  time _ _ := 0

/-- **The assumptions of the model `crashTerminatingModel`**: the survey's, for the variant
"Rings, FSYNC, terminating, φ = 1", with the `faults` axis set to `crash`.  This is the variant
"Rings, FSYNC, terminating, up to `f` crashes", which the survey's data does not record: it is
the question left open at the end of [Ooshita2024Crash]. -/
theorem crashTerminatingModel_assumptions (f : ℕ) :
    (crashTerminatingModel f).assumptions =
      [("direction", "undirected"), ("dynamics", "static"), ("faults", "crash"), ("goal", "terminating"),
       ("memory", "lights"), ("network", "ring"), ("scheduler", "fsync")] := by
  rfl

/-- **`f + 2` robots do not solve crash-tolerant terminating exploration of a ring**, in the
model `crashTerminatingModel`: for every algorithm, and for every threshold `n₀`, there is a
ring of at least `n₀` nodes on which the algorithm fails, whatever the number of colours and
whatever the initial pattern.

This is the theorem of the library (`RingCrashTerminating.not_solves`), the main theorem of the
report `proof/crash-terminating.md` (Theorem A): the additional robot of [Ooshita2024Crash] is
necessary, for every `f`. -/
theorem crash_terminating_fails_on_large_rings (f : ℕ) :
    FailsOnLargeRings (crashTerminatingModel f) := by
  intro alg n₀
  by_contra hcon
  have h1 : ∀ n : ℕ, n₀ ≤ n → (crashTerminatingModel f).Solves alg n := by
    intro n hn
    by_contra hn'
    exact hcon ⟨n, trivial, hn, hn'⟩
  exact (MobilityMatters.Theorems.RingCrashTerminating.not_solves f 1 alg.algo alg.pattern) ⟨n₀, h1⟩

/-- **Three robots with two colours do not solve crash-tolerant terminating exploration of a
ring**, in the model `crashTerminatingModel 1`.

The statement is the `Question` shape of the Framework, that is, the negation of the survey's
claim that some algorithm with at most three agents and at most two colours meets the goal in
every instance.

**Fidelity.**  The goal of the model is **stronger** than the survey's goal of the variant
"Rings, FSYNC, terminating, φ = 1", which records no fault: the exploration must also survive a
crash.  The theorem therefore does not by itself refute the survey's fault-free claim; it
refutes its crash-tolerant reading, which is the question of [Ooshita2024Crash] and the answer
of the report `proof/crash-terminating.md`.  The number of robots of the model is `f + 2 = 3`,
the team of the survey's claim. -/
theorem crash_terminating_answered :
    Question (crashTerminatingModel 1) (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 2))
      Bound.finite Bound.finite := by
  intro h
  obtain ⟨A, _, _, _, _, _, hsol⟩ := h
  obtain ⟨w, _, _, hnot⟩ := crash_terminating_fails_on_large_rings 1 A 0
  exact hnot (hsol w trivial)

end MobilityMatters.Formalization.ObligationsRing
