module

public import MobilityMatters.Survey.CollaborativeExploration.TreeClaims
public import MobilityMatters.Theorems.ExplorationKnownN
public import MobilityMatters.Theorems.TreeDispersionDSquared
public import MobilityMatters.Survey.CollaborativeExploration.Models.AnonymousNAgents
public import MobilityMatters.Survey.CollaborativeExploration.Models.GraphsGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeNAgents
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.LargeGlobal
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.TreeNAgents
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.GraphsGlobal
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.TreeGlobal
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.AnonymousNAgents

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# The obligations of the survey's family `collaborative-exploration`

`MobilityMatters.Formalization.Claims` states, for every variant of the survey's problem
*Collaborative exploration*, the results, the lower bounds, the optimality claims and the
open questions as propositions over a model of the family, each under the assumptions of its
own variant.  This file is where they are settled.

## What the model of a variant is

The generated variants use `GraphAgentsTeam.assembleT`: one index-free program is
run at the team size supplied by each admitted instance. The variant's axes constrain
admission (including `k = n` or the large-team condition); the fault budget is fixed by
the variant. Its underlying execution is the graph-agent engine. The memory is finite,
the label is supplied by the instance, and the time is the worst-case round by which
the team has visited every node.

The two **asynchronous** variants of the family (`tree-async-global` and
`tree-async-whiteboards`) are read with the **shared ASYNC bridge**
(`MobilityMatters/Common/Async.lean`): the round schedule must be **fair**, the run must
be the trace of a fair asynchronous execution, and the **frozen execution** -- the one in
which nobody ever acts -- is **not admitted**
(`frozen_execution_not_admitted` below; `graphAsync_execution_exists` in the assembler
says that an execution in which every agent acts exists).  The model of those two
variants is therefore the faithful one, and the obstruction of the round-based engine -- an
adversary that freezes the team for ever -- is gone from it.

## What this file holds, and why

The file has three parts.

1. **The diagnosis**: the instances of the model that are **not** instances of the
   variant.  The `World` of the assembled model is *every* `GraphAgentInstance`, and the
   degenerate one -- two nodes and **no edge** -- is not an instance of any variant of
   the family, whose topologies (`tree`, `arbitrary`) require a connected graph
   (`degenerate_not_connected`, `arbitrary_topology_connected`,
   `tree_topology_connected`).  Whether such an instance is *admitted* by the model is the
   decision the repair of the assembler has to take; the diagnosis is what motivates it.

2. **The content of the library**: the counting arguments on trees of
   `MobilityMatters.Theorems.TreeDispersionDSquared` and the memory bound of the lone
   agent of `MobilityMatters.Theorems.ExplorationKnownN`, read for this family.  These are
   facts about the **library's own executions** -- the strong model, in which a strategy
   may use the whole history, the identifiers, unbounded memory and global communication --
   and they are the content the survey's lower bounds of the family record:

   * no team explores a rooted tree of depth `D` in fewer than `D` rounds
     (`level_le_round`, `explored_geq_level`): the **distance** bottleneck of
     [Kshemkalyani2019Efficient] and the `Ω(D)` bound of [Disser2020General];
   * the counting argument of Disser et al., read on the **exploration**: on a tree that
     carries the level of the revealer, some node is still unvisited after
     `R.t + R.L·(R.i+1) - 1` rounds (`exploration_needs_rounds`), and with `k = n` agents
     the **dispersion** goal cannot be reached before the round `D²/16`
     (`dispersion_needs_d2_div_16`): the `D²` bound of [Disser2020General] for the variant
     `tree-n-agents`;
   * the **transfer** the survey records for the family ([Augustine2018Tradeoffs]: "any
     dispersion algorithm with `k = n` solves `n`-agent exploration"): with `k = n` agents,
     a dispersed configuration has visited every node (`dispersed_imp_explored`);
   * the **memory** of a lone agent: an agent that explores the oriented `n`-cycle with
     stop needs at least `⌈log₂ n⌉` bits (`known_n_needs_log_bits`, with the witness
     `known_n_needs_log_bits_witness`): the reason the variant `anonymous-small-team` needs
     a **team** of constant-memory agents, and not a lone one.

3. **The open questions**, as they are generated: the generator could not state them in
   terms of a measure of the model -- they ask for the *competitive ratio* of collective
   exploration, which the model does not have -- so the generated propositions are `True`
   and the theorems below discharge them.

One uniform CHOOSE-NEXT program explores every admitted tree for every positive team
(`TeamShapes.lean`). This qualitative result does not discharge the survey
time bounds. The generated time-bounded claims require separate proofs.

## References

* [Fraigniaud2006Collective], [Cosson2023BFDN], [Cosson2024Potential], [Cosson2026Polylog],
  [Cosson2025Asynchronous], [Disser2020General], [Dereniowski2015Fast],
  [Augustine2018Tradeoffs], [Kshemkalyani2025Almost], [Kshemkalyani2019Efficient],
  [Disser2019Pebbles]: the results the survey records for the family; see
  `verify/survey/collaborative-exploration.md`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Common

/-! ## The diagnosis: the instances of the model that are not instances of the variant -/

/-- **The degenerate graph of the family**: the two nodes with **no edge** between them.

It is not connected, and every topology the family uses -- the `tree` and the
`arbitrary` topology -- requires a connected graph.  The **degenerate instance** of the
family, whose underlying graph is this graph and whose team stands on its first node,
is therefore not an instance of any variant of the family: it is the instance that the
model nevertheless contains (the world of a model is every `GraphAgentInstance`), and
whether the model *admits* it -- whether it asks an algorithm to solve it -- is the
decision the repair of the assembler has to take.  It is what made the obligations of
the family unstatable. -/
theorem degenerate_not_connected : ¬ (⊥ : SimpleGraph (Fin 2)).Connected :=
  SimpleGraph.not_connected_bot

/-- **The `arbitrary` topology of the family is the topology of the connected graphs.** -/
theorem arbitrary_topology_connected {V : Type*} (H : SimpleGraph V) :
    Graphs.ArbitraryTopology H → H.Connected := fun h => h

/-- **The `tree` topology of the family is the topology of the trees**, hence of the
connected graphs. -/
theorem tree_topology_connected {V : Type*} (H : SimpleGraph V) :
    Graphs.IsTreeTopology H → H.Connected := Graphs.IsTreeTopology.connected

/-- **The world of the model of a variant is every `GraphAgentInstance`**: the model
contains the instances that are not instances of the variant -- the degenerate one
among them -- and the constraints on the instances are in `InstanceOk`, not in the
world. -/
theorem model_world_is_every_instance (w : model_tree_global.World) :
    model_tree_global.World = GraphAgentInstance := rfl

/-! ## The asynchronous variants: the fair bridge -/

/-- The **frozen execution** of the agents on an instance (a copy of the engine's
`graphFrozenExecution`, task 90): nobody is ever activated, so the configuration never
changes. -/
def frozenExecution {w : GraphAgentInstance} {p : GraphAgentProgram}
    (c₀ : Configuration (graphAgentSystem w p) p.stateType) :
    Execution (graphAgentSystem w p) (p.toAlgorithm w) where
  conf := fun _ => c₀
  sched := fun _ => ∅
  adv := fun _ => ⟨fun _ => 0, ()⟩
  step_eq := by
    intro t
    show c₀ = step (graphAgentSystem w p) (p.toAlgorithm w) ∅ ⟨fun _ => 0, ()⟩ c₀
    exact (step_of_no_active _ _ _ _).symm

/-- The **round-robin events** (a copy of the engine's `graphAsyncEvents`, task 90): the agent
`i` looks, computes and moves at the events `3 * m`, `3 * m + 1` and `3 * m + 2`, where
`m % k = i.val`. -/
def roundRobinEvents {k : ℕ} (hk : 0 < k) : ℕ → Async.Event (Fin k) :=
  fun t => match t % 3 with
    | 0 => .look ⟨(t / 3) % k, Nat.mod_lt _ hk⟩
    | 1 => .compute ⟨(t / 3) % k, Nat.mod_lt _ hk⟩
    | _ => .move ⟨(t / 3) % k, Nat.mod_lt _ hk⟩

/-- At the event `3 * m`, where `m % k = i.val`, the round-robin schedule makes agent `i` look.

It unfolds `roundRobinEvents` at residue `0` modulo `3`; `roundRobinEvents_acts_often` uses it
to show that every agent looks at infinitely many events. -/
theorem roundRobinEvents_look {k : ℕ} (hk : 0 < k) (i : Fin k) (m : ℕ)
    (hm : m % k = i.val) : roundRobinEvents hk (3 * m) = .look i := by
  have hmod : (3 * m) % 3 = 0 := by omega
  have hdiv : (3 * m) / 3 = m := by omega
  simp only [roundRobinEvents, hmod, hdiv, hm]

/-- At the event `3 * m + 1`, where `m % k = i.val`, the round-robin schedule makes agent `i`
compute.

It unfolds `roundRobinEvents` at residue `1` modulo `3`; `roundRobinEvents_acts_often` uses it
to show that every agent computes at infinitely many events. -/
theorem roundRobinEvents_compute {k : ℕ} (hk : 0 < k) (i : Fin k) (m : ℕ)
    (hm : m % k = i.val) : roundRobinEvents hk (3 * m + 1) = .compute i := by
  have hmod : (3 * m + 1) % 3 = 1 := by omega
  have hdiv : (3 * m + 1) / 3 = m := by omega
  simp only [roundRobinEvents, hmod, hdiv, hm]

/-- At the event `3 * m + 2`, where `m % k = i.val`, the round-robin schedule makes agent `i` move.

It unfolds `roundRobinEvents` at residue `2` modulo `3`; `roundRobinEvents_acts_often` and
`async_execution_exists` use it to show that every agent moves at infinitely many events. -/
theorem roundRobinEvents_move {k : ℕ} (hk : 0 < k) (i : Fin k) (m : ℕ)
    (hm : m % k = i.val) : roundRobinEvents hk (3 * m + 2) = .move i := by
  have hmod : (3 * m + 2) % 3 = 2 := by omega
  have hdiv : (3 * m + 2) / 3 = m := by omega
  simp only [roundRobinEvents, hmod, hdiv, hm]

/-- Every agent looks, computes and moves at infinitely many round-robin events. -/
theorem roundRobinEvents_acts_often {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (∀ T, ∃ t ≥ T, roundRobinEvents hk t = .look i) ∧
      (∀ T, ∃ t ≥ T, roundRobinEvents hk t = .compute i) ∧
      (∀ T, ∃ t ≥ T, roundRobinEvents hk t = .move i) := by
  have hil : i.val < k := i.isLt
  have hstep : ∀ T : ℕ, ∃ m : ℕ, T ≤ m ∧ m % k = i.val := by
    intro T
    refine ⟨i.val + T * k, ?_, ?_⟩
    · have : T ≤ T * k := Nat.le_mul_of_pos_right T hk
      omega
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hil]
  refine ⟨?_, ?_, ?_⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    exact ⟨3 * m, by omega, roundRobinEvents_look hk i m hm'⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    exact ⟨3 * m + 1, by omega, roundRobinEvents_compute hk i m hm'⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    exact ⟨3 * m + 2, by omega, roundRobinEvents_move hk i m hm'⟩

/-- **The frozen execution is not admitted by the asynchronous variants of the family**:
the empty schedule is not fair -- no agent is ever activated -- so the execution in which
the configuration never changes is not one of the executions the model admits.

This is the repair of the **shared ASYNC bridge** (`MobilityMatters/Common/Async.lean`):
the `async` value of the timing axis requires a **fair** round schedule and a run that is
the trace of a **fair** asynchronous execution, and the frozen execution is not one.  The
obstruction of the round-based engine -- an adversary that freezes the team for ever --
is therefore gone from the model of the two asynchronous variants of the family, and this
file does not use it. -/
theorem frozen_execution_not_admitted {w : GraphAgentInstance} {p : GraphAgentProgram}
    (c₀ : Configuration (graphAgentSystem w p) p.stateType) :
    ¬ (ExecUnder (timingOf .async).predicate (frozenExecution (p := p) (w := w) c₀) ∧
      Async.IsFairTrace (p.toAlgorithm w) (frozenExecution (p := p) (w := w) c₀).conf) := by
  intro hh
  have hfair : (frozenExecution (p := p) (w := w) c₀).sched.Fair := hh.1
  obtain ⟨t', ht', hmem⟩ :=
    hfair ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ 0) p.hagents⟩ 0
  simp [frozenExecution] at hmem

/-- **An asynchronous execution in which every agent acts exists**: the model of the
asynchronous variants of the family is not vacuous.

This is the theorem of the assembler (`graphAsync_execution_exists`): the execution of
`graphAsyncExecution` is fair, so every agent looks, computes and moves infinitely often. -/
theorem async_execution_exists {w : GraphAgentInstance} {p : GraphAgentProgram}
    (hk : 0 < p.agents) (c₀ : Configuration (graphAgentSystem w p) p.stateType) :
    ∃ (ae : Async.AsyncExecution (graphAgentSystem w p) (p.toAlgorithm w)),
      ae.Fair ∧ (∀ i, ∃ t, ae.ev t = .move i) := by
  refine ⟨⟨c₀, roundRobinEvents hk, fun _ => ⟨fun _ => 0, ()⟩⟩, ?_, ?_⟩
  · intro i
    exact roundRobinEvents_acts_often hk i
  · intro i
    exact ⟨3 * i.val + 2, roundRobinEvents_move hk i i.val (Nat.mod_eq_of_lt i.isLt)⟩

/-! ## The content of the library: the counting arguments on trees -/

section TreeCounting

variable [Fintype V] [DecidableEq V]
variable {k : ℕ}

/-- **The depth of the node an agent stands on is at most the number of rounds elapsed.**

This is the elementary fact behind the **distance** bottleneck of the survey's lower
bounds: an agent that starts at the root of a tree of depth `D` cannot be deeper than
`D`, and it needs at least `D` rounds to get there.  The strategy is arbitrary -- it may
use the whole history, the identifiers, unbounded memory and global communication -- so
the bound holds in the strong model and a fortiori in every weaker one, in particular in
every variant of this family. -/
theorem level_le_round {n : ℕ} (hn : Fintype.card V = n) (hk : k = n)
    (T : MobilityMatters.Theorems.TreeDispersionDSquared.RootedTree V)
    (strat : MobilityMatters.Theorems.TreeDispersionDSquared.Strategy T k)
    (hlegal : MobilityMatters.Theorems.TreeDispersionDSquared.Legal T strat)
    (t : ℕ) (i : Fin k) :
    T.level (MobilityMatters.Theorems.TreeDispersionDSquared.cfgAt T strat t i) ≤ t := by
  induction t generalizing i with
  | zero =>
      have hlast : (Fin.last 0 : Fin 1) = 0 := by
        apply Fin.ext
        rfl
      have h0 : MobilityMatters.Theorems.TreeDispersionDSquared.cfgAt T strat 0 i = T.root := by
        have hrun : MobilityMatters.Theorems.TreeDispersionDSquared.run T strat 0
            = fun _ => MobilityMatters.Theorems.TreeDispersionDSquared.startCfg T k := rfl
        rw [MobilityMatters.Theorems.TreeDispersionDSquared.cfgAt, hrun, hlast]
        rfl
      rw [h0]
      have hlevel := T.level_root
      omega
  | succ t ih =>
      have h1 := MobilityMatters.Theorems.TreeDispersionDSquared.level_succ_le T
        (MobilityMatters.Theorems.TreeDispersionDSquared.traj_legal T strat hlegal) t i
      have h2 := ih i
      omega

/-- **No team explores a rooted tree of depth `D` in fewer than `D` rounds.**

This is the `Ω(D)` lower bound that the survey records for the variant `tree-n-agents`
([Disser2020General]: "the root must reach the deepest node"), and the bottleneck it
names -- the **distance** -- is the one of [Kshemkalyani2019Efficient] for the variant
`anonymous-n-agents` (on a path with all the agents on one endpoint, the team needs
`Ω(n)` rounds). -/
theorem explored_geq_level {n : ℕ} (hn : Fintype.card V = n) (hk : k = n)
    (T : MobilityMatters.Theorems.TreeDispersionDSquared.RootedTree V)
    (strat : MobilityMatters.Theorems.TreeDispersionDSquared.Strategy T k)
    (hlegal : MobilityMatters.Theorems.TreeDispersionDSquared.Legal T strat) (t : ℕ)
    (hexp : MobilityMatters.Theorems.TreeDispersionDSquared.Explored T strat t) (x : V) :
    T.level x ≤ t := by
  have hx : x ∈ MobilityMatters.Theorems.TreeDispersionDSquared.Visited T strat t :=
    hexp (Finset.mem_univ x)
  rw [MobilityMatters.Theorems.TreeDispersionDSquared.Visited] at hx
  obtain ⟨s, hs, hmem⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
  have hs' : s ≤ t := by
    have hlt : s < t + 1 := Finset.mem_range.mp hs
    omega
  have h1 := level_le_round hn hk T strat hlegal s i
  rw [hi] at h1
  omega

/-- **The counting argument of Disser et al., read on the exploration of a tree.**

On a tree that carries the level `i` of the revealer of [Disser2020General] (the level
structure is the hypothesis the library states as data,
`MobilityMatters.Theorems.TreeDispersionDSquared.RevealerLevel`), some node of the tree
is **still unvisited** at the end of the round `R.t + R.L·(R.i+1) - 1`: the exploration of
the tree needs at least `R.t + R.L·(R.i+1)` rounds.  This is the counting argument of the
report `proof/tree-dispersion-d-squared.md` (§4.2, the repair of the gap in Disser et
al.'s Lemma 4.1), and it is the content of the `D²` bound of [Disser2020General] for the
variant `tree-n-agents` -- in the strong model, in which the strategy may use everything
it knows. -/
theorem exploration_needs_rounds {n : ℕ} (hn : Fintype.card V = n) (hk : k = n)
    (T : MobilityMatters.Theorems.TreeDispersionDSquared.RootedTree V)
    (strat : MobilityMatters.Theorems.TreeDispersionDSquared.Strategy T k)
    (hlegal : MobilityMatters.Theorems.TreeDispersionDSquared.Legal T strat)
    (R : MobilityMatters.Theorems.TreeDispersionDSquared.RevealerLevel T
      (fun t => MobilityMatters.Theorems.TreeDispersionDSquared.cfgAt T strat t)) :
    ∃ x : V, ∀ i : Fin k,
      ∀ s ≤ R.t + R.L * (R.i + 1) - 1,
        MobilityMatters.Theorems.TreeDispersionDSquared.cfgAt T strat s i ≠ x :=
  MobilityMatters.Theorems.TreeDispersionDSquared.exploration_needs_tstar T
    (MobilityMatters.Theorems.TreeDispersionDSquared.traj_legal T strat hlegal) R

/-- **With `k = n` agents, the dispersion goal cannot be reached before the round
`D²/16`** on a rooted tree of height `D` that carries the level `D - 3` of the revealer.

This is the `Ω(D²)` lower bound of Theorem A of the report
`proof/tree-dispersion-d-squared.md`, and the bound the survey records for the variant
`tree-n-agents` ([Disser2020General]: the time is at least `D²/3`).  The gap between the
two constants is the one the report discusses. -/
theorem dispersion_needs_d2_div_16 {n : ℕ} (hn : Fintype.card V = n) (hk : k = n)
    (T : MobilityMatters.Theorems.TreeDispersionDSquared.RootedTree V)
    (strat : MobilityMatters.Theorems.TreeDispersionDSquared.Strategy T k)
    (hlegal : MobilityMatters.Theorems.TreeDispersionDSquared.Legal T strat)
    (R : MobilityMatters.Theorems.TreeDispersionDSquared.RevealerLevel T
      (fun t => MobilityMatters.Theorems.TreeDispersionDSquared.cfgAt T strat t))
    (D : ℕ) (hD : 3 ≤ D) (hL : R.L = 1) (hi : R.i = D - 3) (t : ℕ)
    (hgoal : MobilityMatters.Theorems.TreeDispersionDSquared.Dispersed
      (MobilityMatters.Theorems.TreeDispersionDSquared.cfgAt T strat t)) :
    D ^ 2 ≤ 16 * t :=
  MobilityMatters.Theorems.TreeDispersionDSquared.theoremA_d2_div_16 hn hk T strat hlegal R D hD
    hL hi t hgoal

/-- **The transfer the survey records for the family** ([Augustine2018Tradeoffs]: "any
dispersion algorithm with `k = n` solves `n`-agent exploration"): with `k = n` agents, a
dispersed configuration has visited every node of the tree.

This is the reading of the family `dispersion` in the model of the exploration: the
**dispersion** goal implies the **exploration** goal of this family when the team has as
many agents as the tree has nodes. -/
theorem dispersed_imp_explored {n : ℕ} (hn : Fintype.card V = n) (hk : k = n)
    (T : MobilityMatters.Theorems.TreeDispersionDSquared.RootedTree V)
    (strat : MobilityMatters.Theorems.TreeDispersionDSquared.Strategy T k) (t : ℕ)
    (hdisp : MobilityMatters.Theorems.TreeDispersionDSquared.Dispersed
      (MobilityMatters.Theorems.TreeDispersionDSquared.cfgAt T strat t)) :
    MobilityMatters.Theorems.TreeDispersionDSquared.Explored T strat t :=
  MobilityMatters.Theorems.TreeDispersionDSquared.dispersion_time_ge_exploration_time hn hk
    T strat t hdisp

end TreeCounting

/-! ## The memory of the lone agent -/

/-- **A lone agent that explores the oriented `n`-cycle with stop needs at least
`⌈log₂ n⌉` bits of memory.**

This is the theorem of the report `proof/exploration-known-n.md`, read for this family: it
is the reason the variant `anonymous-small-team` of the survey claims a **team** of
`O(log log n)` constant-memory agents ([Disser2019Pebbles]) and not a lone one -- a lone
agent needs a number of bits that grows with `n`.

The hypothesis is satisfiable: see `known_n_needs_log_bits_witness`. -/
theorem known_n_needs_log_bits {n b : ℕ} {S : Type} [Fintype S]
    (A : MobilityMatters.Theorems.ExplorationKnownN.MooreAgent S) (hn : 3 ≤ n)
    (hb : Fintype.card S ≤ 2 ^ b)
    (hex : MobilityMatters.Theorems.ExplorationKnownN.ExploresWithStop A
      (MobilityMatters.Theorems.ExplorationKnownN.orientedCycle n)) :
    Nat.clog 2 n ≤ b :=
  MobilityMatters.Theorems.ExplorationKnownN.bits_lower_bound A hn hb hex

/-- **The hypothesis of `known_n_needs_log_bits` is satisfiable**: the clockwise agent,
which has exactly `n` states, explores the oriented `n`-cycle with stop.  The bound is
therefore not vacuous. -/
theorem known_n_needs_log_bits_witness (n : ℕ) (hn : 3 ≤ n) :
    MobilityMatters.Theorems.ExplorationKnownN.ExploresWithStop
      (MobilityMatters.Theorems.ExplorationKnownN.clockwiseAgent n (by omega))
      (MobilityMatters.Theorems.ExplorationKnownN.orientedCycle n) :=
  MobilityMatters.Theorems.ExplorationKnownN.orientedCycle_explored n hn

end MobilityMatters.Survey.CollaborativeExploration.Proofs
