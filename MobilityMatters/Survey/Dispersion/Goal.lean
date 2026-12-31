module

public import MobilityMatters.Basic
public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/Dispersion/Models.lean`.
-/

/-!
# Dispersion: the goal of the family

The survey's family `dispersion` has 25 variants.  It is the **mobile agents on graphs**
model of *dispersion*: `k` agents spread over the `n` nodes of an anonymous port-labelled
graph, so that **no node hosts more than one agent** (at most `⌈k/n⌉` when `k > n`).  In
most variants the agents have unique identifiers and `k ≤ n`; the variants `more-agents`
and `anonymous-randomized` have **anonymous** agents (audit #196, G1 (a)).  The two
measures of the family are the **time** (rounds until the agents are dispersed for good)
and the **memory** (bits of persistent memory per agent, the identifier included).

This file gives the family its goal, once, and its measures, once.  It does not build the
models of the variants: those are **generated** (`scripts/generate_models.py`) in
`MobilityMatters/Survey/Dispersion/Models/<Variant>.lean`, on the graph-agent engine
`MobilityMatters/Assemble/GraphAgents` (`Compose.composeTCounted`), and the engine reads the
goal through `Assemble/GraphAgents/Assumptions/Family/Dispersion/Goal.lean`.

## The goal, once

The goal of the family is the spec predicate `MobilityMatters.Specs.Disperses`: the
agents reach a configuration in which every node holds at most one agent, and they stay
there.  It is **not** restated here; it is used.  The configuration-level predicate
"every node holds at most one agent" is `MobilityMatters.Graphs.Dispersed` — the value
`initial/dispersed` of the atlas's `initial` axis — read at the round in question.

The variants of the family ask for a few *variants* of that goal, and each of them is
defined once, below:

| goal variant | the survey's words | the Lean definition |
|---|---|---|
| dispersion | "every node holds at most one agent" | `Specs.Disperses` (the spec predicate) |
| terminating dispersion | the agents disperse and then **stop** ([Das2021MemoryOptimal]; the open question of [Molla2019Randomness]) | `TerminatingDisperses` |
| dispersion **with detection** | the agents *know* they are done: "termination detection" (the open question of the `global` variant) | `DetectsDispersion` |
| dispersion **without detection** | the agents need not know: they just have to be dispersed | `Specs.Disperses` |
| perpetual dispersion | the configuration is dispersed again and again | `PerpetualDisperses` |
| ongoing dispersion | "agents that have settled must periodically leave (for example to recharge) and the configuration must be re-dispersed" (the open question of the `base` variant) | `OngoingDisperses` |
| balanced dispersion | `k > n`: "every node hosts at most `⌈k/n⌉` agents" (the `more-agents` variant; the *balanced* dispersion of [Saxena2025Balanced]) | `BalancedDisperses` |
| crash-tolerant dispersion | "the `k - f` non-faulty agents occupy `k - f` distinct nodes" (the `crash` variant) | `CrashDisperses` |
| Byzantine dispersion | "every node holds at most one **non-Byzantine** agent, with all non-Byzantine agents terminated" (the `byzantine` variant) | `ByzantineDisperses` |

The measures of the family, at the level of a trajectory, are the **time** of first
success (`DispersionTime`, the operator of `Common/Goals.lean`), the **time of stable
dispersion** (`DispersionStableTime`, the first round from which the configuration is
dispersed and frozen) and the **memory** in bits per agent (`MemoryBits`).

**What the rows of the survey read (audit #196, G1 (c), (d)).**  The generated models do
not use `DispersionTime` or `MemoryBits`.  Their time is the engine's: the least uniform
round bound of the goal read in a round (`leastTime` of `TimeBound`,
`Assemble/GraphAgents/Compose.lean`), and the dispersion goal is read in round `t` as
"the good agents are pairwise apart in round `t` and do not move from round `t` on"
(`Assemble/GraphAgents/Assumptions/Family/Dispersion/Goal.lean`).  With every agent good
this is `DispersedFrom` below, so the engine's time is `DispersionStableTime`, not
`DispersionTime`; the two differ when the agents pass through a dispersed configuration
and move on (`DispersionTime_le_stableTime`).  It is a *stabilisation* time: the engine has
no termination (`TerminatingDisperses` is read by no engine; engine finding
"stabilisation vs termination").  Their memory is the engine's counted memory:
`⌈log₂⌉` of the number of used (state, data, entry port) triples, plus the register bits,
plus the identifier's bits under a counted label space (`Compose.lean`, `usedMemory`,
`instanceBits`, `composeTCounted`), not `Common.bits` of a state type.

## The variants of the family

In the table below, the assumptions are those of `data/problems/dispersion.json`, and the
components are those of the **shared layer** that name each assumption.  They are *not*
the components the generated models are built from (those are the assumption files of
`Assemble/GraphAgents/Assumptions/`, listed in each `Models/<Variant>.lean`; audit #196,
G1 (b)).  `Graphs.*` lives in `MobilityMatters/Graphs/Agents.lean` or
`Graphs/Dynamics.lean`, `Schedule.*` in `MobilityMatters/Common/Schedule.lean`, and
`Common.Round` is the Look–Compute–Move engine of `MobilityMatters/Common/Round.lean`.
**PENDING** names the file a shared-layer component will come from.

| variant | its assumptions | the Lean components |
|---|---|---|
| `base` | `dynamics=static`, `direction=undirected`, `count=k-le-n`, `ids=unique`, `faults=none`, `communication=local`, `timing=sync` | goal `Specs.Disperses`; `Graphs.Static`, `Graphs.Undirected`, `Graphs.AtMostNodes`, `Graphs.UniqueIds`, `Graphs.NoFaults`, `Graphs.localReadable`, `Schedule.AgentSync`; the Look–Compute–Move system of the agents is `Graphs.agentSystem` (`Graphs/AgentsRound.lean`) |
| `rooted` | the `base` assumptions, plus `initial=rooted` | as `base`, plus `Graphs.Rooted` |
| `async` | the `base` assumptions, with `timing=async` | as `base`, with `Schedule.AgentAsync`; the epochs are `Schedule.AsyncSchedule.IsEpoch` |
| `global` | the `base` assumptions, with `communication=global` | as `base`, with `Graphs.globalReadable`; the static engine runs it on the global view (`Communication.Global.meaning.glob`, hub task 362): its runs follow the step in which every agent reads the memory of every other agent, wherever it is ([Kshemkalyani2022GlobalJ] §2 p.4) |
| `more-agents` | `dynamics=static`, `direction=undirected`, `count=any`, `ids=anonymous`, `algorithm=randomized`, `faults=none`, `communication=local`, `timing=sync` | goal `BalancedDisperses`; `Graphs.AnyCount`, `Graphs.Anonymous`, `Graphs.RandomizedStep`.  **NO MODEL**: the graph-agent engine has no random source (#196 E1; `Survey/Dispersion/Models.lean`) |
| `ring` | the `base` assumptions, plus `topology=ring` | as `base`, plus `Graphs.IsRing` |
| `tree` | the `base` assumptions, plus `topology=tree` | as `base`, plus `Graphs.IsTreeTopology` |
| `tree-rooted` | the `base` assumptions, plus `topology=tree`, `initial=rooted` | as `tree`, plus `Graphs.Rooted` |
| `grid` | the `base` assumptions, plus `topology=grid`, `orientation=unoriented` | as `base`, plus `Graphs.IsGrid`; the orientation of the grid is PENDING (`Graphs/Topology.lean`) |
| `grid-oriented` | the `base` assumptions, plus `topology=grid`, `orientation=oriented` | as `grid`; the orientation of the grid is PENDING (`Graphs/Topology.lean`) |
| `directed` | the `base` assumptions, with `direction=directed` | goal `Specs.Disperses`; `Graphs.StronglyConnected`; the digraph model of the agents is PENDING (`Graphs/AgentsRound.lean`) |
| `directed-hop` | the `directed` assumptions, with `communication=h-hop` | as `directed`, with `Graphs.hopReadable` |
| `dynamic` | the `base` assumptions, with `dynamics=1-interval` | as `base`, with `Graphs.OneIntervalConnected` in place of `Graphs.Static` |
| `dynamic-global` | the `dynamic` assumptions, with `communication=global` | as `dynamic`, with `Graphs.globalReadable`; the *balanced* goal of [Saxena2025Balanced] is `BalancedDisperses` |
| `dynamic-ring` | the `dynamic` assumptions, plus `topology=ring` | as `dynamic`, plus `Graphs.IsRing` |
| `anonymous-randomized` | the `base` assumptions, with `ids=anonymous`, `algorithm=randomized` | as `base`, with `Graphs.Anonymous`, `Graphs.RandomizedStep`; the open question of [Molla2019Randomness] asks for `TerminatingDisperses`.  **NO MODEL**: the graph-agent engine has no random source (#196 E1), and a deterministic reading would be degenerate (`together_never_dispersed`); all 9 records of the variant are NOT STATED (see the audit table below) |
| `crash` | the `base` assumptions, with `faults=crash` | goal `CrashDisperses`; `Graphs.CrashFaults`; the faults over the executions of the engine are `Common.Faults.CrashFaults` and `Common.Faults.WeakByzantine` (`Common/Faults.lean`) |
| `crash-grid` | the `crash` assumptions, plus `topology=grid`, `orientation=unoriented` | as `crash` and `grid` |
| `crash-grid-oriented` | the `crash` assumptions, plus `topology=grid`, `orientation=oriented` | as `crash` and `grid-oriented` |
| `byzantine` | the `base` assumptions, with `faults=weak-byzantine` | goal `ByzantineDisperses`; `Graphs.WeakByzantine` |
| `byzantine-ring` | the `byzantine` assumptions, plus `topology=ring` | as `byzantine`, plus `Graphs.IsRing` |
| `byzantine-grid` | the `byzantine` assumptions, plus `topology=grid`, `orientation=oriented` | as `byzantine` and `grid-oriented` |
| `strong-byzantine` | the `base` assumptions, with `faults=strong-byzantine` | as `byzantine`, with `Graphs.StrongByzantine` |
| `silent` | the `base` assumptions, with `communication=none` | as `base`; the composed model reads `communication = none` as `Silent` programs (`Assemble/GraphAgents/Core.lean` l. 1621-1622: they ignore the co-located lights) over a view that still carries the exact number of agents at the node every round (l. 1251-1253), more than the sources' alone / count-change flags ([Gorain2022Silent] p. 3, [Das2025SilentRing] p. 3; engine finding GA-silent-count, hub task 214); the time is the stabilisation time (`Specs.Disperses`), not the sources' termination |
| `silent-ring` | the `silent` assumptions, plus `topology=ring` | as `silent` and `ring` |

Every model of a variant also uses the **engine** of `Common/Round.lean`
(`Common.System`, `Common.Algorithm`, `Common.Execution`), the **scheduler** of
`Common/Schedule.lean`, and the **memory axis** of `Common/Memory.lean`
(`Common.IsObliviousModel` and the measure `Common.bits`).  The only component of the
family that has no definition yet is the **orientation of a grid** (the family `dispersion`
has its own `orientation` axis), which is PENDING in `Graphs/Topology.lean`.

## What is proved here

The goals are *not* vacuous, and they are *not* trivial: for each of them, a trivial
instance on which the goal holds, and an instance on which it fails (`trivialRun`,
`togetherRun`, `swapRun`).  This is what makes the goal of a variant a faithful statement
of the survey's task.

The measures are proved to be measures: the time of first success is a round at which
the configuration is dispersed (`DispersionTime_spec`), and the memory measure is the
general one of the shared layer (`MobilityMatters.Common.bits`): that many bits name the
states of the agent's memory, and fewer do not suffice (`MemoryBits_le`,
`MemoryBits_min`).

The ceiling of `k / n` is proved to be the least number of agents per node that can hold
`k` agents on `n` nodes (`ceilDiv_spec`), to be one when there are at most as many
agents as nodes (`ceilDiv_one`), and to be at least two when there are more agents than
nodes (`ceilDiv_ge_two`).

Finally, the goal is related to the engine of `Common/Round.lean`: the trajectory of an
execution (`trajectory`), the goal read on an execution (`ExecutionDisperses`), and the
fact that an execution whose scheduler activates nobody from some round on does not
change from that round on (`constant_of_inactive`) — which is what
"the agents stop for good" means.

The goal **read in a round** (audit #196, APPROVAL 18 Nov 2026): `DispersedFrom pos t`
("dispersed in round `t` and frozen from `t` on") holds in every later round
(`DispersedFrom.mono`), and the goal is met exactly when it holds in some round
(`disperses_iff_exists_dispersedFrom`).  Its least round is `DispersionStableTime`
(`DispersionStableTime_spec`, `DispersionStableTime_le`), which is never earlier than the
time of first success (`DispersionTime_le_stableTime`).  Two agents that share a node in
every round are never dispersed (`together_never_dispersed`, `together_not_disperses`):
this is why a deterministic reading of anonymous agents from a rooted start is degenerate.

## The audit of hub task 196 (18 Nov 2026): the variant `anonymous-randomized`

| source | Lean name | status |
|---|---|---|
| [Molla2019Randomness] Thm 4 (rooted, `O(max(log Δ, log D))` bits, `O(m)` rounds, w.h.p.) | `obligation_Molla2019Randomness_anonymous_randomized_0` | NOT STATED: no model (engine has no random source, #196 E1) |
| [Das2021MemoryOptimal] Thms 5-7 (rooted, `O(log Δ)` bits, `Θ(k²)` rounds, terminating) | `obligation_Das2021MemoryOptimal_anonymous_randomized_1` | NOT STATED: no model |
| [Kshemkalyani2019Efficient] Thm 2.1 (`Ω(k)` rounds) | `obligation_lb_Kshemkalyani2019Efficient_anonymous_randomized_0` | NOT STATED: no model |
| [Molla2019Randomness] Thm 7 (`Ω(log Δ)` bits, port-access axiom of §2) | `obligation_lb_Molla2019Randomness_anonymous_randomized_1` | NOT STATED: no model; the engine lacks the port-access axiom (#196 E5) |
| optimal memory (the two rows above) | `obligation_optimal_memory_anonymous_randomized` | NOT STATED: no model |
| time gap `Ω(k)` vs `O(k²)` | (comment only) | text, FAITHFUL |
| open questions 0-2 | `open_anonymous_randomized_dispersion_{0,1,2}` | NOT STATED text records (the third depends on whether a terminated agent is visible, #196 E2; `Theorems/DispersionRing{Visible,Invisible}.lean`) |
| the goal read in a round | `DispersedFrom`, `DispersedFrom.mono`, `disperses_iff_exists_dispersedFrom` | DEFINED, PROVED |
| the engine's time at the goal level | `DispersionStableTime`, `DispersionStableTime_spec`, `DispersionStableTime_le`, `DispersionTime_le_stableTime` | DEFINED, PROVED |
| the degeneracy of the deterministic reading | `together_never_dispersed`, `together_not_disperses` | PROVED |

The contract for a future randomized model (approved): the rows of [Molla2019Randomness]
and [Das2021MemoryOptimal], both lower bounds and the memory optimality need the rooted
start as an instance predicate; the times are w.h.p. or conditional on the local leader
election; the local leader election uses communication sub-rounds (#196 E3); the memory
lower bound of [Molla2019Randomness] needs its port-access axiom (#196 E5).

## The audit of hub task 211 (19 Nov 2026): the variant `more-agents`

| source | Lean name | status |
|---|---|---|
| balanced dispersion, `k > n` ([Molla2019Randomness] OP2; [Saxena2025Balanced]) | `BalancedDisperses` | DEFINED (fixed, #211 G1: no node hosts more than `⌈k/n⌉` agents) |
| the per-node count form | `balancedDisperses_iff_card` | PROVED |
| sanity: satisfiable for `k ≤ n`, for `0 < n < k`, and at `n = |V|` | `balancedDisperses_trivial`, `balancedDisperses_sat_more` (`modRun`), `balancedDisperses_exists_of_card` | PROVED |
| sanity: not trivial (all on one node, `n ≥ 2`, `n < k`) | `balancedDisperses_not_trivial` | PROVED |
| `⌈k/|V|⌉` is the least cap | `ceilDiv_le_of_card_fiber_le` | PROVED |

The eight records of `more-agents` are NOT STATED (no model: no random source, #196 E1);
see verify/survey/dispersion.md.
-/

namespace MobilityMatters.Survey.Dispersion

open MobilityMatters.Goals
open MobilityMatters.Graphs
open MobilityMatters.Specs

variable {V : Type*} {k : ℕ}

/-! ## The goal variants of the family -/

/-- The agent `a` **moves** in the round `t`: its node in the round `t + 1` differs from
its node in the round `t`. -/
def MovesAt (pos : ℕ → Fin k → V) (t : ℕ) (a : Fin k) : Prop := pos (t + 1) a ≠ pos t a

-- problem: dispersion
/-- **Terminating dispersion**: the agents reach a dispersed configuration and stop for
good: from some round on every agent is stopped, and the configuration of that round is
dispersed.  This is the goal of the variants that ask the agents to *stop* once they
are dispersed: [Das2021MemoryOptimal] terminates, and the open question of
[Molla2019Randomness] asks whether anonymous randomized agents can disperse from an
arbitrary configuration *and then stop*.

No engine reads it (audit #196, G2): the graph-agent engine reads dispersion in a round
(`DispersedFrom`), a stabilisation, and it has no terminated status (#196 E2). -/
def TerminatingDisperses (pos : ℕ → Fin k → V) (stopped : (Fin k → V) → Fin k → Prop) : Prop :=
  Terminating pos stopped (fun cfg => Graphs.Dispersed cfg)

-- problem: dispersion
/-- **Dispersion with detection**: the agents know when they are done.  At the round at
which the configuration is dispersed, every agent declares it, and the agents stay
there.  The survey mentions termination detection as one of the things that global
communication could buy (the open question of the `global` variant). -/
def DetectsDispersion (pos : ℕ → Fin k → V) (declares : ℕ → Fin k → Prop) : Prop :=
  ∃ T, Graphs.Dispersed (pos T) ∧ (∀ t ≥ T, pos t = pos T) ∧ ∀ a, declares T a

-- problem: dispersion
/-- **Perpetual dispersion**: the configuration is dispersed in arbitrarily late rounds.
This is the "infinitely often" operator of `Common/Goals.lean`, read on the predicate
"the configuration is dispersed". -/
def PerpetualDisperses (pos : ℕ → Fin k → V) : Prop :=
  InfinitelyOften pos (fun cfg => Graphs.Dispersed cfg)

-- problem: dispersion
/-- **Ongoing dispersion**: the agents that have settled must periodically leave (to
recharge, say) and the configuration must be re-dispersed.  So the configuration is
dispersed in arbitrarily late rounds, and every agent moves in arbitrarily late rounds.
This is the open question of the `base` variant of the survey. -/
def OngoingDisperses (pos : ℕ → Fin k → V) : Prop :=
  PerpetualDisperses pos ∧ ∀ a, ∀ t, ∃ t' ≥ t, MovesAt pos t' a

/-- **The ceiling of `k / n`**: for `n ≥ 1`, the least number of agents per node that can
hold `k` agents on `n` nodes, that is `⌈k/n⌉`; it is `0` when there is no node at all.
This is the number of agents a node must be allowed to host when there are more agents
than nodes. -/
def ceilDiv (k n : ℕ) : ℕ := if n = 0 then 0 else (k + n - 1) / n

-- problem: dispersion
/-- **Balanced dispersion**: no node hosts more than `⌈k/n⌉` agents in the round `t`; that
is, no set of more than `⌈k/n⌉` agents stands on one node.  The per-node count form is
`balancedDisperses_iff_card`.  This is the target of the variants with more agents than
nodes ([Molla2019Randomness], Open Problem 2), and the *balanced* dispersion of
[Saxena2025Balanced] on dynamic graphs.

The parameter `n` is the number of nodes; it is not tied to the node type here.  At
`n = Fintype.card V` the cap `⌈k/n⌉` is met by some configuration
(`balancedDisperses_exists_of_card`) and no smaller cap is
(`ceilDiv_le_of_card_fiber_le`).  (Audit #211, G1: the earlier definition asked every set
of more than `⌈k/n⌉` agents to stand on pairwise distinct nodes, which is unsatisfiable
when `n = |V| < k` and `n ≥ 2`.) -/
def BalancedDisperses (pos : ℕ → Fin k → V) (n : ℕ) (t : ℕ) : Prop :=
  ∀ S : Finset (Fin k), ceilDiv k n < S.card → ¬ ∃ v, ∀ a ∈ S, pos t a = v

-- problem: dispersion
/-- **Crash-tolerant dispersion**: at most `f` agents crash; the agents that have not
crashed occupy pairwise distinct nodes.  This is the goal of the `crash` variants: "the
`k - f` non-faulty agents occupy `k - f` distinct nodes". -/
def CrashDisperses (pos : ℕ → Fin k → V) (f : ℕ) : Prop :=
  ∃ F : Finset (Fin k), F.card ≤ f ∧
    ∃ T, Set.InjOn (pos T) (↑(Finset.univ \ F) : Set (Fin k))

-- problem: dispersion
/-- **Byzantine dispersion**: at most `f` agents are Byzantine; every node holds at most
one non-Byzantine agent, and all the non-Byzantine agents have stopped.  This is the
goal of the `byzantine` variants. -/
def ByzantineDisperses (pos : ℕ → Fin k → V) (f : ℕ)
    (stopped : (Fin k → V) → Fin k → Prop) : Prop :=
  ∃ F : Finset (Fin k), F.card ≤ f ∧ ∃ T,
    (∀ a ∉ F, stopped (pos T) a) ∧ Set.InjOn (pos T) (↑(Finset.univ \ F) : Set (Fin k))

/-! ## The measures of the family -/

/-- The **time of first success** of the family: the round at which the configuration
first becomes dispersed.  It is the time of first success of `Common/Goals.lean`.  The
rows of the survey do not read it: the engine's time is the first round from which the
configuration is dispersed *for good*, `DispersionStableTime` (audit #196, G1 (c)). -/
noncomputable abbrev DispersionTime (pos : ℕ → Fin k → V)
    (h : ∃ t, Graphs.Dispersed (pos t)) : ℕ :=
  Measures.firstTime (P := fun cfg => Graphs.Dispersed cfg) (c := pos) h

/-- The **memory measure** of the family: the number of bits an agent needs for a
memory with `n` states.  It is the measure of the shared layer,
`MobilityMatters.Common.bits`; the survey counts the identifier in the memory,
which is the point of the `Ω(log k)` lower bound of [Augustine2018Tradeoffs].  The rows
of the survey read the engine's counted memory instead: `⌈log₂⌉` of the number of used
(state, data, entry port) triples, plus the register bits, plus the identifier's bits
under a counted label space (`Assemble/GraphAgents/Compose.lean`, `instanceBits`,
`composeTCounted`; audit #196, G1 (d)). -/
abbrev MemoryBits (S : Type*) [Fintype S] : ℕ := Common.bits (S := S)

/-! ## The ceiling division -/

/-- The ceiling of `k / n` is at least one, when there is at least one agent. -/
theorem ceilDiv_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) : 0 < ceilDiv k n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  rw [ceilDiv, ite_eq_right hn0]
  generalize hq : (k + n - 1) / n = q
  have h1 : 1 ≤ q := by
    rw [← hq, Nat.le_div_iff_mul_le (k := n) (x := 1) (y := k + n - 1) hn]
    omega
  omega

/-- **The ceiling of `k / n` is enough**: `⌈k/n⌉` agents per node hold `k` agents. -/
theorem ceilDiv_spec {k n : ℕ} (hn : 0 < n) : ceilDiv k n * n ≥ k := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  rw [ceilDiv, ite_eq_right hn0]
  generalize hq : (k + n - 1) / n = q
  have h1 : q * n ≤ k + n - 1 := by rw [← hq]; exact Nat.div_mul_le_self _ _
  have h2 : k + n - 1 < (q + 1) * n := by
    have h2' : (k + n - 1) / n < q + 1 := by
      have hq' : (k + n - 1) / n = q := hq
      rw [hq']
      exact Nat.lt_succ_self q
    rwa [Nat.div_lt_iff_lt_mul (k := n) (x := k + n - 1) (y := q + 1) hn] at h2'
  have h2' : k + n - 1 < q * n + n := by simpa [Nat.add_mul, Nat.one_mul] using h2
  omega

/-- **`⌈k/n⌉ = 1` when there are at most as many agents as nodes**: one agent per node
is enough. -/
theorem ceilDiv_one {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 0 < n) : ceilDiv k n = 1 := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  rw [ceilDiv, ite_eq_right hn0]
  generalize hq : (k + n - 1) / n = q
  have h1 : 1 ≤ q := by
    rw [← hq, Nat.le_div_iff_mul_le (k := n) (x := 1) (y := k + n - 1) hn]
    omega
  have h2 : q < 2 := by
    rw [← hq, Nat.div_lt_iff_lt_mul (k := n) (x := k + n - 1) (y := 2) hn]
    omega
  omega

/-- **`⌈k/n⌉ ≥ 2` when there are more agents than nodes**: a node must be allowed to
host more than one agent. -/
theorem ceilDiv_ge_two {k n : ℕ} (hkn : n < k) (hn : 0 < n) : 2 ≤ ceilDiv k n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  rw [ceilDiv, ite_eq_right hn0]
  rw [Nat.le_div_iff_mul_le (k := n) (x := 2) (y := k + n - 1) hn]
  omega

/-- **`⌈k/n⌉ < k` when there are more agents than nodes on more than one node**: a
node need never host all the agents. -/
theorem ceilDiv_lt {k n : ℕ} (hkn : n < k) (hn : 2 ≤ n) : ceilDiv k n < k := by
  have hn0 : n ≠ 0 := by omega
  rw [ceilDiv, ite_eq_right hn0]
  rw [Nat.div_lt_iff_lt_mul (k := n) (x := k + n - 1) (y := k) (by omega)]
  have h1 : k * 2 ≤ k * n := Nat.mul_le_mul_left k hn
  have h2 : k + n - 1 < 2 * k := by omega
  calc k + n - 1 < 2 * k := h2
    _ = k * 2 := by omega
    _ ≤ k * n := h1

/-! ## The measures -/

/-- The time of first success is a round at which the configuration is dispersed. -/
theorem DispersionTime_spec {pos : ℕ → Fin k → V} {h : ∃ t, Graphs.Dispersed (pos t)} :
    Graphs.Dispersed (pos (DispersionTime pos h)) := Measures.firstTime_spec (h := h)

/-- **The bits of the memory are enough**: the states of the agent's memory are named
by `MemoryBits` bits, and fewer bits do not suffice. -/
theorem MemoryBits_le (S : Type*) [Fintype S] :
    Fintype.card S ≤ 2 ^ MemoryBits S :=
  (Common.bits_le_iff (S := S) (k := MemoryBits S)).mp le_rfl

/-- **Fewer bits do not suffice**: `k` bits name `2 ^ k` states, so the measure is at
most `k` exactly when there are at most `2 ^ k` states. -/
theorem MemoryBits_min {S : Type*} [Fintype S] {k : ℕ} (h : Fintype.card S ≤ 2 ^ k) :
    MemoryBits S ≤ k :=
  (Common.bits_le_iff (S := S) k).mpr h

/-! ## The trivial instances -/

/-- **The trivial instance** of the dispersion problem: on `n` nodes, the agent `i`
stands on the node `i`, and nobody moves.  The goal is met from the start. -/
def trivialRun {n k : ℕ} (hk : k ≤ n) : ℕ → Fin k → Fin n :=
  fun _ i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- **The trivial failure**: every agent stands on the same node, and nobody moves. -/
def togetherRun {V : Type*} (k : ℕ) (v : V) : ℕ → Fin k → V := fun _ _ => v

/-- **The swap**: the two agents of `Fin 2` walk around the two-node ring in opposite
directions; they are never on the same node, and each of them moves in every round. -/
def swapRun (t : ℕ) (i : Fin 2) : ZMod 2 := (i.val : ZMod 2) + t

/-- Injectivity on the whole universe is injectivity on every subset of it. -/
theorem injOn_finset_univ {α : Type*} [Fintype α] {β : Type*} {f : α → β}
    (h : Set.InjOn f (↑(Finset.univ : Finset α))) : Function.Injective f := by
  intro a b hab
  exact h (Finset.mem_univ a) (Finset.mem_univ b) hab

/-! ## Sanity: the goals are satisfiable, and they are not trivial -/

/-- In the trivial instance the agents stand on pairwise distinct nodes. -/
theorem trivialRun_injective {n k : ℕ} (hk : k ≤ n) : Function.Injective (trivialRun hk 0) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  simpa [trivialRun] using h

/-- In the trivial instance the configuration is dispersed. -/
theorem trivialRun_dispersed {n k : ℕ} (hk : k ≤ n) : Graphs.Dispersed (trivialRun hk 0) :=
  trivialRun_injective hk

/-- The trivial instance never moves. -/
theorem trivialRun_const {n k : ℕ} (hk : k ≤ n) (t : ℕ) : trivialRun hk t = trivialRun hk 0 := by
  funext i
  apply Fin.ext
  rfl

/-- **The goal of the family is satisfiable**: in the trivial instance the agents are
dispersed from the start, and they stay there. -/
theorem disperses_trivial {n k : ℕ} (hk : k ≤ n) : Disperses (trivialRun hk) :=
  ⟨0, trivialRun_dispersed hk, fun t _ => trivialRun_const hk t⟩

/-- Two agents on the same node are not dispersed. -/
theorem togetherRun_not_dispersed {V : Type*} {k : ℕ} (hk : 2 ≤ k) (v : V) (t : ℕ) :
    ¬ Graphs.Dispersed (togetherRun k v t) := by
  intro h
  have h0 : (⟨0, by omega⟩ : Fin k) ≠ (⟨1, by omega⟩ : Fin k) := by
    intro hcon
    have := congrArg Fin.val hcon
    simp at this
  exact h0 (h (show togetherRun k v t ⟨0, by omega⟩ = togetherRun k v t ⟨1, by omega⟩ from rfl))

/-- **The goal of the family is not trivial**: with two agents on one node, the goal
fails. -/
theorem disperses_not_trivial {V : Type*} {k : ℕ} (hk : 2 ≤ k) (v : V) :
    ¬ Disperses (togetherRun k v) := by
  rintro ⟨T, hinj, _⟩
  exact togetherRun_not_dispersed hk v T hinj

/-- **Terminating dispersion is satisfiable**: in the trivial instance the agents are
dispersed and may stop. -/
theorem terminatingDisperses_trivial {n k : ℕ} (hk : k ≤ n) :
    TerminatingDisperses (trivialRun hk) (fun _ _ => True) :=
  ⟨0, fun _ _ _ => trivial, trivialRun_dispersed hk⟩

/-- **Terminating dispersion is not trivial**: agents that never stop do not meet it. -/
theorem terminatingDisperses_not_trivial {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ¬ TerminatingDisperses (trivialRun hk) (fun _ _ => False) := by
  rintro ⟨T, hT, _⟩
  exact hT T le_rfl ⟨0, by omega⟩

/-- **Dispersion with detection is satisfiable**: in the trivial instance every agent
declares that the configuration is dispersed. -/
theorem detectsDispersion_trivial {n k : ℕ} (hk : k ≤ n) :
    DetectsDispersion (trivialRun hk) (fun _ _ => True) :=
  ⟨0, trivialRun_dispersed hk, fun t _ => trivialRun_const hk t, fun _ => trivial⟩

/-- **Detection is not free**: if no agent declares anything, the goal fails. -/
theorem detectsDispersion_not_trivial {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ¬ DetectsDispersion (trivialRun hk) (fun _ _ => False) := by
  rintro ⟨T, _, _, h⟩
  exact h ⟨0, by omega⟩

/-- **Terminating dispersion implies dispersion**: if a stopped agent never moves again,
then the agents that stop for good in a dispersed configuration stay there.  This is
the model-level meaning of `stopped`: the agent is stopped for good, so it does not
move any more (as in `Common.Execution.inactive_unchanged`). -/
theorem TerminatingDisperses.disperses {pos : ℕ → Fin k → V}
    {stopped : (Fin k → V) → Fin k → Prop}
    (hstable : ∀ t a, stopped (pos t) a → ∀ t' ≥ t, pos t' a = pos t a)
    (h : TerminatingDisperses pos stopped) : Disperses pos := by
  obtain ⟨T, hT, hfinal⟩ := h
  refine ⟨T, hfinal, fun t ht => ?_⟩
  funext a
  exact hstable T a (hT T le_rfl a) t ht

/-- **Dispersion with detection implies dispersion**: an agent that declares the goal
knows that it is met. -/
theorem DetectsDispersion.disperses {pos : ℕ → Fin k → V} {declares : ℕ → Fin k → Prop}
    (h : DetectsDispersion pos declares) : Disperses pos := by
  obtain ⟨T, h1, h2, _⟩ := h
  exact ⟨T, h1, h2⟩

/-- **Perpetual dispersion implies that the configuration is dispersed in some round**:
the goal of the family is met, at least once. -/
theorem PerpetualDisperses.dispersed {pos : ℕ → Fin k → V} (h : PerpetualDisperses pos) :
    ∃ t, Graphs.Dispersed (pos t) := by
  obtain ⟨t, _, ht⟩ := h 0
  exact ⟨t, ht⟩

/-- **Perpetual dispersion is satisfiable**: in the trivial instance the configuration is
dispersed in every round. -/
theorem perpetualDisperses_trivial {n k : ℕ} (hk : k ≤ n) : PerpetualDisperses (trivialRun hk) :=
  fun t => ⟨t, le_rfl, trivialRun_dispersed hk⟩

/-- **Perpetual dispersion is not trivial**: with two agents on one node, the
configuration is never dispersed. -/
theorem perpetualDisperses_not_trivial {V : Type*} {k : ℕ} (hk : 2 ≤ k) (v : V) :
    ¬ PerpetualDisperses (togetherRun k v) := by
  intro h
  obtain ⟨t, _, ht⟩ := h 0
  exact togetherRun_not_dispersed hk v t ht

/-- In the swap, the two agents are never on the same node. -/
theorem swapRun_dispersed (t : ℕ) : Graphs.Dispersed (swapRun t) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg (fun z : ZMod 2 => z) hij
  have h' : (i.val : ZMod 2) = (j.val : ZMod 2) := add_right_cancel h
  have hmod : i.val ≡ j.val [MOD 2] := (ZMod.natCast_eq_natCast_iff i.val j.val 2).mp h'
  exact Nat.ModEq.eq_of_lt_of_lt hmod i.isLt j.isLt

/-- In the swap, each agent moves in every round. -/
theorem swapRun_moves (t : ℕ) (i : Fin 2) : swapRun (t + 1) i ≠ swapRun t i := by
  intro h
  have h1 : (i.val : ZMod 2) + ((t : ZMod 2) + 1) = (i.val : ZMod 2) + (t : ZMod 2) := by
    have h' := congrArg (fun z : ZMod 2 => z) h
    simp only [swapRun, Nat.cast_add, Nat.cast_one] at h'
    exact h'
  have h2 : ((t : ZMod 2) + 1) = (t : ZMod 2) := add_left_cancel h1
  have h3 : ((t : ZMod 2) + 1) = (t : ZMod 2) + 0 := by rw [h2]; simp
  have h4 : (1 : ZMod 2) = 0 := add_left_cancel h3
  have h5 : (2 : ℕ) = 1 := ZMod.one_eq_zero_iff.mp h4
  omega

/-- **Ongoing dispersion is satisfiable**: in the swap the agents are dispersed in every
round, and each of them moves in every round. -/
theorem ongoingDisperses_swap : OngoingDisperses (swapRun : ℕ → Fin 2 → ZMod 2) := by
  refine ⟨fun t => ⟨t, le_rfl, swapRun_dispersed t⟩, fun a t => ?_⟩
  exact ⟨t + 1, by omega, swapRun_moves (t + 1) a⟩

/-- **Ongoing dispersion is not trivial**: agents that never move do not meet it. -/
theorem ongoingDisperses_not_trivial {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ¬ OngoingDisperses (trivialRun hk) := by
  rintro ⟨_, ha⟩
  obtain ⟨t, _, ht⟩ := ha ⟨0, by omega⟩ 0
  have heq : trivialRun hk (t + 1) = trivialRun hk t :=
    (trivialRun_const hk (t + 1)).trans (trivialRun_const hk t).symm
  exact ht (congrFun heq ⟨0, by omega⟩)

/-- **Balanced dispersion is satisfiable**: with at most as many agents as nodes, one
agent per node is enough, and `⌈k/n⌉ = 1`. -/
theorem balancedDisperses_trivial {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 0 < n) :
    BalancedDisperses (trivialRun hkn) n 0 ∧ ceilDiv k n = 1 := by
  have h1 := ceilDiv_one hk hkn hn
  refine ⟨?_, h1⟩
  rintro S hS ⟨v, hv⟩
  rw [h1] at hS
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  exact hab (trivialRun_injective hkn ((hv a ha).trans (hv b hb).symm))

/-- **Balanced dispersion is not trivial**: with more agents than nodes (and more than
one node), the agents cannot all be on one node. -/
theorem balancedDisperses_not_trivial {V : Type*} {k n : ℕ} (hkn : n < k) (hn : 2 ≤ n) (v : V) :
    ¬ BalancedDisperses (togetherRun k v) n 0 := by
  intro h
  have hcard : ceilDiv k n < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact ceilDiv_lt hkn hn
  exact h Finset.univ hcard ⟨v, fun _ _ => rfl⟩

/-- **Balanced dispersion, per node**: no node hosts more than `⌈k/n⌉` agents. -/
theorem balancedDisperses_iff_card {V : Type*} [DecidableEq V] {k : ℕ}
    {pos : ℕ → Fin k → V} {n t : ℕ} :
    BalancedDisperses pos n t ↔
      ∀ v, (Finset.univ.filter (fun a => pos t a = v)).card ≤ ceilDiv k n := by
  constructor
  · intro h v
    by_contra hlt
    exact h _ (not_le.mp hlt) ⟨v, fun a ha => (Finset.mem_filter.mp ha).2⟩
  · rintro h S hS ⟨v, hv⟩
    have hsub : S ⊆ Finset.univ.filter (fun a => pos t a = v) := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hv a ha⟩
    have h1 := Finset.card_le_card hsub
    have h2 := h v
    omega

/-- **The round-robin placement**: on `n` nodes, the agent `a` stands on the node
`a mod n`, and nobody moves. -/
def modRun {n : ℕ} (k : ℕ) (hn : 0 < n) : ℕ → Fin k → Fin n :=
  fun _ a => ⟨a.val % n, Nat.mod_lt _ hn⟩

/-- In the round-robin placement a node hosts at most `⌈k/n⌉` agents. -/
theorem modRun_card_le {n k : ℕ} (hn : 0 < n) (t : ℕ) (v : Fin n) :
    (Finset.univ.filter (fun a : Fin k => modRun k hn t a = v)).card ≤ ceilDiv k n := by
  have hcd : k ≤ ceilDiv k n * n := ceilDiv_spec hn
  calc (Finset.univ.filter (fun a : Fin k => modRun k hn t a = v)).card
      ≤ (Finset.range (ceilDiv k n)).card := by
        apply Finset.card_le_card_of_injOn (fun a : Fin k => a.val / n)
        · intro a _
          simp only [Finset.mem_coe, Finset.mem_range]
          exact (Nat.div_lt_iff_lt_mul hn).mpr (lt_of_lt_of_le a.isLt hcd)
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have ha' : a.val % n = v.val := congrArg Fin.val ha
          have hb' : b.val % n = v.val := congrArg Fin.val hb
          have hab' : a.val / n = b.val / n := hab
          apply Fin.ext
          calc a.val = n * (a.val / n) + a.val % n := (Nat.div_add_mod _ _).symm
            _ = n * (b.val / n) + b.val % n := by rw [hab', ha', hb']
            _ = b.val := Nat.div_add_mod _ _
    _ = ceilDiv k n := Finset.card_range _

/-- The round-robin placement is balanced, for every number of agents. -/
theorem modRun_balanced {n k : ℕ} (hn : 0 < n) (t : ℕ) :
    BalancedDisperses (modRun k hn) n t :=
  balancedDisperses_iff_card.mpr (fun v => modRun_card_le hn t v)

/-- **Balanced dispersion is satisfiable with more agents than nodes** (`0 < n < k`, where
`⌈k/n⌉ ≥ 2`): the round-robin placement. -/
theorem balancedDisperses_sat_more {n k : ℕ} (hn : 0 < n) (hkn : n < k) :
    BalancedDisperses (modRun k hn) n 0 ∧ 2 ≤ ceilDiv k n :=
  ⟨modRun_balanced hn 0, ceilDiv_ge_two hkn hn⟩

/-- **Tying `n` to the nodes, satisfiable**: on any nonempty finite node type, with
`n = Fintype.card V`, some configuration of any `k` agents is balanced. -/
theorem balancedDisperses_exists_of_card {V : Type*} [Fintype V] (k : ℕ)
    (hV : 0 < Fintype.card V) :
    ∃ cfg : Fin k → V, BalancedDisperses (fun _ => cfg) (Fintype.card V) 0 := by
  let e := Fintype.equivFin V
  refine ⟨fun a => e.symm (modRun k hV 0 a), ?_⟩
  rintro S hS ⟨v, hv⟩
  exact modRun_balanced hV 0 S hS ⟨e v, fun a ha => (e.symm_apply_eq).mp (hv a ha)⟩

/-- **Tying `n` to the nodes, optimal**: if every node of `V` hosts at most `c` agents,
then `⌈k/|V|⌉ ≤ c`; no cap below `⌈k/|V|⌉` can be met. -/
theorem ceilDiv_le_of_card_fiber_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (cfg : Fin k → V) {c : ℕ}
    (h : ∀ v, (Finset.univ.filter (fun a => cfg a = v)).card ≤ c) :
    ceilDiv k (Fintype.card V) ≤ c := by
  have h1 : (Finset.univ : Finset (Fin k)).card ≤ c * (Finset.univ.image cfg).card :=
    Finset.card_le_mul_card_image _ _ (fun v _ => h v)
  have h2 : (Finset.univ.image cfg).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have hk : k ≤ c * Fintype.card V := le_trans h1 (Nat.mul_le_mul_left c h2)
  rw [ceilDiv]
  split_ifs with hn0
  · exact Nat.zero_le _
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
    have hlt : (k + Fintype.card V - 1) / Fintype.card V < c + 1 := by
      rw [Nat.div_lt_iff_lt_mul hpos, Nat.add_mul, Nat.one_mul]
      omega
    omega

/-- **Crash-tolerant dispersion is satisfiable**: with no crash, the trivial instance is
dispersed. -/
theorem crashDisperses_trivial {n k : ℕ} (hk : k ≤ n) : CrashDisperses (trivialRun hk) 0 := by
  refine ⟨∅, by simp, 0, ?_⟩
  intro a₁ a₂ _ _ h
  exact trivialRun_dispersed hk h

/-- **Crash-tolerant dispersion is not trivial**: with two agents on one node and no
crash, the goal fails. -/
theorem crashDisperses_not_trivial {V : Type*} {k : ℕ} (hk : 2 ≤ k) (v : V) :
    ¬ CrashDisperses (togetherRun k v) 0 := by
  rintro ⟨F, hF, T, hinj⟩
  have hF0 : F = ∅ := by
    have : F.card = 0 := Nat.eq_zero_of_le_zero hF
    simpa [Finset.card_eq_zero] using this
  have hmem : ∀ a : Fin k, a ∈ (Finset.univ \ F : Finset (Fin k)) := by
    intro a
    rw [Finset.mem_sdiff]
    simp [hF0]
  have hinj' : Function.Injective (togetherRun k v T) := by
    intro a b hab
    exact hinj (hmem a) (hmem b) hab
  exact togetherRun_not_dispersed hk v T hinj'

/-- **Byzantine dispersion is satisfiable**: with no Byzantine agent, the trivial
instance is dispersed and every agent has stopped. -/
theorem byzantineDisperses_trivial {n k : ℕ} (hk : k ≤ n) :
    ByzantineDisperses (trivialRun hk) 0 (fun _ _ => True) := by
  refine ⟨∅, by simp, 0, fun _ _ => trivial, ?_⟩
  intro a₁ a₂ _ _ h
  exact trivialRun_dispersed hk h

/-- **Byzantine dispersion is not trivial**: with two agents on one node and no
Byzantine agent, the goal fails. -/
theorem byzantineDisperses_not_trivial {V : Type*} {k : ℕ} (hk : 2 ≤ k) (v : V) :
    ¬ ByzantineDisperses (togetherRun k v) 0 (fun _ _ => True) := by
  rintro ⟨F, hF, T, _, hinj⟩
  have hF0 : F = ∅ := by
    have : F.card = 0 := Nat.eq_zero_of_le_zero hF
    simpa [Finset.card_eq_zero] using this
  have hmem : ∀ a : Fin k, a ∈ (Finset.univ \ F : Finset (Fin k)) := by
    intro a
    rw [Finset.mem_sdiff]
    simp [hF0]
  have hinj' : Function.Injective (togetherRun k v T) := by
    intro a b hab
    exact hinj (hmem a) (hmem b) hab
  exact togetherRun_not_dispersed hk v T hinj'

/-! ## The goal read in a round, and the engine's time (audit #196) -/

/-- **Dispersed from the round `t` on**: the configuration of the round `t` is dispersed,
and it does not change from the round `t` on.  This is the dispersion goal of the
graph-agent engine read in the round `t`
(`Assemble/GraphAgents/Assumptions/Family/Dispersion/Goal.lean`) when every agent is good
(audit #196, APPROVAL 18 Nov 2026). -/
def DispersedFrom (pos : ℕ → Fin k → V) (t : ℕ) : Prop :=
  Graphs.Dispersed (pos t) ∧ ∀ t' ≥ t, pos t' = pos t

/-- **Once dispersed for good, dispersed for good in every later round.** -/
theorem DispersedFrom.mono {pos : ℕ → Fin k → V} {t s : ℕ} (h : DispersedFrom pos t)
    (hts : t ≤ s) : DispersedFrom pos s := by
  unfold DispersedFrom at h ⊢
  obtain ⟨hd, hc⟩ := h
  have hs : pos s = pos t := hc s hts
  constructor
  · rw [hs]
    exact hd
  · intro t' ht'
    rw [hc t' (le_trans hts ht'), hs]

/-- **The goal of the family is the goal read in some round**: the agents disperse
(`Specs.Disperses`) exactly when they are dispersed for good from some round on. -/
theorem disperses_iff_exists_dispersedFrom {pos : ℕ → Fin k → V} :
    Disperses pos ↔ ∃ t, DispersedFrom pos t :=
  Iff.rfl

open Classical in
/-- The **time of stable dispersion**: the first round from which the configuration is
dispersed and frozen (`DispersedFrom`).  It is the time the rows of the survey read through
the graph-agent engine (the least round in which the goal read in a round holds), a
*stabilisation* time (audit #196, G1 (c)). -/
noncomputable def DispersionStableTime (pos : ℕ → Fin k → V) (h : Disperses pos) : ℕ :=
  Nat.find (disperses_iff_exists_dispersedFrom.mp h)

open Classical in
/-- In the round of stable dispersion the configuration is dispersed for good. -/
theorem DispersionStableTime_spec {pos : ℕ → Fin k → V} (h : Disperses pos) :
    DispersedFrom pos (DispersionStableTime pos h) :=
  Nat.find_spec (disperses_iff_exists_dispersedFrom.mp h)

open Classical in
/-- The round of stable dispersion is no later than any round from which the
configuration is dispersed for good. -/
theorem DispersionStableTime_le {pos : ℕ → Fin k → V} (h : Disperses pos) {t : ℕ}
    (ht : DispersedFrom pos t) : DispersionStableTime pos h ≤ t :=
  Nat.find_min' (disperses_iff_exists_dispersedFrom.mp h) ht

/-- **The first success is no later than the stable dispersion**: the configuration is
dispersed in the round of stable dispersion, so it is first dispersed no later.  The two
differ when the agents pass through a dispersed configuration and move on. -/
theorem DispersionTime_le_stableTime {pos : ℕ → Fin k → V} (h : Disperses pos)
    (hd : ∃ t, Graphs.Dispersed (pos t)) :
    DispersionTime pos hd ≤ DispersionStableTime pos h :=
  Measures.firstTime_le (P := fun cfg => Graphs.Dispersed cfg) (c := pos) (h := hd)
    (DispersionStableTime_spec h).1

/-- **Two agents that always share a node are never dispersed**: if the agents `a ≠ b`
stand on the same node in every round, no configuration of the trajectory is dispersed.
This is the reason a deterministic reading of anonymous agents from a rooted start is
degenerate (audit #196, F0): agents with the same state, the same light and the same view
make the same move in every round, so they never separate. -/
theorem together_never_dispersed {pos : ℕ → Fin k → V} {a b : Fin k} (hab : a ≠ b)
    (h : ∀ t, pos t a = pos t b) (t : ℕ) : ¬ Graphs.Dispersed (pos t) :=
  fun hinj => hab (hinj (h t))

/-- **Two agents that always share a node do not disperse**: the goal of the family fails
on such a trajectory. -/
theorem together_not_disperses {pos : ℕ → Fin k → V} {a b : Fin k} (hab : a ≠ b)
    (h : ∀ t, pos t a = pos t b) : ¬ Disperses pos := by
  rintro ⟨T, hinj, _⟩
  exact together_never_dispersed hab h T hinj

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **trajectory** of an execution: the position of each entity in each round.  It
is the read of an execution that the goals above are stated on; it belongs to the
engine, and will move to `Common/Round.lean` (PENDING) with the rest of it. -/
def trajectory {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-- An execution of the Look–Compute–Move engine **disperses** the agents: they reach a
configuration in which every node holds at most one agent, and they stay there. -/
def ExecutionDisperses {sys : Common.System (Fin k)} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg) : Prop :=
  Disperses (trajectory e : ℕ → Fin k → sys.Pos)

/-- If the scheduler activates nobody from some round on, the execution does not change
from that round on: the agents have stopped for good.  This is what "the agents stop"
means for the *terminating* goal of the family.  (It belongs to the engine, and will
move to `Common/Round.lean` (PENDING) with the rest of it.) -/
theorem constant_of_inactive {ι : Type*} {sys : Common.System ι}
    {S : Type*} {alg : Common.Algorithm sys S} (e : Common.Execution sys alg) (T : ℕ)
    (h : ∀ t ≥ T, e.sched t = ∅) : ∀ t ≥ T, e.conf t = e.conf T := by
  intro t ht
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
  rw [hd]
  have key : ∀ d, e.conf (T + d) = e.conf T := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
        calc e.conf (T + Nat.succ d) = e.conf (Nat.succ (T + d)) := by rw [Nat.add_succ]
          _ = Common.step sys alg (e.sched (T + d)) (e.adv (T + d)) (e.conf (T + d)) :=
            e.step_eq (T + d)
          _ = Common.step sys alg ∅ (e.adv (T + d)) (e.conf (T + d)) := by
            rw [h (T + d) (by omega)]
          _ = e.conf (T + d) :=
            Common.step_of_no_active sys alg (e.adv (T + d)) (e.conf (T + d))
          _ = e.conf T := ih
  exact key d

end MobilityMatters.Survey.Dispersion
