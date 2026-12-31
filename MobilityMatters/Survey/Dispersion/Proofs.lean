module

public import MobilityMatters.Survey.Dispersion.GridTimeBridge
public import MobilityMatters.Survey.Dispersion.GridMemoryBridge
public import MobilityMatters.Survey.Dispersion.GridOrientedLowerExports
public import MobilityMatters.Formalization.ObligationsDispersion
public import MobilityMatters.Theorems.DispersionRingVisible
public import MobilityMatters.Theorems.DispersionMoreAgentsLowerBound
public import MobilityMatters.Papers.DispersionModel
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import MobilityMatters.Survey.Dispersion.Models.Async
public import MobilityMatters.Survey.Dispersion.Models.Base
public import MobilityMatters.Survey.Dispersion.Models.Byzantine
public import MobilityMatters.Survey.Dispersion.Models.ByzantineGrid
public import MobilityMatters.Survey.Dispersion.Models.ByzantineRing
public import MobilityMatters.Survey.Dispersion.Models.Crash
public import MobilityMatters.Survey.Dispersion.Models.CrashGrid
public import MobilityMatters.Survey.Dispersion.Models.CrashGridOriented
public import MobilityMatters.Survey.Dispersion.Models.Directed
public import MobilityMatters.Survey.Dispersion.Models.DirectedHop
public import MobilityMatters.Survey.Dispersion.Models.Dynamic
public import MobilityMatters.Survey.Dispersion.Models.DynamicGlobal
public import MobilityMatters.Survey.Dispersion.Models.DynamicRing
public import MobilityMatters.Survey.Dispersion.Models.Global
public import MobilityMatters.Survey.Dispersion.Models.Grid
public import MobilityMatters.Survey.Dispersion.Models.GridOriented
public import MobilityMatters.Survey.Dispersion.Models.Ring
public import MobilityMatters.Survey.Dispersion.Models.Rooted
public import MobilityMatters.Survey.Dispersion.Models.Silent
public import MobilityMatters.Survey.Dispersion.Models.SilentRing
public import MobilityMatters.Survey.Dispersion.Models.StrongByzantine
public import MobilityMatters.Survey.Dispersion.Models.Tree
public import MobilityMatters.Survey.Dispersion.Models.TreeRooted
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Rooted
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Grid
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.CrashGridOriented
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.GridOriented
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Ring
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Global
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Byzantine
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.ByzantineRing
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DynamicGlobal
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Base
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DirectedHop
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.ByzantineGrid
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Async
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Tree
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Crash
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Silent
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.StrongByzantine
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.CrashGrid
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DynamicRing
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Directed
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Dynamic
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.SilentRing
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.TreeRooted

@[expose] public section

/-!
# The obligations of the survey's family `dispersion`

`MobilityMatters.Formalization/Claims.lean` states, for every variant of the survey's problem
*Dispersion*, the results, the lower bounds, the optimality claims and the open questions as
propositions over a model of the family, each under the assumptions of its own variant.  This
file discharges the obligations of the family that the **theorems of the library** settle, and
it leaves the others stated.

## The model of the family

The model of every variant is the assembled model of the mobile agents on graphs
(`MobilityMatters.Assemble.GraphAgents.assemble`), with the goal of the family
`Survey.Dispersion.familyGoal` -- the agents disperse: no node hosts two of them:

* an **instance** is a `GraphAgentInstance`: a port-labelled graph `G` on `n` nodes, the
  underlying simple graph `H`, the **team** of the agents, their **start** (which the
  adversary chooses, in every variant that does not designate it), their identifiers, and the
  data of the other families of the assembler;
* an **algorithm** is a *program* for the Look-Compute-Move engine of
  `Graphs/AgentsRound.lean`, with an output channel;
* the model **admits** an algorithm on the well-formed instances of its own team
  (`M.admits alg w := w.team = p.agents ∧ InstanceOk axes w`), so that a claim of the survey
  asks for one algorithm that works on every instance *of its own team*;
* the measures are the ones of the survey: the **memory** of an algorithm (the bits of its
  states and of what it carries; the label is the instance's, S11), the **time**
  (the number of rounds until the goal holds), the number of agents and of colours.

## What is discharged, and what is not

* **Twenty lower bounds are discharged non-vacuously** in models built on the papers' model
  `MobilityMatters.Papers.DispersionModel` (anonymous port-labelled graph, synchronous
  rounds, local communication, memory = the bits of the state, the label stored in the
  state), over the sub-families the survey's preconditions name:
  - `paperPathModel` (paths, all agents at one end): `Ω(k)` rounds (Kshemkalyani–Ali
    Theorem 2.1) for the variants `base`, `rooted`, `async`, `crash`, `byzantine`,
    `strong-byzantine`, and `Ω(log k)` bits (Augustine–Moses Theorem 2) for `base`,
    `rooted`, `async`, `tree`, `tree-rooted`, `crash`, `byzantine`;
  - `paperRingModel` (rings, all agents on one node): `Ω(k)` rounds and `Ω(log k)` bits for
    `ring`, `Ω(n)` rounds and `Ω(log n)` bits with `k = n` for `byzantine-ring`, `Ω(n)`
    rounds with `k = n` for `dynamic-ring` (static rings);
  - `trajectoryModel` (every algorithm whose agents cross one edge per round, whatever they
    communicate): `Ω(k)` rounds for `global` and `dynamic-global` (static paths).
  The models are not degenerate: the walker of the paper file meets the goal in every
  instance with `⌈log₂ k⌉` bits and `k − 1` rounds (`paperPathModel_nonvacuous`,
  `paperRingModel_nonvacuous`, `walkTrajectory_solves`), and the idle algorithm has `0`
  bits.
* **The square-grid TIME lower bound `Ω(√k)` is proved** in
  `GridTimeBridge.lean`, via a stronger-capability movement relaxation admitting all
  square-grid starts and feasible teams. Its coordinate-route solver proves nonvacuity;
  hard witnesses have both team and size unbounded. The clock-preserving projection
  `GridTime.paper_grid_deadline_lower_bound` proves the bound for arbitrary local
  port-labelled paper executions. This does not discharge the generated `model_grid`,
  nor any upper-bound row.
* **The square-grid total-memory lower bound `Ω(log k)` is proved** in
  `GridMemoryBridge.lean` through a stronger-observation counted-state model.
  The rule sees common world/configuration/clock data, but not its private index
  or an uncounted own identifier. A universal relaxed solver and admitted
  zero-bit candidates establish nonvacuity. `PaperFamily.run_eq` preserves the
  local paper engine and counted state exactly; separate recoverable-ID
  accounting covers the source's total-memory convention independently of
  cross-write semantics. Full source CCM cross-write simulation and the
  generated free-ID assembler are not certified. No source-local upper bound
  or memory optimality is inferred from the relaxed solver.
* **The oriented-grid TIME and MEMORY rows are corollaries of these same two
  arguments**, exported by `GridOrientedLowerExports.lean`. The movement class
  already permits arbitrary coordinate-aware trajectories, and the counted-ID
  initialization bound is independent of compass observations. This is not an
  implication from impossibility with fewer observations to impossibility with
  a compass; no operational equivalence of compass-labelled missing ports to
  the ordinary-port paper engine is asserted. These are two source exports,
  not two new independent proofs.
* **The generated models carry no lower bound yet.**  Before S11 they admitted ill-formed
  instances, and every `Ω`-obligation was discharged over them vacuously; S11 repaired the
  model (well-formedness in `admits`, the label not counted in the memory), the generated
  models now have solvers, and the vacuous discharges were withdrawn.  The obligations
  without a discharge in a papers' model are `STATED ONLY`.
* The two lower bounds of the variant "Rings and paths" were first discharged in the
  *visible-termination* model `M_vis` of `MobilityMatters.Formalization.ObligationsDispersion`,
  on instances with a **single** agent (where `Ω(log k)` is `0`); those theorems are kept,
  and superseded by `..._ring_0_paperRing` and `..._ring_1_paperRing`.
* The **explicit-termination question** of the variant "Arbitrary graph, arbitrary initial
  configuration" (`open_base_dispersion_1`: *can all agents terminate explicitly in `O(k)`
  rounds without any knowledge of `k`, `m` or `Δ`?*) and the **ring question**
  (`open_ring_dispersion_0`: *is `O(1)`-bit dispersion with termination possible on rings?*)
  are answered, in the negative, by the theorem of the library that says that **no** uniform
  deterministic algorithm terminates a dispersion on a ring at all, of any memory and of any
  time -- in the model in which a terminated agent is **invisible**, the model of
  [Molla2019Randomness] and [Das2021MemoryOptimal].  With **one extra bit of sensing** the
  answer is **yes**: *Straight-Settle* disperses the agents on a ring and terminates, with
  three bits of memory, in `O(k)` rounds.
* **Theorem A of the report `proof/dispersion-more-agents.md`** -- on the path with `n`
  nodes, with `k` agents at the root, every strategy that reaches the balanced
  configuration needs at least `⌈k/⌈k/n⌉⌉ - 1` rounds -- is the content the library has on
  the variant "More agents than nodes".  The survey records no time lower bound for that
  variant, so it discharges no obligation of the family.
* The **results of the papers** (the 52 `Claim`s), the tightness claims that contain one, the
  two `Needs` obligations of the variant `dynamic`, and the open questions the library does
  not answer are **not** discharged: the rows of `verify/survey/dispersion.md` say
  `STATED ONLY`.
-/

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace MobilityMatters.Survey.Dispersion.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Graphs

/-! ## The generated models after S11

The models `model_<variant>` assembled by `MobilityMatters.Assemble.GraphAgents.assemble`
**admit** an algorithm on the **well-formed** instances of its own team (`admits alg w :=
w.team = alg.agents ∧ InstanceOk axes w`, S11), and their memory measure counts the program's
states only (`instanceBits`, S11): the label an agent carries is part of the instance.  The
models are not vacuous: the idle algorithm of one agent meets the goal in every instance it
admits, in every variant (`assemble_dispersion_one_agent_solver`), and an algorithm of two
agents meets it on a well-formed instance of the variant `base`
(`model_dispersion_base_two_agents_solve`).

What still stands between the generated models and the papers' model
(`MobilityMatters.Papers.DispersionModel`):

* **a program of the generated model is uniform and has a fixed team**, and its engine is
  `labelledAgentSystem`; a bridge to `DispersionModel.run` needs a simulation lemma between
  the two engines (one edge per round for the time bound, the twin argument for the memory
  bound), which the library does not have.

The lower bounds are therefore discharged in models **built from the papers' model**, below,
over the sub-families the survey's preconditions name. -/

/-! ## The lower bounds in the papers' model

The model of `MobilityMatters.Papers.DispersionModel` (Augustine–Moses §2.1,
Kshemkalyani–Ali §2): an anonymous port-labelled graph, synchronous rounds, local
communication (an agent reads the multiset of the (state, entry port) pairs at its node),
an agent's whole memory is its state, and the label of an agent is stored in its initial
state.  An algorithm here **knows `k`** (it is a family `A k` of algorithms, one per team
size) -- more than the survey's uniform agents know, which only strengthens the lower
bounds -- and its memory in an instance of `k` agents is `⌈log₂ |Q_k|⌉` bits.  The labels
are drawn by the adversary from `{0, …, k - 1}` (injectively), as in the generated model
(`LabelsOk`).  The team `k` is part of the **instance**, and so is the start.

The instances are the sub-families named by the survey's preconditions: a **path with all
`k` agents at one end** (Kshemkalyani–Ali Theorem 2.1; "an initial configuration with
co-located agents (rooted suffices)" for the memory bound), and a **ring with all `k`
agents on one node** (the variant "Rings and paths"; with `k = n` for the variants whose
precondition says so).  A start of this kind is one the adversary may choose in every
variant whose start is arbitrary, a path is a tree, and a fault-tolerant algorithm meets
the goal in the executions in which the adversary corrupts no agent (the generated model
allows `goodCount = team` in every faulty variant, `GoodCountOk`). -/

section PaperModel

open MobilityMatters.Papers.DispersionModel SimpleGraph

/-- The local finiteness of the path (its adjacency is decided classically). -/
@[instance_reducible] noncomputable def pathLocallyFinite (n : ℕ) :
    (pathGraph n).LocallyFinite := by
  classical
  infer_instance

attribute [local instance] pathLocallyFinite

/-- **An algorithm of the papers' model**: for every team size `k`, an algorithm with labels
in `Fin k` and `states k` states. -/
structure PaperAlgo where
  /-- the number of states of an agent, for a team of `k` agents -/
  states : ℕ → ℕ
  /-- the algorithm for a team of `k` agents -/
  A : ∀ k, MobilityMatters.Papers.DispersionModel.Algo (Fin k) (Fin (states k))

section Generic

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- The algorithm disperses the `k` agents started on the node `r`, for every injective
labelling. -/
def PaperAlgo.SolvesAt (alg : PaperAlgo) (P : PortLabelling G) (k : ℕ) (r : V) : Prop :=
  ∀ lab : Fin k → Fin k, Function.Injective lab →
    ReachesDispersion (alg.A k) P lab (fun _ => r)

/-- `T` bounds the time: for every injective labelling, a dispersed configuration is
reached by round `T`. -/
def PaperAlgo.TimeOKAt (alg : PaperAlgo) (P : PortLabelling G) (k : ℕ) (r : V) (T : ℕ) :
    Prop :=
  ∀ lab : Fin k → Fin k, Function.Injective lab →
    ∃ t ≤ T, Dispersed (run (alg.A k) P lab (fun _ => r) t)

/-- **The time**: the least uniform bound on the round of the first dispersed
configuration, in the worst case over the labellings (`0` if there is none). -/
noncomputable def PaperAlgo.timeAt (alg : PaperAlgo) (P : PortLabelling G) (k : ℕ) (r : V) :
    ℕ :=
  sInf {T | alg.TimeOKAt P k r T}

/-- **The memory**, in bits: `⌈log₂ |Q_k|⌉`. -/
def PaperAlgo.bitsAt (alg : PaperAlgo) (k : ℕ) : ℕ :=
  Common.bits (S := Fin (alg.states k))

/-- An algorithm that disperses for every labelling has a uniform time bound (there are
finitely many labellings). -/
theorem PaperAlgo.timeOKAt_of_solvesAt {alg : PaperAlgo} {P : PortLabelling G} {k : ℕ}
    {r : V} (h : alg.SolvesAt P k r) : ∃ T, alg.TimeOKAt P k r T := by
  classical
  have hf : ∀ lab : Fin k → Fin k, ∃ T, Function.Injective lab →
      Dispersed (run (alg.A k) P lab (fun _ => r) T) := by
    intro lab
    by_cases hl : Function.Injective lab
    · obtain ⟨T, hT⟩ := h lab hl
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h' => absurd h' hl⟩
  choose f hf using hf
  exact ⟨Finset.univ.sup f, fun lab hl =>
    ⟨f lab, Finset.le_sup (Finset.mem_univ lab), hf lab hl⟩⟩

/-- The run with the identity labelling is dispersed by round `timeAt`. -/
theorem PaperAlgo.timeAt_spec {alg : PaperAlgo} {P : PortLabelling G} {k : ℕ} {r : V}
    (h : alg.SolvesAt P k r) :
    ∃ t ≤ alg.timeAt P k r, Dispersed (run (alg.A k) P (fun i => i) (fun _ => r) t) :=
  (Nat.sInf_mem (alg.timeOKAt_of_solvesAt h)) (fun i => i) (fun _ _ h => h)

/-- **Augustine–Moses Theorem 2, in the model**: an algorithm that disperses `k` agents
started on one node has at least `⌈log₂ k⌉` bits. -/
theorem PaperAlgo.bitsAt_ge {alg : PaperAlgo} {P : PortLabelling G} {k : ℕ} {r : V}
    (h : alg.SolvesAt P k r) : Nat.clog 2 k ≤ alg.bitsAt k :=
  theorem2_bits (h (fun i => i) (fun _ _ h => h))

end Generic

/-- `⌊log₂ k⌋ ≤ ⌈log₂ k⌉`. -/
theorem log2_le_clog (k : ℕ) : Nat.log2 k ≤ Nat.clog 2 k := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_le_clog 2 k

/-- **The walker** of `Papers/DispersionModel.lean` as an algorithm of the model: `k`
states for a team of `k` agents. -/
def walkerAlgo : PaperAlgo := ⟨fun k => k, fun k => walker k⟩

/-- **The idle algorithm**: one state (`0` bits), nobody moves. -/
def idleAlgo : PaperAlgo := ⟨fun _ => 1, fun _ => ⟨fun _ => 0, fun q _ _ _ => (q, none)⟩⟩

/-- The walker has `⌈log₂ k⌉` bits. -/
theorem walkerAlgo_bits (k : ℕ) : walkerAlgo.bitsAt k = Nat.clog 2 k :=
  Common.bits_fin k

/-- The idle algorithm has `0` bits: the values below every memory bound exist. -/
theorem idleAlgo_bits (k : ℕ) : idleAlgo.bitsAt k = 0 := by
  show Common.bits (S := Fin 1) = 0
  rw [Common.bits_fin]
  rfl

/-- The idle algorithm takes time `0` on every instance with two agents or more (it never
disperses, and the time of an algorithm without a time bound is `0`): the values below every
time bound exist. -/
theorem idleAlgo_timeAt {V : Type} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (P : PortLabelling G) (k : ℕ) (r : V) (hk : 2 ≤ k) : idleAlgo.timeAt P k r = 0 := by
  apply Nat.sInf_eq_zero.mpr
  right
  ext T
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hT
  obtain ⟨t, _, hd⟩ := hT (fun i => i) (fun _ _ h => h)
  exact theorem2_impossible (idleAlgo.A k) P (fun i => i) r
    (by show Fintype.card (Fin 1) < k; rw [Fintype.card_fin]; omega) t hd

/-! ### Paths, all agents at one end -/

/-- **An instance on the path**: `n` nodes, `k ≤ n` agents, any port labelling; the agents
start at the end `0` (Kshemkalyani–Ali Theorem 2.1). -/
structure PathInst where
  /-- the number of nodes -/
  n : ℕ
  /-- the number of agents -/
  k : ℕ
  hk : 1 ≤ k
  hkn : k ≤ n
  /-- the port labelling, chosen by the adversary -/
  P : PortLabelling (pathGraph n)

theorem PathInst.npos (w : PathInst) : 0 < w.n := by have := w.hk; have := w.hkn; omega

/-- The end `0` of the path, where the agents start. -/
def PathInst.root (w : PathInst) : Fin w.n := ⟨0, w.npos⟩

/-- **The model of a variant, built on the papers' model, over the paths rooted at an
end.**  The goal is to reach a dispersed configuration (the weakest goal of dispersion, so
the lower bounds are the strongest); the time is `timeAt`, the memory `bitsAt`. -/
noncomputable def paperPathModel (asm : Assumptions) : Model where
  assumptions := asm
  World := PathInst
  Algo := PaperAlgo
  goal alg w := alg.SolvesAt w.P w.k w.root
  Solves alg w := alg.SolvesAt w.P w.k w.root
  team w := w.k
  size w := w.n
  edges w := w.n - 1
  degree w := min 2 (w.n - 1)
  agents _ := 0
  colours _ := 1
  bits alg w := alg.bitsAt w.k
  time alg w := alg.timeAt w.P w.k w.root

/-- **Kshemkalyani–Ali Theorem 2.1, in the model**: `k − 1 ≤ time`. -/
theorem paperPath_time_ge {alg : PaperAlgo} {w : PathInst}
    (h : alg.SolvesAt w.P w.k w.root) : w.k - 1 ≤ alg.timeAt w.P w.k w.root := by
  obtain ⟨t, ht, hd⟩ := PaperAlgo.timeAt_spec h
  have := theorem2_1 w.npos (alg.A w.k) w.P (fun i => i) t hd
  omega

/-- **Non-vacuity on the paths**: the walker meets the goal in every instance, with time
exactly `k − 1` and memory exactly `⌈log₂ k⌉` bits (both bounds are attained), and the idle
algorithm, with `0` bits and time `0`, shows that the smaller values exist. -/
theorem paperPathModel_nonvacuous (asm : Assumptions) :
    (∀ w, (paperPathModel asm).Solves walkerAlgo w) ∧
    (∀ w : PathInst, (paperPathModel asm).time walkerAlgo w = w.k - 1) ∧
    (∀ w : PathInst, (paperPathModel asm).bits walkerAlgo w = Nat.clog 2 w.k) ∧
    (∀ w : PathInst, (paperPathModel asm).bits idleAlgo w = 0) ∧
    (∀ w : PathInst, 2 ≤ w.k → (paperPathModel asm).time idleAlgo w = 0) := by
  have hsol : ∀ w : PathInst, walkerAlgo.SolvesAt w.P w.k w.root := fun w lab hlab =>
    ⟨w.k - 1, (walker_disperses w.P w.npos w.hkn lab hlab).1⟩
  refine ⟨hsol, fun w => ?_, fun w => walkerAlgo_bits w.k, fun w => idleAlgo_bits w.k,
    fun w hk => idleAlgo_timeAt w.P w.k w.root hk⟩
  exact le_antisymm (Nat.sInf_le fun lab hlab =>
      ⟨w.k - 1, le_rfl, (walker_disperses w.P w.npos w.hkn lab hlab).1⟩)
    (paperPath_time_ge (hsol w))

/-- The instance with `m` nodes and `m` agents, with some port labelling. -/
noncomputable def pathInst (m : ℕ) (hm : 1 ≤ m) : PathInst := by
  classical
  exact ⟨m, m, hm, le_rfl, Classical.choice PortLabelling.exists⟩

theorem pathInst_k (m : ℕ) (hm : 1 ≤ m) : (pathInst m hm).k = m := rfl

/-- **`Ω(k)` rounds on the paths** (Kshemkalyani–Ali Theorem 2.1), in the `Ω`-shape of the
Framework with the team from the instance (`NeedsOmegaT`: the growth clause), with the
constant `2`, on the instances with `k = n`. -/
theorem paperPath_time (asm : Assumptions) :
    NeedsOmegaT (paperPathModel asm) (fun alg w => (paperPathModel asm).time alg w)
      (fun w => (paperPathModel asm).team w) := by
  intro alg hsol
  refine ⟨2, by norm_num, fun N => ⟨pathInst (max N 2) (by omega), trivial, trivial, ?_, ?_⟩⟩
  · show N ≤ max N 2
    omega
  · have := paperPath_time_ge (hsol (pathInst (max N 2) (by omega)) trivial trivial)
    show (pathInst (max N 2) (by omega)).k ≤ 2 * alg.timeAt _ _ _ + 2
    rw [pathInst_k] at this ⊢
    omega

/-- `N ≤ log₂ k` as soon as `2^N ≤ k`. -/
theorem le_log2_of_pow_le {N k : ℕ} (h : 2 ^ N ≤ k) : N ≤ Nat.log2 k :=
  (Nat.le_log2 (by have := Nat.one_le_two_pow (n := N); omega)).2 h

/-- **`Ω(log k)` bits on the paths** (Augustine–Moses Theorem 2), in the `Ω`-shape of the
Framework with the team from the instance (`NeedsOmegaT`: the witness has `2^N` agents), with
the constant `1`; it holds on **every** instance. -/
theorem paperPath_bits (asm : Assumptions) :
    NeedsOmegaT (paperPathModel asm) (fun alg w => (paperPathModel asm).bits alg w)
      (fun w => Nat.log2 ((paperPathModel asm).team w)) := by
  intro alg hsol
  refine ⟨1, by norm_num, fun N =>
    ⟨pathInst (2 ^ N) Nat.one_le_two_pow, trivial, trivial, ?_, ?_⟩⟩
  · exact le_log2_of_pow_le le_rfl
  · rw [one_mul]
    exact Nat.le_add_right_of_le ((log2_le_clog _).trans
      (PaperAlgo.bitsAt_ge (hsol (pathInst (2 ^ N) Nat.one_le_two_pow) trivial trivial)))

/-! ### Rings, all agents on one node -/

section Ring

open Fin.CommRing

variable {m : ℕ}

/-- The adjacency of the ring of `m + 3` nodes. -/
theorem cyc_adj_iff {u v : Fin (m + 3)} :
    (cycleGraph (m + 3)).Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  show (cycleGraph (m + 1 + 2)).Adj u v ↔ _
  rw [cycleGraph_adj]
  constructor
  · rintro (h | h)
    · right; linear_combination -h
    · left; linear_combination h
  · rintro (h | h)
    · right; linear_combination h
    · left; linear_combination -h

/-- A walk of length `L` on the ring from `u` ends at `u + a - b` with `a + b = L`. -/
theorem cyc_walk {u v : Fin (m + 3)} (p : (cycleGraph (m + 3)).Walk u v) :
    ∃ a b : ℕ, a + b = p.length ∧ v = u + (a : Fin (m + 3)) - (b : Fin (m + 3)) := by
  induction p with
  | nil => exact ⟨0, 0, rfl, by simp⟩
  | @cons u u' v h p ih =>
    obtain ⟨a, b, hab, hv⟩ := ih
    rcases cyc_adj_iff.mp h with h' | h'
    · refine ⟨a + 1, b, by simp [Walk.length_cons]; omega, ?_⟩
      rw [hv, h']
      push_cast
      ring
    · refine ⟨a, b + 1, by simp [Walk.length_cons]; omega, ?_⟩
      rw [hv, h']
      push_cast
      ring

/-- **Kshemkalyani–Ali Theorem 2.1 on the ring**: from a rooted start, a dispersed
configuration reached at round `T` has `k ≤ 2 T + 1` (the ball of radius `T` of the ring has
at most `2 T + 1` nodes). -/
theorem ring_card_le {L Q : Type*} {k : ℕ} (A : MobilityMatters.Papers.DispersionModel.Algo L Q)
    (P : PortLabelling (cycleGraph (m + 3))) (lab : Fin k → L) (r : Fin (m + 3)) (T : ℕ)
    (hd : Dispersed (run A P lab (fun _ => r) T)) : k ≤ 2 * T + 1 := by
  have hw : ∀ i, ∃ a b : ℕ, a + b ≤ T ∧
      (run A P lab (fun _ => r) T).pos i = r + (a : Fin (m + 3)) - (b : Fin (m + 3)) := by
    intro i
    obtain ⟨p, hp⟩ := exists_walk_run A P lab (fun _ => r) i T
    obtain ⟨a, b, hab, hv⟩ := cyc_walk p
    exact ⟨a, b, by omega, hv⟩
  choose a b hab hv using hw
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k)))
    (t := Finset.range (2 * T + 1)) (fun i => a i + T - b i)
    (by
      intro i _
      simp only [Finset.coe_range, Set.mem_Iio]
      have := hab i
      omega)
    (by
      intro i _ j _ hij
      simp only at hij
      apply hd
      have h1 : a i + b j = a j + b i := by have := hab i; have := hab j; omega
      have h2 : ((a i : ℕ) : Fin (m + 3)) + ((b j : ℕ) : Fin (m + 3)) =
          ((a j : ℕ) : Fin (m + 3)) + ((b i : ℕ) : Fin (m + 3)) := by
        have := congrArg (fun x : ℕ => (x : Fin (m + 3))) h1
        simpa only [Nat.cast_add] using this
      rw [hv i, hv j]
      linear_combination h2)
  simpa using this

variable (P : PortLabelling (cycleGraph (m + 3)))

theorem cyc_degree (v : Fin (m + 3)) : (cycleGraph (m + 3)).degree v = 2 :=
  cycleGraph_degree_three_le

/-- The direction of the port `0` of the root: `+1` or `-1`. -/
noncomputable def ringDir (r : Fin (m + 3)) : Fin (m + 3) :=
  P.neighbour r ⟨0, by rw [cyc_degree]; omega⟩ - r

theorem ringDir_cases (r : Fin (m + 3)) : ringDir P r = 1 ∨ ringDir P r = -1 := by
  have h := P.adj r ⟨0, by rw [cyc_degree]; omega⟩
  rcases cyc_adj_iff.mp h with h' | h'
  · left; unfold ringDir; rw [h']; ring
  · right; unfold ringDir; rw [h']; ring

theorem ringDir_mul_self (r : Fin (m + 3)) : ringDir P r * ringDir P r = 1 := by
  rcases ringDir_cases P r with h | h <;> rw [h] <;> ring

/-- The entry port of an agent that walks in the direction `s` leads back to `v - s`. -/
def REntryOK (s v : Fin (m + 3)) (e : Option ℕ) : Prop :=
  ∃ e' : Fin ((cycleGraph (m + 3)).degree v), e = some e'.val ∧ P.neighbour v e' = v - s

/-- The walker's forward port leads to `v + s`. -/
def RFwdOK (s v : Fin (m + 3)) (e : Option ℕ) : Prop :=
  ∃ p, fwdPort ((cycleGraph (m + 3)).degree v) e = some p ∧ P.neighbour v p = v + s

theorem rfwd_root (r : Fin (m + 3)) : RFwdOK P (ringDir P r) r none := by
  have h0 : 0 < (cycleGraph (m + 3)).degree r := by rw [cyc_degree]; omega
  refine ⟨⟨0, h0⟩, by simp [fwdPort, h0], ?_⟩
  unfold ringDir
  ring

theorem rfwd_entry (r v : Fin (m + 3)) (e : Option ℕ) (he : REntryOK P (ringDir P r) v e) :
    RFwdOK P (ringDir P r) v e := by
  obtain ⟨e', rfl, he'⟩ := he
  have hd : (cycleGraph (m + 3)).degree v = 2 := cyc_degree v
  have h0 : 0 < (cycleGraph (m + 3)).degree v := by omega
  have h1 : 1 < (cycleGraph (m + 3)).degree v := by omega
  obtain ⟨p, hp, hpe⟩ : ∃ p : Fin ((cycleGraph (m + 3)).degree v),
      fwdPort ((cycleGraph (m + 3)).degree v) (some e'.val) = some p ∧ p ≠ e' := by
    by_cases hz : e'.val = 0
    · refine ⟨⟨1, h1⟩, by simp [fwdPort, hz, h1], fun h => ?_⟩
      have := congrArg Fin.val h
      simp at this
      omega
    · refine ⟨⟨0, h0⟩, by simp [fwdPort, hz, h0], fun h => hz ?_⟩
      have := congrArg Fin.val h
      simp at this
      omega
  refine ⟨p, hp, ?_⟩
  have hne : P.neighbour v p ≠ v - ringDir P r := fun h =>
    hpe (P.injective v (h.trans he'.symm))
  rcases cyc_adj_iff.mp (P.adj v p) with h' | h' <;> rcases ringDir_cases P r with hs | hs <;>
    rw [hs] at hne ⊢ <;> rw [h'] at hne ⊢
  all_goals first
    | ring1
    | exact absurd (by ring1) hne

theorem ring_walker_stay {k : ℕ} (c : Cfg (Fin (m + 3)) (Fin k) k) (i : Fin k)
    (h : (c.st i).val = 0) :
    (step (walker k) P c).pos i = c.pos i ∧ (step (walker k) P c).st i = c.st i ∧
      (step (walker k) P c).entry i = c.entry i := by
  simp [step, localStep, walker, h, move]

theorem ring_walker_go {k : ℕ} (c : Cfg (Fin (m + 3)) (Fin k) k) (i : Fin k)
    (h : (c.st i).val ≠ 0) (p : Fin ((cycleGraph (m + 3)).degree (c.pos i)))
    (hp : fwdPort ((cycleGraph (m + 3)).degree (c.pos i)) (c.entry i) = some p) :
    (step (walker k) P c).pos i = P.neighbour (c.pos i) p ∧
      ((step (walker k) P c).st i).val = (c.st i).val - 1 ∧
      (step (walker k) P c).entry i =
        some (P.reverse (c.pos i) (P.neighbour (c.pos i) p) (P.adj _ p)).val := by
  simp [step, localStep, walker, h, hp, move]

/-- **The invariant of the walker on the ring**: every agent walks in the direction of the
port `0` of the root; the agent with label `ℓ` is at `r + s · min t ℓ` after `t` rounds. -/
theorem ring_walker_inv {k : ℕ} (r : Fin (m + 3)) (lab : Fin k → Fin k) (i : Fin k) :
    ∀ t, (run (walker k) P lab (fun _ => r) t).pos i =
        r + ringDir P r * ((min t (lab i).val : ℕ) : Fin (m + 3)) ∧
      ((run (walker k) P lab (fun _ => r) t).st i).val = (lab i).val - min t (lab i).val ∧
      (min t (lab i).val = 0 → (run (walker k) P lab (fun _ => r) t).entry i = none) ∧
      (0 < min t (lab i).val → REntryOK P (ringDir P r)
        ((run (walker k) P lab (fun _ => r) t).pos i)
        ((run (walker k) P lab (fun _ => r) t).entry i)) := by
  intro t
  induction t with
  | zero =>
    refine ⟨by simp [run, start], by simp [run, start, walker], fun _ => rfl,
      fun h => by simp at h⟩
  | succ t ih =>
    obtain ⟨hpos, hst, hnone, hent⟩ := ih
    set c := run (walker k) P lab (fun _ => r) t with hc
    have hrun : run (walker k) P lab (fun _ => r) (t + 1) = step (walker k) P c := rfl
    rw [hrun]
    by_cases hle : (lab i).val ≤ t
    · have hm : min t (lab i).val = (lab i).val := min_eq_right hle
      have hm' : min (t + 1) (lab i).val = (lab i).val := min_eq_right (by omega)
      obtain ⟨h1, h2, h3⟩ := ring_walker_stay P c i (by rw [hst, hm]; simp)
      rw [h1, h2, h3, hm']
      rw [hm] at hpos hst hnone hent
      exact ⟨hpos, hst, hnone, hent⟩
    · have hm : min t (lab i).val = t := min_eq_left (by omega)
      have hm' : min (t + 1) (lab i).val = t + 1 := min_eq_left (by omega)
      rw [hm] at hpos hst hnone hent
      have hfwd : RFwdOK P (ringDir P r) (c.pos i) (c.entry i) := by
        by_cases ht : t = 0
        · rw [hnone ht, hpos, ht]
          simpa using rfwd_root P r
        · exact rfwd_entry P r _ _ (hent (Nat.pos_of_ne_zero ht))
      obtain ⟨p, hp, hnext⟩ := hfwd
      obtain ⟨h1, h2, h3⟩ := ring_walker_go P c i (by rw [hst]; omega) p hp
      rw [hm']
      refine ⟨?_, by rw [h2, hst]; omega, fun h => by omega, fun _ => ?_⟩
      · rw [h1, hnext, hpos]
        push_cast
        ring
      · rw [h1, h3]
        refine ⟨P.reverse (c.pos i) (P.neighbour (c.pos i) p) (P.adj _ p), rfl, ?_⟩
        rw [P.reverse_neighbour, hnext]
        ring

/-- **The witness on the ring**: from any node `r` of the ring of `m + 3` nodes and for every
port labelling, the walker disperses `k ≤ m + 3` agents at round `k − 1`. -/
theorem ring_walker_disperses {k : ℕ} (hk : k ≤ m + 3) (r : Fin (m + 3))
    (lab : Fin k → Fin k) (hlab : Function.Injective lab) :
    Dispersed (run (walker k) P lab (fun _ => r) (k - 1)) := by
  intro i j hij
  have hi := (ring_walker_inv P r lab i (k - 1)).1
  have hj := (ring_walker_inv P r lab j (k - 1)).1
  have hmi : min (k - 1) (lab i).val = (lab i).val :=
    min_eq_right (by have := (lab i).isLt; omega)
  have hmj : min (k - 1) (lab j).val = (lab j).val :=
    min_eq_right (by have := (lab j).isLt; omega)
  rw [hmi] at hi
  rw [hmj] at hj
  have h1 : ringDir P r * (((lab i).val : ℕ) : Fin (m + 3)) =
      ringDir P r * (((lab j).val : ℕ) : Fin (m + 3)) := by
    have := hi.symm.trans (hij.trans hj)
    linear_combination this
  have h2 : (((lab i).val : ℕ) : Fin (m + 3)) = (((lab j).val : ℕ) : Fin (m + 3)) := by
    have := congrArg (fun x => ringDir P r * x) h1
    simp only [← mul_assoc, ringDir_mul_self, one_mul] at this
    exact this
  have h3 := congrArg Fin.val h2
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by have := (lab i).isLt; omega),
    Nat.mod_eq_of_lt (by have := (lab j).isLt; omega)] at h3
  exact hlab (Fin.ext h3)

end Ring

/-- **An instance on the ring**: `m + 3` nodes, `k ≤ m + 3` agents, any port labelling, all
the agents on the node `r` (both chosen by the adversary). -/
structure RingInst where
  /-- the ring has `m + 3` nodes -/
  m : ℕ
  /-- the number of agents -/
  k : ℕ
  hk : 1 ≤ k
  hkn : k ≤ m + 3
  /-- the port labelling -/
  P : PortLabelling (cycleGraph (m + 3))
  /-- the node every agent starts on -/
  r : Fin (m + 3)

/-- **The model of a variant, built on the papers' model, over the rings with a rooted
start**, restricted to the instances `Fam` (all of them, or those with `k = n`). -/
noncomputable def paperRingModel (asm : Assumptions) (Fam : RingInst → Prop) : Model where
  assumptions := asm
  World := {w : RingInst // Fam w}
  Algo := PaperAlgo
  goal alg w := alg.SolvesAt w.1.P w.1.k w.1.r
  Solves alg w := alg.SolvesAt w.1.P w.1.k w.1.r
  team w := w.1.k
  size w := w.1.m + 3
  edges w := w.1.m + 3
  degree _ := 2
  agents _ := 0
  colours _ := 1
  bits alg w := alg.bitsAt w.1.k
  time alg w := alg.timeAt w.1.P w.1.k w.1.r

/-- The variants "Rings and paths": every ring instance. -/
def AllRings : RingInst → Prop := fun _ => True

/-- The variants whose precondition is `k = n`. -/
def FullRings : RingInst → Prop := fun w => w.k = w.m + 3

/-- The ring of `m + 3` nodes with `m + 3` agents, with some port labelling. -/
noncomputable def ringInstFull (m : ℕ) : RingInst := by
  classical
  exact ⟨m, m + 3, by omega, le_rfl, Classical.choice PortLabelling.exists, 0⟩

theorem ringInstFull_k (m : ℕ) : (ringInstFull m).k = m + 3 := rfl

/-- On the ring, `k ≤ 2 · time + 1`. -/
theorem paperRing_time_ge {alg : PaperAlgo} {w : RingInst} (h : alg.SolvesAt w.P w.k w.r) :
    w.k ≤ 2 * alg.timeAt w.P w.k w.r + 1 := by
  obtain ⟨t, ht, hd⟩ := PaperAlgo.timeAt_spec h
  have := ring_card_le (alg.A w.k) w.P (fun i => i) w.r t hd
  omega

/-- **Non-vacuity on the rings**: the walker meets the goal in every ring instance, with
`⌈log₂ k⌉` bits and at most `k − 1` rounds; the idle algorithm has `0` bits. -/
theorem paperRingModel_nonvacuous (asm : Assumptions) (Fam : RingInst → Prop) :
    (∀ w, (paperRingModel asm Fam).Solves walkerAlgo w) ∧
    (∀ w : {w : RingInst // Fam w}, (paperRingModel asm Fam).time walkerAlgo w ≤ w.1.k - 1) ∧
    (∀ w : {w : RingInst // Fam w},
      (paperRingModel asm Fam).bits walkerAlgo w = Nat.clog 2 w.1.k) ∧
    (∀ w : {w : RingInst // Fam w}, (paperRingModel asm Fam).bits idleAlgo w = 0) := by
  refine ⟨fun w lab hlab => ⟨w.1.k - 1, ring_walker_disperses w.1.P w.1.hkn w.1.r lab hlab⟩,
    fun w => Nat.sInf_le fun lab hlab =>
      ⟨w.1.k - 1, le_rfl, ring_walker_disperses w.1.P w.1.hkn w.1.r lab hlab⟩,
    fun w => walkerAlgo_bits w.1.k, fun w => idleAlgo_bits w.1.k⟩

/-- **`Ω(k)` rounds on the rings**, with the constant `3`, on the instances with `k = n`. -/
theorem paperRing_time (asm : Assumptions) (Fam : RingInst → Prop)
    (hFam : ∀ m, Fam (ringInstFull m)) :
    NeedsOmegaT (paperRingModel asm Fam) (fun alg w => (paperRingModel asm Fam).time alg w)
      (fun w => (paperRingModel asm Fam).team w) := by
  intro alg hsol
  refine ⟨3, by norm_num, fun N => ⟨⟨ringInstFull N, hFam N⟩, trivial, trivial, ?_, ?_⟩⟩
  · show N ≤ N + 3
    omega
  · have := paperRing_time_ge (w := ringInstFull N)
      (hsol ⟨ringInstFull N, hFam N⟩ trivial trivial)
    show (ringInstFull N).k ≤
      3 * alg.timeAt (ringInstFull N).P (ringInstFull N).k (ringInstFull N).r + 3
    rw [ringInstFull_k] at this ⊢
    omega

/-- **`Ω(n)` rounds on the rings with `k = n`**, with the constant `3`, the precondition
`k = n` being the instance predicate of the bound. -/
theorem paperRing_time_size (asm : Assumptions) (Fam : RingInst → Prop)
    (hFam : ∀ m, Fam (ringInstFull m)) :
    NeedsOmegaT (paperRingModel asm Fam) (fun alg w => (paperRingModel asm Fam).time alg w)
      (fun w => (paperRingModel asm Fam).size w)
      (fun w => (paperRingModel asm Fam).team w = (paperRingModel asm Fam).size w) := by
  intro alg hsol
  refine ⟨3, by norm_num, fun N => ⟨⟨ringInstFull N, hFam N⟩, trivial, rfl, ?_, ?_⟩⟩
  · show N ≤ N + 3
    omega
  · have := paperRing_time_ge (w := ringInstFull N)
      (hsol ⟨ringInstFull N, hFam N⟩ trivial rfl)
    show N + 3 ≤ 3 * alg.timeAt (ringInstFull N).P (ringInstFull N).k (ringInstFull N).r + 3
    rw [ringInstFull_k] at this ⊢
    omega

/-- **`Ω(log k)` bits on the rings**, with the constant `1`. -/
theorem paperRing_bits (asm : Assumptions) (Fam : RingInst → Prop)
    (hFam : ∀ m, Fam (ringInstFull m)) :
    NeedsOmegaT (paperRingModel asm Fam) (fun alg w => (paperRingModel asm Fam).bits alg w)
      (fun w => Nat.log2 ((paperRingModel asm Fam).team w)) := by
  intro alg hsol
  refine ⟨1, by norm_num, fun N =>
    ⟨⟨ringInstFull (2 ^ N), hFam _⟩, trivial, trivial, ?_, ?_⟩⟩
  · show N ≤ Nat.log2 (ringInstFull (2 ^ N)).k
    rw [ringInstFull_k]
    exact le_log2_of_pow_le (Nat.le_add_right _ _)
  · rw [one_mul]
    exact Nat.le_add_right_of_le ((log2_le_clog _).trans
      (PaperAlgo.bitsAt_ge (hsol ⟨ringInstFull (2 ^ N), hFam _⟩ trivial trivial)))

/-- **`Ω(log n)` bits on the rings with `k = n`**, with the constant `1`. -/
theorem paperRing_bits_size (asm : Assumptions) :
    NeedsOmegaT (paperRingModel asm FullRings)
      (fun alg w => (paperRingModel asm FullRings).bits alg w)
      (fun w => Nat.log2 ((paperRingModel asm FullRings).size w))
      (fun w => (paperRingModel asm FullRings).team w = (paperRingModel asm FullRings).size w) := by
  intro alg hsol
  refine ⟨1, by norm_num, fun N =>
    ⟨⟨ringInstFull (2 ^ N), rfl⟩, trivial, rfl, ?_, ?_⟩⟩
  · show N ≤ Nat.log2 (2 ^ N + 3)
    exact le_log2_of_pow_le (Nat.le_add_right _ _)
  · rw [one_mul]
    have := PaperAlgo.bitsAt_ge (hsol ⟨ringInstFull (2 ^ N), rfl⟩ trivial rfl)
    show Nat.log2 (2 ^ N + 3) ≤ alg.bitsAt (ringInstFull (2 ^ N)).k + 1
    rw [ringInstFull_k] at this ⊢
    exact Nat.le_add_right_of_le ((log2_le_clog _).trans this)

/-! ### Trajectories: the time bound for any algorithm

The `Ω(k)` time bound needs nothing of the algorithm but that **an agent crosses at most one
edge per round** (the survey's precondition: "holds for randomized algorithms, unbounded
memory and global communication").  The model below has as its algorithms the
**trajectories** themselves: for every instance and every labelling, a position of every
agent in every round, starting at the root and moving along at most one edge per round.
Every execution of an algorithm with global communication, of any memory, is such a
trajectory, so a lower bound on the trajectories is one on those algorithms.  The model is
for the time bound only (it has no memory measure). -/

/-- **A trajectory** of the agents on every path instance, for every labelling. -/
structure Trajectory where
  /-- the node of the agent `i` at round `t`, with the labelling `lab` -/
  pos : (w : PathInst) → (Fin w.k → Fin w.k) → ℕ → Fin w.k → Fin w.n

/-- The trajectory starts at the root and moves along at most one edge per round. -/
def Trajectory.Legal (τ : Trajectory) (w : PathInst) (lab : Fin w.k → Fin w.k) : Prop :=
  (∀ i, τ.pos w lab 0 i = w.root) ∧
    ∀ t i, τ.pos w lab (t + 1) i = τ.pos w lab t i ∨
      (pathGraph w.n).Adj (τ.pos w lab t i) (τ.pos w lab (t + 1) i)

/-- The trajectory is legal and reaches a dispersed configuration, for every injective
labelling. -/
def Trajectory.Solves (τ : Trajectory) (w : PathInst) : Prop :=
  ∀ lab : Fin w.k → Fin w.k, Function.Injective lab →
    τ.Legal w lab ∧ ∃ T, Function.Injective (τ.pos w lab T)

/-- The time of a trajectory: the least uniform bound on its first dispersed round. -/
noncomputable def Trajectory.time (τ : Trajectory) (w : PathInst) : ℕ :=
  sInf {T | ∀ lab : Fin w.k → Fin w.k, Function.Injective lab →
    ∃ t ≤ T, Function.Injective (τ.pos w lab t)}

/-- **The model of a variant over the trajectories on the paths rooted at an end.** -/
noncomputable def trajectoryModel (asm : Assumptions) : Model where
  assumptions := asm
  World := PathInst
  Algo := Trajectory
  goal τ w := τ.Solves w
  Solves τ w := τ.Solves w
  team w := w.k
  size w := w.n
  edges w := w.n - 1
  degree w := min 2 (w.n - 1)
  agents _ := 0
  colours _ := 1
  bits _ _ := 0
  time τ w := τ.time w

/-- A legal trajectory is at a node `≤ t` after `t` rounds. -/
theorem Trajectory.val_le {τ : Trajectory} {w : PathInst} {lab : Fin w.k → Fin w.k}
    (h : τ.Legal w lab) (i : Fin w.k) : ∀ t, (τ.pos w lab t i).val ≤ t := by
  intro t
  induction t with
  | zero => rw [h.1 i]; rfl
  | succ t ih =>
    rcases h.2 t i with h' | h'
    · rw [h']; omega
    · rw [pathGraph_adj] at h'
      omega

/-- **Kshemkalyani–Ali Theorem 2.1 for the trajectories**: `k − 1 ≤ time`. -/
theorem Trajectory.time_ge {τ : Trajectory} {w : PathInst} (h : τ.Solves w) :
    w.k - 1 ≤ τ.time w := by
  classical
  have hne : ∃ T, ∀ lab : Fin w.k → Fin w.k, Function.Injective lab →
      ∃ t ≤ T, Function.Injective (τ.pos w lab t) := by
    have hf : ∀ lab : Fin w.k → Fin w.k, ∃ T, Function.Injective lab →
        Function.Injective (τ.pos w lab T) := by
      intro lab
      by_cases hl : Function.Injective lab
      · obtain ⟨T, hT⟩ := (h lab hl).2
        exact ⟨T, fun _ => hT⟩
      · exact ⟨0, fun h' => absurd h' hl⟩
    choose f hf using hf
    exact ⟨Finset.univ.sup f, fun lab hl =>
      ⟨f lab, Finset.le_sup (Finset.mem_univ lab), hf lab hl⟩⟩
  obtain ⟨t, ht, hinj⟩ := (Nat.sInf_mem hne) (fun i => i) (fun _ _ h => h)
  have hleg : τ.Legal w (fun i => i) := (h (fun i => i) (fun _ _ h => h)).1
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin w.k)))
    (t := Finset.range (t + 1)) (fun i => (τ.pos w (fun i => i) t i).val)
    (by
      intro i _
      simp only [Finset.coe_range, Set.mem_Iio]
      have := Trajectory.val_le hleg i t
      omega)
    (fun i _ j _ hij => hinj (Fin.ext hij))
  simp at this
  change w.k - 1 ≤ τ.time w at *
  have : t ≤ τ.time w := ht
  omega

/-- **The walking trajectory**: the agent with label `ℓ` walks `ℓ` steps away from the root. -/
def walkTrajectory : Trajectory :=
  ⟨fun w lab t i => ⟨min t (lab i).val, by have := (lab i).isLt; have := w.hkn; omega⟩⟩

/-- **Non-vacuity of the trajectory model**: the walking trajectory meets the goal in every
instance, at round `k − 1`. -/
theorem walkTrajectory_solves (w : PathInst) : walkTrajectory.Solves w := by
  intro lab hlab
  refine ⟨⟨fun i => rfl, fun t i => ?_⟩, w.k - 1, fun i j hij => hlab (Fin.ext ?_)⟩
  · by_cases h : (lab i).val ≤ t
    · left
      exact Fin.ext (by simp [walkTrajectory]; omega)
    · right
      rw [pathGraph_adj]
      left
      simp [walkTrajectory]
      omega
  · have := congrArg Fin.val hij
    simp [walkTrajectory] at this
    have := (lab i).isLt
    have := (lab j).isLt
    omega

/-- **`Ω(k)` rounds for every algorithm whose agents cross one edge per round** (global
communication, any memory), in the `Ω`-shape of the Framework, with the constant `2`. -/
theorem trajectory_time (asm : Assumptions) :
    NeedsOmegaT (trajectoryModel asm) (fun τ w => (trajectoryModel asm).time τ w)
      (fun w => (trajectoryModel asm).team w) := by
  intro τ hsol
  refine ⟨2, by norm_num, fun N => ⟨pathInst (max N 2) (by omega), trivial, trivial, ?_, ?_⟩⟩
  · show N ≤ max N 2
    omega
  · have := Trajectory.time_ge (hsol (pathInst (max N 2) (by omega)) trivial trivial)
    show (pathInst (max N 2) (by omega)).k ≤ 2 * τ.time _ + 2
    rw [pathInst_k] at this ⊢
    omega

end PaperModel

/-! ## The lower bounds, discharged in the models built from the papers' model

Each theorem below is the generated obligation, read in a model built on
`Papers/DispersionModel.lean` (`paperPathModel`, `paperRingModel`, `trajectoryModel`) with the
assumptions of its variant.  The models are not degenerate (`paperPathModel_nonvacuous`,
`paperRingModel_nonvacuous`, `walkTrajectory_solves`): some algorithm meets the goal in every
instance, and the values below the bounds exist.  The rows of `verify/survey/dispersion.md`
say `PROVED (SUB-FAMILY)`. -/

/-- **`Ω(k)` rounds (Kshemkalyani–Ali Theorem 2.1), variant `base`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model: the start (all agents at one end of a path) is one the adversary may choose. -/
theorem obligation_lb_Kshemkalyani2019Efficient_base_0_paperPath :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_base_0
      (paperPathModel Claims.dispersion.assumptions_base) rfl :=
  NeedsOmegaTimeT.of_needsOmegaT (paperPath_time _)

/-- **`Ω(k)` rounds (Kshemkalyani–Ali Theorem 2.1), variant `rooted`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model: the rooted start at an end of a path is a rooted start. -/
theorem obligation_lb_Kshemkalyani2019Efficient_rooted_0_paperPath :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_rooted_0
      (paperPathModel Claims.dispersion.assumptions_rooted) rfl :=
  NeedsOmegaTimeT.of_needsOmegaT (paperPath_time _)

/-- **`Ω(k)` rounds (Kshemkalyani–Ali Theorem 2.1), variant `async`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model: the synchronous executions are among the asynchronous ones (a round is an epoch); the inclusion is by the definition of the adversary and is not formalised. -/
theorem obligation_lb_Kshemkalyani2019Efficient_async_0_paperPath :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_async_0
      (paperPathModel Claims.dispersion.assumptions_async) rfl :=
  NeedsOmegaTimeT.of_needsOmegaT (paperPath_time _)

/-- **`Ω(k)` rounds (Kshemkalyani–Ali Theorem 2.1), variant `crash`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model: the adversary may crash no agent (`f = 0`, the precondition "fault-free bound"; `GoodCountOk` allows `goodCount = team`). -/
theorem obligation_lb_Kshemkalyani2019Efficient_crash_0_paperPath :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_crash_0
      (paperPathModel Claims.dispersion.assumptions_crash) rfl :=
  NeedsOmegaTimeT.of_needsOmegaT (paperPath_time _)

/-- **`Ω(k)` rounds (Kshemkalyani–Ali Theorem 2.1), variant `byzantine`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model: the adversary may corrupt no agent (`f = 0`, the precondition "fault-free bound"; `GoodCountOk` allows `goodCount = team`). -/
theorem obligation_lb_Kshemkalyani2019Efficient_byzantine_0_paperPath :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_byzantine_0
      (paperPathModel Claims.dispersion.assumptions_byzantine) rfl :=
  NeedsOmegaTimeT.of_needsOmegaT (paperPath_time _)

/-- **`Ω(k)` rounds (Kshemkalyani–Ali Theorem 2.1), variant `strong-byzantine`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model: the adversary may corrupt no agent (`f = 0`, the precondition "fault-free bound"). -/
theorem obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0_paperPath :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0
      (paperPathModel Claims.dispersion.assumptions_strong_byzantine) rfl :=
  NeedsOmegaTimeT.of_needsOmegaT (paperPath_time _)

/-- **`Ω(log k)` bits (Augustine–Moses Theorem 2), variant `base`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model (the label is stored in the state): the start (all agents at one end of a path) is one the adversary may choose. -/
theorem obligation_lb_Augustine2018Tradeoffs_base_1_paperPath :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_base_1
      (paperPathModel Claims.dispersion.assumptions_base) rfl :=
  paperPath_bits _

/-- **`Ω(log k)` bits (Augustine–Moses Theorem 2), variant `rooted`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model (the label is stored in the state): the rooted start at an end of a path is a rooted start. -/
theorem obligation_lb_Augustine2018Tradeoffs_rooted_1_paperPath :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_rooted_1
      (paperPathModel Claims.dispersion.assumptions_rooted) rfl :=
  paperPath_bits _

/-- **`Ω(log k)` bits (Augustine–Moses Theorem 2), variant `async`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model (the label is stored in the state): the synchronous executions are among the asynchronous ones (a round is an epoch); the inclusion is by the definition of the adversary and is not formalised. -/
theorem obligation_lb_Augustine2018Tradeoffs_async_1_paperPath :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_async_1
      (paperPathModel Claims.dispersion.assumptions_async) rfl :=
  paperPath_bits _

/-- **`Ω(log k)` bits (Augustine–Moses Theorem 2), variant `tree`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model (the label is stored in the state): a path is a tree, and the start is one the adversary may choose. -/
theorem obligation_lb_Augustine2018Tradeoffs_tree_1_paperPath :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_tree_1
      (paperPathModel Claims.dispersion.assumptions_tree) rfl :=
  paperPath_bits _

/-- **`Ω(log k)` bits (Augustine–Moses Theorem 2), variant `tree-rooted`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model (the label is stored in the state): a path is a tree, and the start at its end is rooted. -/
theorem obligation_lb_Augustine2018Tradeoffs_tree_rooted_1_paperPath :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_tree_rooted_1
      (paperPathModel Claims.dispersion.assumptions_tree_rooted) rfl :=
  paperPath_bits _

/-- **`Ω(log k)` bits (Augustine–Moses Theorem 2), variant `crash`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model (the label is stored in the state): the adversary may crash no agent (`f = 0`, the precondition "fault-free bound"; `GoodCountOk` allows `goodCount = team`). -/
theorem obligation_lb_Augustine2018Tradeoffs_crash_1_paperPath :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_crash_1
      (paperPathModel Claims.dispersion.assumptions_crash) rfl :=
  paperPath_bits _

/-- **`Ω(log k)` bits (Augustine–Moses Theorem 2), variant `byzantine`** -- PROVED on the sub-family of the paths with all agents at one end, in the papers' model (the label is stored in the state): the adversary may corrupt no agent (`f = 0`, the precondition "fault-free bound"; `GoodCountOk` allows `goodCount = team`). -/
theorem obligation_lb_Augustine2018Tradeoffs_byzantine_2_paperPath :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_byzantine_2
      (paperPathModel Claims.dispersion.assumptions_byzantine) rfl :=
  paperPath_bits _

/-- **`Ω(k)` rounds on the rings, variant `ring`** -- PROVED on the rings with a rooted start, in the papers' model (`k ≤ 2 T + 1`, `ring_card_le`), with instances of every size and `k = n`; the walker disperses every ring instance (`ring_walker_disperses`). This supersedes the discharge in `M_vis` below, whose instances have a single agent. -/
theorem obligation_lb_Kshemkalyani2019Efficient_ring_0_paperRing :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_ring_0
      (paperRingModel Claims.dispersion.assumptions_ring AllRings) rfl :=
  NeedsOmegaTimeT.of_needsOmegaT (paperRing_time _ _ fun _ => trivial)

/-- **`Ω(log k)` bits on the rings, variant `ring`** -- PROVED on the rings with a rooted start, in the papers' model, with instances of every size and `k = n`. This supersedes the discharge in `M_vis` below, whose instances have a single agent (the bound is `log₂ 1 = 0` there). -/
theorem obligation_lb_Augustine2018Tradeoffs_ring_1_paperRing :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_ring_1
      (paperRingModel Claims.dispersion.assumptions_ring AllRings) rfl :=
  paperRing_bits _ _ fun _ => trivial

/-- **`Ω(n)` rounds on the rings with `k = n`, variant `byzantine-ring`** -- PROVED on the rings with a rooted start and `k = n` (the precondition), in the papers' model, in the executions in which the adversary corrupts no agent (`GoodCountOk` allows `goodCount = team`). -/
theorem obligation_lb_Molla2020WeakRing_byzantine_ring_0_paperRing :
    Claims.dispersion.obligation_lb_Molla2020WeakRing_byzantine_ring_0
      (paperRingModel Claims.dispersion.assumptions_byzantine_ring FullRings) rfl :=
  NeedsOmegaTimeT.of_needsOmegaT (paperRing_time_size _ _ fun _ => rfl)

/-- **`Ω(log n)` bits on the rings with `k = n`, variant `byzantine-ring`** -- PROVED on the rings with a rooted start and `k = n` (the precondition), in the papers' model, in the executions in which the adversary corrupts no agent. -/
theorem obligation_lb_Augustine2018Tradeoffs_byzantine_ring_1_paperRing :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_byzantine_ring_1
      (paperRingModel Claims.dispersion.assumptions_byzantine_ring FullRings) rfl :=
  paperRing_bits_size _

/-- **`Ω(n)` rounds on the rings with `k = n`, variant `dynamic-ring`** -- PROVED on the **static** rings with a rooted start and `k = n`, in the papers' model; the precondition reads "rooted configuration on an `n`-node ring, static or 1-interval connected; `k = n`", and a static ring is 1-interval connected. -/
theorem obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0_paperRing :
    Claims.dispersion.obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0
      (paperRingModel Claims.dispersion.assumptions_dynamic_ring FullRings) rfl (fun _ => True) := by
  -- every world of `paperRingModel` has one start node, so the rooted class is every world
  intro alg hsol
  obtain ⟨c, hc, h⟩ := paperRing_time_size _ FullRings (fun _ => rfl) alg
    (fun w hw hP => hsol w hw ⟨hP, trivial⟩)
  exact ⟨c, hc, fun N => let ⟨w, h1, h2, h3, h4⟩ := h N; ⟨w, h1, ⟨h2, trivial⟩, h3, Or.inr h4⟩⟩

/-- **`Ω(k)` rounds with global communication, variant `global`** -- PROVED over the trajectories (every algorithm whose agents cross at most one edge per round, whatever they communicate), on the paths with all agents at one end (the precondition). -/
theorem obligation_lb_Kshemkalyani2022GlobalJ_global_0_trajectory :
    Claims.dispersion.obligation_lb_Kshemkalyani2022GlobalJ_global_0
      (trajectoryModel Claims.dispersion.assumptions_global) rfl :=
  NeedsOmegaTimeT.of_needsOmegaT (trajectory_time _)

/-- **`Ω(k)` rounds, variant `dynamic-global`** -- PROVED over the trajectories on the **static** paths with all agents at one end (a static connected graph is 1-interval connected).  The survey's argument is a different one (adversarial edge changes on a tree of dynamic diameter `O(1)`); the obligation's shape, `Ω(k)` in the worst case, is met by the static sub-family. -/
theorem obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0_trajectory :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0
      (trajectoryModel Claims.dispersion.assumptions_dynamic_global) rfl :=
  NeedsOmegaTimeT.of_needsOmegaT (trajectory_time _)

/-! ## The lower bounds over the generated models (withdrawn after S11)

Before S11 every `Ω`-obligation of the family was discharged over the generated model of its
variant **vacuously**, because the generated model admitted ill-formed instances that no
algorithm solves.  S11 moved `InstanceOk` into `admits`, and the generated models now have
solvers (`Assemble.GraphAgents.assemble_dispersion_one_agent_solver`,
`Assemble.GraphAgents.model_dispersion_base_two_agents_solve`), so those discharges rested on
the flaw and are withdrawn.  The obligations that have no discharge in a model built from the
papers' model (above) are `STATED ONLY`. -/

/-! ## The ring model with visible termination -/

open MobilityMatters.Theorems.DispersionRingVisible
open MobilityMatters.Theorems.DispersionMoreAgentsLowerBound
open MobilityMatters.Formalization.ObligationsDispersion.Visible
/-! ## The lower bounds of the variant "Rings and paths", in the visible model -/

/-- The **port labelling** of the ring in which every node is numbered the same way: the
port `0` of a node leads to its clockwise neighbour and the port `1` to its
counterclockwise one. -/
def ringStdLab (n : ℕ) : Lab n := fun _ => true

/-- The **Local Leader Election** of the instance with a single agent: it names the agent
of the node `0`, and no agent anywhere else. -/
def ringStdEl (n : ℕ) : Election n 1 := fun _ x => if x = 0 then some 0 else none

/-- The **initial configuration** of the instance with a single agent: the agent stands on
the node `0` and has not moved yet. -/
def ringStdC0 (n : ℕ) : Config n 1 := fun _ => (0, ⟨.active, none⟩)

/-- In the first round the agent **settles** at the node `0`: it is the leader of its node,
and the leader terminates there. -/
lemma ringRunOne (n : ℕ) :
    run (ringStdLab n) (ringStdEl n) (ringStdC0 n) 1 = fun _ => (0, ⟨.terminated, none⟩) := by
  funext i
  have hi0 : i = 0 := by
    apply Fin.ext
    exact Nat.eq_zero_of_le_zero (by omega)
  subst hi0
  show stepCfg (ringStdLab n) (ringStdEl n) 0 (ringStdC0 n) 0 = (0, ⟨.terminated, none⟩)
  simp [stepCfg, leaderAt, hasTerm, agentsAt, ringStdC0, ringStdEl]

/-- The agent has **terminated** from the first round on: a terminated agent never moves. -/
lemma ringRunTerminated (n : ℕ) (t : ℕ) (ht : 1 ≤ t) :
    run (ringStdLab n) (ringStdEl n) (ringStdC0 n) t = fun _ => (0, ⟨.terminated, none⟩) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h0 : t = 0
    · subst h0
      exact ringRunOne n
    · have ht1 : 1 ≤ t := by omega
      have h1 : run (ringStdLab n) (ringStdEl n) (ringStdC0 n) t
          = fun _ => (0, ⟨.terminated, none⟩) := ih ht1
      show stepCfg (ringStdLab n) (ringStdEl n) t (run (ringStdLab n) (ringStdEl n) (ringStdC0 n) t)
        = fun _ => (0, ⟨.terminated, none⟩)
      rw [h1]
      funext i
      rw [stepCfg_terminated _ _ _ _ _ (by rfl)]

/-- The Local Leader Election of the instance with a single agent is **well formed**: in
every round, at every node that holds an active agent and no terminated agent, it names an
active agent of that node. -/
lemma ringElectionOK (n : ℕ) :
    ElectionOK (ringStdLab n) (ringStdEl n) (ringStdC0 n) := by
  intro t x h1 h2
  by_cases ht : t = 0
  · -- the only agent is at the node `0`, and it is active
    subst ht
    have hrun : run (ringStdLab n) (ringStdEl n) (ringStdC0 n) 0 = ringStdC0 n := rfl
    rw [hrun] at h1 ⊢
    obtain ⟨i, hi, ha⟩ := h1
    have hi0 : i = 0 := by
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero (by omega)
    subst hi0
    refine ⟨0, hi, ha, ?_⟩
    have hx : x = 0 := by
      have h0 : (ringStdC0 n 0).1 = (0 : MobilityMatters.Theorems.DispersionRingVisible.Node n) := rfl
      rw [h0] at hi
      exact hi.symm
    simp [ringStdEl, hx]
  · -- the agent has terminated, so no agent is active
    have hterm : (run (ringStdLab n) (ringStdEl n) (ringStdC0 n) t 0).2.status = .terminated := by
      rw [ringRunTerminated n t (by omega)]
    obtain ⟨i, hi, ha⟩ := h1
    have hi0 : i = 0 := by
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero (by omega)
    subst hi0
    exact absurd (hterm ▸ ha) (by decide)

/-- An **instance** of the visible model: a ring of `n` nodes with a single agent, standing
on the node `0`.  There are instances of every size, which is what the `Ω`-shape of the
Framework asks for. -/
def ringInst1 (n : ℕ) (hn : 3 ≤ n) : VisInst where
  n := n
  hn := hn
  k := 1
  hk := by omega
  hkn := by omega
  lab := ringStdLab n
  el := ringStdEl n
  c₀ := ringStdC0 n
  hc0 := by intro i; rfl
  hwf := ringElectionOK n

/-- **The `Ω(k)` lower bound on the time, in the visible model** -- and it is **not
vacuous**: the model has an algorithm that meets the goal in every instance
(*Straight-Settle*, `ObligationsDispersion.Visible.straight_settle_terminates`), and the
time of that algorithm is `k` rounds.

The bound is discharged in the model `ringVisibleRingModel` of
`MobilityMatters.Formalization.ObligationsDispersion` -- the model of the report
`proof/dispersion-ring.md` in which an active agent can tell a node that holds a
terminated agent from an empty node -- and **not** in the generated model `model_ring`,
which lacks that axis value (the sensing of a terminated agent is not an axis of the
survey) and in which no algorithm meets the goal.

**Superseded** by `obligation_lb_Kshemkalyani2019Efficient_ring_0_paperRing`: the instances
used here have a single agent, so the bound `k` is `1` on them; the paper-model discharge uses
rings with `k = n` agents of every size.

**Retired as a discharge (6 Nov 2026).**  The generated obligation is now `NeedsOmegaTimeT`,
whose growth clause asks for witnesses on which the bound `k` is at least `N`; single-agent
instances cannot meet it (this is what the clause is for).  The statement is kept in the old
shape `NeedsOmegaTime`, as the record of the degenerate discharge, and is not booked. -/
theorem ring_time_visible_single_agent :
    NeedsOmegaTime ringVisibleRingModel (fun w => ringVisibleRingModel.team w) := by
  intro alg hsol
  refine ⟨1, Nat.zero_lt_one, fun N => ?_⟩
  set w := ringInst1 (max N 3) (by omega) with hw
  refine ⟨w, trivial, ?_, ?_⟩
  · -- the instance is large enough
    show (max N 3 : ℕ) ≥ N
    omega
  · -- the bound on the time
    refine Or.inr ?_
    show ringVisibleRingModel.team w ≤ 1 * ringVisibleRingModel.time alg w + 1
    simp [ringVisibleRingModel, ringVisibleModelWith, hw, ringInst1]

/-- **The `Ω(log k)` lower bound on the memory, in the visible model** -- and it is **not
vacuous**: the model has an algorithm that meets the goal in every instance
(*Straight-Settle*, with three bits of memory), and the memory of the model ranges over
the values below the bound.

The bound is discharged in the model `ringVisibleRingModel` of
`MobilityMatters.Formalization.ObligationsDispersion`, and not in the generated model
`model_ring`, which lacks the axis value of the sensing of a terminated agent.

**A caveat on the shape.**  The `Ω`-shape of the Framework asks for instances of
arbitrarily large size on which the measure is at least `f w / c`; it does not ask for the
bound to hold on *every* instance.  The instances used here have a single agent, and the
bound `log₂ k` is `0` there: the discharge is **degenerate**, and it is **superseded** by
`obligation_lb_Augustine2018Tradeoffs_ring_1_paperRing`.

**Retired as a discharge (6 Nov 2026)**, as `ring_time_visible_single_agent`: the generated
obligation is now `NeedsOmegaT`, with the growth clause; the old shape is kept, not booked. -/
theorem ring_bits_visible_single_agent :
    NeedsOmega ringVisibleRingModel (fun alg w => ringVisibleRingModel.bits alg w)
      (fun w => Nat.log2 (ringVisibleRingModel.team w)) := by
  intro alg hsol
  refine ⟨1, Nat.zero_lt_one, fun N => ?_⟩
  set w := ringInst1 (max N 3) (by omega) with hw
  refine ⟨w, trivial, ?_, ?_⟩
  · -- the instance is large enough
    show (max N 3 : ℕ) ≥ N
    omega
  · -- the bound on the memory
    show Nat.log2 (ringVisibleRingModel.team w) ≤ 1 * ringVisibleRingModel.bits alg w + 1
    simp [ringVisibleRingModel, ringVisibleModelWith, hw, ringInst1]

/-! ## The questions the library answers -/

/-- **The explicit-termination question of the variant "Arbitrary graph, arbitrary initial
configuration", in the shape of the Framework.**

The survey asks (`open_base_dispersion_1`): *can all agents **terminate explicitly** in `O(k)`
rounds without any knowledge of `k`, `m` or `Δ`?*  The `Question` shape is the negation of a
`Claim`: it says that **no** algorithm with `O(1)` bits of memory disperses the agents on a
ring from an arbitrary initial configuration and terminates explicitly in `O(k)` rounds.

The answer is **no**, and it is stronger than the question: in the model in which a
**terminated agent is invisible** -- the model of [Molla2019Randomness] and
[Das2021MemoryOptimal] -- **no** uniform deterministic algorithm terminates a dispersion on
a ring at all, of any memory and of any time (`ObligationsDispersion.Invisible`).

The model used here is the one of `ObligationsDispersion`, restricted to the **ring
instances** of the variant; it lacks the axis value of the *sensing of a terminated agent*,
which the generated model `model_base` does not have either. -/
theorem question_base_termination (Q : Type) [Fintype Q] :
    Question (ObligationsDispersion.Invisible.ringInvisibleBaseModel Q)
      (Bound.finite) (Bound.finite) (Bound.bigO (fun _ => 1))
      (Bound.bigO (fun w => (ObligationsDispersion.Invisible.ringInvisibleBaseModel Q).team w)) :=
  ObligationsDispersion.Invisible.no_terminating_dispersion_invisible Q
    Claims.dispersion.assumptions_base

/-- **The ring question of the variant "Rings and paths", in the shape of the Framework.**

The survey asks (`open_ring_dispersion_0`): *from an **arbitrary** configuration, is
`O(1)`-bit dispersion with termination possible on rings?*  The answer is **no** in the
model in which a terminated agent is invisible: no uniform deterministic algorithm
terminates a dispersion on a ring at all.

The model used here is the one of `ObligationsDispersion`, the model of the variant "Rings
and paths" of the survey. -/
theorem question_ring_termination (Q : Type) [Fintype Q] :
    Question (ObligationsDispersion.Invisible.ringInvisibleRingModel Q)
      (Bound.finite) (Bound.finite) (Bound.bigO (fun _ => 1))
      (Bound.bigO (fun w => (ObligationsDispersion.Invisible.ringInvisibleRingModel Q).team w)) :=
  ObligationsDispersion.Invisible.no_terminating_dispersion_invisible Q
    Claims.dispersion.assumptions_ring

/-- **The ring question, with one extra bit of sensing: the answer is yes.**

In the model `M_vis` -- the model of the report `proof/dispersion-ring.md` in which an
active agent can tell a node that holds a terminated agent from an empty node -- the
algorithm *Straight-Settle* disperses the agents on a ring and terminates, with **three
bits** of memory per agent and in `O(k)` rounds
(`ObligationsDispersion.Visible.straight_settle_terminates`).

This is the model that has an algorithm that meets the goal in every instance, and it is
the model in which the lower bounds of the variant "Rings and paths" are discharged
without vacuity. -/
theorem question_ring_termination_visible :
    Claim (ObligationsDispersion.Visible.ringVisibleRingModel) (Bound.finite) (Bound.finite)
      (Bound.bigO (fun _ => 1))
      (Bound.bigO (fun w => (ObligationsDispersion.Visible.ringVisibleRingModel).team w)) :=
  ObligationsDispersion.Visible.straight_settle_terminates Claims.dispersion.assumptions_ring

/-! ## Theorem A of the report on more agents than nodes -/

/-- **Theorem A of the report `proof/dispersion-more-agents.md`, in the `Ω`-shape of the
Framework**: on the path with `n` nodes, with `k` agents at the root, every strategy that
reaches the balanced configuration (at most `⌈k/n⌉` agents on every node) needs at least
`⌈k/⌈k/n⌉⌉ - 1` rounds.

This is a theorem of the library over its own executions
(`MobilityMatters.Theorems.DispersionMoreAgentsLowerBound`), in the model of the report; the
survey records **no** time lower bound for the variant "More agents than nodes" (the `Ω(k)`
path argument of [Kshemkalyani2019Efficient] is stated for `k ≤ n`), so it discharges no
obligation of the family: the rows of `verify/survey/dispersion.md` for that variant stay
`STATED ONLY`. -/
theorem more_agents_needsOmega (k : ℕ) (hk : 1 ≤ k) :
    NeedsOmega (ObligationsDispersion.More.moreAgentsModel k) (fun alg w => (ObligationsDispersion.More.moreAgentsModel k).time alg w)
      (fun w => Nat.ceil ((k : ℚ) / capacity w.n k) - 1) :=
  ObligationsDispersion.More.more_agents_needsOmega k hk

/-- **Theorem A of the report, in its per-instance form**: on the path with `n` nodes, with
`k ≥ n - 1` agents at the root, every strategy that reaches the balanced configuration needs
at least `⌈n/2⌉ - 1` rounds. -/
theorem more_agents_needs_half (k : ℕ) (hk : 1 ≤ k) (w : ObligationsDispersion.More.PathInst) (hkn : w.n - 1 ≤ k)
    (A : (ObligationsDispersion.More.moreAgentsModel k).Algo) (hlegal : Legal (A w.n).1)
    (T : ℕ) (hT : ObligationsDispersion.More.Reached w.hnz (A w.n).1 T) :
    Nat.ceil ((w.n : ℚ) / 2) - 1 ≤ T :=
  ObligationsDispersion.More.more_agents_needs_half k hk w hkn A hlegal T hT

end MobilityMatters.Survey.Dispersion.Proofs
