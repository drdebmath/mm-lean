module

public import MobilityMatters.Assemble.GraphAgents.RendezvousAsyncMemoryCore
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Assemble.GraphAgents.Idle
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.GoalAsync

@[expose] public section

/-!
# Unrestricted working registers for asynchronous anonymous rendezvous (hub task #2980)

New, additive leaf (Step-1 contract of hub task #2980, notes (1/8)–(8/8) of 8 Dec 2026;
coordinator ruling of 8 Dec 2026: APPROVED, option (a)).  NOT GENERATED.  No existing file
changes: `Core.lean`, `Compose.lean`, the goal meanings and the generated model are untouched;
routing `rendezvous/async-anonymous` to `compose` below is the coordinator's 2b.

**Why** (finding of hub task #2390, notes of 3 Dec 2026, ruling of 4 Dec 2026): the engine's task
`Compose.Parts.graphTask` contains `Parts.RegBoundedOn`, a uniform bound on the register bits over
every round of every admitted run (the memory horizon is vacuous for rendezvous, `coverage` is
false).  On a mirror instance this makes each agent finite-state on its solo run, and a
voltage-cover separation refutes the upper row of [Guilbault2011Asynchronous] Theorem 1 (p.431).
The source does not bound memory: "We do not impose any restriction on the memory of the agents:
from the computational point of view agents are Turing machines" (§1, p.423), and Algorithm
`Deterministic-RV` (§3, pp.428–429) keeps growing port codes, DFS depths and route histories
"until rendezvous or indefinitely".

## The reading (option (a))

* `task axes X a w`: the conjuncts of `Compose.Parts.graphTask` in order, with the conjunct
  `(silence) ∧ RegBoundedOn` reduced to the silence guard.  Team equality, the exploration and
  rendezvous team guards and the runs read (timing, initial configuration, `execOk`) are the
  engine's, token for token.  The D1 goal of #309 (`GoalAsync`: fair atomic rounds, node meeting or
  swap) is unchanged.
* `readings axes goal epochs X`: the parts' readings with only the task replaced, and only when the
  goal is not live (`cond X.goal.live old new`).  Admissible programs, instances, bits, time and
  time bound are definitionally the engine's.
* `compose axes goal epochs X := Compose.modelOf axes goal (readings axes goal epochs X)`.

**Memory measure.** `bits` is the engine's `Parts.instanceBits`, whose register part is
`sSup (regBits '' usedRegs)`.  It is a quantitative reading **only under `RegBoundedOn`**: on an
unbounded set of register sizes the `sSup` on `ℕ` falls back to `0`.  The bound row of the variant
uses `Bound.finite` for memory, which imposes no numerical condition; any future numeric memory row
of this variant needs an explicit boundedness guard or a measure with an infinite value.

## Table

| source / contract item | Lean | status |
|---|---|---|
| unrestricted memory, §1 p.423 (task without register bound) | `task`, `readings`, `compose` | DEFINED |
| same assumptions | `compose_assumptions` | PROVED (`rfl`) |
| same admitted instances, algorithms, bits, time | `compose_admits_iff`, `compose_bits`, `compose_time`, `compose_timeBounded` | PROVED (`rfl`) |
| old task = new task ∧ `RegBoundedOn` (goal not live) | `old_task_iff`, `old_solves_iff` | PROVED |
| live goals unchanged | `task_of_live` | PROVED |
| bounded programs keep the same success | `solves_iff_old_of_regBounded` | PROVED |
| Counter solves the anonymous two-node palindrome (D1 swap / node meeting) | `counter_admits_solves` | PROVED |
| idle program fails on the same admitted instance | `idle_admits_not_solves` | PROVED |
| Counter's register is `t` at round `t` of the synchronous run | `counter_reg` | PROVED |
| Counter is not `RegBoundedOn`; the old model rejects it | `counter_not_regBounded`, `counter_not_solves_old` | PROVED |
| Thm 1 of [Guilbault2011Asynchronous] (both directions) | `#2389`, `#2390` | NOT STATED here |

The definitions and the rows of the table up to "bounded programs keep the same success" are in
`RendezvousAsyncMemoryCore.lean` since 23 Dec 2026, under the same names.

`parts` is a field-for-field copy of `Survey.Rendezvous.Models.parts_async_anonymous` (this leaf
does not import generated models); the separation facts hold for every axes record, goal and
epoch flag.
-/

namespace MobilityMatters.Assemble.GraphAgents.RendezvousAsyncMemory

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions
open MobilityMatters.Assemble.GraphAgents.Compose

noncomputable section

variable (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)

/-! ## The parts of `rendezvous/async-anonymous` and the sanity facts -/

/-- Field-for-field copy of `Survey.Rendezvous.Models.parts_async_anonymous`. -/
def parts : Parts where
  communication := Model.Communication.None.meaning
  timing := Model.Timing.Async.meaning
  ids := Model.Ids.Anonymous.meaning
  faults := Model.Faults.None.meaning
  nodeMemory := Model.NodeMemory.None.meaning
  nodeIds := Model.NodeIds.Anonymous.meaning
  topology := Model.Topology.Arbitrary.meaning
  initial := Model.Initial.Arbitrary.meaning
  direction := Model.Direction.Undirected.meaning
  count := Model.Count.Any.meaning
  termination := Family.Termination.Return.meaning
  knowledge := Family.Knowledge.None.meaning
  team := Family.Team.Any.meaning
  graphSize := Family.GraphSize.Finite.meaning
  start := Family.Start.Delay.meaning
  goal := Family.Rendezvous.GoalAsync.meaning

theorem parts_live : parts.goal.live = false := rfl

/-- The two-node path (a palindrome: one port `0` at each end) with two anonymous agents. -/
def twoNodePath : GraphAgentInstance :=
  { ComposeFacts.twoPathInstance with labels := fun _ => 0 }

/-- **The counter**: take port `0` on the first activation, then stay; add one to the register in
every activation. -/
def counterProgram : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 2
  hstates := by decide
  dataStates := 1
  hdata := by decide
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (0 : ℕ)⟩
  compute := fun D state snap =>
    (1, { snap.own with reg := snap.own.reg + 1 },
      if state = 0 then (if h : 0 < D then .leave ⟨0, h⟩ else .stay) else .stay)

theorem counterProgram_silent : counterProgram.Silent := fun _ _ _ => rfl

def counterAlgorithm : GraphAgentAlgorithm where
  program := counterProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

def counterAlgo : (compose axes goal epochs parts).Algo :=
  ⟨counterAlgorithm, fun _ => counterProgram_silent⟩

def idleAlgo : (compose axes goal epochs parts).Algo :=
  ⟨idleAlgorithm 2 (by decide), fun _ => idleProgram_silent 2 (by decide)⟩

/-- The two-node path is well formed for the parts, under every axes record. -/
theorem twoNodePath_instanceOk : parts.instanceOk axes twoNodePath := by
  refine ⟨(by show (1 : ℕ) ≤ 2; decide), trivial, fun _ => (by show 0 < 2 + 0; decide),
    ⟨(by show (1 : ℕ) ≤ 2; decide), (by show (2 : ℕ) ≤ 2; decide), fun _ => rfl⟩, trivial,
    ComposeFacts.twoPath_connected, fun _ => ComposeFacts.twoPath_connected,
    fun _ _ _ h => h.symm, (by show (1 : ℕ) ≤ 2; decide), ComposeFacts.finite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

/-- **The counter solves the anonymous two-node palindrome** under unrestricted registers: at the
first nonempty fair round one move gives a node meeting and two moves a swap (D1). -/
theorem counter_admits_solves :
    (compose axes goal epochs parts).admits (counterAlgo axes goal epochs) twoNodePath ∧
      (compose axes goal epochs parts).Solves (counterAlgo axes goal epochs) twoNodePath := by
  classical
  refine ⟨⟨rfl, twoNodePath_instanceOk axes⟩, ?_⟩
  change task axes parts counterAlgorithm twoNodePath
  refine ⟨rfl, fun _ => counterProgram_silent,
    fun h => absurd (h : GraphAgentFamily.rendezvous = .exploration) (by decide), fun _ => rfl, ?_⟩
  intro h e hf h0 hok
  have hstep : ∀ t i, e.FollowsStep t i := hok.1
  have hsome : ∃ t : ℕ, ∃ i, i ∈ e.sched t := by
    obtain ⟨t, _, ht⟩ := (show e.sched.Fair from hf) (0 : Fin 2) 0
    exact ⟨t, (0 : Fin 2), ht⟩
  let t := Nat.find hsome
  have hat : ∃ i, i ∈ e.sched t := Nat.find_spec hsome
  have hbefore : ∀ s ≤ t, e.conf s = e.conf 0 := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      funext i
      have hn : i ∉ e.sched s := fun hi => Nat.find_min hsome (by omega : s < t) ⟨i, hi⟩
      exact (RelaxedExecution.inactive_unchanged (hstep s i) hn).trans (congrFun (ih (by omega)) i)
  have hp (i : Fin 2) : (e.conf t i).1.1 = i := by
    rw [hbefore t le_rfl, h0]
    rfl
  have hop (i : Fin 2) (hi : i ∈ e.sched t) : (e.conf (t + 1) i).1.1 = 1 - i := by
    have moved := step_active_position (graphAgentSystem twoNodePath counterAlgorithm.program)
      (counterAlgorithm.program.toAlgorithm twoNodePath) (e.sched t) (e.adv t) (e.conf t) hi
    have hpstep := (congrArg (fun c => c.1.1) (hstep t i)).trans moved
    refine hpstep.trans ?_
    rw [hbefore t le_rfl, h0]
    fin_cases i <;> simp [graphAgentSystem, labelledAgentSystem, GraphAgentProgram.toAlgorithm,
      counterAlgorithm, counterProgram, Compose.Parts.initialConf,
      twoNodePath, ComposeFacts.twoPathInstance, ComposeFacts.twoPathPortGraph, Fin.cast]
  have stay (i : Fin 2) (hi : i ∉ e.sched t) : (e.conf (t + 1) i).1.1 = i := by
    rw [RelaxedExecution.inactive_unchanged (hstep t i) hi, hp]
  have hdistinct : (0 : Fin 2) ≠ 1 := by decide
  by_cases hleft : (0 : Fin 2) ∈ e.sched t
  · by_cases hright : (1 : Fin 2) ∈ e.sched t
    · exact ⟨t, (0 : Fin 2), (1 : Fin 2), hdistinct, Or.inr
        ⟨(hp 0).trans (hop 1 hright).symm, (hp 1).trans (hop 0 hleft).symm⟩⟩
    · exact ⟨t + 1, (0 : Fin 2), (1 : Fin 2), hdistinct,
        Or.inl ((hop 0 hleft).trans (stay 1 hright).symm)⟩
  · have hright : (1 : Fin 2) ∈ e.sched t := by
      obtain ⟨i, hi⟩ := hat
      fin_cases i
      · exact (hleft hi).elim
      · exact hi
    exact ⟨t + 1, (0 : Fin 2), (1 : Fin 2), hdistinct,
      Or.inl ((stay 0 hleft).trans (hop 1 hright).symm)⟩

/-- **The idle program fails** on the same admitted instance: in the fully synchronous run the
agents stay at their distinct starts. -/
theorem idle_admits_not_solves :
    (compose axes goal epochs parts).admits (idleAlgo axes goal epochs) twoNodePath ∧
      ¬ (compose axes goal epochs parts).Solves (idleAlgo axes goal epochs) twoNodePath := by
  refine ⟨⟨rfl, twoNodePath_instanceOk axes⟩, ?_⟩
  intro hs
  have hs' : task axes parts (idleAlgorithm 2 (by decide)) twoNodePath := hs
  obtain ⟨-, -, -, -, hrun⟩ := hs'
  obtain ⟨t, i, j, hij, hmeet⟩ := hrun rfl (parts.idleExecution twoNodePath).toRelaxed
    (fun i T => ⟨T, le_refl T, Set.mem_univ i⟩) rfl
    ⟨parts.idleExecution_noFaults twoNodePath, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  rcases hmeet with h | ⟨h, -⟩
  · exact hij (Fin.ext (congrArg Fin.val h))
  · exact hij (Fin.ext (congrArg Fin.val h))

/-! ## The counter's register is unbounded -/

/-- The initial configuration of the counter on the two-node path. -/
def counterConf : GraphAgentConf twoNodePath counterProgram :=
  parts.initialConf twoNodePath counterProgram rfl

/-- **The register of the counter is `t` at round `t`** of the fully synchronous run. -/
theorem counter_reg (t : ℕ) (i : Fin 2) :
    ((graphAgentRun twoNodePath counterProgram counterConf t i).1.2.reg : ℕ) = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hl := step_active_light (graphAgentSystem twoNodePath counterProgram)
      (counterProgram.toAlgorithm twoNodePath) Set.univ
      ((graphAgentExecution twoNodePath counterProgram counterConf).adv t)
      (graphAgentRun twoNodePath counterProgram counterConf t) (Set.mem_univ i)
    have e1 : graphAgentRun twoNodePath counterProgram counterConf (t + 1) =
        step (graphAgentSystem twoNodePath counterProgram) (counterProgram.toAlgorithm twoNodePath)
          Set.univ ((graphAgentExecution twoNodePath counterProgram counterConf).adv t)
          (graphAgentRun twoNodePath counterProgram counterConf t) := rfl
    rw [e1, hl]
    exact congrArg (fun x : ℕ => x + 1) ih

/-- Every natural number is a register the counter holds in an admitted run. -/
theorem counter_usedReg (n : ℕ) :
    (n : counterProgram.Reg) ∈ parts.usedRegs axes twoNodePath counterProgram := by
  let E := graphAgentExecution twoNodePath counterProgram counterConf
  refine ⟨rfl, E.toRelaxed, n, (0 : Fin 2), fun i T => ⟨T, le_refl T, Set.mem_univ i⟩, rfl,
    ⟨E.noFaults, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩,
    fun s _ => E.noFaults s (0 : Fin 2),
    parts.memoryHorizon_whole _
      (fun h => absurd (h.1 : GraphAgentFamily.rendezvous = .exploration) (by decide)) n,
    counter_reg n 0⟩

/-- **The counter has no register bound** on the two-node path. -/
theorem counter_not_regBounded : ¬ parts.RegBoundedOn axes twoNodePath counterProgram := by
  rintro ⟨B, hB⟩
  have hle : counterProgram.regBits ((2 ^ B : ℕ) : counterProgram.Reg) ≤ B :=
    hB ⟨_, counter_usedReg axes (2 ^ B), rfl⟩
  have hlt : regCode true (2 ^ B : ℕ) < 2 ^ B := regCode_lt_of_regSize_le hle
  exact lt_irrefl (2 ^ B) hlt

/-- **Strictness**: the engine's model rejects the counter on the instance it solves here. -/
theorem counter_not_solves_old :
    ¬ (Compose.compose axes goal epochs parts).Solves (counterAlgo axes goal epochs) twoNodePath :=
  fun h => counter_not_regBounded axes
    ((old_solves_iff axes goal epochs parts parts_live (counterAlgo axes goal epochs) twoNodePath).1 h).2

end

end MobilityMatters.Assemble.GraphAgents.RendezvousAsyncMemory
