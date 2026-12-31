module

public import MobilityMatters.Survey.Exploration.StopImpossible
public import MobilityMatters.Theorems.ExplorationKnownN
public import MobilityMatters.Survey.Exploration.KnownSize
public import MobilityMatters.Survey.Exploration.Models.KnownN
public import MobilityMatters.Survey.Exploration.Models.Stop
public import MobilityMatters.Survey.Exploration.ProofsLemmas
public import MobilityMatters.Survey.Exploration.Models.Assumptions.Stop

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# Exploration obligations in the generated survey models

The variant models are assembled from their recorded axes. The knowledge of a bound is
represented by a family of programs indexed by that bound; the family's team size is fixed
in its type. The program's instance identifier is read-only and is not working memory.

| Survey obligation | Status | Operational proof |
|---|---|---|
| Four `stop` impossibility/optimality rows | PROVED | `StopImpossible.stop_question`, using a fair fully synchronous execution and cycle indistinguishability |
| `open_known_n_exploration_0`: is logarithmic working memory necessary? | PROVED in the generated `model_known_n` | `KnownMemoryBridge.known_n_needsOmega_bits`: admitted arbitrarily large cycles force `log₂ n ≤ 3 · bits` |
| Reingold's known-size upper bound | STATED ONLY | The universal exploration sequence algorithm has not been formalised |
| Other memory, pebble and time bounds | STATED ONLY except where explicitly discharged below | Missing algorithms, markers, resource measures or lower-bound arguments remain recorded in `verify/survey/exploration.md` |

The known-size proof projects an actual engine run to its finite control: internal state,
carried data and the entry port. On degree-two cycles the entry field has three possible
values. Eventual stopping and full coverage imply at least n controls. The immutable label
provides no writable storage, so the program's counted bits give the logarithmic bound.
The witness cycles are admitted instances of the size-indexed program family, including its
adversarial start and fixed team constraints. The source-level Moore-agent statements are
retained below as separate useful theorems.

Frozen executions are not admitted by the fair timing semantics and are not used to
discharge any row. Earlier shape refutations remain withdrawn. Model or algorithm gaps in
other variants do not become survey refutations.
-/

namespace MobilityMatters.Survey.Exploration.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Problems
open MobilityMatters.Schedule

/-! ## The instance: the ring of three nodes -/

/-- The instance has three nodes. -/
theorem exploration3Instance_n (k : ℕ) (hk : 1 ≤ k) : (exploration3Instance k hk).n = 3 := rfl

/-- The instance has the team of the algorithm. -/
theorem exploration3Instance_team (k : ℕ) (hk : 1 ≤ k) :
    (exploration3Instance k hk).team = k := rfl

/-! ## The frozen execution -/

/-- The schedule of the frozen execution: nobody is ever activated. -/
def frozenSchedule (ι : Type*) : RoundSchedule ι := fun _ => ∅

/-- **The execution in which nobody is ever activated**: the configuration is constant,
and the agent never moves.  It is the execution the adversary chooses when the model leaves
the round schedule unconstrained (the *timing* axis is `async`). -/
noncomputable def frozenExecutionAux {sys : Common.System ι} {S : Type}
    {alg : Common.Algorithm sys S} (c : Common.Configuration sys S)
    (adv : ℕ → sys.Adv) : Common.Execution sys alg where
  conf := fun _ => c
  sched := frozenSchedule ι
  adv := adv
  step_eq := by
    intro t
    change c = step sys alg (∅ : Set ι) (adv t) c
    rw [step_of_no_active]

/-- **The frozen execution** of an algorithm on an instance: the execution in which the
adversary never activates anybody, so that the agent never moves. -/
noncomputable def frozenExecution (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (a : GraphAgentAlgorithm) (h : a.program.agents = w.team) : GraphAgentExecution a w :=
  (frozenExecutionAux ((partsOf axes familyGoal).initialConf w a.program h) (fun _ => ⟨fun _ => 0, ()⟩)).toRelaxed

/-- The configuration of the frozen execution is the initial configuration, in every
round. -/
theorem frozenExecution_conf (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (a : GraphAgentAlgorithm) (h : a.program.agents = w.team) (t : ℕ) :
    (frozenExecution axes w a h).conf t = (partsOf axes familyGoal).initialConf w a.program h := rfl

/-- The lone agent of the frozen execution stands at its start node, in every round. -/
theorem frozenExecution_agent (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (a : GraphAgentAlgorithm) (h : a.program.agents = w.team) (hk : 0 < a.program.agents)
    (t : ℕ) :
    (frozenExecution axes w a h).conf t ⟨0, hk⟩ =
      ((w.start (Fin.cast h ⟨0, hk⟩),
        ⟨(a.program.initLight w.D).mem, (idsOf axes.ids).visible w (Fin.cast h ⟨0, hk⟩),
          (a.program.initLight w.D).reg⟩),
        a.program.init) := rfl

/-- **The frozen execution is not admitted**: the *timing* axis of every variant of the
family is `async`, and the assembler reads that value with the **shared ASYNC bridge**
(`MobilityMatters/Common/Async.lean`), whose adversary is fair: the frozen execution
is not the trace of a fair asynchronous execution, and it is not a witness for
anything. -/
theorem frozenExecution_not_admitted (axes : GraphAgentAxes) (htim : axes.timing = .async)
    (w : GraphAgentInstance) (a : GraphAgentAlgorithm) (h : a.program.agents = w.team) :
    ¬ (timingOf axes.timing).predicate (frozenExecution axes w a h).sched := by
  intro hunder
  have hfair : (frozenExecution axes w a h).sched.Fair := by
    rw [htim] at hunder
    exact hunder
  obtain ⟨t', ht', hmem⟩ :=
    hfair ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ 0) a.program.hagents⟩ 0
  simp [frozenExecution, frozenExecutionAux, frozenSchedule, Execution.toRelaxed] at hmem

/-- **The frozen execution is admissible in every other way**: it has no fault (the agent
is correct, and it is simply never activated), the whiteboards are empty, the agents do
not start simultaneously (the *start* axis is `delay`), and the goal of the family is not
the black-hole search. -/
theorem frozenExecution_ok (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (hfam : goal.family = .exploration) (hstart : axes.start = .delay)
    (w : GraphAgentInstance) (a : GraphAgentAlgorithm) (h : a.program.agents = w.team)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes goal).execOk axes w h (frozenExecution axes w a h) := by
  have hnf : MobilityMatters.Common.NoFaults (frozenExecution axes w a h) :=
    Execution.noFaults
      (frozenExecutionAux ((partsOf axes familyGoal).initialConf w a.program h) (fun _ => ⟨fun _ => 0, ()⟩))
  refine (Parts.execOk_of_glob_false _ axes hglob).2 ?_
  dsimp only [partsOf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases axes.faults with
    | none => exact hnf
    | crash =>
        refine ⟨{ crashed := ∅, crashAt := fun _ => 0, correct := ?_, crashes := ?_ }, ?_, ?_⟩
        · intro t i _
          exact hnf t i
        · intro i hi
          simp at hi
        · exact AtMostFaulty.empty _
        · intro i hi
          simp at hi
    | weakByzantine =>
        refine ⟨∅, AtMostFaulty.empty _, ?_, ?_, ?_, fun _ i hi => absurd hi (Set.notMem_empty i)⟩
        · intro t i _
          exact hnf t i
        · intro t i
          rfl
        · intro i hi
          simp at hi
    | strongByzantine =>
        refine ⟨∅, AtMostFaulty.empty _, ?_, ?_, fun _ i hi => absurd hi (Set.notMem_empty i)⟩
        · intro t i _
          exact hnf t i
        · intro i hi
          simp at hi
  · intro _ t v
    rfl
  · intro hs
    simp [startOf_isSimultaneous, hstart] at hs
  · intro hbh
    simp [goalOf_isBlackHole, hfam] at hbh

/-- **The goal of the family, read on an execution**: the termination requirement of the
axis, read on the walk of the lone agent. -/
theorem read_exploration (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (hfam : goal.family = .exploration) (w : GraphAgentInstance) (a : GraphAgentAlgorithm)
    (hk : 0 < a.program.agents) (e : GraphAgentExecution a w) :
    (partsOf axes goal).read a w e =
      axes.termination.goal (fun t => (e.conf t ⟨0, hk⟩).1.1) := by
  obtain ⟨f, m⟩ := goal
  cases hfam
  exact terminationOf_goal axes.termination _

/-! ## The impossibility -/

/-- **A node of `Fin n` that is not `x`, when `n ≥ 2`. -/
theorem fin_exists_ne (n : ℕ) (hn : 2 ≤ n) (x : Fin n) : ∃ v : Fin n, v ≠ x := by
  by_cases h0 : x = ⟨0, by omega⟩
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro hc
    have hval : (1 : ℕ) = x.val := congrArg Fin.val hc
    have hx : x.val = 0 := by simpa using congrArg Fin.val h0
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro hc
    have hval : (0 : ℕ) = x.val := congrArg Fin.val hc
    have hx : x.val ≠ 0 := by
      intro hval'
      exact h0 (Fin.ext hval')
    omega

/-- **No termination requirement of the family is met by a walk that never moves**, when
the graph has a node the walk does not visit.

This is the content of the impossibility: an agent that stands still visits one node, and
the goal of the family asks it to visit every node. -/
theorem termination_goal_fails (term : Termination) {V : Type*} (w : ℕ → V) (v : V)
    (hconst : ∀ t, w t = w 0) (hv : v ≠ w 0) :
    ¬ term.goal w := by
  cases term with
  | return_ =>
      simp only [Termination.goal, ExploreReturn, CoversBy]
      rintro ⟨T, hc, _, _⟩
      obtain ⟨t, _, ht⟩ := hc v
      exact hv (hconst t ▸ ht).symm
  | stop =>
      simp only [Termination.goal, ExploreStop, CoversBy]
      rintro ⟨T, hc, _⟩
      obtain ⟨t, _, ht⟩ := hc v
      exact hv (hconst t ▸ ht).symm
  | perpetual =>
      simp only [Termination.goal, ExplorePerpetual]
      rintro h
      obtain ⟨t, ht⟩ := h v
      exact hv (hconst t ▸ ht).symm

/-- **The goal of the family fails on the frozen execution**, when the instance has at
least two nodes. -/
theorem frozenExecution_goal_fails (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (a : GraphAgentAlgorithm) (h : a.program.agents = w.team)
    (hk : 0 < a.program.agents) (hn : 2 ≤ w.n) :
    ¬ axes.termination.goal (fun t => ((frozenExecution axes w a h).conf t ⟨0, hk⟩).1.1) := by
  obtain ⟨v, hv⟩ := fin_exists_ne w.n hn (w.start (Fin.cast h ⟨0, hk⟩))
  refine termination_goal_fails axes.termination _ v (fun t => ?_) ?_
  · rw [frozenExecution_agent]
    rfl
  · intro hcon
    exact hv hcon

/-- **The goal of the family fails on the frozen execution**, read as the goal of the
assembler. -/
theorem frozenExecution_read_fails (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (hfam : goal.family = .exploration) (w : GraphAgentInstance)
    (a : GraphAgentAlgorithm) (h : a.program.agents = w.team)
    (hk : 0 < a.program.agents) (hn : 2 ≤ w.n) :
    ¬ (partsOf axes goal).read a w (frozenExecution axes w a h) := by
  intro hread
  rw [read_exploration axes goal hfam w a hk] at hread
  exact frozenExecution_goal_fails axes w a h hk hn hread

/-! ## The frozen execution is not admitted any more

The **timing** axis of every variant of the family is `async`, and the assembler reads
that value with the **shared ASYNC bridge** (`MobilityMatters/Common/Async.lean`): the
events *Look*, *Compute* and *Move*, the action computed from the agent's *last*
snapshot (possibly stale), the fairness, and the order *Look* < *Compute* < *Move*.  The
adversary is therefore **fair**: it cannot keep the team frozen for ever, and the
execution in which nobody ever acts -- the **frozen execution** -- is **not** admitted
(`frozenExecution_not_admitted`).

The impossibility of the previous version of this file rested on that execution: the
adversary froze the lone agent, and the agent never visited a second node.  In the
repaired model that execution is not a witness for anything, and the impossibility it
gave is **withdrawn**: the file discharges no obligation that rests on it.  A bound
proved from the frozen execution is not a result.

What the model says about the family is now the *faithful* thing: the model is the one
of the survey -- a lone agent on a connected port-labelled graph, activated by a fair
adversary -- and the impossibility the survey records for the variant `stop`
([Dieudonne2012Tokens]) is a statement about that model that this file does **not**
prove: it needs the trap argument (a lone agent with a fixed memory cannot explore an
arbitrary graph of unbounded size), which is not formalised here.

The rows of `verify/survey/exploration.md` that recorded those obligations as
discharged are therefore marked `STATED ONLY`. -/

/-! ## The open question of the variant `known-n`

The survey asks: *is `Ω(log n)` bits necessary when `n` is known?*  The trap arguments of
[Fraigniaud2005Automaton] are stated for the agents that know nothing.

The answer is **yes**, and it is proved in `MobilityMatters.Theorems.ExplorationKnownN`
(the report `proof/exploration-known-n.md`): an agent that explores the oriented `n`-cycle
with stop needs at least `n` states, hence at least `⌈log₂ n⌉` bits -- and the agent may
know `n` and the whole port labelling.  The theorem below is that lower bound.

The proof is **not vacuous**: the hypothesis -- that the agent explores the oriented cycle
with stop -- is satisfiable, and `known_n_needs_log_bits_witness` exhibits an agent that
satisfies it (the clockwise agent, with exactly `n` states).

The generated model carries the bound through a fixed-team family of programs. The
question is now a genuine `NeedsOmega` memory statement. `KnownMemoryBridge` proves it
using the actual program and execution types, while the Moore-agent lemmas below record
the sharper source-level count of states. -/

/-- **`Ω(log n)` bits are necessary when `n` is known**: an agent that explores the
oriented `n`-cycle with stop needs at least `⌈log₂ n⌉` bits of memory ([Fraigniaud2005Automaton],
[Diks2004Tree]; the report `proof/exploration-known-n.md`).

The hypothesis is satisfiable -- see `known_n_needs_log_bits_witness` -- so this is a
genuine lower bound, and not a vacuous one. -/
theorem known_n_needs_log_bits {n b : ℕ} {S : Type} [Fintype S]
    (A : MobilityMatters.Theorems.ExplorationKnownN.MooreAgent S) (hn : 3 ≤ n)
    (hb : Fintype.card S ≤ 2 ^ b)
    (hex : MobilityMatters.Theorems.ExplorationKnownN.ExploresWithStop A
      (MobilityMatters.Theorems.ExplorationKnownN.orientedCycle n)) :
    Nat.clog 2 n ≤ b :=
  MobilityMatters.Theorems.ExplorationKnownN.bits_lower_bound A hn hb hex

/-- **The hypothesis of `known_n_needs_log_bits` is satisfiable**: the clockwise agent,
which has exactly `n` states, explores the oriented `n`-cycle with stop.  The lower bound
is therefore not vacuous. -/
theorem known_n_needs_log_bits_witness (n : ℕ) (hn : 3 ≤ n) :
    MobilityMatters.Theorems.ExplorationKnownN.ExploresWithStop
      (MobilityMatters.Theorems.ExplorationKnownN.clockwiseAgent n (by omega))
      (MobilityMatters.Theorems.ExplorationKnownN.orientedCycle n) :=
  MobilityMatters.Theorems.ExplorationKnownN.orientedCycle_explored n hn

/-- **The known-size memory question, in the generated model.**
Any bounded-knowledge algorithm solving every admitted instance needs `Ω(log n)` bits.
The bridge constructs admitted cycle witnesses of arbitrarily large size. -/
theorem open_known_n_exploration_0 :
    Claims.exploration.open_known_n_exploration_0 model_known_n rfl :=
  KnownSize.known_n_memory_question

/-! ## The four obligations of the variant `stop` (nothing known)

The survey records that exploration with stop is **impossible** when nothing is known
([Dieudonne2012Tokens]).  The four obligations are `Question M finite finite finite finite`,
that is, *no algorithm of the model solves every instance it admits*.  They are proved in
`MobilityMatters/Survey/Exploration/StopImpossible.lean` (`stop_question`) with a **fair**
execution -- the fully synchronous one, in which the lone agent acts in every round -- and not
with the frozen execution of the withdrawn proof: a uniform program has the same snapshots on
every oriented cycle `C_n`, so its displacement sequence does not depend on `n`; if it solves
`C_3` it stops at some round `T`, and then it visits at most `T + 1` nodes of `C_{T+3}`.  The
proofs are **not vacuous**: `stop_nonvacuous` exhibits an algorithm of the model that solves an
instance it admits (the idle agent on a one-node graph; the witness is degenerate, and it is
stated as such). -/

/-- **Survey lower bound [Dieudonne2012Tokens], measure `time`: impossible.** -/
theorem obligation_lb_Dieudonne2012Tokens_stop_0 :
    Claims.exploration.obligation_lb_Dieudonne2012Tokens_stop_0 model_stop
      model_stop_assumptions :=
  StopImpossible.stop_question _ _ _ _

/-- **Survey lower bound [Dieudonne2012Tokens], measure `memory`: impossible.** -/
theorem obligation_lb_Dieudonne2012Tokens_stop_1 :
    Claims.exploration.obligation_lb_Dieudonne2012Tokens_stop_1 model_stop
      model_stop_assumptions :=
  StopImpossible.stop_question _ _ _ _

/-- **Survey optimality: the memory of the variant `stop` is impossible.** -/
theorem obligation_optimal_memory_stop :
    Claims.exploration.obligation_optimal_memory_stop model_stop model_stop_assumptions :=
  StopImpossible.stop_question _ _ _ _

/-- **Survey optimality: the time of the variant `stop` is impossible.** -/
theorem obligation_optimal_time_stop :
    Claims.exploration.obligation_optimal_time_stop model_stop model_stop_assumptions :=
  StopImpossible.stop_question _ _ _ _

end MobilityMatters.Survey.Exploration.Proofs
