module

public import MobilityMatters.Assemble.GraphAgents.UniformForm
public import MobilityMatters.Survey.GatheringGraphs.Lemmas.LoneAgentRing
public import MobilityMatters.Survey.GatheringGraphs.Models.Common
public import MobilityMatters.Survey.GatheringGraphs.Models.WeakByzantine
public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.WeakByzantine

@[expose] public section

/-!
# No program gathers weakly Byzantine agents with termination ([Hirose2025SelfStabilizing], Theorem 3.1)

The survey records for the variant "Weakly Byzantine agents" of the family `gathering-graphs`
the impossibility of [Hirose2025SelfStabilizing], Theorem 3.1: *for any number of good agents, no
algorithm solves the gathering problem (all good agents eventually stop at one node) without
global knowledge* -- "since `f` is unknown, a good agent may be the only one, so it must stop even
if it meets no good agent; a single agent cannot visit every node of a ring of unknown size and
stop (Lemma 3.1), and two good agents that each stop before visiting some node are placed in two
graphs joined by an edge between those nodes, so they never meet".

This file proves the generated obligation
`Claims.gathering_graphs.obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1` -- the uniform
`QuestionT` over the generated model `model_weak_byzantine` -- **by the paper's argument**, on
oriented rings (the rings of the paper's Lemma 3.1):

* **A lone good agent stops within a bounded excursion** (Case 1 of the paper,
  `solo_eventually_still`).  On the ring of three nodes, a team of two in which only one agent is
  good (`goodCount = 1`, admitted by the model: the budget of weakly Byzantine agents is `f = 1`)
  and the other one is weakly Byzantine and *keeps away* from the good agent (it stands, in every
  round, on the node after the good agent's; it never forges its label).  The good agent is alone
  on its node in every round, so it runs exactly its **solo run** -- the run of a lone agent on an
  oriented ring, which is the same on every oriented ring, since every node looks alike
  (`soloSeq`, `soloDisp`).  The goal makes it stay on one node from some round on, so its solo
  displacement is constant from some round `T` on, and never exceeds `T` (`solo_bounded`).
* **Two good agents far apart never meet** (Case 2 of the paper).  On the ring of `2R + 3` nodes,
  `R = T₀ + T₁`, the agents labelled `0` and `1` start `R + 1` nodes apart, both good.  Each one
  runs its solo run while it is alone, and the two solo runs stay within `T₀` and `T₁` of their
  starts, so the agents are never on one node (`apart`): the run of the engine is the pair of solo
  runs, and the good agents never gather.  The ring of `2R + 3` nodes plays the role of the
  paper's two graphs joined by an edge between unvisited nodes.

So no program meets the goal on every admitted instance (`no_program_gathers`).

**The Byzantine agent walks** (engine task #355, hub task #1411).  Since 4 Dec 2026 the engine's
weakly Byzantine meaning, and so the generated `model_weak_byzantine`, requires every agent of the
faulty set to stay on its node or move to a neighbour in every round, as in the paper ("can choose
an arbitrary port when it moves").  The adversary of Case 1 walks: on the ring of three nodes any
two distinct nodes are neighbours, and it moves from the node after the good agent's to the next
such node (`runA_admitted`, last conjunct); the run of Case 2 has no Byzantine agent (`F = ∅`).  So
the impossibility holds over the walking adversary, the papers' own, and stays PROVED.

**What the proof does not use.**  It does not use the detection conjunct of the model's goal (it
refutes the positions alone: no program even keeps the good agents on one node from some round
on), the finiteness of the program's memory, the communication between co-located agents (the
generated model has local communication since hub task #100, as in the paper, §2.1; before it the
model had `communication = none`, and the proof was the same: the agents of the runs above are
never on one node with another agent, so what they would read off a co-located agent is never
read), or the fixed initial memory (the paper's self-stabilizing
setting starts from *every* memory, the initial one among them).  The program knows `D` (the
degree bound of the instance) and, implicitly, the budget `f = 1` of the variant; the paper's
argument needs neither `n` nor `k`, and neither does this proof.

**Non-vacuity.**  The goal is met by a real program: the program that stays and declares meets
the goal on every admitted instance with one good agent (`stay_solves`), and such instances exist
(`wA_ok`).  The impossibility is the paper's: it comes from the instances with two good agents
far apart, after the lone good agent has been forced to stop.

**Where the argument is** (hub task #6086, 22 Dec 2026).  The solo run, the two rings and
`no_program_gathers` are in `Survey/GatheringGraphs/Lemmas/LoneAgentRing.lean`, in this namespace;
this file has the row and its non-vacuity.
-/

set_option linter.unusedVariables false

namespace MobilityMatters.Survey.GatheringGraphs.HiroseImpossibility

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.Models
open Fin.CommRing

/-! ## The generated obligation -/

/-- The generated weak-Byzantine model `model_weak_byzantine` is the uniform assembly `composeU axes_weak_byzantine familyGoal false (partsOf axes_weak_byzantine familyGoal)`, i.e. the `composeT` assembly unfolded to its uniform form. -/
theorem model_weak_byzantine_eq_uniform :
    model_weak_byzantine = composeU axes_weak_byzantine familyGoal false (partsOf axes_weak_byzantine familyGoal) := by
  show composeT axes_weak_byzantine familyGoal false (partsOf axes_weak_byzantine familyGoal) = _
  exact Survey.Dispersion.UniformTime.assembleT_eq_uniform _ _ (by decide)

/-- **[Hirose2025SelfStabilizing], Theorem 3.1, over the generated model of the variant "Weakly
Byzantine agents"**: no program meets the goal (terminating gathering of the good agents) on every
admitted instance, whatever its team.  The proof is the paper's (Cases 1 and 2,
`no_program_gathers`); it uses neither the detection conjunct of the goal, nor the finiteness
of the memory, nor the communication between co-located agents. -/
theorem obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1 :
    Claims.gathering_graphs.obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1
      model_weak_byzantine model_weak_byzantine_assumptions := by
  show QuestionT model_weak_byzantine _ _ _ _
  rw [model_weak_byzantine_eq_uniform]
  rintro ⟨u, C, -, -, -, -, hall⟩
  exact no_program_gathers u.1 (fun w hw =>
    hall w ((Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ u w).2 hw)))

/-! ## Non-vacuity: a program that meets the goal -/

/-- The program that **stays and declares**: one state, one value of data, it never moves and it
always declares that the gathering is accomplished. -/
def stayProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ s v => (s, v.own, .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, some true, none⟩⟩

/-- The stay program is silent.  Since hub task #100 the model has local communication, so the
hypothesis `communication = none` is false and the statement is vacuous; it is kept as a record
that the stay program is admissible under either reading. -/
theorem stayProgram_admissible :
    axes_weak_byzantine.communication = .none → stayProgram.Silent :=
  fun _ _ _ _ => rfl

/-- **The stay program meets the goal on every admitted instance with one good agent**: the good
agent never moves, and it declares from the first round on. -/
theorem stay_solves (w : GraphAgentInstance) (hg : w.goodCount = 1) :
    (partsOf axes_weak_byzantine familyGoal).graphTask axes_weak_byzantine (stayProgram.runAlgorithm w.team) w
      (fun e => (partsOf axes_weak_byzantine familyGoal).read (stayProgram.runAlgorithm w.team) w e) := by
  refine ⟨Nat.max_eq_right w.hteam, ⟨runProgram_silent stayProgram (fun _ _ _ _ => rfl) w.team,
    Parts.regBoundedOn_of_not_usesReg _ _ _ _ rfl⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide), ?_⟩
  intro h e hsync hinit hok
  obtain ⟨⟨F, -, hF, -, hFgood, -⟩, -⟩ := hok
  have hgood : ∀ a, a ∈ goodTeamOf (p := (stayProgram.runAlgorithm w.team).program) (w := w) →
      ∀ t, agentPosition e t a = agentPosition e 0 a := by
    intro a ha t
    have haF : a ∉ F := fun hF' => hFgood a hF' ha
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← ih]
      have hstep := hF t a haF
      unfold RelaxedExecution.FollowsStep at hstep
      unfold agentPosition
      rw [hstep]
      simp only [Common.step, hsync t, Set.mem_univ, ite_true]
      rfl
  show ∃ T v, (∀ t ≥ T, ∀ a ∈ goodTeamOf, agentPosition e t a = v) ∧
    ∀ a ∈ goodTeamOf, flagOf (algorithmOutput e T a) = true
  have hk : 0 < (stayProgram.runAlgorithm w.team).program.agents :=
    lt_of_lt_of_le (by norm_num) (Nat.le_max_left 1 w.team)
  refine ⟨0, agentPosition e 0 ⟨0, hk⟩, ?_, fun _ _ => rfl⟩
  intro t _ a ha
  have ha0 : a = ⟨0, hk⟩ := by
    have : a.val < w.goodCount := (Finset.mem_filter.mp ha).2
    exact Fin.ext (show a.val = 0 by omega)
  subst ha0
  exact hgood _ ha t

/-- **Non-vacuity**: the goal of the model is met, by the stay program, on an admitted instance
(Case 1's ring of three nodes, one good agent). -/
theorem obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1_met :
    QuestionOnT.Met model_weak_byzantine (fun _ => True) .finite := by
  rw [model_weak_byzantine_eq_uniform]
  exact ⟨⟨stayProgram, stayProgram_admissible⟩, 0, wA 0,
    (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2 (wA_ok 0 (by norm_num))),
    trivial, stay_solves (wA 0) rfl⟩

end MobilityMatters.Survey.GatheringGraphs.HiroseImpossibility
