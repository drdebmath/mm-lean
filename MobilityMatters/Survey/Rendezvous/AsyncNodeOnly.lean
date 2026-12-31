module

public import MobilityMatters.Survey.Rendezvous.Models.AsyncAnonymous
public import MobilityMatters.Survey.Rendezvous.Goal
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Rendezvous.Shared.LookEq
public import MobilityMatters.Survey.Rendezvous.Shared.InvStep
public import MobilityMatters.Assemble.GraphAgents.Idle
public import MobilityMatters.Survey.Rendezvous.Shared.UnivFair

@[expose] public section

/-!
# The node-only goal refutes [Guilbault2011Asynchronous] Theorem 1 (task 309, finding D1)

[Guilbault2011Asynchronous] Theorem 1 (p.431): anonymous agents can meet asynchronously exactly
when the views from their starts differ or the starts are joined by a palindrome; a meeting may
happen inside an edge (§1, p.424).  On the two-node path (`ComposeFacts.twoPathInstance`: one edge,
port `0` at both ends, agents on the two nodes) the one-edge path is a palindrome, so the source
says rendezvous is feasible there.  Under the goal the engine generated for `async-anonymous` until
task 309 (meeting **at a node** only, `Assumptions/Family/Rendezvous/Goal.lean`), no algorithm
solves this admitted instance: under the fully synchronous schedule (a fair one) two identical,
silent, deterministic agents stay in equal states forever, so they both stay or both cross the edge
in every round, and they are never on the same node.

`model_async_anonymous_nodeOnly` pins that node-only reading (the generated model with the family's
node-only goal), so that the statement survives the D1 change of the generated goal.

| source | Lean | status |
|---|---|---|
| [Guilbault2011Asynchronous] Thm 1 p.431: the one-edge path is a palindrome, so the two-node path is feasible | `twoPath_startsFeasible` | PROVED |
| the two-node path is an admitted instance of the node-only model | `nodeOnly_twoPath_admitted` | PROVED |
| no algorithm of the node-only model solves it (finding D1: the node-only goal is not the source's) | `nodeOnly_twoPath_unsolvable` | PROVED |

Proof of the impossibility: an admitted program is silent (communication `none`), the agents are
anonymous (`Ids.Anonymous.meaning.visible = none`) and start in equal states with equal lights.
Under the fully synchronous schedule (`syncExec`: every agent active in every round, empty
whiteboards) the two agents see the same view after `forgetOthers` (degree `1`, arrival port `0`,
one agent at each node), so by induction (`inv_all`) they keep equal states and lights and stay on
different nodes (`nbr_ne`: crossing the edge from both ends swaps them).  The schedule is fair, the
run starts at the initial configuration and has no faults, so the task's reading fails.  A meeting
inside the edge (a swap) does happen, which is what the source counts (§1, p.424).
-/

namespace MobilityMatters.Survey.Rendezvous.AsyncNodeOnly

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

/-- The model of `async-anonymous` with the node-only goal of the family. -/
noncomputable def model_async_anonymous_nodeOnly : Model :=
  Compose.compose axes_async_anonymous familyGoal true
    { parts_async_anonymous with
      goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal.meaning }

/-- The starts of agents `0` and `1` satisfy the condition of [Guilbault2011Asynchronous]
Theorem 1 on the instance's port graph. -/
def StartsFeasible (w : GraphAgentInstance) : Prop :=
  ∃ h : 2 ≤ w.team,
    MobilityMatters.Survey.Rendezvous.AsyncAnonFeasible w.G (w.start ⟨0, by omega⟩) (w.start ⟨1, h⟩)

/-- The source's condition holds on the two-node path: the edge is a palindrome. -/
theorem twoPath_startsFeasible : StartsFeasible ComposeFacts.twoPathInstance :=
  ⟨le_rfl, Or.inr ⟨[⟨0, by decide⟩], [0, 0], rfl, rfl⟩⟩

/-- The parts of `model_async_anonymous_nodeOnly`. -/
noncomputable abbrev partsNodeOnly : Compose.Parts :=
  { parts_async_anonymous with
    goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal.meaning }

open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The two-node path is an admissible instance of `partsNodeOnly` for the axes of `async-anonymous`: every instance condition of the composed model holds (team size, connectivity of the one-edge port graph, finiteness, label space). -/
theorem twoPath_instanceOk :
    partsNodeOnly.instanceOk axes_async_anonymous ComposeFacts.twoPathInstance :=
  ⟨(by decide : 1 ≤ 2), trivial, fun i => i.isLt, ⟨(by decide : 1 ≤ 2), (by decide : 2 ≤ 2), fun _ => rfl⟩,
    trivial, ComposeFacts.twoPath_connected, fun _ => ComposeFacts.twoPath_connected,
    fun _ _ _ huv => huv.symm, (by decide : 1 ≤ 2), ComposeFacts.finite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

/-- The instance is admitted (for some algorithm). -/
theorem nodeOnly_twoPath_admitted :
    ∃ a, model_async_anonymous_nodeOnly.admits a ComposeFacts.twoPathInstance :=
  ⟨⟨idleAlgorithm 2 (by decide), fun _ => idleProgram_silent _ _⟩, rfl, twoPath_instanceOk⟩

/-- The environment of every round: empty whiteboards. -/
def env0 (p : GraphAgentProgram) : (graphAgentSystem ComposeFacts.twoPathInstance p).Adv :=
  ⟨fun _ => 0, ()⟩

/-- The configurations of the fully synchronous run. -/
noncomputable def syncConf (X : Compose.Parts) (p : GraphAgentProgram)
    (h : p.agents = ComposeFacts.twoPathInstance.team) :
    ℕ → MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType
  | 0 => X.initialConf ComposeFacts.twoPathInstance p h
  | t + 1 => MobilityMatters.Common.step _ (p.toAlgorithm ComposeFacts.twoPathInstance) Set.univ
      (env0 p) (syncConf X p h t)

/-- The fully synchronous execution of a program on the two-node path. -/
noncomputable def syncExec (X : Compose.Parts) (p : GraphAgentProgram)
    (h : p.agents = ComposeFacts.twoPathInstance.team) :
    MobilityMatters.Common.Execution (graphAgentSystem ComposeFacts.twoPathInstance p)
      (p.toAlgorithm ComposeFacts.twoPathInstance) where
  conf := syncConf X p h
  sched := fun _ => Set.univ
  adv := fun _ => env0 p
  step_eq := fun _ => rfl

/-- The invariant: equal states, equal lights, distinct nodes. -/
def Inv (p : GraphAgentProgram)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType) : Prop :=
  ∀ i j, (c i).2 = (c j).2 ∧ (c i).1.2 = (c j).1.2 ∧ (i ≠ j → (c i).1.1 ≠ (c j).1.1)

/-- Under the invariant `Inv`, any two agents `i` and `j` get the same view after `forgetOthers` in the fully synchronous round: equal lights, and exactly one agent at each own node. The proof is the shared lemma `Shared.LookEq.look_eq_of_lights_nodes` (task #4937). -/
theorem look_eq (p : GraphAgentProgram)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType) (hc : Inv p c) (i j : Fin p.agents) :
    forgetOthers ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
        (fun a => (c a).1) i) =
      forgetOthers ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
        (fun a => (c a).1) j) :=
  MobilityMatters.Survey.Rendezvous.Shared.LookEq.look_eq_of_lights_nodes p c
    (fun i j => (hc i j).2.1) (fun i j => (hc i j).2.2) i j

/-- The invariant holds at the start: anonymous agents carry equal lights. -/
theorem inv_init (p : GraphAgentProgram) (h : p.agents = ComposeFacts.twoPathInstance.team) :
    Inv p (partsNodeOnly.initialConf ComposeFacts.twoPathInstance p h) := by
  intro i j
  exact ⟨rfl, rfl, fun hij hpos => hij (Fin.ext (congrArg (fun x : Fin 2 => x.val) hpos))⟩

/-- Crossing the edge from two different nodes ends on two different nodes. The proof is the
shared lemma `Shared.InvStep.twoPath_nbr_ne` (task #4966). -/
theorem nbr_ne : ∀ (u v : Fin 2) (q : Fin 1), u ≠ v →
    ComposeFacts.twoPathPortGraph.nbr u q ≠ ComposeFacts.twoPathPortGraph.nbr v q :=
  MobilityMatters.Survey.Rendezvous.Shared.InvStep.twoPath_nbr_ne

/-- One fully synchronous round keeps the invariant. The proof is the shared lemma
`Shared.InvStep.symInv_step_of_silent` (task #4966): `Inv` and `env0` are definitionally its
`SymInv` and `env0`. -/
theorem inv_step (p : GraphAgentProgram) (hp : p.Silent)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType) (hc : Inv p c) :
    Inv p (MobilityMatters.Common.step _ (p.toAlgorithm ComposeFacts.twoPathInstance) Set.univ
      (env0 p) c) :=
  MobilityMatters.Survey.Rendezvous.Shared.InvStep.symInv_step_of_silent p hp c hc

/-- For a silent program with the two-node team, the invariant `Inv` (equal states and lights, distinct nodes) holds in every configuration of the fully synchronous run; by induction using `inv_init` and `inv_step`. -/
theorem inv_all (p : GraphAgentProgram) (hp : p.Silent)
    (h : p.agents = ComposeFacts.twoPathInstance.team) (t : ℕ) :
    Inv p (syncConf partsNodeOnly p h t) := by
  induction t with
  | zero => exact inv_init p h
  | succ t ih => exact inv_step p hp _ ih

/-- The fully synchronous schedule is fair. -/
theorem univ_fair {A : Type} :
    MobilityMatters.Schedule.RoundSchedule.Fair (A := A) (fun _ => Set.univ) :=
  MobilityMatters.Survey.Rendezvous.Shared.UnivFair.univ_fair

/-- **No algorithm solves it** under the node-only goal. -/
theorem nodeOnly_twoPath_unsolvable (a : model_async_anonymous_nodeOnly.Algo)
    (ha : model_async_anonymous_nodeOnly.admits a ComposeFacts.twoPathInstance) :
    ¬ model_async_anonymous_nodeOnly.Solves a ComposeFacts.twoPathInstance := by
  intro hs
  obtain ⟨-, ⟨hsil, -⟩, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  have hp : a.1.program.Silent := hsil rfl
  have h : a.1.program.agents = ComposeFacts.twoPathInstance.team := ha.1.symm
  obtain ⟨t, i, j, hij, hpos⟩ := hread h (syncExec partsNodeOnly a.1.program h).toRelaxed
    univ_fair rfl
    ⟨MobilityMatters.Common.Execution.noFaults _, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  exact (inv_all a.1.program hp h t i j).2.2 hij hpos

end MobilityMatters.Survey.Rendezvous.AsyncNodeOnly
