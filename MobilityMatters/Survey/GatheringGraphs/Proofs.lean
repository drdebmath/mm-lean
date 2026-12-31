module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Rendezvous.Proofs
public import MobilityMatters.Papers.Bouchard2016Byzantine
public import MobilityMatters.Papers.Dieudonne2016Anonymous
public import MobilityMatters.Survey.GatheringGraphs.Models.Anonymous
public import MobilityMatters.Survey.GatheringGraphs.Models.Byzantine
public import MobilityMatters.Survey.GatheringGraphs.Models.Common
public import MobilityMatters.Survey.GatheringGraphs.Models.Homonymous
public import MobilityMatters.Survey.GatheringGraphs.Models.Labelled
public import MobilityMatters.Survey.GatheringGraphs.Models.WeakByzantine
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Labelled
public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.Labelled
public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.Byzantine
public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.WeakByzantine

@[expose] public section

/-!
# The obligations of the survey's family `gathering-graphs`, over the models of its variants

`MobilityMatters.Formalization.Claims` states, for every variant of the survey's problem
*Gathering in graphs*, the results, the lower bounds and the open questions as propositions
over a model of the family, each under the assumptions of its own variant.  This file
discharges the obligations of the family over the models of
`MobilityMatters.Survey.GatheringGraphs.Models` -- the five assembled models
`model_<variant>`, one per variant -- and it records the **diagnosis** of the models that
cannot discharge the others.

## The model of the family

The model of every variant is the *assembled* model of the mobile agents on graphs
(`MobilityMatters.Assemble.GraphAgents.assemble`), with the goal of the family
`Survey.GatheringGraphs.familyGoal` -- the good agents of the team meet on one node:

* an **instance** is a `GraphAgentInstance`: a port-labelled graph `G` on `n` nodes, the
  underlying simple graph `H`, the **team** `w.team` of the agents, their **start** (which
  the adversary chooses: the `initial` axis of every variant of the family asks for a
  *dispersed* start), their identifiers, and the number `w.goodCount` of **good** agents
  of the team;
* an **algorithm** is a *program* `p` for the Look-Compute-Move engine of
  `Graphs/AgentsRound.lean`: the number `p.agents` of agents of the team, an internal
  state and a *Compute* function -- together with an output channel;
* `M.agents alg = p.agents` is the measure of the *algorithm* and `M.team w = w.team` the
  measure of the *instance*; the model **admits** an algorithm on the well-formed instances
  of its own team (`M.admits alg w ↔ w.team = p.agents ∧ InstanceOk axes w`, S11), so a
  claim of the survey asks for one
  algorithm with a given team that works on every instance of that team;
* `M.size w = w.n`, `M.degree w = w.D`, `M.edges w = |E H|`, and `M.time alg w` is
  `leastTime TimeBound` (`Assemble/GraphAgents/Compose.lean`): the least `t` such that every
  admitted run meets the goal by round `execDelay e + t`, which is round `t` under FSYNC
  (`execDelay = 0`), and `0` when there is no such bound;
* `M.Solves alg w` is `graphTask`: the program uses as many agents as the instance has
  (`p.agents = w.team`), the program is admissible, and **every** execution the axes allow reaches the goal of the
  family.  The goal is read by `gatheringGraphsRead`, which follows the `termination` axis
  of the variant: the variants without faults ask for the **gathering** itself
  (`Survey.GatheringGraphs.Gathers`), and the Byzantine ones for the **terminating
  gathering with detection** (`Survey.GatheringGraphs.TerminatingGathersWithDetection`).

## The content of this file: the symmetry obstruction

The survey records, for the variant "Anonymous agents", the impossibility that *identical
agents in a symmetric configuration never gather*
([Dieudonne2016Anonymous]; the survey's own "Symmetric configurations of identical
agents").  The file proves it over the model, and it is the same argument as the one of
the family `rendezvous` (`MobilityMatters.Survey.Rendezvous.Proofs`, whose engine-level
machinery -- the symmetry of a port-labelled graph, the preservation of the symmetry by a
round, and the two symmetric instances -- is reused here):

* the two agents of a team cannot be told apart **by their identifier** *when their labels
  coincide*: the program of the model is the same for every agent, and the only difference
  between the agents' initial states is the label in their initial light
  (`Parts.initialConf` puts `ids.visible w i` there: `none` for anonymous agents,
  `some (w.labels i)` for homonymous and labelled ones).  On the two-node path both agents
  carry the label `0`, so their initial lights are equal (`hvis` in
  `no_gathering_twoNodePath`).  On a symmetric instance their **views** coincide as well
  -- the two agents are at mirror-image nodes, with the same memory and the same private
  state -- so they compute the same thing.  The obstruction therefore needs equal labels:
  it applies to the anonymous and homonymous variants, and **not** to the variants with
  `ids = unique`, whose instances carry distinct labels (`UniqueIds`), so the two-node path
  with equal labels is not one of their instances;
* the **two-node path** with one agent at each end is a symmetric port-labelled graph
  (`PortSym`), the swap of its two nodes is a symmetry without a fixed point, and the two
  agents start at mirror-image nodes.  The start of an instance is the **adversary's**
  (the `initial` axis of every variant of the family asks for a *dispersed* start, and
  the instance says where the agents are), so this start is one of the starts a program
  has to cope with;
* a round **preserves** the symmetry (`round_preserves_symmetry`), so in the fully
  synchronous run the two agents are at mirror-image nodes in every round, and they
  **never meet** (`run_agents_apart`);
* hence no algorithm of the team of two gathers on the two-node path
  (`no_gathering_twoNodePath`), under any axes, because both agents of the two-node path
  carry the label `0`; the two-node path is an instance of the anonymous and homonymous
  variants only (`twoNodePath_instanceOk`).

**A remark on the crossings.**  The two agents of the two-node path *cross* on its edge:
in every round they swap.  The model counts a meeting **at a node** only, and so does the
survey -- "all agents must be at the same node at the same time"
([Dieudonne2016Anonymous], §1) -- so the reading of the model is the survey's own.

**Fidelity.**  The obstruction concerns agents whose labels coincide.  The agent's own
label is in its initial light (`ids.visible`), so a program of the labelled and Byzantine
variants may read it, exactly as the survey's labelled algorithms do; those variants admit
only instances with distinct labels, the obstruction does not reach them, and the survey's
labelled results are **not** refuted.  It is weaker than the survey's claim in that the model's goal is
*gathering*, which the survey asks of the **gatherable** configurations only:
[Dieudonne2016Anonymous] characterises them, and the two-node path with one agent at each
end is not one of them.

## The diagnosis of the models -- facts about the models, not results

1. **The model's time is a round count, not the survey's bound.**  `M.time alg w` is
   `leastTime TimeBound`: the least `t` such that every admitted run meets the goal by
   round `execDelay e + t` (round `t`: the runs are FSYNC, `execDelay = 0`), and `0` when
   no such bound exists.  The obligations of the survey's time bounds -- `poly(n)`,
   `O(n^3)`, `poly(n, log λ)` -- are not stated (`RESULT_NOT_STATED`), and the `0` of an
   algorithm with no bound must not be read as a time.
2. **The model's "detection" is free.**  The declaration of an agent is read from the
   **output channel** of the algorithm, which may always answer "yes": so the goal
   `GathersWithDetection` of the model is the goal `Gathers` with an extra hypothesis that
   the algorithm can satisfy for free.  The survey's detection -- the agents *know* that
   the gathering is complete, which for anonymous agents needs a bound on `n`
   ([Dieudonne2016Anonymous]) -- is therefore not expressed by the model.
3. **The model does not tie the number of good agents to the fault budget.**  The number
   of good agents of an instance is `w.goodCount`, which `InstanceOk` does not constrain,
   while the number of agents that may misbehave is the *variant's* budget `f`
   (`axes.crashes`).  The survey's **team** measure -- `f + 2` good agents against `f`
   weakly Byzantine ones, `f + 1` against `f` strongly Byzantine ones
   ([Dieudonne2014Mischief], [Bouchard2016Byzantine]) -- is therefore not a measure of the
   model, and the generator left the bound on the number of agents unconstrained.
4. **(Repaired by S1, 22 Oct 2026.)**  The executions the model ranged over were
   *ordinary* executions, so the Byzantine variants had no Byzantine agent.  Since S1 the
   model ranges over relaxed runs in which up to `f` agents (never good ones) deviate.
   Before the repair the model of the two Byzantine variants did not express the
   Byzantine task at all.
5. **(Repaired by S11.)**  The model used to admit the instances that are **not well
   formed for the axes** -- the *degenerate* instance, two nodes and **no edge** -- and so
   no algorithm met the goal in every instance it admitted.  S11 moved `InstanceOk` into
   `admits`; the shape refutations that rested on the flaw (`model_anonymous_no_claim`,
   `model_homonymous_no_claim`) are withdrawn.

## What is discharged, exactly

| survey obligation | Lean declaration | status |
|---|---|---|
| the results of the **anonymous** and **homonymous** variants and the lower bound of **anonymous** | -- | **NOT STATED** since hub task 265 (`RESULT_NOT_STATED`, ruling of 23 Nov 2026): no declaration is generated; the two-node path still defeats every algorithm of the team of two (`no_algorithm_meets_anonymous`), which concerns the model, not a survey row |
| the results of the **Byzantine** variants (`weak_byzantine`, `byzantine`) | -- | **not settled**: the agents may read their own label, so the symmetry obstruction does not apply -- the rows are `STATED ONLY` |
| the open questions of the Byzantine variants (`open_byzantine_gathering_graphs_0`, `open_weak_byzantine_gathering_graphs_0`) | -- | **NOT STATED**: comments in the claims file: they name no measure the model can state, so there is no proposition; the questions are not settled |
| the results of **labelled** and its open question (`open_labelled_gathering_graphs_0`) | -- | **NOT STATED** since hub task 265 (`RESULT_NOT_STATED`, `OPEN_NOT_STATED`, ruling of 23 Nov 2026): no declaration is generated; the trivial discharge of the open question is retired |

The **content** of the file is the symmetry obstruction above: `no_gathering_twoNodePath`
and its instances `no_algorithm_meets_anonymous` and `no_algorithm_meets_homonymous`.
It is the survey's own bottleneck
for the variant "Anonymous agents" -- *symmetry* -- and it is what the model says about
the gathering of two agents that cannot be told apart.

## References

* [Dieudonne2014Mischief], [Dieudonne2016Anonymous], [Bouchard2016Byzantine],
  [Bouchard2022Polynomial], [Bouchard2023Chatter], [Devismes2026Homonymous],
  [Molla2023Fast]: the results the survey records for the family; see
  `verify/survey/gathering-graphs.md`.
-/

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace MobilityMatters.Survey.GatheringGraphs.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.GatheringGraphs.Models
open MobilityMatters.Survey.GatheringGraphs
open MobilityMatters.Survey.Rendezvous.Proofs

/-! ## The instances of the family -/

/-- The **degenerate instance** of the family, for a team of `k` agents: two nodes with no
edge between them, and the `k` agents all standing on the first node.

It is not an instance of any variant of the family: its graph is **not connected**, and
every variant of the family has the topology `arbitrary`, which requires a connected
graph.  Since S11 the model does not admit it (`InstanceOk` is in `admits`). -/
def degenerate (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance :=
  GraphAgentInstance.mk (n := 2) (D := 1)
    (G := { degree := fun _ => 0
            degree_le := by intro v; simp
            nbr := fun _ p => ⟨0, by decide⟩
            nbr_inj := by intro v p q hp hq h; simp at hp
            rev := fun _ p => ⟨0, by decide⟩
            rev_valid := by intro v p hp; simp at hp
            rev_spec := by intro v p hp; simp at hp })
    (H := ⊥)
    (hAdj := inferInstance)
    (compat := by
      intro v w
      constructor
      · intro h
        simp at h
      · rintro ⟨p, hp, _⟩
        simp at hp)
    (team := k) (hteam := hk) (hgoodCount := by omega)
    (start := fun _ => 0) (labels := fun i => i.val)
    (blackHole := 0) (goodCount := 0) (weights := fun _ => 0) (treasure := 0)
    (nodeLabel := ⟨Fin.val, Fin.val_injective⟩) (labelsVisible := false) (labelBound := 0)

/-- The degenerate instance is **not connected**: it is not an instance of any variant of
the family, all of whose topologies require a connected graph. -/
theorem degenerate_not_connected : ¬ (⊥ : SimpleGraph (Fin 2)).Connected :=
  SimpleGraph.not_connected_bot

/-- The degenerate instance is **not well formed** for the axes of a variant whose
topology is `arbitrary`: its graph is not connected. -/
theorem degenerate_not_instanceOk (axes : GraphAgentAxes) (htopo : axes.topology = .arbitrary)
    (k : ℕ) (hk : 1 ≤ k) :
    ¬ (partsOf axes familyGoal).instanceOk axes (degenerate k hk) := by
  intro h
  letI := (degenerate k hk).hAdj
  have htopo' : (topologyOf axes.topology).ok (degenerate k hk) := h.2.2.2.2.2.1
  rw [htopo] at htopo'
  exact degenerate_not_connected htopo'

/-- The **two-node path** of the family `rendezvous` (`MobilityMatters.Survey.Rendezvous.Proofs`)
is an instance of the family `gathering-graphs`: two nodes joined by one edge, two agents,
one at each end -- a **dispersed** start, as the `initial` axis of every variant of the
family asks for, and a connected graph, as the topology `arbitrary` asks for.

The instance is used with the team of two agents; the good agents of the team are the two
agents themselves (`goodCount = 2`). -/
theorem twoNodePath_instanceOk (axes : GraphAgentAxes)
    (hcount : axes.count = .any)
    (hids : axes.ids = .anonymous ∨ axes.ids = .homonymous)
    (hcrashes : axes.crashes = 0)
    (hinit : axes.initial = .dispersed)
    (htopo : axes.topology = .arbitrary)
    (hteam : axes.team = .any)
    (hsize : axes.graphSize = .countable)
    (hdir : axes.direction = .undirected) (hnode : axes.nodeIds = .anonymous := by rfl) :
    (partsOf axes familyGoal).instanceOk axes twoNodePath := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, graphSizeOf_ok_all _ _, ?_,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · show (countOf axes.count).ok _ _
    rw [hcount]
    show 1 ≤ 2
    decide
  · show (idsOf axes.ids).admits _
    rcases hids with hids | hids
    · rw [hids]
      trivial
    · rw [hids]
      trivial
  · -- the labels of the two agents are the same, and they are in range
    intro i
    simp [twoNodePath]
  · -- the good agents: the two of them
    exact ⟨by simp [twoNodePath], by simp [twoNodePath], fun _ => by simp [twoNodePath]⟩
  · show (initialOf axes.initial).ok _
    rw [hinit]
    intro i j hij
    exact Fin.val_injective (by simpa [twoNodePath] using congrArg (fun x => x.val) hij)
  · show (topologyOf axes.topology).ok _
    rw [htopo]
    haveI : Nonempty (Fin twoNodePath.n) := ⟨⟨0, by simp [twoNodePath]⟩⟩
    exact SimpleGraph.connected_top
  · -- the graph is connected
    intro _
    haveI : Nonempty (Fin twoNodePath.n) := ⟨⟨0, by simp [twoNodePath]⟩⟩
    exact SimpleGraph.connected_top
  · intro _ u v huv
    exact huv.symm
  · show (teamOf axes.team).ok _ _
    rw [hteam]
    show 1 ≤ 2
    decide
  · show (nodeIdsOf axes.nodeIds).ok _
    rw [hnode]
    rfl

/-! ## The goals, and the fact that two agents apart never gather -/

/-- **Two agents that are apart in every round do not gather.**  This is the reading of
the symmetry obstruction for the goal `Gathers` of the family. -/
theorem not_Gathers_of_apart {k : ℕ} {V : Type*} (pos : ℕ → Fin k → V)
    (i j : Fin k) (hij : i ≠ j) (hpos : ∀ t, pos t i ≠ pos t j) :
    ¬ Gathers (Finset.univ : Finset (Fin k)) pos := by
  rintro ⟨T, v, h⟩
  have hi := (h i (Finset.mem_univ i)).1
  have hj := (h j (Finset.mem_univ j)).1
  exact hpos T (hi.trans hj.symm)

/-- **Two agents that are apart in every round do not gather *with detection*.** -/
theorem not_GathersWithDetection_of_apart {k : ℕ} {V : Type*} (pos : ℕ → Fin k → V)
    (declares : ℕ → Fin k → Prop) (i j : Fin k) (hij : i ≠ j)
    (hpos : ∀ t, pos t i ≠ pos t j) :
    ¬ GathersWithDetection (Finset.univ : Finset (Fin k)) pos declares := by
  rintro ⟨T, v, h⟩
  have hi := (h i (Finset.mem_univ i)).1
  have hj := (h j (Finset.mem_univ j)).1
  exact hpos T (hi.trans hj.symm)

/-- **Two agents that are apart in every round do not gather *terminatingly*.** -/
theorem not_TerminatingGathersWithDetection_of_apart {k : ℕ} {V : Type*}
    (pos : ℕ → Fin k → V) (declares : ℕ → Fin k → Prop) (i j : Fin k) (hij : i ≠ j)
    (hpos : ∀ t, pos t i ≠ pos t j) :
    ¬ TerminatingGathersWithDetection (Finset.univ : Finset (Fin k)) pos declares := by
  rintro ⟨T, v, hstay, -⟩
  have hi := hstay T le_rfl i (Finset.mem_univ i)
  have hj := hstay T le_rfl j (Finset.mem_univ j)
  exact hpos T (hi.trans hj.symm)

/-! ## The symmetry obstruction -/

/-- The **two agents** of a team of two, as elements of `Fin a.program.agents`. -/
def firstAgent {a : GraphAgentAlgorithm} (hagents : a.program.agents = 2) : Fin a.program.agents :=
  ⟨0, by omega⟩

/-- The second agent of a team of two. -/
def secondAgent {a : GraphAgentAlgorithm} (hagents : a.program.agents = 2) : Fin a.program.agents :=
  ⟨1, by omega⟩

/-- The two agents of a team of two are different. -/
theorem firstAgent_ne_secondAgent {a : GraphAgentAlgorithm} (hagents : a.program.agents = 2) :
    firstAgent hagents ≠ secondAgent hagents := by
  intro h
  have h' := congrArg Fin.val h
  simp only [firstAgent, secondAgent, Fin.val_mk] at h'
  omega

/-- The **swap** of the two agents of the team of two sends the first agent to the second
one. -/
theorem swapAgents_first {a : GraphAgentAlgorithm} (hagents : a.program.agents = 2) :
    swapAgents a.program hagents (firstAgent hagents) = secondAgent hagents := by
  apply Fin.ext
  simp [swapAgents, firstAgent, secondAgent]

/-- **No algorithm gathers on the two-node path.**  The two agents of the two-node path carry
the same label (`0`), so their initial lights `ids.visible` coincide under every `ids` axis
(`hvis`) and they cannot be told apart; the two-node path cannot be told apart either: the two agents start at
mirror-image nodes of a symmetric port-labelled graph, and they stay there for ever.  So
the goal of the family is not met on that instance, and no algorithm meets it in every
execution the axes allow.

The goal is read by `gatheringGraphsRead`, which follows the `termination` axis of the
variant: the three readings of the goal -- gathering, gathering with detection and
terminating gathering with detection -- all ask for the good agents to be **at one node**
in some round, which the two agents never are. -/
theorem no_gathering_twoNodePath (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (hagents : a.program.agents = twoNodePath.team)
    (hsilent : a.program.Silent)
    (hgood : twoNodePath.goodCount = a.program.agents)
    (hweak : axes.faults ≠ .weakByzantine) :
    ¬ (∀ (h : a.program.agents = twoNodePath.team)
        (e : GraphAgentExecution a twoNodePath),
        (partsOf axes familyGoal).timing.predicate e.sched →
        e.conf 0 = (partsOf axes familyGoal).initialConf twoNodePath a.program h →
        (partsOf axes familyGoal).execOk axes twoNodePath h e →
        (partsOf axes familyGoal).read a twoNodePath e) := by
  intro hgoal
  set c₀ : Conf twoNodePath a.program :=
    (partsOf axes familyGoal).initialConf twoNodePath a.program hagents with hc₀
  set e₀ : Common.Execution (graphAgentSystem twoNodePath a.program)
      (a.program.toAlgorithm twoNodePath) :=
    fsyncExec twoNodePath a.program c₀ with he₀
  set e : GraphAgentExecution a twoNodePath := e₀.toRelaxed with he
  have hread : (partsOf axes familyGoal).read a twoNodePath e := by
    refine hgoal hagents e ?_ ?_ ?_
    · exact execUnder_fsync axes twoNodePath a.program c₀
    · rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · -- the program is silent, so it also follows the step of the global view (hub task 362)
        show cond (communicationOf axes.communication).glob
          ((faultsOf axes.faults).execOkG true axes.crashes (idsOf axes.ids).visible hagents e)
          ((faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible hagents e)
        cases hc : (communicationOf axes.communication).glob
        · show (faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible hagents e
          cases hfaults : axes.faults with
          | none =>
              exact Common.Execution.noFaults e₀
          | crash =>
              obtain ⟨d, hdcrashed, hAtMost⟩ := e₀.noFaults.noCrash
              refine ⟨d, hAtMost, ?_⟩
              intro i hi
              rw [hdcrashed] at hi
              exact absurd hi (by simp)
          | weakByzantine =>
              exact absurd hfaults hweak
          | strongByzantine =>
              obtain ⟨d, hdcrashed, hAtMost⟩ := e₀.noFaults.noCrash
              refine ⟨d.crashed, hAtMost, ?_, ?_, ?_⟩
              · intro t i hi
                exact d.correct t i hi
              · intro i hi
                rw [hdcrashed] at hi
                exact absurd hi (by simp)
              · intro t i hi
                rw [hdcrashed] at hi
                exact absurd hi (by simp)
        · show (faultsOf axes.faults).execOkG true axes.crashes (idsOf axes.ids).visible hagents e
          have hnf' : Common.NoFaults (e.viewAs true) :=
            (noFaults_viewAs_of_silent hsilent true _).2 (Common.Execution.noFaults e₀)
          cases hfaults : axes.faults with
          | none => exact hnf'
          | crash =>
              exact ⟨⟨∅, fun _ => 0, fun t i _ => hnf' t i, fun i hi => absurd hi (Set.notMem_empty i)⟩,
                ⟨Set.finite_empty, by simp⟩, fun i hi => absurd hi (Set.notMem_empty i)⟩
          | weakByzantine => exact absurd hfaults hweak
          | strongByzantine =>
              exact ⟨∅, ⟨Set.finite_empty, by simp⟩, fun t i _ => hnf' t i,
                fun i hi => absurd hi (Set.notMem_empty i), fun _ i hi => absurd hi (Set.notMem_empty i)⟩
      · intro _ t v
        rfl
      · intro _
        rfl
      · intro h
        exact absurd h (show ¬ (goalOf familyGoal).isBlackHole by decide)
  -- the two agents are at mirror-image nodes in every round of the fully synchronous run
  -- the two agents carry the same label (the two-node path labels both agents alike)
  have hvis : ∀ j j' : Fin twoNodePath.team, (partsOf axes familyGoal).ids.visible twoNodePath j =
      (partsOf axes familyGoal).ids.visible twoNodePath j' := by
    intro j j'
    show (idsOf axes.ids).visible twoNodePath j = (idsOf axes.ids).visible twoNodePath j'
    cases axes.ids <;> rfl
  have hpart : ∀ t, agentPosition e t (firstAgent hagents)
      ≠ agentPosition e t (secondAgent hagents) := by
    intro t
    have h := run_agents_apart twoNodePath a.program twoNodeSwap twoNodePath_sym
      twoNodeSwap_ne (swapAgents a.program hagents) (swapAgents_involutive a.program hagents)
      c₀ (fun i => by
        simp only [hc₀, Parts.initialConf]
        rw [hvis _ (Fin.cast hagents i)]) (fun i => rfl) (twoNodePath_start hagents hagents) hsilent rfl t
      (firstAgent hagents)
    intro hcon
    apply h
    rw [swapAgents_first hagents]
    exact hcon
  -- the good agents of the team are the two agents
  have hgoodteam : goodTeamOf (p := a.program) (w := twoNodePath)
      = (Finset.univ : Finset (Fin a.program.agents)) := by
    ext i
    simp [goodTeamOf, hgood]
  -- the goal of the family is not met
  have hread' : Assumptions.Family.GatheringGraphs.Goal.readOf
      (terminationOf axes.termination) e := hread
  generalize axes.termination = tm at hread'
  cases tm with
  | return_ =>
      refine not_Gathers_of_apart (agentPosition e)
        (firstAgent hagents) (secondAgent hagents) (firstAgent_ne_secondAgent hagents) hpart ?_
      simpa [Assumptions.Family.GatheringGraphs.Goal.readOf, terminationOf,
        Assumptions.Family.Termination.Return.meaning, hgoodteam] using hread'
  | stop =>
      refine not_TerminatingGathersWithDetection_of_apart (agentPosition e)
        (fun t i => flagOf (algorithmOutput e t i))
        (firstAgent hagents) (secondAgent hagents) (firstAgent_ne_secondAgent hagents) hpart ?_
      simpa [Assumptions.Family.GatheringGraphs.Goal.readOf, terminationOf,
        Assumptions.Family.Termination.Stop.meaning, hgoodteam] using hread'
  | perpetual =>
      refine not_GathersWithDetection_of_apart (agentPosition e)
        (fun t i => flagOf (algorithmOutput e t i))
        (firstAgent hagents) (secondAgent hagents) (firstAgent_ne_secondAgent hagents) hpart ?_
      simpa [Assumptions.Family.GatheringGraphs.Goal.readOf, terminationOf,
        Assumptions.Family.Termination.Perpetual.meaning, hgoodteam] using hread'

/-! ## The obstruction, in each variant of the family -/

/-- The **two-node path is a well-formed instance** of the variant "Anonymous agents": a
dispersed start on a connected graph, with anonymous agents.  The obstruction below is
therefore not an artefact of an instance that fails the axes: it is a genuine one. -/
theorem twoNodePath_instanceOk_anonymous : parts_anonymous.instanceOk axes_anonymous twoNodePath :=
  twoNodePath_instanceOk axes_anonymous (by rfl) (Or.inl (by rfl)) (by rfl) (by rfl)
    (by rfl) (by rfl) (by rfl) (by rfl)

/-- The **two-node path is a well-formed instance** of the variant "Homonymous agents". -/
theorem twoNodePath_instanceOk_homonymous : parts_homonymous.instanceOk axes_homonymous twoNodePath :=
  twoNodePath_instanceOk axes_homonymous (by rfl) (Or.inr (by rfl)) (by rfl) (by rfl)
    (by rfl) (by rfl) (by rfl) (by rfl)

/-- **No algorithm of the model of the variant "Anonymous agents" gathers on the two-node
path.**  The two agents carry no label (`ids.visible = none`), so they cannot be told
apart, and the two-node path cannot be told apart either: they stay at mirror-image nodes
for ever.

The statement is about the algorithms of the **team of two**: the model asks of a program
that it use as many agents as the instance has, so the question is not even asked of the
algorithms of another team. -/
theorem no_algorithm_meets_anonymous_fixed
    (alg : (compose axes_anonymous familyGoal false parts_anonymous).Algo) :
    ¬ (compose axes_anonymous familyGoal false parts_anonymous).Solves alg twoNodePath := by
  intro h
  obtain ⟨a, ha⟩ := alg
  have htask : (partsOf axes_anonymous familyGoal).graphTask axes_anonymous a twoNodePath
      (fun e => (partsOf axes_anonymous familyGoal).read a twoNodePath e) := h
  have hagents := htask.1
  have hsilent : a.program.Silent :=
    silent_of_admissible axes_anonymous a.program htask.2.1.1 (by rfl)
  exact no_gathering_twoNodePath axes_anonymous a hagents hsilent
      ((by rfl : twoNodePath.goodCount = 2).trans hagents.symm) (by decide)
    (fun hh e hfs hinit hok' => htask.2.2.2.2 hagents e hfs hinit hok')


/-- **No algorithm of the model of the variant "Homonymous agents" gathers on the two-node
path.**  Each agent's initial light holds its label (`ids.visible = some (labels i)`), but
both agents of the two-node path carry the label `0`. -/
theorem no_algorithm_meets_homonymous_fixed
    (alg : (compose axes_homonymous familyGoal false parts_homonymous).Algo) :
    ¬ (compose axes_homonymous familyGoal false parts_homonymous).Solves alg twoNodePath := by
  intro h
  obtain ⟨a, ha⟩ := alg
  have htask : (partsOf axes_homonymous familyGoal).graphTask axes_homonymous a twoNodePath
      (fun e => (partsOf axes_homonymous familyGoal).read a twoNodePath e) := h
  have hagents := htask.1
  have hsilent : a.program.Silent :=
    silent_of_admissible axes_homonymous a.program htask.2.1.1 (by rfl)
  exact no_gathering_twoNodePath axes_homonymous a hagents hsilent
      ((by rfl : twoNodePath.goodCount = 2).trans hagents.symm) (by decide)
    (fun hh e hfs hinit hok' => htask.2.2.2.2 hagents e hfs hinit hok')



/-! ## The team from the instance (6 Nov 2026)

The generated models are now `assembleT` (`Assemble/GraphAgentsTeam.lean`): an algorithm is
one index-free program, run by the team of the instance (`model_<variant>_teamAt`).  On the
two-node path the program is run by a team of two, which is a fixed-team algorithm of the
old assembler (`uniform_run_transfer`), so the obstruction transfers as it is. -/

/-- The generated model `model_anonymous` of the variant "Anonymous agents" is, by definitional
unfolding (`rfl`), the assembled model `composeU axes_anonymous familyGoal false
parts_anonymous`, whose algorithms are index-free programs run by the team of the instance.
It lets the obstruction `no_algorithm_meets_anonymous`, stated over `composeU`, be read as a
statement about `model_anonymous`. -/
theorem model_anonymous_eq_uniform :
    model_anonymous = composeU axes_anonymous familyGoal false parts_anonymous :=
  rfl

/-- The generated model `model_homonymous` of the variant "Homonymous agents" is, by definitional
unfolding (`rfl`), the model `composeArbitraryT axes_homonymous familyGoal false
parts_homonymous` wrapped by `Model.withAdvice`.  It relates the generated model to the
assembled one. -/
theorem model_homonymous_eq_advised :
    model_homonymous = MobilityMatters.Formalization.Model.withAdvice
      (MobilityMatters.Assemble.GraphAgents.AdviceLabelMeasure.composeArbitraryT
        axes_homonymous familyGoal false parts_homonymous) :=
  rfl

/-- **No program of the model of the variant "Anonymous agents" gathers on the two-node
path**: run by the team of two of the instance, it is an algorithm of the team of two. -/
theorem no_algorithm_meets_anonymous
    (u : (composeU axes_anonymous familyGoal false parts_anonymous).Algo) :
    ¬ (composeU axes_anonymous familyGoal false parts_anonymous).Solves u twoNodePath :=
  no_algorithm_meets_anonymous_fixed
    ⟨u.1.runAlgorithm twoNodePath.team, runProgram_silent u.1 u.2 twoNodePath.team⟩

/-- **No program of the model of the variant "Homonymous agents" gathers on the two-node
path.** -/
theorem no_algorithm_meets_homonymous
    (u : (composeU axes_homonymous familyGoal false parts_homonymous).Algo) :
    ¬ (composeU axes_homonymous familyGoal false parts_homonymous).Solves u twoNodePath :=
  no_algorithm_meets_homonymous_fixed
    ⟨u.1.runAlgorithm twoNodePath.team, runProgram_silent u.1 u.2 twoNodePath.team⟩

/-! ## The Byzantine variants have Byzantine agents (S1)

Before S1 the runs the model quantified over were *ordinary* executions -- every agent
followed the algorithm in every round -- so the Byzantine variants had no Byzantine agent
(`execOk_faults_of_ordinary`, withdrawn).  Since S1 the model quantifies over **relaxed
runs** (`GraphAgentExecution` is `Common.RelaxedExecution`): the adversary chooses up to
`axes.crashes` faulty agents, never good ones, and their behaviour; only the other agents
follow the algorithm (`ExecOk`, `ExecOk_good_follows`). -/

/-! ## The degenerate instance is no longer admitted (S11)

Before S11 the model admitted an algorithm on *every* instance of its own team, the
degenerate one included, and this file proved that no algorithm meets the goal in every
instance it admits (`no_algorithm_meets_every_instance`) and hence that the claims of the
variants "Anonymous agents" and "Homonymous agents" are false in the model
(`model_anonymous_no_claim`, `model_homonymous_no_claim`).  Those theorems rested on the
flaw, and S11 removed it: the model now admits only the instances that are well formed for
the axes (`InstanceOk` is in `admits`), and the degenerate instance is not one of them
(`degenerate_not_instanceOk`).  The theorems are withdrawn. -/

/-! ## The obligations of the family, one by one

The generated obligations of `MobilityMatters.Formalization.Claims` are *claims*: they say
that some algorithm meets the goal of the family in every instance it admits, with the
bounds the survey records.  The two-node path defeats every algorithm of the team of two
(`no_algorithm_meets_anonymous`, `no_algorithm_meets_homonymous`); the claims themselves
are not settled in the model.

**Fidelity.**  The survey's claims for the variants with `ids = unique` are about
algorithms that may read their own label, and so are the model's: the label of an agent
is in its initial light (`Parts.initialConf` puts `ids.visible w i = some (w.labels i)`
there), and those variants admit only instances with distinct labels, where the symmetry
obstruction does not apply.  The claims are therefore **not** refuted, in the survey or in
the model.  The model's time is `leastTime TimeBound` (the first round by which every
admitted FSYNC run meets the goal, `0` when there is none), its "detection" is free (the
output channel of the algorithm may always answer "yes"), and it does not tie the number
of good agents of an instance to the fault budget of the variant -- so the survey's
**time** and **team** bounds are not stated as obligations of the model. -/









/-! ## The papers' model: what [Dieudonne2014Mischief], [Bouchard2016Byzantine] and
[Dieudonne2016Anonymous] prove, and which rows it touches

The paper files `MobilityMatters/Papers/Dieudonne2014Mischief.lean` (Theorem 4.7),
`Bouchard2016Byzantine.lean` (Theorem 3.2, the "only if" of Theorem 3.1) and
`Dieudonne2016Anonymous.lean` (Lemma 3.1, the "only if" of Theorem 3.1) are proved in the
faithful gathering model `MobilityMatters/Papers/GatheringModel.lean` (labels read by the
agent, starts and wake-up times of the adversary, dormant agents woken by visitors, exchange
of information between co-located agents, strongly Byzantine agents within a budget `f`,
termination as a halting state of the program).

**None of them is a generated obligation.**  The lower bound `f + 1` of the variant
"Byzantine agents" (Theorem 4.7) is recorded by the generator as **text only** (the bound
mentions `f`, which the model's interface does not have), so there is no proposition to
discharge; the theorems below state it in the paper's model, as the oblivious-exploration
file does for the `k ∣ n` impossibility of [Flocchini2013Ring].  The generated obligations
these papers are cited for -- the `Claim`s of [Dieudonne2014Mischief] (`2f + 1` good agents)
and of [Bouchard2016Byzantine] (`f + 1` good agents), the `Claim` of [Dieudonne2016Anonymous]
(gathering without detection) and its lower bound (no universal gathering with detection,
Theorem 4.1) -- need the papers' **algorithms** or Theorem 4.1, which the paper files do not
formalise (NOT STATED there); their rows stay `STATED ONLY`.

**Why not the generated models.**  (1) the start is not the obstacle: the assembled model
starts the agents where the instance says, the adversary's choice
(`initialConf_is_the_instance_start`, S5); (2) the faults are not the obstacle either since
S1 (the runs are relaxed, and up to `f` agents deviate), but the bridge from the paper's
Byzantine agents to the engine's relaxed runs is not formalised; (3) its engine has no dormant agents woken by visitors and no exchange of memories;
(4) the team measure is not tied to the fault budget (see the header). -/

section PaperModels

open MobilityMatters.Papers

/-- **The survey's text-only lower bound `f + 1` of the variant "Byzantine agents"**
([Dieudonne2014Mischief], Theorem 4.7: "`f` good agents cannot gather deterministically
against `f` strongly Byzantine agents", "holds even in a ring of known size") -- **in the
paper's model, for `f ≥ 2`**: no deterministic program (any memory type, even dedicated to
the oriented ring of `2f` nodes) gathers with termination every admitted team of exactly `f`
good agents and at most `f` strongly Byzantine ones on that ring.  The paper's theorem,
re-exported.  The case `f = 1` is not covered (see the paper file).  The goal is satisfiable
in the model (`GatheringModel.haltAtOnce_gathers`), but the matching algorithm with `f + 1`
good agents ([Bouchard2016Byzantine], Theorem 3.3) is not formalised. -/
theorem lb_team_byzantine_f (f : ℕ) [NeZero (2 * f)] (hf : 2 ≤ f) (hn : 3 ≤ 2 * f) :
    ¬ ∃ (Mem : Type) (A : GatheringModel.Algo ℕ 2 Mem),
      ∀ I : GatheringModel.Instance (Fin (2 * f)) ℕ 2 Mem (Bool × Fin f),
        I.G = Dieudonne2014Mischief.ring (2 * f) hn → Dieudonne2014Mischief.Admits f f I →
          GatheringModel.GathersWithTermination A I :=
  Dieudonne2014Mischief.theorem4_7 f hf hn

/-- **The same bound in the "at least" reading** ([Bouchard2016Byzantine], Theorem 3.2, quoting
[Dieudonne2014Mischief]): for `2 ≤ k ≤ f`, no program gathers with termination, on the
oriented ring of `2k` nodes, every team with at least `k` good agents and at most `f` strongly
Byzantine ones.  The paper's theorem, re-exported. -/
theorem lb_team_byzantine_atLeast (f k : ℕ) [NeZero (2 * k)] (hk2 : 2 ≤ k) (hkf : k ≤ f)
    (hn : 3 ≤ 2 * k) :
    ¬ ∃ (Mem : Type) (A : GatheringModel.Algo ℕ 2 Mem),
      ∀ I : GatheringModel.Instance (Fin (2 * k)) ℕ 2 Mem (Bool × Fin k),
        I.G = Dieudonne2014Mischief.ring (2 * k) hn → GatheringModel.Connected I.G →
          GatheringModel.StartsDistinct I → GatheringModel.LabelsDistinct I →
          GatheringModel.ByzBound I f → k ≤ GatheringModel.goodCount I →
          GatheringModel.SomeGoodWoken I → GatheringModel.GathersWithTermination A I :=
  Bouchard2016Byzantine.theorem3_2 f k hk2 hkf hn

/-- **The "only if" of the characterisation of gatherable configurations** of the variant
"Anonymous agents" ([Dieudonne2016Anonymous], Theorem 3.1; the survey's summary "which
configurations of identical agents can gather is characterised") -- **in the paper's model**:
a gatherable configuration of at least two anonymous agents satisfies condition G.  Not an
obligation: the generator records the characterisation as text.  The "if" direction (the
algorithm *Gathering-with-Detection*) is not formalised. -/
theorem anonymous_gatherable_only_if {V ι : Type} {D : ℕ} [Fintype ι]
    (G : PortGraph V D) (start : ι → V) (hinj : Function.Injective start) {a b : ι}
    (hab : a ≠ b) (hg : Dieudonne2016Anonymous.Gatherable G start) :
    Dieudonne2016Anonymous.conditionG G start :=
  Dieudonne2016Anonymous.theorem3_1_only_if G start hinj hab hg

end PaperModels


end MobilityMatters.Survey.GatheringGraphs.Proofs
