module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.TreasureHunt.Models.Common
public import MobilityMatters.Survey.TreasureHunt.Models.Finite
public import MobilityMatters.Survey.TreasureHunt.Models.InfiniteDegrees
public import MobilityMatters.Survey.TreasureHunt.Models.Labelled
public import MobilityMatters.Survey.TreasureHunt.Models.Assumptions.Finite
public import MobilityMatters.Survey.TreasureHunt.Models.Assumptions.Labelled
public import MobilityMatters.Survey.TreasureHunt.Models.Assumptions.InfiniteDegrees

@[expose] public section

set_option linter.style.haveILetI false

/-!
# The obligations of the survey's family `treasure-hunt`, over the generated models

`MobilityMatters.Formalization.Claims` states, for the five variants of the survey's
problem *Treasure hunt*, the results, the lower bounds, the optimality claims and the
open questions as propositions over **a model of the variant**.  This file records the
**diagnosis** of the models of `MobilityMatters.Survey.TreasureHunt.Models`: what they
say, what they cannot say, and what they make of the obligations of the survey.

## The model of a variant

The finite, infinite-degrees and labelled models are assembled by
`MobilityMatters.Assemble.GraphAgents.Compose.compose` from the axes of the variant and from
the goal of the family (`treasureHuntGoal`):

* the **instance** is a `GraphAgentInstance`: a port-labelled graph `G` on `n` nodes,
  the underlying simple graph `H`, the **team** `w.team` of the agents, the node every
  agent starts on, the **labels** of the agents, and the **treasure** `w.treasure`;
* the **algorithm** is a **uniform program** (`GraphAgentProgram`): a Look--Compute--Move
  program with finitely many control and data states and an optional natural-number
  register. Register boundedness is checked per instance;
* the **goal** is the goal of the family: the hunter reaches the treasure
  (`treasureHuntRead`);
* the **measures**: `M.agents` is the team of the program, `M.colours` the number of
  things it may carry, `M.bits` the memory of the *program* in bits, and `M.time` the
  number of rounds until the goal holds (`instanceTime`);
* the model **admits the instances of the algorithm's own team** (`Model.admits`), so
  that a claim of the survey asks for one algorithm that works on every instance of
  that team.

## The graph and cost assumptions

The finite and infinite-degrees variants admit the same instances
(`instanceOk_finite_iff_infinite_degrees`): both have finite vertices and finite
port sets. The labelled variant requires visible injective node labels, which its
agent can read. The graph-task equivalences below compare executions on an already
specified instance. Admission also checks label visibility.

The model counts program memory, including the optional register. The survey's
memory column records help, such as advice bits or pebbles. The time slot uses
a synchronous round bound whose per-round test currently checks eventual reach.
Every successful hunt therefore satisfies the bound at round zero. The advice and pebbles variants await their own models. The finite
model admits a ring with the treasure at the start, where the goal holds at once.
The idle execution fails when the treasure is elsewhere.

## Source audit (hub tasks 319 and 320)

The #320 generator withdrawals and replacement rows landed with the coordinator's 2b
(25 Nov 2026). The labelled result and lower bound are stated over the first-hit sibling
`model_labelled_firstHit` (`BallEdgesModel.lean`) until engine task #1364.

| Source | Lean reading | Status |
|---|---|---|
| [Bouchard2023Almost], Thm 5.1 | proposed one-hunter bound with `d = max 2 dist(s,treasure)` on finite labelled graphs of source radius at least 2 | bound awaits round-sensitive time |
| [Bouchard2023Almost], Prop. 2.1 | proposed lower bound with edge volume `e(r)` | bound awaits round-sensitive time |
| [Pattanayak2024Treasure], Thm 2.1 and Prop. 2.1 | countably infinite degrees and path-type weights are outside this model | NOT STATED |
| [Pattanayak2024Treasure] and [Bouchard2023Almost], survey memory optimality | absence of help | NOT STATED |
| [Bouchard2023Almost], §7 | removal of the logarithmic factor | NOT STATED |
| [Gorain2022Pebble], Thms 2.1 and 3.1 | pebble-guided hunt awaits its model (#836) | survey text and unbound result placeholder |
| [Miller2015Tradeoffs] | advice model needed | NOT STATED |
| [TaShma2014Deterministic], [Xin2007Faster], [Xin2026Faster] | delayed appearance needed | NOT STATED |

## References

* [TaShma2014Deterministic], [Xin2007Faster], [Pattanayak2024Treasure],
  [Bouchard2023Almost], [Miller2015Tradeoffs], [Gorain2022Pebble]: the results the
  survey records for the family; see `verify/survey/treasure-hunt.md`.
-/

namespace MobilityMatters.Survey.TreasureHunt.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.TreasureHunt.Models
open MobilityMatters.Specs
open MobilityMatters.Graphs (AnyCount ArbitraryStart ArbitraryTopology Ids)

/-! ## The instances used below -/

/-- The **ring of three nodes**, with the **treasure at the node at which the agents
start**: the instance that shows the goal of the model is satisfiable.

The graph is the ring of the assembler (`ring3PortGraph`), the agents start on the
first node, and the treasure is there.  The team is the team of the algorithm: the
model admits an algorithm on the instances of its own team. -/
def ringTreasureInstance (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := 3
  D := 2
  G := ComposeFacts.ring3PortGraph
  H := SimpleGraph.cycleGraph 3
  hAdj := inferInstance
  compat := by decide
  team := k
  hteam := hk
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := k
  hgoodCount := by omega
  weights := fun _ => 0
  treasure := 0

/-! ## The axes the assembler reads, and the ones it does not -/

/-- **The initial configuration depends only on the `ids` axis**: the label the
adversary assigned to an agent is `none` when the agents are anonymous, and the
agent's own label otherwise.  (Restated at the parts of the axes, task 90;
`RestateCheck.initialConf_congr_restate`.) -/
theorem initialConf_congr (axes₁ axes₂ : GraphAgentAxes) (hids : axes₁.ids = axes₂.ids)
    (w : GraphAgentInstance) (p : GraphAgentProgram) (h : p.agents = w.team) :
    (partsOf axes₁ familyGoal).initialConf w p h = (partsOf axes₂ familyGoal).initialConf w p h := by
  unfold Parts.initialConf
  rw [partsOf_ids, partsOf_ids, hids]

/-- **The schedule the timing axis allows depends only on the `timing` axis.**  (Restated at the
parts of the axes, for schedules over agents in `Type`, the universe of the timing meaning; the
legacy statement, for every universe, is kept verbatim in `RestateCheck.lean`.) -/
theorem timingPredicate_congr {ι : Type} (axes₁ axes₂ : GraphAgentAxes)
    (htiming : axes₁.timing = axes₂.timing) :
    ((partsOf axes₁ familyGoal).timing.predicate (ι := ι)) =
      ((partsOf axes₂ familyGoal).timing.predicate (ι := ι)) := by
  simp only [partsOf_timing, htiming]

/-- **The executions the axes allow depend only on the `ids`, the `faults`, the
`node-memory`, the `start` and (since hub task 362, which gives `global` its own view) the
`communication` axes.**  (Restated at the parts of the axes, task 90.) -/
theorem ExecOk_congr (axes₁ axes₂ : GraphAgentAxes) (goal : GraphAgentGoal)
    (hids : axes₁.ids = axes₂.ids)
    (hfaults : axes₁.faults = axes₂.faults)
    (hcrashes : axes₁.crashes = axes₂.crashes)
    (hnmem : axes₁.nodeMemory = axes₂.nodeMemory)
    (hstart : axes₁.start = axes₂.start)
    (hcomm : axes₁.communication = axes₂.communication) (w : GraphAgentInstance)
    {p : GraphAgentProgram} (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) :
    (partsOf axes₁ goal).execOk axes₁ w h e ↔ (partsOf axes₂ goal).execOk axes₂ w h e := by
  simp only [Parts.execOk, partsOf_faults, partsOf_ids, partsOf_nodeMemory, partsOf_start,
    partsOf_goal, partsOf_communication, hids, hfaults, hcrashes, hnmem, hstart, hcomm]

/-- **The registers the agents hold depend only on the axes the executions read** (6 Nov
2026): the `timing`, the `ids`, the `faults`, the fault budget, the `node-memory` and the
`start`, and the `communication` (hub task 362).  (Restated at the parts of the axes, task 90.) -/
theorem usedRegs_congr (axes₁ axes₂ : GraphAgentAxes) (goal : GraphAgentGoal)
    (hterm : axes₁.termination = axes₂.termination)
    (hids : axes₁.ids = axes₂.ids) (htiming : axes₁.timing = axes₂.timing)
    (hfaults : axes₁.faults = axes₂.faults) (hcrashes : axes₁.crashes = axes₂.crashes)
    (hnmem : axes₁.nodeMemory = axes₂.nodeMemory) (hstart : axes₁.start = axes₂.start)
    (hcomm : axes₁.communication = axes₂.communication)
    (w : GraphAgentInstance) (p : GraphAgentProgram) :
    (partsOf axes₁ goal).usedRegs axes₁ w p = (partsOf axes₂ goal).usedRegs axes₂ w p := by
  have hic : ∀ (w : GraphAgentInstance) (p : GraphAgentProgram) (h : p.agents = w.team),
      (partsOf axes₁ goal).initialConf w p h = (partsOf axes₂ goal).initialConf w p h := by
    intro w p h
    unfold Parts.initialConf
    rw [partsOf_ids, partsOf_ids, hids]
  simp only [Parts.usedRegs, hic, Parts.execOk, Parts.memoryHorizon,
    Parts.coverage, Parts.schedule, partsOf_timing, partsOf_ids, partsOf_faults,
    partsOf_nodeMemory, partsOf_start, partsOf_goal, partsOf_termination, partsOf_communication,
    hterm, hids, htiming, hfaults, hcrashes, hnmem, hstart, hcomm]

/-- **The task of the model depends only on the axes the assembler reads.**  Two sets
of axes that agree on them give the same task.  (Restated at the parts of the axes, task 90.) -/
theorem graphTask_congr (axes₁ axes₂ : GraphAgentAxes) (goal : GraphAgentGoal)
    (hterm : axes₁.termination = axes₂.termination)
    (hcount : axes₁.count = axes₂.count) (hids : axes₁.ids = axes₂.ids)
    (hinit : axes₁.initial = axes₂.initial) (htopo : axes₁.topology = axes₂.topology)
    (hdir : axes₁.direction = axes₂.direction) (hteam : axes₁.team = axes₂.team)
    (hcomm : axes₁.communication = axes₂.communication)
    (htiming : axes₁.timing = axes₂.timing)
    (hfaults : axes₁.faults = axes₂.faults)
    (hcrashes : axes₁.crashes = axes₂.crashes)
    (hnmem : axes₁.nodeMemory = axes₂.nodeMemory)
    (hstart : axes₁.start = axes₂.start) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (r : GraphAgentExecution a w → Prop) :
    (partsOf axes₁ goal).graphTask axes₁ a w r ↔ (partsOf axes₂ goal).graphTask axes₂ a w r := by
  have hic : ∀ (w : GraphAgentInstance) (p : GraphAgentProgram) (h : p.agents = w.team),
      (partsOf axes₁ goal).initialConf w p h = (partsOf axes₂ goal).initialConf w p h := by
    intro w p h
    unfold Parts.initialConf
    rw [partsOf_ids, partsOf_ids, hids]
  simp only [Parts.graphTask, Parts.RegBoundedOn, hic,
    usedRegs_congr axes₁ axes₂ goal hterm hids htiming hfaults hcrashes hnmem hstart hcomm,
    Parts.execOk, partsOf_communication, partsOf_goal, partsOf_timing,
    partsOf_ids, partsOf_faults, partsOf_nodeMemory, partsOf_start, hcomm, htiming, hids,
    hfaults, hcrashes, hnmem, hstart]

/-- The task of the model of the variant `finite` is the task of the model of the
variant `infinite-degrees`: the two variants differ on the `graph-size` only, and that
axis is vacuous in the model. -/
theorem graphTask_finite_eq_infinite_degrees (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) :
    parts_finite.graphTask axes_finite a w (fun e => treasureHuntRead e) ↔
      parts_infinite_degrees.graphTask axes_infinite_degrees a w (fun e => treasureHuntRead e) :=
  graphTask_congr axes_finite axes_infinite_degrees familyGoal (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) 
    a w (fun e => treasureHuntRead e)

/-- The finite and labelled variants use the same graph task on a given instance.
The view reads the instance's labels when visible, and the labelled variant's
admission predicate requires that visibility. -/
theorem graphTask_finite_eq_labelled (a : GraphAgentAlgorithm) (w : GraphAgentInstance) :
    parts_finite.graphTask axes_finite a w (fun e => treasureHuntRead e) ↔
      parts_labelled.graphTask axes_labelled a w (fun e => treasureHuntRead e) :=
  graphTask_congr axes_finite axes_labelled familyGoal (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) 
    a w (fun e => treasureHuntRead e)

/-- The three generated models share this graph-task reading on a given
instance. The historical name also refers to the advice and pebbles variants. -/
theorem the_five_models_are_one (a : GraphAgentAlgorithm) (w : GraphAgentInstance) :
    parts_finite.graphTask axes_finite a w (fun e => treasureHuntRead e) ↔
      parts_infinite_degrees.graphTask axes_infinite_degrees a w (fun e => treasureHuntRead e) ∧
      parts_labelled.graphTask axes_labelled a w (fun e => treasureHuntRead e) := by
  have hfinite : parts_finite.graphTask axes_finite a w (fun e => treasureHuntRead e) ↔
      parts_infinite_degrees.graphTask axes_infinite_degrees a w (fun e => treasureHuntRead e) :=
    graphTask_finite_eq_infinite_degrees a w
  have hlabelled : parts_finite.graphTask axes_finite a w (fun e => treasureHuntRead e) ↔
      parts_labelled.graphTask axes_labelled a w (fun e => treasureHuntRead e) :=
    graphTask_finite_eq_labelled a w
  constructor
  · intro h
    exact ⟨hfinite.mp h, hlabelled.mp h⟩
  · rintro ⟨h1, _⟩
    exact hfinite.mpr h1

/-! ## The measures of the model -/

/-- The time slot of the finite variant uses the compositor's round-bound
formula. The current goal test reads eventual arrival at each round. -/
theorem model_finite_time (alg : model_finite.Algo) (w : model_finite.World) :
    model_finite.time alg w = leastTime (parts_finite.TimeBound axes_finite alg.1 w) := rfl

/-- The time slot of the infinite-degrees variant uses the compositor's
round-bound formula with the eventual-arrival goal test. -/
theorem model_infinite_degrees_time (alg : model_infinite_degrees.Algo)
    (w : model_infinite_degrees.World) :
    model_infinite_degrees.time alg w =
      leastTime (parts_infinite_degrees.TimeBound axes_infinite_degrees alg.1 w) :=
  rfl

/-- The labelled variant uses the compositor's round-bound formula. The goal
test reads eventual arrival, so a successful hunt satisfies it at round zero. -/
theorem model_labelled_time (alg : model_labelled.Algo) (w : model_labelled.World) :
    model_labelled.time alg w = leastTime (parts_labelled.TimeBound axes_labelled alg.1 w) := rfl

/-- **The memory of the model is the memory the program uses**: the bits of the states,
data and arrival ports it actually takes on the instance (D2; the label the adversary
assigned is the instance's and is not counted, S11) -- and not
the **help** the survey measures (the number of advice bits or of pebbles). -/
theorem model_finite_bits (alg : model_finite.Algo) (w : model_finite.World) :
    model_finite.bits alg w = parts_finite.instanceBits axes_finite w alg.1.program := rfl

/-! ## The goal of the model: it is satisfiable, and it is not trivial -/

/-- The instance of the ring is **well formed** for the axes of every variant of the
family: a connected graph, with an arbitrary start and any number of agents. -/
theorem ringTreasureInstance_ok (axes : GraphAgentAxes) (k : ℕ) (hk : 1 ≤ k)
    (hcount : axes.count = .any) (hids : axes.ids = .anonymous)
    (hfaults : axes.faults = .none) (hinit : axes.initial = .arbitrary)
    (htop : axes.topology = .arbitrary) (hdir : axes.direction = .undirected)
    (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous := by rfl) :
    (partsOf axes familyGoal).instanceOk axes (ringTreasureInstance k hk) := by
  refine ⟨?_, ?_, ?_, ⟨hk, le_rfl, fun _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, graphSizeOf_ok_all _ _, ?_,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · show (countOf axes.count).ok _ _
    rw [hcount]
    exact hk
  · show (idsOf axes.ids).admits _
    rw [hids]
    trivial
  · intro i
    exact i.isLt
  · show (initialOf axes.initial).ok _
    rw [hinit]
    trivial
  · show (topologyOf axes.topology).ok _
    rw [htop]
    exact MobilityMatters.Graphs.cycleGraph_connected_of_three (by decide)
  · intro _
    exact MobilityMatters.Graphs.cycleGraph_connected_of_three (by decide)
  · intro _ u v huv
    exact huv.symm
  · show (teamOf axes.team).ok _ _
    rw [hteam]
    exact hk
  · show (nodeIdsOf axes.nodeIds).ok _
    rw [hnode]
    rfl

/-- **Every algorithm meets the goal of the family in the instance in which the
treasure sits at the node the agents start on.**  The goal is met in round `0`, in
every execution the axes allow.

This is the non-vacuity check of the model: the goal of the family *can* be met.  (Since
6 Nov 2026 an algorithm solves an instance only if its register is bounded there,
`RegBoundedOn`; a program without a register meets this for free.) -/
theorem model_finite_solves_the_ring (alg : model_finite.Algo)
    (hreg : parts_finite.RegBoundedOn axes_finite
      (ringTreasureInstance alg.1.program.agents alg.1.program.hagents) alg.1.program) :
    model_finite.Solves alg
      (ringTreasureInstance alg.1.program.agents alg.1.program.hagents) := by
  have htask : parts_finite.graphTask axes_finite alg.1
      (ringTreasureInstance alg.1.program.agents alg.1.program.hagents)
      (fun e => treasureHuntRead e) := by
    refine ⟨?_, ⟨alg.2, hreg⟩, ?_, ?_, ?_⟩
    · rfl
    · intro h
      exact absurd h (by decide)
    · intro h
      exact absurd h (by decide)
    · intro h e _ hinit _
      have hk : 0 < alg.1.program.agents :=
        Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) alg.1.program.hagents
      refine ⟨0, ?_⟩
      have hconf : e.conf 0 = parts_finite.initialConf
          (ringTreasureInstance alg.1.program.agents alg.1.program.hagents)
          alg.1.program h := hinit
      have hpos : (e.conf 0 ⟨0, hk⟩).1.1 =
          (ringTreasureInstance alg.1.program.agents alg.1.program.hagents).treasure := by
        rw [hconf]
        rfl
      exact hpos
  exact htask

/-- **The program that does nothing never meets the goal**, when the treasure is not
where the agents start: the goal of the family is **not** trivially true. -/
theorem idleExecution_not_finds (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (hk : 0 < w.team) (hstart : ∀ i : Fin w.team, w.start i ≠ w.treasure) :
    ¬ Specs.FindsTreasure
      (fun t => agentPosition ((partsOf axes familyGoal).idleExecution w).toRelaxed t ⟨0, hk⟩)
      w.treasure := by
  intro h
  obtain ⟨t, ht⟩ := h
  have hpos : agentPosition ((partsOf axes familyGoal).idleExecution w).toRelaxed t ⟨0, hk⟩ =
      w.start ⟨0, hk⟩ := by
    exact Parts.idleExecution_trajectory (partsOf axes familyGoal) w t ⟨0, hk⟩
  exact hstart ⟨0, hk⟩ (hpos.symm.trans ht)

/-! ## General claim equivalences -/

/-- **A claim with no constraint on the measures is the existence of an algorithm that
meets the goal in every instance the model admits.** -/
theorem claim_eq_exists (M : Model) :
    Claim M Bound.finite Bound.finite Bound.finite Bound.finite ↔
      ∃ alg : M.Algo, (∃ w : M.World, M.admits alg w) ∧
        ∀ w : M.World, M.admits alg w → M.Solves alg w := by
  constructor
  · rintro ⟨alg, _, _, _, _, hin, hsol⟩
    exact ⟨alg, hin, hsol⟩
  · rintro ⟨alg, hin, hsol⟩
    exact ⟨alg, trivial, trivial, trivial, trivial, hin, hsol⟩

/-- **A claim whose memory is constrained to be `0` is the existence of an algorithm
with no memory at all that meets the goal in every instance the model admits.** -/
theorem claim_eq_exists_zero_memory (M : Model) :
    Claim M Bound.finite Bound.finite (Bound.exact 0) Bound.finite ↔
      ∃ alg : M.Algo, (∀ w : M.World, M.bits alg w = 0) ∧ (∃ w : M.World, M.admits alg w) ∧
        (∀ w : M.World, M.admits alg w → M.Solves alg w) := by
  constructor
  · rintro ⟨alg, _, _, hbits, _, hin, hsol⟩
    refine ⟨alg, ?_, hin, hsol⟩
    intro w
    exact hbits w
  · rintro ⟨alg, hbits, hin, hsol⟩
    refine ⟨alg, trivial, trivial, ?_, trivial, hin, hsol⟩
    intro w
    exact hbits w

/-- **The memory claim, read on the admitted instances** (`ClaimT`, defect queue item 30):
some program of zero memory on every admitted instance meets the goal on them. -/
theorem claimT_eq_exists_zero_memory (M : Model) :
    ClaimT M Bound.finite Bound.finite (Bound.exact 0) Bound.finite ↔
      ∃ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.bits alg w = 0) ∧
        (∃ w : M.World, M.admits alg w) ∧ (∀ w : M.World, M.admits alg w → M.Solves alg w) := by
  constructor
  · rintro ⟨alg, C, ⟨w₀, hw₀⟩, -, hbits, -, hsol⟩
    exact ⟨alg, fun w hw => hbits w ⟨hw, trivial⟩, ⟨w₀, hw₀.1⟩, fun w hw => hsol w ⟨hw, trivial⟩⟩
  · rintro ⟨alg, hbits, ⟨w₀, hw₀⟩, hsol⟩
    exact ⟨alg, 0, ⟨w₀, hw₀, trivial⟩, trivial, fun w hw => hbits w hw.1, trivial,
      fun w hw => hsol w hw.1⟩

/-- **The variants `finite` and `infinite-degrees` admit the same instances** (task 90, in place
of the legacy `InstanceOk_congr` at these two axes records): they differ on the graph size only,
whose meaning every instance satisfies. -/
theorem instanceOk_finite_iff_infinite_degrees (w : GraphAgentInstance) :
    parts_finite.instanceOk axes_finite w ↔
      parts_infinite_degrees.instanceOk axes_infinite_degrees w :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12⟩ =>
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by
      first
      | exact ComposeFacts.countable_ok w
      | exact ComposeFacts.locallyFinite_ok w
      | exact ComposeFacts.finite_ok w, h11, h12⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12⟩ =>
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ComposeFacts.finite_ok w, h11, h12⟩⟩

end MobilityMatters.Survey.TreasureHunt.Proofs
