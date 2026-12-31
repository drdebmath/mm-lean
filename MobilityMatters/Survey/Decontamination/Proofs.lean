module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Decontamination.Models.Common
public import MobilityMatters.Survey.Decontamination.Models.UnknownMonotone

@[expose] public section

/-!
# The obligations of the survey's family `decontamination`

`MobilityMatters.Formalization.Claims` states, for every variant of the survey's problem
*Network decontamination*, the results, the lower bounds and the optimality claims as
propositions over a **model of the variant**.  This file discharges the obligations of the
family over the models of `MobilityMatters/Survey/Decontamination/Models.lean` -- the
model `model_unknown_monotone` -- and it says exactly which ones the models cannot host.
Since 12 Nov 2026 the variants `trees` and `hypercube` have no model (defect queue item 38:
the engine does not give the agents the graph they know, `knowledge = known`); their
obligations are stated only.

## The model of a variant

The model of every variant is the *assembled* model of the mobile agents on graphs
(`MobilityMatters.Assemble.GraphAgents`), with the goal of the family
`Survey.Decontamination.Models.familyGoal`:

* an **instance** is a `GraphAgentInstance`: a port-labelled graph `G` on `n` nodes, the
  underlying simple graph `H`, the **team** of agents that walk on it (`w.team`), the
  **initial configuration** the adversary chooses (`w.start`), the identifiers of the
  agents, and the data the other families of the model need (the black hole, the good
  agents, the weights, the treasure);
* an **algorithm** is a *program* `p` for the Look-Compute-Move engine of
  `Graphs/AgentsRound.lean`: the number `p.agents` of agents of the team, an internal
  state, and a *Compute* function -- together with an output channel;
* `M.agents alg = p.agents` is the measure of the *algorithm* and `M.team w = w.team` the
  measure of the *instance*; the model **admits** an algorithm on the well-formed instances
  of its own team (`M.admits alg w ↔ w.team = p.agents ∧ InstanceOk axes w`, S11), so a
  claim of the survey asks for one
  algorithm with a given team that works on every instance of that team;
* `M.size w = w.n`, `M.degree w = w.D`, `M.edges w = |E H|`, `M.bits alg w` is the memory
  of the program and `M.time alg w = 0` (the model has no measure for the number of
  moves: the *moves* of the family are the measure `MoveCost` of
  `Survey/Decontamination/Goal.lean`, and the assembler has no measure for them);
* `M.Solves alg w` is `graphTask`: the program uses as many agents as the instance has
  (`p.agents = w.team`), the program is admissible, and **every** execution the axes allow decontaminates the
  network: `decontaminationRead`, that is, the goal of the family, the connectedness of
  the clean part, and -- in the variant `unknown-monotone` -- the monotonicity of the
  strategy.

## The fact about the model that decides what can be proved

**The adversary may not freeze the team.**  The *timing* axis of every variant of the
family is `async`, and the *repair* of the assembler (the coordinator's UPDATE 6) reads
that value with the **shared ASYNC bridge** (`MobilityMatters/Common/Async.lean`): the
events Look, Compute and Move, the action computed from the agent's last snapshot, the
fairness of the adversary, and the order Look < Compute < Move.  The adversary is
therefore **fair**: it cannot keep the team frozen for ever, and the execution in which
nobody ever acts -- the **quiet execution** of `Common/Round.lean` -- is **not** admitted
by the model.

The file keeps the quiet execution as a fact about the **engine** (`quietExecution`,
`quietExecution_agent`), but **no obligation is discharged that rests on it**: a lower
bound proved from a frozen execution is not a result, and the file discharges none.

## The content of the bounds, and the non-vacuity of the model

The counting argument of the family is a fact about the **semantics** of the
decontamination, and it does not depend on the frozen execution:

* `recontaminate_compl`: the contamination of the next round never reaches an occupied
  node;
* `recontaminate_supset`: an unguarded contaminated node is contaminated again;
* `goal_forces_cover`: **in a run whose agents never move, the network is clean only if
  the team covers every node of it** -- the contamination then never shrinks;
* `goal_fails_of_no_cover`: the contrapositive.

The **non-vacuity** of the model is established on the two-node network (the path `0 - 1`,
which is also the hypercube `Q_1`).  The next two-node path results are about the generic
asynchronous family-axes hypotheses (`FamilyAxes`):

* `idle_solves_path2`: **the team that starts on every node of the two-node network meets
  the goal** -- the idle program never moves, the network is clean from the start, the
  clean part is connected and the strategy is monotone.  This witness rests on the
  *program* (the idle program never moves, in every execution), and not on the frozen
  execution;
* `idle_does_not_clean_path2`: **the one-agent team does not clean the two-node network**;
* `one_agent_does_not_solve_path2`: **the model does not solve the two-node network with
  the one-agent team** -- the execution in which every agent acts in every round is
  **fair**, and it is therefore one of the executions the model admits (the asynchronous
  value of the *timing* axis is the shared ASYNC bridge, in which the adversary is fair;
  the frozen execution is ruled out by `Timing.frozen_not_admitted`, not this one).

## What is discharged here

| survey obligation | Lean declaration | status |
|---|---|---|
| `Claims.decontamination.obligation_lb_Flocchini2008Hypercubes_hypercube_0` (the `Ω(n/√log n)` lower bound on the number of agents) | -- | **stated only**: the model cannot settle it |
| `obligation_lb_Ilcinkas2009Monotonicity_unknown_monotone_0` (the `Ω(n/log n)·opt` lower bound on the number of agents) | -- | STATED ONLY in `Formalization.Previews.Decontamination` (Theorem 2, pinned synchronous node-search shape over `model_unknown_monotone_lb`) |
| `Claims.decontamination.obligation_Barriere2002Capture_trees_0` (the result on trees) | -- | **not stated** (hub task 195): no model (GA-map); the every-team form was false (T3); restate with #366 |
| `Claims.decontamination.obligation_Flocchini2008Hypercubes_hypercube_0` (the result on hypercubes) | -- | **stated only**: the model cannot settle it |
| `Claims.decontamination.obligation_Ilcinkas2009Monotonicity_unknown_monotone_0` (the result on unknown graphs) | -- | NOT STATED (hub task 96: Theorem 4 uses asynchronous writable whiteboards and an edge-search benchmark; the generated statement omitted the optimum) |

The two **lower bounds** are the obligations the model would have to settle, and it does
not:

* the survey's bounds are the **pathwidth** of the hypercube ([Flocchini2008Hypercubes])
  and the **search number** `mcs(G, v₀)` of the unknown graph
  ([Ilcinkas2009Monotonicity], §1) -- combinatorial quantities the model does not have;
* the counting argument of this file would give the bound "at least `n` agents", but it
  needs the execution in which the adversary freezes the team, and the repaired assembler
  does **not** admit that execution.  A bound that rests on the frozen execution is **not**
  a result, and the file discharges none of the obligations that way.

The three **results** of the papers are the `Claim`s of the family, and the model does not
host them: a `Claim` asks for one algorithm that decontaminates *every* instance the model
admits to it -- the instances of its own team -- and the model has no component for the
**home base** at which the agents of the family start, nor for the **map** of the graph
the variants `trees` and `hypercube` know, nor for the **optimum** the competitive ratio
of the variant `unknown-monotone` is measured against.

[Barriere2002Capture]: https://doi.org/10.1145/564870.564906
[Flocchini2008Hypercubes]: https://doi.org/10.1002/net.20240
[Ilcinkas2009Monotonicity]: https://doi.org/10.1007/s00446-009-0089-1
-/

namespace MobilityMatters.Survey.Decontamination.Proofs

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Survey.Decontamination
open MobilityMatters.Survey.Decontamination.Models

/-! ## The algorithms of the family -/

/-- The **algorithm** of a variant of the family `decontamination`: a Look-Compute-Move
program, together with an output channel that produces nothing.  This is the type of the
algorithms of the assembled model of the family (the family is scored by the number of
agents and the number of moves, and not by an output). -/
abbrev DeconAlgo (axes : GraphAgentAxes) :=
  { a : GraphAgentAlgorithm //
    (partsOf axes Models.familyGoal).communication.isNone → a.program.Silent }

/-! ## The axes every variant of the family shares -/

/-- The **axes every variant of the family `decontamination` shares**: the number of
agents is at most the number of nodes, the agents are anonymous, the algorithm is
deterministic, there are no faults, the agents do not communicate, the timing is
asynchronous, the nodes have no memory and no identifiers, the initial configuration is
arbitrary, the orientation is unoriented, the termination requirement is the return to the
start, the graph is countable, the agents may start at different times, they are given no
help, the team is of any size, the fault budget is `0`, the edges are undirected and the
graph does not change. -/
structure FamilyAxes (axes : GraphAgentAxes) : Prop where
  /-- the number of agents -/
  count : axes.count = .kLeN
  /-- the identifiers of the agents -/
  ids : axes.ids = .anonymous
  /-- the randomness of the algorithm -/
  algorithm : axes.algorithm = .deterministic
  /-- the faults of the team -/
  faults : axes.faults = .none
  /-- the communication model -/
  communication : axes.communication = .none
  /-- the timing of the rounds -/
  timing : axes.timing = .async
  /-- the memory of the nodes -/
  nodeMemory : axes.nodeMemory = .none
  /-- the identifiers of the nodes -/
  nodeIds : axes.nodeIds = .anonymous
  /-- the initial configuration -/
  initial : axes.initial = .arbitrary
  /-- the orientation of a grid -/
  orientation : axes.orientation = .unoriented
  /-- the termination requirement -/
  termination : axes.termination = .return_
  /-- the size of the graph -/
  graphSize : axes.graphSize = .countable
  /-- the start of the agents -/
  start : axes.start = .delay
  /-- the help the agents are given -/
  help : axes.help = .none
  /-- the size of the team -/
  team : axes.team = .any
  /-- the fault budget -/
  crashes : axes.crashes = 0
  /-- the direction of the edges -/
  direction : axes.direction = .undirected
  /-- the dynamics of the graph -/
  dynamics : axes.dynamics = .static

/-! ## The quiet execution: the adversary freezes the team -/

/-- The **quiet execution** of an algorithm: the configuration is constant, and no entity
is ever activated. -/
noncomputable def quietExecutionAux {sys : Common.System ι} {S : Type}
    {alg : Common.Algorithm sys S} (c : Common.Configuration sys S)
    (adv : ℕ → sys.Adv) : Common.Execution sys alg where
  conf := fun _ => c
  sched := fun _ => ∅
  adv := adv
  step_eq := by
    intro t
    change c = step sys alg (∅ : Set ι) (adv t) c
    rw [step_of_no_active]

/-- The **quiet execution** of an algorithm on an instance: the agents stand where the
instance says, and they never move.  This is the execution the adversary chooses when the
model leaves the round schedule unconstrained (the *timing* axis is `async`). -/
noncomputable def quietExecution (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (a : GraphAgentAlgorithm) (h : a.program.agents = w.team) : GraphAgentExecution a w :=
  (quietExecutionAux ((partsOf axes Models.familyGoal).initialConf w a.program h)
    (fun _ => ⟨fun _ => 0, ()⟩)).toRelaxed

/-- The configuration of the quiet execution is the initial configuration, in every
round. -/
theorem quietExecution_conf (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (a : GraphAgentAlgorithm) (h : a.program.agents = w.team) (t : ℕ) :
    (quietExecution axes w a h).conf t = (partsOf axes Models.familyGoal).initialConf w a.program h :=
  rfl

/-- **The agents of the quiet execution never move**: they stand on the nodes the
instance prescribes, in every round. -/
theorem quietExecution_agent (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (a : GraphAgentAlgorithm) (h : a.program.agents = w.team) (i : Fin a.program.agents)
    (t : ℕ) :
    (quietExecution axes w a h).conf t i |>.1.1 = w.start (Fin.cast h i) := rfl

/-! **The quiet execution is not admitted by the model.**  The *timing* axis of every
variant of the family is `async`, and the repaired assembler reads that value with the
**shared ASYNC bridge** (`MobilityMatters/Common/Async.lean`): the events Look, Compute
and Move, the action computed from the agent's last snapshot, the fairness of the
adversary, and the order Look < Compute < Move.  The adversary is therefore **fair** -- it
cannot freeze the team for ever -- and the execution in which nobody ever acts is **not**
admitted.

The quiet execution is a fact about the **engine** (`Common/Round.lean`), and the file
keeps it as such; but a bound that rests on it is **not** a result, and none of the
obligations of the family is discharged that way. -/

/-! ## The semantics of the decontamination -/

/-- **Recontamination never reaches an occupied node**: the contaminated nodes of the next
round are all unguarded.  This is the rule of [Ilcinkas2009Monotonicity], §1: "a clear
node is recontaminated only if there is a path to a contaminated node that no agent stands
on". -/
theorem recontaminate_compl {V : Type*} {G : SimpleGraph V} {C occ : Set V} :
    recontaminate G C occ ⊆ occᶜ := by
  intro v hv
  exact hv.1

/-- **A contaminated node stays contaminated**: an unguarded contaminated node is reached
from itself, so it is contaminated again in the next round. -/
theorem recontaminate_supset {V : Type*} {G : SimpleGraph V} {C occ : Set V}
    (h : C ⊆ occᶜ) : C ⊆ recontaminate G C occ := by
  intro u hu
  have hu' : u ∉ occ := h hu
  exact ⟨hu', ⟨u, hu, hu', Relation.ReflTransGen.refl⟩⟩

/-- **The set of the occupied nodes of a run whose agents never move**. -/
theorem range_eq_of_const {V : Type*} {k : ℕ} (c : Run V k) (pos : Fin k → V)
    (hconst : ∀ t a, (c t).pos a = pos a) (t : ℕ) :
    Set.range (c t).pos = Set.range pos := by
  ext v
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (hconst t a).symm ▸ ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, hconst t a ▸ ha⟩

/-- **The goal of a run whose agents never move**: the network can be clean only if the
team covers every node of the graph.

Indeed, the contaminated set of the first round is the complement of the occupied nodes,
and the contamination can only reach unguarded nodes: it therefore never shrinks, and the
network is clean at some round only if the occupied nodes are all the nodes. -/
theorem goal_forces_cover {V : Type*} {k : ℕ} {G : SimpleGraph V}
    (c : Run V k) (pos : Fin k → V)
    (hconst : ∀ t a, (c t).pos a = pos a)
    (hgoal : Goal G c) :
    Set.range pos = Set.univ := by
  obtain ⟨hinit, hrecon, hclean⟩ := (goal_iff G c).1 hgoal
  have hocc : ∀ t, (c t).contaminated = (Set.range pos)ᶜ := by
    intro t
    induction t with
    | zero =>
      have h0 : (c 0).contaminated = (Set.range (c 0).pos)ᶜ := hinit
      rw [h0, range_eq_of_const c pos hconst 0]
    | succ t ih =>
      have hrange : Set.range (c (Nat.succ t)).pos = Set.range pos :=
        range_eq_of_const c pos hconst _
      rw [hrecon t, ih, hrange]
      exact Set.Subset.antisymm
        (recontaminate_compl (G := G) (C := (Set.range pos)ᶜ) (occ := Set.range pos))
        (recontaminate_supset (G := G) (C := (Set.range pos)ᶜ) (occ := Set.range pos)
          (Set.compl_subset_compl.mpr (Set.Subset.refl _)))
  obtain ⟨T, hT⟩ := hclean
  have hempty : (Set.range pos)ᶜ = ∅ := (hocc T).symm.trans hT
  exact Set.compl_empty_iff.mp hempty

/-- **The goal fails in every execution in which the agents never move and do not
cover the network.**  This is the counting argument of the family, in the form in which
it does not rest on the adversary freezing the team.

The execution in which the agents never move is the execution of the **idle program** (the
program that always asks to stay): `idleExecution_position`.  The team of such a program
never cleans a network it does not cover, so the smaller values of the team -- the teams
that do not cover the network -- fail on the networks of the family. -/
theorem goal_fails_of_no_cover {V : Type*} {k : ℕ} {G : SimpleGraph V}
    (c : Run V k) (pos : Fin k → V)
    (hconst : ∀ t a, (c t).pos a = pos a)
    (hnocover : Set.range pos ≠ Set.univ) :
    ¬ Goal G c := by
  intro hgoal
  exact hnocover (goal_forces_cover c pos hconst hgoal)

/-- **A division never exceeds its dividend**: `n / d ≤ n` for every `n` and every `d`. -/
theorem div_le_self' (n d : ℕ) : n / d ≤ n := Nat.div_le_self n d

/-! ## The two-node network: the witness that the model is not vacuous -/

/-- The **port-labelled graph of the two-node path**: every node has one port, and the
port leads to the other node. -/
def path2PortGraph : PortGraph (Fin 2) 1 where
  degree := fun _ => 1
  degree_le := by
    intro v
    simp
  nbr := fun v p => ⟨1 - v.val, by omega⟩
  nbr_inj := by
    intro v p q hp hq hpq
    have h : p = q := by
      fin_cases p
      fin_cases q
      rfl
    exact absurd h hpq
  rev := fun _ _ => 0
  rev_valid := by
    intro v p hp
    exact Fin.isLt _
  rev_spec := by
    intro v p hp
    fin_cases p
    apply Fin.ext
    simp only
    omega

/-- The adjacency of the two-node path is decidable. -/
instance path2_decidable : DecidableRel path2.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y))

/-- The **two-node path**, as an instance of the family: the port-labelled path, the
underlying graph, and a team of `k` agents.  The agents start where `start` says, and they
all carry the same label -- the agents of the family are **anonymous**. -/
def path2Instance (k : ℕ) (hk : 1 ≤ k) (start : Fin k → Fin 2) : GraphAgentInstance where
  n := 2
  D := 1
  G := path2PortGraph
  H := path2
  hAdj := fun x y => inferInstanceAs (Decidable (x ≠ y))
  compat := by
    intro v w
    have hdeg : path2PortGraph.degree v = 1 := rfl
    have hnbr : path2PortGraph.nbr v ⟨0, by decide⟩ = ⟨1 - v.val, by omega⟩ := rfl
    have hv : v.val ≤ 1 := by omega
    have hw : w.val ≤ 1 := by omega
    constructor
    · intro h
      have hne : v ≠ w := h
      refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · rw [hdeg]
        decide
      · apply Fin.ext
        simp only [hnbr]
        omega
    · rintro ⟨p, hp, hn⟩
      have hp0 : p = 0 := by
        fin_cases p
        rfl
      subst hp0
      intro hcon
      have h1 : path2PortGraph.nbr v ⟨0, by decide⟩ = v := by
        calc path2PortGraph.nbr v ⟨0, by decide⟩ = w := hn
          _ = v := hcon.symm
      have hval : (path2PortGraph.nbr v ⟨0, by decide⟩).val = v.val :=
        congrArg Fin.val h1
      simp only [hnbr] at hval
      omega
  team := k
  hteam := hk
  start := start
  labels := fun _ => 0
  blackHole := 0
  goodCount := k
  hgoodCount := by omega
  weights := fun _ => 0
  treasure := 0

/-- The two nodes of the path are adjacent. -/
theorem path2_adj (u v : Fin 2) (hne : u ≠ v) : path2.Adj u v := hne

/-- The two-node path is **connected**. -/
theorem path2_connected : path2.Connected := by
  have h : path2 = SimpleGraph.completeGraph (Fin 2) := by
    ext x y
    simp [path2, SimpleGraph.completeGraph]
  rw [h]
  exact SimpleGraph.connected_top

/-- The two-node path is a **tree**. -/
theorem path2_isTree : path2.IsTree := by
  refine ⟨path2_connected, ?_⟩
  exact SimpleGraph.IsAcyclic.of_card_le_two (by simp)

/-- The **equivalence** between the two nodes of the path and the two vertices of the
hypercube `Q_1` (the binary strings of length one). -/
def path2Equiv : Fin 2 ≃ (Fin 1 → Bool) where
  toFun a := fun _ => a.val == 1
  invFun x := if x 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  left_inv a := by
    fin_cases a <;> decide
  right_inv x := by
    funext i
    fin_cases i
    by_cases h : x 0 = true
    · simp [h]
    · simp [h]

/-- The hypercube `Q_1` is the two-node path: two of its vertices are adjacent when they
differ in their only bit. -/
theorem hypercube1_adj (x y : Fin 1 → Bool) :
    (hypercube 1).Adj x y ↔ x 0 ≠ y 0 := by
  constructor
  · rintro ⟨i, hi, -⟩
    have hi0 : i = 0 := by
      fin_cases i
      rfl
    rwa [hi0] at hi
  · intro h
    refine ⟨0, h, ?_⟩
    intro i' hi'
    have hi'0 : i' = 0 := by
      fin_cases i'
      rfl
    exact absurd hi'0 hi'

/-- The two-node path **is** the hypercube `Q_1`. -/
def path2Iso : path2 ≃g hypercube 1 where
  toEquiv := path2Equiv
  map_rel_iff' := by
    intro a b
    rw [hypercube1_adj]
    fin_cases a <;> fin_cases b <;> decide

/-- The two-node path is a **hypercube**. -/
theorem path2_isHypercube : Graphs.IsHypercube path2 :=
  ⟨path2_connected, ⟨1, ⟨path2Iso⟩⟩⟩

/-- The instance of the two-node path is **well formed** for the axes of a variant of the
family whose topology is *arbitrary*, *tree* or *hypercube*. -/
theorem path2Instance_ok (axes : GraphAgentAxes) (hfam : FamilyAxes axes)
    (htop : axes.topology = .arbitrary ∨ axes.topology = .tree ∨ axes.topology = .hypercube)
    (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 2) (start : Fin k → Fin 2)
    (hnode : axes.nodeIds = .anonymous := by rfl) :
    (partsOf axes Models.familyGoal).instanceOk axes (path2Instance k hk start) := by
  have hcount : axes.count = .kLeN := hfam.count
  have hids : axes.ids = .anonymous := hfam.ids
  have hinit : axes.initial = .arbitrary := hfam.initial
  have hteam : axes.team = .any := hfam.team
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, graphSizeOf_ok_all _ _, ?_,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · show (countOf axes.count).ok _ _
    rw [hcount]
    show Graphs.AtMostNodes k 2
    exact ⟨hk, hk2⟩
  · show (idsOf axes.ids).admits _
    rw [hids]
    trivial
  · intro i
    simp [path2Instance]
    omega
  · refine ⟨?_, ?_, ?_⟩
    · simp [path2Instance, hk]
    · simp [path2Instance]
    · intro _
      simp [path2Instance]
  · show (initialOf axes.initial).ok _
    rw [hinit]
    trivial
  · show (topologyOf axes.topology).ok _
    rcases htop with htop | htop | htop
    · rw [htop]
      exact path2_connected
    · rw [htop]
      exact path2_isTree
    · rw [htop]
      exact path2_isHypercube
  · intro _
    exact path2_connected
  · intro _ u v huv
    have hne : u ≠ v := huv
    exact fun hvu => hne hvu.symm
  · show (teamOf axes.team).ok _ _
    rw [hteam]
    exact hk
  · show (nodeIdsOf axes.nodeIds).ok _
    rw [hnode]
    rfl

/-- The **run of a team that never moves**: the agents stand on the nodes they started
on, and the network is clean. -/
def stillRun {V : Type*} {k : ℕ} (pos : Fin k → V) : Run V k :=
  fun _ => { pos := pos, contaminated := (∅ : Set V) }

/-- **The run of a team that stands on every node of the two-node path** meets the goal of
the family: the network is clean from the start, the clean part is connected, and the
strategy is monotone. -/
theorem path2Goal_of_cover {k : ℕ} (pos : ℕ → Fin k → Fin 2)
    (hcover : Set.range (pos 0) = Set.univ) :
    Goal path2 (fun t => { pos := pos t, contaminated := (∅ : Set (Fin 2)) }) ∧
      CleanConnected path2 (fun t => { pos := pos t, contaminated := (∅ : Set (Fin 2)) }) ∧
      Monotone (fun t => { pos := pos t, contaminated := (∅ : Set (Fin 2)) }) := by
  have hcompl : (Set.range (pos 0))ᶜ = (∅ : Set (Fin 2)) := by
    rw [hcover]
    ext v
    simp
  have hrecon : ∀ t : ℕ, (∅ : Set (Fin 2))
      = recontaminate path2 (∅ : Set (Fin 2)) (Set.range (pos (t + 1))) := by
    intro t
    ext v
    simp [recontaminate]
  have hinit : InitiallyContaminated (fun t => { pos := pos t, contaminated := (∅ : Set (Fin 2)) }) := by
    show (∅ : Set (Fin 2)) = (Set.range (pos 0))ᶜ
    exact hcompl.symm
  refine ⟨(goal_iff path2 (fun t => { pos := pos t, contaminated := (∅ : Set (Fin 2)) })).2
    ⟨hinit, hrecon, ⟨0, rfl⟩⟩, ?_, ?_⟩
  · intro t u v hu hv
    by_cases h : u = v
    · subst h
      exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨path2_adj u v h, ?_, ?_⟩
      · simp
      · simp
  · intro t
    simp

/-- **The agents of an execution of the idle program never move**: the idle program always
asks to stay, and staying leaves the agent where it is. -/
theorem idleExecution_agent_stay (w : GraphAgentInstance) (k : ℕ) (hk : 1 ≤ k)
    (e : Common.Execution (graphAgentSystem w (idleProgram k hk))
      ((idleProgram k hk).toAlgorithm w)) (t : ℕ) (i : Fin k) :
    (e.conf (t + 1) i).1.1 = (e.conf t i).1.1 := by
  rw [e.step_eq t]
  by_cases hi : i ∈ e.sched t
  · rw [Common.step_active_position (graphAgentSystem w (idleProgram k hk))
      ((idleProgram k hk).toAlgorithm w) (e.sched t) (e.adv t) (e.conf t) hi]
    have hh : ((idleProgram k hk).toAlgorithm w).compute (e.conf t i).2
        ((graphAgentSystem w (idleProgram k hk)).look (e.adv t)
          (fun j => (e.conf t j).1) i) |>.2.2 = .stay := rfl
    rw [hh]
    rfl
  · rw [Common.step_inactive (graphAgentSystem w (idleProgram k hk))
      ((idleProgram k hk).toAlgorithm w) (e.sched t) (e.adv t) (e.conf t) hi]

/-- **The positions of an execution of the idle program are the initial ones**, in every
round. -/
theorem idleExecution_position (w : GraphAgentInstance) (k : ℕ) (hk : 1 ≤ k)
    (e : Common.RelaxedExecution (graphAgentSystem w (idleProgram k hk))
      ((idleProgram k hk).toAlgorithm w)) (hnf : Common.NoFaults e) (t : ℕ) (i : Fin k) :
    (e.conf t i).1.1 = (e.conf 0 i).1.1 :=
  Compose.idle_position_const e i (fun t => hnf t i) t

/-- The **start of the two agents of the two-node path**: the first agent on the node
`0`, the second one on the node `1`.  The two agents cover the two nodes of the path. -/
def path2Start2 : Fin 2 → Fin 2 := fun i => ⟨i.val, by omega⟩

/-- The **idle algorithm**, as an algorithm of the model of a variant of the family. -/
def deconIdle (axes : GraphAgentAxes) (k : ℕ) (hk : 1 ≤ k) : DeconAlgo axes :=
  ⟨idleAlgorithm k hk, fun _ => idleProgram_silent k hk⟩

/-- **A fault-free run of a silent program follows the step**, whatever the communication (hub
task 362: under `global` the run follows the global step, which is the same for a silent program). -/
theorem execOk_noFaults_of_silent {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)} (hp : p.Silent)
    (hf : axes.faults = .none) (hok : (partsOf axes goal).execOk axes w h e) :
    Common.NoFaults e := by
  cases hc : (communicationOf axes.communication).glob
  · exact execOk_noFaults hf hok hc
  · exact (noFaults_viewAs_of_silent hp true e).1 (execOk_noFaults_global hf hok hc)

/-- **The idle algorithm solves the two-node path**: the team of the two agents starts on
the two nodes of the path, and the network is clean from the start. -/
theorem idle_solves_path2 (axes : GraphAgentAxes) (hfam : FamilyAxes axes)
    (htop : axes.topology = .arbitrary ∨ axes.topology = .tree ∨ axes.topology = .hypercube) :
    (compose axes Models.familyGoal false (partsOf axes Models.familyGoal)).Solves
      (deconIdle axes 2 (by decide)) (path2Instance 2 (by decide) path2Start2) := by
  have hcover : Set.range path2Start2 = Set.univ := by
    ext v
    fin_cases v <;> simp [path2Start2]
  refine ⟨rfl, ⟨(deconIdle axes 2 (by decide)).2,
    Parts.regBoundedOn_of_not_usesReg _ _ _ _ rfl⟩, ?_, ?_, ?_⟩
  · intro hf
    exact absurd hf (show ¬ (goalOf Models.familyGoal).isExploration by decide)
  · intro hf
    exact absurd hf (show ¬ (goalOf Models.familyGoal).isRendezvous by decide)
  · intro h e hunder he0 hok
    have hpos : ∀ t i, (e.conf t i).1.1
        = (path2Instance 2 (by decide) path2Start2).start (Fin.cast h i) := by
      intro t i
      have h1 := idleExecution_position (path2Instance 2 (by decide) path2Start2)
        2 (by decide) e (execOk_noFaults_of_silent (idleProgram_silent _ _) hfam.faults hok) t i
      have h2 : (e.conf 0 i).1.1 = ((partsOf axes Models.familyGoal).initialConf
          (path2Instance 2 (by decide) path2Start2) (idleProgram 2 (by decide)) h i).1.1 := by
        rw [he0]
        rfl
      rw [h1, h2]
      rfl
    have hsurj : Function.Surjective (Fin.cast h) := by
      intro j
      refine ⟨Fin.cast h.symm j, ?_⟩
      apply Fin.ext
      rfl
    have hcover' : Set.range (fun i => agentPosition e 0 i) = Set.univ := by
      apply Set.Subset.antisymm
      · intro a ha
        exact Set.mem_univ a
      · intro a ha
        obtain ⟨i, hi⟩ := hsurj a
        refine Set.mem_range.mpr ⟨i, ?_⟩
        have h1 := hpos 0 i
        show (e.conf 0 i).1.1 = a
        rw [h1, hi]
        show path2Start2 a = a
        apply Fin.ext
        rfl
    obtain ⟨hgoal, hconn, hmono⟩ :=
      path2Goal_of_cover (fun t i => agentPosition e t i) hcover'
    refine ⟨(fun _ => (∅ : Set (Fin 2))), ?_, ?_, ?_⟩
    · show Goal path2 (decontaminationState e (fun _ => (∅ : Set (Fin 2))))
      exact hgoal
    · show CleanConnected path2 (decontaminationState e (fun _ => (∅ : Set (Fin 2))))
      exact hconn
    · intro hk
      show Monotone (decontaminationState e (fun _ => (∅ : Set (Fin 2))))
      exact hmono

/-- The **start of the one-agent team** on the two-node path: the agent stands on the
node `0`. -/
def path2Start1 : Fin 1 → Fin 2 := fun _ => 0

/-- **The one-agent team does not cover the two-node path**: the range of its start is a
singleton, and the network has two nodes. -/
theorem path2Start1_not_cover : Set.range path2Start1 ≠ Set.univ := by
  intro heq
  have h1 : (1 : Fin 2) ∉ Set.range path2Start1 := by
    rintro ⟨i, hi⟩
    have hi' : path2Start1 i = 0 := rfl
    rw [hi'] at hi
    exact absurd (congrArg Fin.val hi) (by decide)
  have h2 : (1 : Fin 2) ∈ (Set.univ : Set (Fin 2)) := Set.mem_univ _
  exact h1 (heq ▸ h2)

/-- The range of the start of the team, read through the cast of the team equality, is the
range of the start itself. -/
theorem range_start_cast {w : GraphAgentInstance}
    {h : (idleProgram w.team w.hteam).agents = w.team} (start : Fin w.team → Fin w.n) :
    Set.range (fun i => start (Fin.cast h i)) = Set.range start := by
  ext v
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Fin.cast h i, hi⟩
  · rintro ⟨j, hj⟩
    refine ⟨Fin.cast h.symm j, ?_⟩
    have h3 : Fin.cast h (Fin.cast h.symm j) = j := by
      apply Fin.ext
      rfl
    show start (Fin.cast h (Fin.cast h.symm j)) = v
    rw [h3]
    exact hj

/-- **The idle program never cleans a network that its team does not cover.**  This is
the model-level form of the counting argument of the family: the idle program never
moves, the contamination never shrinks, and the network is never clean.  It rests on the
*program*, and not on the adversary freezing the team. -/
theorem idle_goal_fails {axes : GraphAgentAxes} {w : GraphAgentInstance}
    (hagents : (idleProgram w.team w.hteam).agents = w.team)
    (e : GraphAgentExecution (idleAlgorithm w.team w.hteam) w)
    (hconf0 : e.conf 0 =
      (partsOf axes Models.familyGoal).initialConf w (idleProgram w.team w.hteam) hagents)
    (hnf : Common.NoFaults e)
    (hnocover : Set.range (fun i : Fin w.team => w.start (Fin.cast hagents i)) ≠ Set.univ) :
    ¬ (partsOf axes Models.familyGoal).read (idleAlgorithm w.team w.hteam) w e := by
  intro hread
  obtain ⟨C, hgoal, _, _⟩ := hread
  have hconst : ∀ t i, (decontaminationState e C t).pos i = w.start (Fin.cast hagents i) := by
    intro t i
    have h1 := idleExecution_position w w.team w.hteam e hnf t i
    have h2 : (e.conf 0 i).1.1 =
        ((partsOf axes Models.familyGoal).initialConf w (idleProgram w.team w.hteam) hagents i).1.1 := by
      rw [hconf0]
    show (e.conf t i).1.1 = _
    rw [h1, h2]
    rfl
  exact goal_fails_of_no_cover (decontaminationState e C)
    (fun i => w.start (Fin.cast hagents i)) hconst hnocover hgoal

/-- **The one-agent team does not clean the two-node network**: the idle program never
moves, and one agent does not cover the two nodes of the path, so the network is never
clean.  This is the content of the witness "the smaller values of the team fail" -- it
rests on the *program* (the idle program never moves), and not on the adversary freezing
the team. -/
theorem idle_does_not_clean_path2 (axes : GraphAgentAxes)
    (e : GraphAgentExecution (idleAlgorithm 1 (by decide))
      (path2Instance 1 (by decide) path2Start1))
    (hconf0 : e.conf 0 = (partsOf axes Models.familyGoal).initialConf
      (path2Instance 1 (by decide) path2Start1) (idleProgram 1 (by decide)) rfl)
    (hnf : Common.NoFaults e) :
    ¬ (partsOf axes Models.familyGoal).read (idleAlgorithm 1 (by decide))
      (path2Instance 1 (by decide) path2Start1) e := by
  have hrange : Set.range (fun i =>
      (path2Instance 1 (by decide) path2Start1).start (Fin.cast rfl i))
      = Set.range path2Start1 := by
    have hstart : (path2Instance 1 (by decide) path2Start1).start = path2Start1 := rfl
    rw [hstart]
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := Set.mem_range.mp hv
      have hi' : path2Start1 (Fin.cast rfl i) = v := by
        show (fun j => path2Start1 (Fin.cast rfl j)) i = v
        exact hi
      refine ⟨Fin.cast rfl.symm i, ?_⟩
      show path2Start1 (Fin.cast rfl (Fin.cast rfl.symm i)) = v
      have h2 : path2Start1 (Fin.cast rfl (Fin.cast rfl.symm i)) = path2Start1 i := rfl
      rw [h2]
      have h3 : path2Start1 (Fin.cast rfl i) = path2Start1 i := rfl
      rw [h3] at hi'
      exact hi'
    · intro hv
      obtain ⟨i, hi⟩ := Set.mem_range.mp hv
      have hi' : path2Start1 i = v := by
        show (fun j => path2Start1 (Fin.cast rfl j)) i = v
        exact hi
      refine ⟨Fin.cast rfl i, ?_⟩
      show path2Start1 (Fin.cast rfl i) = v
      have h3 : path2Start1 (Fin.cast rfl i) = path2Start1 i := rfl
      rw [h3]
      exact hi'
  refine idle_goal_fails (axes := axes) (w := path2Instance 1 (by decide) path2Start1) rfl e
    hconf0 hnf ?_
  exact hrange.symm ▸ path2Start1_not_cover

/-- **The idle algorithm does not solve an instance whose team does not cover the
network**, as soon as the model admits an execution of the algorithm.  The execution in
which every agent acts in every round is **fair**, and it is therefore one of the
executions the model admits: the asynchronous value of the *timing* axis is the shared
ASYNC bridge, in which the adversary is fair (the frozen execution is ruled out by
`Timing.frozen_not_admitted`, not this one). -/
theorem idle_does_not_solve {axes : GraphAgentAxes} {w : GraphAgentInstance}
    (htiming : axes.timing = .async) (hfaults : axes.faults = .none)
    (hadm : (partsOf axes Models.familyGoal).communication.isNone →
      (idleAlgorithm w.team w.hteam).program.Silent)
    (hexec : GraphAgentExecution (idleAlgorithm w.team w.hteam) w)
    (hconf0 : hexec.conf 0 =
      (partsOf axes Models.familyGoal).initialConf w (idleProgram w.team w.hteam) rfl)
    (hfair : (timingOf .async).predicate hexec.sched)
    (hok : (partsOf axes Models.familyGoal).execOk axes w rfl hexec)
    (hnocover : Set.range (fun i : Fin w.team => w.start (Fin.cast rfl i)) ≠ Set.univ) :
    ¬ (compose axes Models.familyGoal false (partsOf axes Models.familyGoal)).Solves
      ⟨idleAlgorithm w.team w.hteam, hadm⟩ w := by
  intro hsol
  obtain ⟨-, -, -, -, hgoal⟩ := hsol
  have hfair' : (timingOf axes.timing).predicate hexec.sched := by
    rw [htiming]
    exact hfair
  exact (idle_goal_fails (axes := axes) (w := w) rfl hexec hconf0
    (execOk_noFaults_of_silent (idleProgram_silent _ _) hfaults hok) hnocover)
    (hgoal rfl hexec hfair' hconf0 hok)

/-- **The idle algorithm does not solve the two-node network with a one-agent team.** -/
theorem one_agent_does_not_solve_path2 (axes : GraphAgentAxes) (hfam : FamilyAxes axes) :
    ¬ (compose axes Models.familyGoal false (partsOf axes Models.familyGoal)).Solves
      (deconIdle axes 1 (by decide)) (path2Instance 1 (by decide) path2Start1) := by
  have hstart : (path2Instance 1 (by decide) path2Start1).start = path2Start1 := rfl
  have hrange : Set.range (fun i : Fin 1 => (path2Instance 1 (by decide) path2Start1).start
      (Fin.cast rfl i)) = Set.range path2Start1 := by
    rw [hstart]
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := Set.mem_range.mp hv
      have hi' : path2Start1 (Fin.cast rfl i) = v := by
        show (fun j => path2Start1 (Fin.cast rfl j)) i = v
        exact hi
      refine ⟨Fin.cast rfl.symm i, ?_⟩
      show path2Start1 (Fin.cast rfl (Fin.cast rfl.symm i)) = v
      have h2 : path2Start1 (Fin.cast rfl (Fin.cast rfl.symm i)) = path2Start1 i := rfl
      rw [h2]
      have h3 : path2Start1 (Fin.cast rfl i) = path2Start1 i := rfl
      rw [h3] at hi'
      exact hi'
    · intro hv
      obtain ⟨i, hi⟩ := Set.mem_range.mp hv
      have hi' : path2Start1 i = v := by
        show (fun j => path2Start1 (Fin.cast rfl j)) i = v
        exact hi
      refine ⟨Fin.cast rfl i, ?_⟩
      show path2Start1 (Fin.cast rfl i) = v
      have h3 : path2Start1 (Fin.cast rfl i) = path2Start1 i := rfl
      rw [h3]
      exact hi'
  -- the execution in which every agent acts in every round: its schedule is fair
  letI : Nonempty (Fin (idleProgram (path2Instance 1 (by decide) path2Start1).team
      (path2Instance 1 (by decide) path2Start1).hteam).agents) :=
    ⟨⟨0, by decide⟩⟩
  have hfsync : IsFSync ((partsOf axes Models.familyGoal).idleExecution
      (path2Instance 1 (by decide) path2Start1)).sched :=
    Parts.idleExecution_isFSync _ (path2Instance 1 (by decide) path2Start1)
  have hfair : (timingOf .async).predicate ((partsOf axes Models.familyGoal).idleExecution
      (path2Instance 1 (by decide) path2Start1)).toRelaxed.sched := by
    exact (hfsync.isSSync).2
  -- the execution is admissible
  have hok : (partsOf axes Models.familyGoal).execOk axes (path2Instance 1 (by decide) path2Start1)
      rfl ((partsOf axes Models.familyGoal).idleExecution
        (path2Instance 1 (by decide) path2Start1)).toRelaxed := by
    refine (Parts.execOk_of_glob_false _ axes (by
      show (communicationOf axes.communication).glob = false
      rw [hfam.communication]; rfl)).2 ⟨?_, ?_, ?_, ?_⟩
    · show (faultsOf axes.faults).execOk _ _ _ _
      rw [hfam.faults]
      exact Parts.idleExecution_noFaults (partsOf axes Models.familyGoal)
        (path2Instance 1 (by decide) path2Start1)
    · intro _ t v
      exact Parts.idleExecution_boards (partsOf axes Models.familyGoal)
        (path2Instance 1 (by decide) path2Start1) t v
    · intro hs
      have h' : axes.start = .simultaneous := (startOf_isSimultaneous axes.start) ▸ hs
      rw [hfam.start] at h'
      exact absurd h' (by decide)
    · intro hbh
      exact absurd hbh (show ¬ (goalOf Models.familyGoal).isBlackHole by decide)
  exact idle_does_not_solve (axes := axes)
    (w := path2Instance 1 (by decide) path2Start1) hfam.timing hfam.faults
    (fun _ => idleProgram_silent 1 (by decide))
    ((partsOf axes Models.familyGoal).idleExecution (path2Instance 1 (by decide) path2Start1)).toRelaxed
    rfl hfair hok
    (hrange.symm ▸ path2Start1_not_cover)

/-! ## The obligations of the family -/

/-!
The **two lower bounds** of the family are the obligations that the model would have to
settle.  The model does not settle them:

* the survey's bounds are the **pathwidth** of the hypercube ([Flocchini2008Hypercubes])
  and the **search number** `mcs(G, v₀)` of the unknown graph ([Ilcinkas2009Monotonicity],
  §1) -- combinatorial quantities the model does not have;
* the counting argument of this file -- a team that never moves cleans the network only if
  it covers every node of it (`goal_forces_cover`, `goal_fails_of_no_cover`) -- would give
  the bound "at least `n` agents", but it needs the execution in which the adversary
  freezes the team, and the repaired assembler does **not** admit that execution (the
  asynchronous value of the *timing* axis now uses the shared ASYNC bridge, in which the
  adversary is fair).  A bound that rests on the frozen execution is **not** a result.

The **three results** of the papers are the `Claim`s of the family, and the model does not
host them: a `Claim` asks for one algorithm that decontaminates *every* instance the model
admits to it, the instances of its own team, and the model has no component for the
**home base** at which the agents of the family start, nor for the **map** of the graph
the variants `trees` and `hypercube` know, nor for the **optimum** the competitive ratio
of the variant `unknown-monotone` is measured against.

The rows of `verify/survey/decontamination.md` therefore read `STATED ONLY` for the five
obligations of the family.  What the file establishes is the *content* of the bounds and
the *non-vacuity* of the model: some algorithm does meet the goal (`idle_solves_path2`),
and the smaller values of the team fail (`idle_does_not_clean_path2`).

The generic path witnesses concern the asynchronous hypotheses of this file.  The arithmetic on
the two-node instance below evaluates `n/log₂ n` and the team; it is separate from the
competitive guarantee.  (Since hub task 96 the variant `unknown-monotone` has distinct
identifiers, synchronous rounds and the knowledge `unknown`; its axes are no longer
`FamilyAxes`, and the former admission lemmas `familyAxes_unknown_monotone`,
`model_unknown_monotone_admits_one_agent_fixed` and `model_unknown_monotone_admits_one_agent`,
stated for the old anonymous asynchronous axes, were retired.)

-/

/-- **The bound of the variant `unknown-monotone` is `2` on the two-node network**, and the
team of the one-agent algorithm is `1`: the bound of the survey is strictly above the
smaller values of the team. -/
theorem model_unknown_monotone_bound_two_nodes_fixed :
    (compose axes_unknown_monotone Models.familyGoal false parts_unknown_monotone).size
        (path2Instance 1 (by decide) (fun _ => 0))
      / Nat.log2 ((compose axes_unknown_monotone Models.familyGoal false parts_unknown_monotone).size
        (path2Instance 1 (by decide) (fun _ => 0)))
      = 2 ∧ (compose axes_unknown_monotone Models.familyGoal false parts_unknown_monotone).agents
        (deconIdle axes_unknown_monotone 1 (by decide)) = 1 := by
  constructor
  · show 2 / Nat.log2 2 = 2
    norm_num
  · rfl

/-! ## The team from the instance (6 Nov 2026)

The generated models are now `assembleT` (`Assemble/GraphAgentsTeam.lean`): an algorithm is
one index-free program, run by the team of the instance, and the model admits it on every
well-formed instance (`assembleUniform_admits`).  The non-vacuity facts above are about the
fixed-team assembler `assemble` (suffix `_fixed`); below the arithmetic is restated over the
generated model: on the two-node network with a team of one, `n/log₂ n` is `2` and the team is
`1`. -/

theorem model_unknown_monotone_eq_uniform :
    model_unknown_monotone =
      composeU axes_unknown_monotone Models.familyGoal false parts_unknown_monotone :=
  rfl

/-- **The arithmetic of the variant `unknown-monotone` on the two-node network**: `n/log₂ n`
is `2` there, and the team of the instance is `1`. -/
theorem model_unknown_monotone_bound_two_nodes :
    model_unknown_monotone.size (path2Instance 1 (by decide) (fun _ => 0))
      / Nat.log2 (model_unknown_monotone.size (path2Instance 1 (by decide) (fun _ => 0)))
      = 2 ∧ model_unknown_monotone.team (path2Instance 1 (by decide) (fun _ => 0)) = 1 := by
  constructor
  · show 2 / Nat.log2 2 = 2
    norm_num
  · rfl

end MobilityMatters.Survey.Decontamination.Proofs
