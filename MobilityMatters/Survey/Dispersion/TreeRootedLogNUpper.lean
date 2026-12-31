module

public import MobilityMatters.Survey.Dispersion.Models.TreeRooted
public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.Program
public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.Abstract
public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.Engine

@[expose] public section

/-!
# Rooted trees, `k = n`: `O(log n)` bits and `O(D²)` rounds ([Augustine2018Tradeoffs] Thm 6)

Subtask of hub task 425 (row `obligation_Augustine2018Tradeoffs_tree_rooted_0`, and the claim
half of `obligation_optimal_memory_tree_rooted`).  [Augustine2018Tradeoffs] (arXiv full version)
Thm 6 p. 12: Algorithm Rooted-Tree-LogN (Algorithms 5-7, pp. 11-13; proof pp. 13-14) disperses
`k = n` robots from the root of a tree with `O(log n)` bits each in `O(D²)` rounds, `D` the height
of the rooted tree (height ≤ diameter, so the bound implies the statement below, which reads
`Model.diameter`).  The statement is the body of the generated row, over the generated model
`model_tree_rooted`, unchanged.
-/

/-!
## How the statement is proved (hub task 514, split 21 Nov 2026)

The program is `TreeRootedLogN.logNAlg` (`TreeRootedLogN/Program.lean`): a variant of
Rooted-Tree-LogN in which every variable lives in a capped register, the counter of fully
dispersed ports is replaced by the count `need` of nodes still to be filled at the current depth
(a robot with `need = 0` freezes), and the unassigned robots wait at the root.  Any program meeting
the bounds proves the row (brief).  The run on an admitted instance with `k = n` is the abstract
run (`engine_pos_eq`), which is dispersed and frozen from round `d² + 3 d + 1`, `d` any bound on
the distances from the root (`absRun_disperses`); here `d` is the diameter
(`dist_le_graphDiameter`: height ≤ diameter, the declared reading of audit #217), and
`d² + 3 d + 1 ≤ 5 d² + 5`.  The memory is the register (`logN_bits_le`, `O(log k)` bits) plus the
identifier charge `⌈log₂ k⌉` of `composeTCounted`, `O(log n)` at `k = n`.

| source | Lean name | status |
|---|---|---|
| [Augustine2018Tradeoffs] Thm 6 p. 12 (Alg. 5-7), `k = n`: `O(log n)` bits, `O(D²)` rounds | `treeRooted_logN_upper` | PROVED |
| program of the row; memory `O(log k)` and bounded registers | `TreeRootedLogN.logN_bits_le`, `logN_regBounded` | PROVED (subtask 528) |
| Lemma 1 p. 14 and the round count, abstract run | `TreeRootedLogN.absRun_disperses` | PROVED (subtask 529) |
| engine run = abstract run (model readings of audit #217) | `TreeRootedLogN.engine_pos_eq` | PROVED (subtask 530) |
| the instance class is inhabited (one node, `k = n = 1`) | `oneInst`, `oneInst_ok` | PROVED |
| solving, time `≤ diam² + 3 diam + 1`, memory bound from the subtasks | `run_final`, `logN_timeBound`, `logN_time_le`, `logN_solves` | PROVED |

Declared readings used (audit #217): stabilisation time (dispersed and frozen), not termination;
height read through the diameter (implied); labels `[0, k)`; the degree bound `D ≥ Δ` given to
the program (unused: the program reads only the degree of its node); the identifier charge of
`composeTCounted`.  Axioms: `propext`, `Classical.choice`, `Quot.sound` only (hub build of 21 Nov 2026,
subtasks 528-530 proved).  Import closure: 58 files (budget 60).
-/

namespace MobilityMatters.Survey.Dispersion.TreeRootedLogNUpper

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Graphs.AgentsRound in
/-- The port graph with one node and no port. -/
def onePG : PortGraph (Fin 1) 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ p => p.elim0
  rev := fun _ p => p
  rev_valid := fun _ p => p.elim0
  rev_spec := fun _ p => p.elim0

open MobilityMatters.Assemble.GraphAgents in
/-- The instance with one node and one robot (as `GraphFacts.oneDispInst`, restated here: the import
closure of this file is at the budget of 60, so it cannot import `GraphFacts`): `k = n = 1`. -/
def oneInst : GraphAgentInstance where
  n := 1
  D := 0
  G := onePG
  H := ⊥
  hAdj := inferInstance
  compat := by
    intro v w
    simp only [SimpleGraph.bot_adj, false_iff, not_exists]
    exact fun p => p.elim0
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

theorem oneInst_connected : (oneInst.H).Connected := by
  have : Nonempty (Fin oneInst.n) := ⟨(0 : Fin 1)⟩
  exact ⟨fun u v => by rw [Subsingleton.elim (α := Fin 1) u v]⟩

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- The one-node instance is admitted by `model_tree_rooted`. -/
theorem oneInst_ok : (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted oneInst := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (countOf axes_tree_rooted.count).ok _ _
    simp [countOf, axes_tree_rooted, Assumptions.Model.Count.KLeN.meaning, oneInst,
      Graphs.AtMostNodes]
  · show (idsOf axes_tree_rooted.ids).admits _
    intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show 0 < 1; omega
  · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
  · show (initialOf axes_tree_rooted.initial).ok _
    intro a b; rfl
  · show (topologyOf axes_tree_rooted.topology).ok _
    exact ⟨oneInst_connected, SimpleGraph.isAcyclic_bot⟩
  · intro _; exact oneInst_connected
  · intro _ u v huv; exact huv.symm
  · show (teamOf axes_tree_rooted.team).ok _ _
    simp [teamOf, axes_tree_rooted, Assumptions.Family.Team.Any.meaning, oneInst]
  · exact ⟨partsOf_graphSize_ok _ _ _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

open MobilityMatters.Common MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- **Every admitted run on a tree with `k = n`** is dispersed in round `d² + 3 d + 1`, `d` the
diameter, and never moves again (subtasks: the abstract run and the simulation). -/
theorem run_final (w : GraphAgentInstance)
    (hw : (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted w) (hkn : w.team = w.n)
    (h : (logNProgram.runProgram w.team).agents = w.team)
    (e : RelaxedExecution (graphAgentSystem w (logNProgram.runProgram w.team))
      ((logNProgram.runProgram w.team).toAlgorithm w))
    (htime : (partsOf axes_tree_rooted familyGoal).timing.predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes_tree_rooted familyGoal).initialConf w
      (logNProgram.runProgram w.team) h)
    (hok : (partsOf axes_tree_rooted familyGoal).execOk axes_tree_rooted w h e) :
    let T := graphDiameter w.H ^ 2 + 3 * graphDiameter w.H + 1
    (∀ a b, a ≠ b → (e.conf T a).1.1 ≠ (e.conf T b).1.1) ∧
      ∀ t, T ≤ t → ∀ a, (e.conf t a).1.1 = (e.conf T a).1.1 := by
  intro T
  have htree : w.H.IsTree := hw.2.2.2.2.2.1
  have hlab : Function.Injective w.labels := hw.2.1
  have hd : ∀ v, w.H.dist (w.start ⟨0, w.hteam⟩) v ≤ graphDiameter w.H :=
    fun v => dist_le_graphDiameter htree.connected _ _
  obtain ⟨hA, hB⟩ := absRun_disperses (EngineMask.maskInst w) htree hlab hkn _ _ hd
  refine ⟨fun a b hab => ?_, fun t ht a => ?_⟩
  · rw [engine_pos_eq w hw h e htime h0 hok, engine_pos_eq w hw h e htime h0 hok]
    exact hA _ _ (fun h' => hab (Fin.cast_injective h h'))
  · rw [engine_pos_eq w hw h e htime h0 hok, engine_pos_eq w hw h e htime h0 hok]
    exact hB t ht _

open MobilityMatters.Common MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- The time bound `d² + 3 d + 1` of the runs, `d` the diameter. -/
theorem logN_timeBound (w : GraphAgentInstance)
    (hw : (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted w) (hkn : w.team = w.n)
    (h : (logNProgram.runProgram w.team).agents = w.team) :
    (partsOf axes_tree_rooted familyGoal).TimeBound axes_tree_rooted
      ((partsOf axes_tree_rooted familyGoal).uniformRun (axes := axes_tree_rooted)
        (goal := familyGoal) (epochs := false) logNAlg () w.team).1 w h
      (graphDiameter w.H ^ 2 + 3 * graphDiameter w.H + 1) := by
  intro e htime h0 hok
  obtain ⟨hd, hs⟩ := run_final w hw hkn h e htime h0 hok
  exact ⟨_, Nat.le_add_left _ _, fun a b _ _ hab => hd a b hab, fun t' ht' a _ => hs t' ht' a⟩

open MobilityMatters.Common MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- The time is at most `d² + 3 d + 1`, `d` the diameter, and is a uniform bound. -/
theorem logN_time_le (w : GraphAgentInstance)
    (hw : (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted w) (hkn : w.team = w.n) :
    (composeU axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)).time
        logNAlg w ≤ graphDiameter w.H ^ 2 + 3 * graphDiameter w.H + 1 ∧
      (composeU axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)).timeBounded
        logNAlg w := by
  have hag : (logNProgram.runProgram w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hT := logN_timeBound w hw hkn hag
  exact ⟨leastTime_le hag _ hT, ⟨hag, _, hT⟩⟩

open MobilityMatters.Common MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- **The program disperses** on every admitted instance with `k = n`. -/
theorem logN_solves (w : GraphAgentInstance)
    (hw : (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted w) (hkn : w.team = w.n) :
    (composeU axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)).Solves
      logNAlg w := by
  have hag : (logNProgram.runProgram w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes_tree_rooted familyGoal).graphTask axes_tree_rooted
    ((partsOf axes_tree_rooted familyGoal).uniformRun (axes := axes_tree_rooted)
      (goal := familyGoal) (epochs := false) logNAlg () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent logNProgram logNAlg.2 w.team, logN_regBounded w⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨hd, hs⟩ := run_final w hw hkn h e htime h0 hok
  exact ⟨_, fun a b _ _ hab => hd a b hab, fun t ht a _ => hs t ht a⟩

/-- **[Augustine2018Tradeoffs] Thm 6** over `model_tree_rooted`: one program that, on every
admitted instance with `k = n`, disperses with `O(log n)` bits and in `O(diameter²)` rounds. -/
theorem treeRooted_logN_upper :
    ∃ alg : model_tree_rooted.Algo, ∃ C : ℕ, MeetsOn model_tree_rooted
      (fun w => Covers model_tree_rooted Bound.finite C alg w ∧
        model_tree_rooted.team w = model_tree_rooted.size w)
      Bound.finite (Bound.bigO (fun w => Nat.log2 (model_tree_rooted.size w)))
      (Bound.bigO (fun w => model_tree_rooted.diameter w ^ 2)) alg := by
  open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
    MobilityMatters.Survey.Dispersion.TreeRootedLogN in
  rw [show model_tree_rooted = composeTCounted axes_tree_rooted familyGoal false
    (partsOf axes_tree_rooted familyGoal) from rfl]
  open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
    MobilityMatters.Survey.Dispersion.TreeRootedLogN in
  obtain ⟨C, hC⟩ := logN_bits_le
  open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
    MobilityMatters.Survey.Dispersion.TreeRootedLogN in
  have hadm : ∀ w, Covers (composeTCounted axes_tree_rooted familyGoal false
      (partsOf axes_tree_rooted familyGoal)) .finite 0 logNAlg w →
      (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
    MobilityMatters.Survey.Dispersion.TreeRootedLogN in
  refine ⟨logNAlg, 0, ⟨⟨oneInst, (Covers_finite _ _ _ _).2
      ((composeU_admits _ _ _ _ _ _).2 oneInst_ok), rfl⟩, trivial,
    ⟨C + 1, fun w hw => ?_⟩, ⟨⟨5, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · -- memory: the program's bits and the identifier charge
    have h1 := composeTCounted_bits_le axes_tree_rooted familyGoal false
      (partsOf axes_tree_rooted familyGoal) logNAlg w
    have h2 := hC w
    have h3 := clog_le_log2_succ w.team
    have hkn : w.team = w.n := hw.2
    show (composeTCounted axes_tree_rooted familyGoal false
      (partsOf axes_tree_rooted familyGoal)).bits logNAlg w ≤ (C + 1) * Nat.log2 w.n + (C + 1)
    rw [hkn] at h1 h2 h3
    have : (C + 1) * Nat.log2 w.n = C * Nat.log2 w.n + Nat.log2 w.n := by ring
    omega
  · -- time
    have := (logN_time_le w (hadm w hw.1) hw.2).1
    show (composeU axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)).time
      logNAlg w ≤ 5 * graphDiameter w.H ^ 2 + 5
    have hsq : 3 * graphDiameter w.H ≤ 3 * graphDiameter w.H ^ 2 + 3 := by
      rcases Nat.eq_zero_or_pos (graphDiameter w.H) with h0 | h0
      · rw [h0]; norm_num
      · nlinarith
    exact this.trans (by omega)
  · exact (logN_time_le w (hadm w hw.1) hw.2).2
  · exact logN_solves w (hadm w hw.1) hw.2

end MobilityMatters.Survey.Dispersion.TreeRootedLogNUpper
