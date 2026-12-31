module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridFacts
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Survey.Dispersion.Models.Common
public import MobilityMatters.Graphs.GridPortGraph
public import MobilityMatters.Graphs.Topology
public import MobilityMatters.Survey.Dispersion.Shared.Helpers17
public import MobilityMatters.Survey.Dispersion.Shared.GridinstOk
public import MobilityMatters.Survey.Dispersion.Shared.GridinstTopologyOk

@[expose] public section

/-!
# Label-blind symmetry on grids with crash faults

| Source | Declaration | Status |
| --- | --- | --- |
| Augustine2018Tradeoffs, Thm 2, PDF p.6 (equal-memory symmetry) | `sym_round`, `sym_run`, `not_labelBlind` | PROVED in the counted grid engine |
| Kshemkalyani2020Grids, Thm 1.2, PDF p.3 (memory optimality) | `needsOmega_log` | PROVED transfer to the counted crash-grid models |
| Local grid and execution witnesses | `gridInst`, `gridInst_ok'`, `fullExecution_admitted`, `assembleUniform_admits` (over the parts) | DEFINED / PROVED |

This transfers the memory obstruction through fault-free executions admitted by
the crash model; Theorem 1.2 is not a crash algorithm. Symmetry excludes a
label-blind solver. The logarithmic bound then comes from the counted model's
`labelCharge`: a program that reads labels pays `Nat.clog 2 w.team` bits,
which dominates `Nat.log2 w.team`. It is not a separate pigeonhole proof for
arbitrary encodings of identifiers.

The explicit `hnode` hypothesis requires anonymous nodes. Its default proof
`by rfl` applies at the concrete axes used by the rows; it does not establish
anonymity for arbitrary axes. The family `s = k = 2^N` is admitted and has
unbounded log-team. Smaller resource values are admitted: a label-blind program
has zero label charge (and can have one private state), although it cannot solve
all instances. All-instance solvers for the two concrete models are documented
in the row modules. The canonical witness satisfies the oriented topology with the same port numbering.
The symmetry argument uses no compass.

Migration status (task 90, round 2, 16 Nov 2026): MIGRATED. The statements read the composed
engine at the parts of the axes, `Compose.partsOf axes goal` (`composeU`, `composeTCounted`,
`Parts.instanceOk`, `Parts.execOk`, `Parts.uniformRun`); the import closure contains no legacy
graph-agent engine. The legacy statements are derived in `Assemble/GraphAgents/RestateCheck.lean`
(`*_old`).
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridLabelSymmetry

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Graphs MobilityMatters.Graphs.GridPortGraph

/-- The row-major equivalence between `Fin (s * s)` and the nodes of the `s × s`
grid. -/
def gridEquiv (s : ℕ) : Fin (s * s) ≃ Fin s × Fin s := finProdFinEquiv.symm

/-- The port graph of the `s × s` grid, transported to `Fin (s * s)`. -/
def gridPGF (s : ℕ) : PortGraph (Fin (s * s)) 4 where
  degree v := (gridPG s).degree (gridEquiv s v)
  degree_le v := (gridPG s).degree_le (gridEquiv s v)
  nbr v p := (gridEquiv s).symm ((gridPG s).nbr (gridEquiv s v) p)
  nbr_inj := by
    intro v p q hp hq hpq heq
    exact (gridPG s).nbr_inj (gridEquiv s v) p q hp hq hpq
      ((gridEquiv s).symm.injective heq)
  rev v p := (gridPG s).rev (gridEquiv s v) p
  rev_valid := by
    intro v p hp
    show (gridPG s).rev (gridEquiv s v) p <
      (gridPG s).degree (gridEquiv s ((gridEquiv s).symm ((gridPG s).nbr (gridEquiv s v) p)))
    rw [(gridEquiv s).apply_symm_apply]
    exact (gridPG s).rev_valid (gridEquiv s v) p hp
  rev_spec := by
    intro v p hp
    show (gridEquiv s).symm ((gridPG s).nbr
        ((gridEquiv s) ((gridEquiv s).symm ((gridPG s).nbr (gridEquiv s v) p)))
        ((gridPG s).rev (gridEquiv s v) p)) = v
    rw [(gridEquiv s).apply_symm_apply, (gridPG s).rev_spec (gridEquiv s v) p hp,
      (gridEquiv s).symm_apply_apply]

/-- The `s × s` grid, transported to `Fin (s * s)`. -/
def gridHF (s : ℕ) : SimpleGraph (Fin (s * s)) :=
  (gridGraph s s).comap (gridEquiv s)

/-- The transported grid is isomorphic to the `s × s` grid. -/
def gridHIso (s : ℕ) : gridHF s ≃g gridGraph s s where
  toEquiv := gridEquiv s
  map_rel_iff' := Iff.rfl

/-- The grid instance: `s * s ≥ k` nodes, the `k` agents all on the corner `(0,0)`,
with labels `0, …, k-1`. -/
def gridInst (s k : ℕ) (hs : 0 < s) (hk : 1 ≤ k) :
    GraphAgentInstance where
  n := s * s
  D := 4
  G := gridPGF s
  H := gridHF s
  hAdj := by
    show DecidableRel (gridHF s).Adj
    unfold gridHF
    infer_instance
  compat := by
    intro v w
    show (gridGraph s s).Adj (gridEquiv s v) (gridEquiv s w) ↔
      ∃ p : Fin 4, p.val < (gridPG s).degree (gridEquiv s v) ∧
        (gridEquiv s).symm ((gridPG s).nbr (gridEquiv s v) p) = w
    constructor
    · intro h
      obtain ⟨p, hp, hpn⟩ := (gridPG_compat (gridEquiv s v) (gridEquiv s w)).1 h
      exact ⟨p, hp, by rw [hpn, (gridEquiv s).symm_apply_apply]⟩
    · rintro ⟨p, hp, hpw⟩
      exact (gridPG_compat (gridEquiv s v) (gridEquiv s w)).2
        ⟨p, hp, (gridEquiv s).symm_apply_eq.mp hpw⟩
  team := k
  hteam := hk
  start := fun _ => (gridEquiv s).symm (⟨0, hs⟩, ⟨0, hs⟩)
  labels := fun i => i.val
  blackHole := ⟨0, Nat.mul_pos hs hs⟩
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := ⟨0, Nat.mul_pos hs hs⟩

open MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology

/-- The existing row-major port graph supports straight continuation on every square grid. -/
theorem gridInst_oriented (s k : ℕ) (hs : 0 < s) (hk : 1 ≤ k) :
    SquareGridOriented.meaning.ok (gridInst s k hs hk) := by
  apply SquareGridFacts.of_gridPG hs (gridHIso s) rfl (fun _ => rfl) ?_ (fun _ _ => rfl)
  intro v q
  exact (gridEquiv s).apply_symm_apply _

/-- The canonical grid instance has the topology required by either grid orientation. -/
theorem gridInst_topology_ok (axes : GraphAgentAxes) (s k : ℕ) (hs : 0 < s)
    (hk : 1 ≤ k) (ht : axes.topology = .grid) :
    (topologyOfAxes axes.topology familyGoal.family axes.orientation).ok (gridInst s k hs hk) :=
  MobilityMatters.Survey.Dispersion.Shared.topologyOfAxes_ok_of_squareGridOriented axes _
    (gridInst_oriented s k hs hk) ht

/-- `gridInst_ok` without its unused fault hypothesis. -/
theorem gridInst_ok' (axes : GraphAgentAxes) (s k : ℕ) (hs : 0 < s) (hk : 1 ≤ k)
    (hks : k ≤ s * s) (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary)
    (ht : axes.topology = .grid) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous := by rfl) :
    (partsOf axes familyGoal).instanceOk axes (gridInst s k hs hk) := by
  have hconnGrid : (gridGraph s s).Connected :=
    @MobilityMatters.Graphs.gridGraph_connected s s ⟨by omega⟩ ⟨by omega⟩
  have hconn : (gridHF s).Connected := (gridHIso s).connected_iff.mpr hconnGrid
  exact MobilityMatters.Survey.Dispersion.Shared.instanceOk_of_grid axes (gridInst s k hs hk) k
    hk hks rfl (fun _ => rfl) rfl rfl rfl hconn (gridInst_topology_ok axes s k hs hk ht)
    hc hi hin hteam hnode

/-- A round keeps every agent's label (the label is read-only, `computeFixed`). -/
theorem round_label (w : GraphAgentInstance) (p : GraphAgentProgram) (c : GraphAgentConf w p)
    (i : Fin p.agents) : (graphAgentRound w p c i).1.2.label = (c i).1.2.label := by
  unfold graphAgentRound MobilityMatters.Common.step
  simp only [Set.mem_univ, ite_true]
  rfl

/-- **The fully synchronous run is admitted under every timing** (fault-free axes): it is
`FSYNC`, and its schedule is fair. -/
theorem fullExecution_admitted (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    {a : GraphAgentAlgorithm} {w : GraphAgentInstance} (h : a.program.agents = w.team)
    (hgoal : goal.family ≠ .blackHoleSearch)
    (hcomm : (communicationOf axes.communication).glob = false := by decide) :
    let e := (graphAgentExecution w a.program ((partsOf axes goal).initialConf w a.program h)).toRelaxed
    (timingOf axes.timing).predicate e.sched ∧
      e.conf 0 = (partsOf axes goal).initialConf w a.program h ∧
        (partsOf axes goal).execOk axes w h e := by
  intro e
  have hnf : MobilityMatters.Common.NoFaults e := MobilityMatters.Common.Execution.noFaults _
  have hsmall : MobilityMatters.Common.AtMostFaulty axes.crashes (∅ : Set (Fin a.program.agents)) :=
    ⟨Set.finite_empty, by simp⟩
  refine ⟨?_, rfl, ?_⟩
  · cases ht : axes.timing with
    | sync => intro t; rfl
    | async => intro i t; exact ⟨t, le_rfl, Set.mem_univ _⟩
  · refine (Parts.execOk_of_glob_false _ axes hcomm).2 ⟨?_, ?_, ?_, ?_⟩
    · show (faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible h e
      cases hf : axes.faults with
      | none => exact hnf
      | crash =>
        exact ⟨⟨∅, fun _ => 0, fun t i _ => hnf t i, fun i hi => absurd hi (Set.notMem_empty i)⟩,
          hsmall, fun i hi => absurd hi (Set.notMem_empty i)⟩
      | weakByzantine =>
        refine ⟨∅, hsmall, fun t i _ => hnf t i, ?_, fun i hi => absurd hi (Set.notMem_empty i),
          fun _ i hi => absurd hi (Set.notMem_empty i)⟩
        intro t i
        induction t with
        | zero => rfl
        | succ t ih => exact (round_label w a.program _ i).trans ih
      | strongByzantine =>
        exact ⟨∅, hsmall, fun t i _ => hnf t i, fun i hi => absurd hi (Set.notMem_empty i),
          fun _ i hi => absurd hi (Set.notMem_empty i)⟩
    · intro _ t v; rfl
    · intro _; rfl
    · intro hb
      rw [partsOf_goal, goalOf_isBlackHole] at hb
      exact absurd hb hgoal

/-- Uniform admission reduces to instance well-formedness (over the parts: the composed
uniform model `composeU` at `partsOf axes goal`; it is `Compose.composeU_admits` there). -/
theorem assembleUniform_admits (axes : GraphAgentAxes) (goal : GraphAgentGoal) {epochs : Bool}
    (u : (partsOf axes goal).UniformAlgo) (w : GraphAgentInstance) :
    (composeU axes goal epochs (partsOf axes goal)).admits u w ↔
      (partsOf axes goal).instanceOk axes w :=
  composeU_admits _ _ _ _ u w

/-! The label symmetry (`others_swap`, `eview`, `eview_eq`, `mv`, `round_parts`, `sym_round`,
`sym_run`) and `clog_ge_log2` live once in `Dispersion/Shared/Helpers17.lean` (task 4637). They are
re-exported here because `Rows/ByzantineGrid` and `CrashOrientedLabelSymmetry` (outside task 4637)
use them through this namespace. -/
export MobilityMatters.Survey.Dispersion.LabelSymmetry
  (others_swap eview eview_eq mv round_parts sym_round sym_run clog_ge_log2)

/-- No label-blind program solves a grid model. -/
theorem not_labelBlind (axes : GraphAgentAxes) (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary)
    (ht : axes.topology = .grid) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous)
    (u : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Algo)
    (hsol : ∀ w, (composeTCounted axes familyGoal false (partsOf axes familyGoal)).admits u w →
      (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Solves u w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ¬ u.1.LabelBlind := by
  classical
  intro hb
  let w := gridInst 2 2 (by norm_num) (by norm_num)
  have hadm : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).admits u w :=
    (assembleUniform_admits _ _ _ _).2
      (gridInst_ok' axes 2 2 (by norm_num) (by norm_num) (by norm_num) hc hi
        hin ht hteam hnode)
  have hS := hsol w hadm
  set alg := (partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal)
    (epochs := false) u () w.team
  have h : alg.1.program.agents = w.team := rfl
  have hag : alg.1.program.agents = 2 := by rw [h]; rfl
  change (partsOf axes familyGoal).graphTask axes alg.1 w
    (fun e => (partsOf axes familyGoal).read alg.1 w e) at hS
  set E := (graphAgentExecution w alg.1.program
    ((partsOf axes familyGoal).initialConf w alg.1.program h)).toRelaxed
  have hadmE := fullExecution_admitted axes familyGoal (a := alg.1) h (by decide) hglob
  have hread := hS.2.2.2.2 h E hadmE.1 hadmE.2.1 hadmE.2.2
  change GoodDisperses (goodTeam (a := alg.1) (w := w)) (trajectory E) at hread
  obtain ⟨T, hdT, -⟩ := hread
  have hgood : ∀ a : Fin alg.1.program.agents, a ∈ goodTeam (a := alg.1) (w := w) := by
    intro a
    simp [goodTeam, goodTeamOf, w, gridInst]
    have : a.val < 2 := by
      calc a.val < alg.1.program.agents := a.isLt
           _ = w.team := h
           _ = 2 := rfl
    exact Nat.lt_succ_iff.mp this
  have h0 : 0 < alg.1.program.agents := by rw [hag]; norm_num
  have h1 : 1 < alg.1.program.agents := by rw [hag]; norm_num
  let i0 : Fin alg.1.program.agents := ⟨0, h0⟩
  let i1 : Fin alg.1.program.agents := ⟨1, h1⟩
  have hsym := sym_run (w := w) (k := w.team) hb
    ((partsOf axes familyGoal).initialConf w alg.1.program h)
    (fun i j => ⟨rfl, rfl, rfl⟩) T i0 i1
  have hne : i0 ≠ i1 := fun h' => by have := congrArg Fin.val h'; simp [i0, i1] at this
  exact hdT i0 i1 (hgood _) (hgood _) hne hsym

/-- `Ω(log k)` bits on grids in the counted model. -/
theorem needsOmega_log (axes : GraphAgentAxes) (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary)
    (ht : axes.topology = .grid) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    NeedsOmegaT (composeTCounted axes familyGoal false (partsOf axes familyGoal))
      (fun alg w => (composeTCounted axes familyGoal false (partsOf axes familyGoal)).bits alg w)
      (fun w => Nat.log2 ((composeTCounted axes familyGoal false (partsOf axes familyGoal)).team w)) := by
  intro u hsol
  have hnb := not_labelBlind axes hc hi hin ht hteam hnode u (fun w hw => hsol w hw trivial) hglob
  refine ⟨1, by norm_num, fun N => ?_⟩
  have hk : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  refine ⟨gridInst (2 ^ N) (2 ^ N) hk hk, (assembleUniform_admits _ _ _ _).2
    (gridInst_ok' axes (2 ^ N) (2 ^ N) hk hk (by exact Nat.le_mul_self (2 ^ N)) hc hi
      hin ht hteam hnode), trivial, ?_, ?_⟩
  · change N ≤ Nat.log2 (2 ^ N)
    rw [Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]
  · have hcharge : labelCharge u.1 (gridInst (2 ^ N) (2 ^ N) hk hk) =
        Nat.clog 2 (gridInst (2 ^ N) (2 ^ N) hk hk).team := by
      unfold labelCharge
      exact ite_eq_right hnb
    have := clog_ge_log2 (gridInst (2 ^ N) (2 ^ N) hk hk).team
    change Nat.log2 (gridInst (2 ^ N) (2 ^ N) hk hk).team ≤
      1 * ((composeU axes familyGoal false (partsOf axes familyGoal)).bits u (gridInst (2 ^ N) (2 ^ N) hk hk) +
        labelCharge u.1 (gridInst (2 ^ N) (2 ^ N) hk hk)) + 1
    omega

end MobilityMatters.Survey.Dispersion.CrashGridLabelSymmetry