module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridFacts
public import MobilityMatters.Graphs.GridPortGraph
public import MobilityMatters.Graphs.Topology
public import MobilityMatters.Assemble.GraphAgentsFacts
public import MobilityMatters.Assemble.GraphAgents.RunFollowsFacts
public import MobilityMatters.Theorems.GridDispersionTime
public import MobilityMatters.Survey.Dispersion.UniformTime
public import MobilityMatters.Survey.Dispersion.Models.Common
public import MobilityMatters.Survey.Dispersion.Models.Grid
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Grid
public import MobilityMatters.Survey.Dispersion.Shared.GridinstTopologyOk

@[expose] public section

/-!
# Dispersion on grids needs `Ω(√k)` rounds, in the generated model

Kshemkalyani–Ali 2019, the time lower bound of dispersion on grids, proved over the
**generated** model `model_grid` of the variant `grid` of the family `dispersion`
(`Survey/Dispersion/Models.lean`), with the repaired `Ω`-shape (`NeedsOmega`).

The hard instances are square grids of side `s = N + k`, with the `k` agents of the
algorithm all starting on the corner `(0,0)`.  By the locality of the engine
(`round_pos`) every agent stays on the grid, and after `t` synchronous rounds its two
coordinates are at most `t` (`GridDispersionTime.coordinates_le_time`).  So at most
`(t + 1)^2` nodes are occupied, and the agents can be dispersed only in a round `r`
with `k ≤ (r + 1)^2`, that is `√k ≤ r + 1` (`GridDispersionTime.card_le_square_time`).
The variant is `sync`, fault-free and without node memory, so the synchronous run is
the only execution the axes admit (`sync_exec_eq_run`) and the time measure is the
first round of the goal in it (`instanceTime_ge_of_sync`).  Hence
`√k ≤ 2 · time + 2`.

The witness instances are **admitted** (well formed for the axes, with the
algorithm's team), as the repaired shape requires.
-/

namespace MobilityMatters.Survey.Dispersion.GridTimeLower

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Graphs.GridPortGraph

/-! ## The grid instance, on `Fin (s * s)` -/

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

/-- The grid instance is well formed for every variant with `count = k-le-n`, unique
labels, no faults, an arbitrary start, the grid topology and any team. -/
theorem gridInst_ok (axes : GraphAgentAxes) (s k : ℕ) (hs : 0 < s) (hk : 1 ≤ k)
    (hks : k ≤ s * s) (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (_hf : axes.faults = .none) (hin : axes.initial = .arbitrary)
    (ht : axes.topology = .grid) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous := by rfl) :
    (partsOf axes familyGoal).instanceOk axes (gridInst s k hs hk) := by
  have hconnGrid : (gridGraph s s).Connected :=
    @MobilityMatters.Graphs.gridGraph_connected s s ⟨by omega⟩ ⟨by omega⟩
  have hconn : (gridHF s).Connected := (gridHIso s).connected_iff.mpr hconnGrid
  dsimp only [Parts.instanceOk, partsOf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, graphSizeOf_ok_all axes.graphSize _, by rw [hnode]; rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · rw [hc]; exact ⟨hk, hks⟩
  · rw [hi]
    intro a b hab
    exact Fin.val_injective hab
  · intro i; exact i.isLt
  · refine ⟨hk, le_rfl, fun _ => rfl⟩
  · rw [hin]; trivial
  · exact gridInst_topology_ok axes s k hs hk ht
  · intro _; exact hconn
  · intro _ u v huv; exact huv.symm
  · rw [hteam]; exact hk


/-! ## Locality on the grid -/

/-- The corner of the grid. -/
def corner (s : ℕ) (hs : 0 < s) : Fin s × Fin s := (⟨0, hs⟩, ⟨0, hs⟩)

/-- The transported neighbour is the neighbour of the transported node. -/
@[simp] theorem gridEquiv_gridPGF_nbr (s : ℕ) (v : Fin (s * s)) (q : Fin 4) :
    gridEquiv s ((gridPGF s).nbr v q) =
      (gridPG s).nbr (gridEquiv s v) q := by
  show gridEquiv s ((gridEquiv s).symm ((gridPG s).nbr (gridEquiv s v) q)) = _
  rw [(gridEquiv s).apply_symm_apply]

/-- After `t` synchronous rounds from the corner, both coordinates of every agent
are at most `t`. -/
theorem run_pos_near (axes : GraphAgentAxes) (p : GraphAgentProgram) (s k : ℕ)
    (hs : 0 < s) (hk : 1 ≤ k) (h : p.agents = (gridInst s k hs hk).team) (t : ℕ)
    (i : Fin p.agents) :
    (gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
        ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1)).1.val ≤ t ∧
    (gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
        ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1)).2.val ≤ t := by
  induction t generalizing i with
  | zero =>
    have hpos : (graphAgentRun (gridInst s k hs hk) p
        ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) 0 i).1.1 =
        (gridEquiv s).symm (corner s hs) := rfl
    rw [hpos, (gridEquiv s).apply_symm_apply]
    exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih i
    have hrun : graphAgentRun (gridInst s k hs hk) p
        ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) (t + 1) =
        graphAgentRound (gridInst s k hs hk) p
          (graphAgentRun (gridInst s k hs hk) p
            ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t) := rfl
    rw [hrun]
    rcases round_pos (gridInst s k hs hk) p
        (graphAgentRun (gridInst s k hs hk) p
          ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t) i with
      hstay | ⟨q, hq⟩
    · rw [hstay]
      exact ⟨by omega, by omega⟩
    · have hstep : gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
            ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1) =
          gridEquiv s ((graphAgentRound (gridInst s k hs hk) p
            (graphAgentRun (gridInst s k hs hk) p
              ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t) i).1.1) ∨
          (gridGraph s s).Adj
            (gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
              ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1))
            (gridEquiv s ((graphAgentRound (gridInst s k hs hk) p
              (graphAgentRun (gridInst s k hs hk) p
                ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t) i).1.1)) := by
        rw [hq]
        have hq' : gridEquiv s (((gridInst s k hs hk).G.nbr
            ((graphAgentRun (gridInst s k hs hk) p
              ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1) q)) =
            (gridPG s).nbr (gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
              ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1)) q :=
          gridEquiv_gridPGF_nbr s _ q
        rw [hq']
        rcases nbr_eq_or_adj (gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
            ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1)) q with hn | hn
        · left; exact hn.symm
        · right; exact hn
      obtain ⟨b1, b2⟩ :=
        MobilityMatters.GridDispersionTime.grid_step_coordinate_bounds hstep
      exact ⟨by omega, by omega⟩


/-- Every synchronous round stays on the grid or crosses one grid edge. -/
theorem run_step (axes : GraphAgentAxes) (p : GraphAgentProgram) (s k : ℕ)
    (hs : 0 < s) (hk : 1 ≤ k) (h : p.agents = (gridInst s k hs hk).team) (t : ℕ)
    (i : Fin p.agents) :
    gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
        ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1) =
      gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
        ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) (t + 1) i).1.1) ∨
      (gridGraph s s).Adj
        (gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
          ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1))
        (gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
          ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) (t + 1) i).1.1)) := by
  rw [show graphAgentRun (gridInst s k hs hk) p
      ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) (t + 1) =
      graphAgentRound (gridInst s k hs hk) p
        (graphAgentRun (gridInst s k hs hk) p
          ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t) from rfl]
  rcases round_pos (gridInst s k hs hk) p
      (graphAgentRun (gridInst s k hs hk) p
        ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t) i with hstay | ⟨q, hq⟩
  · left; rw [hstay]
  · have hq' : gridEquiv s (((gridInst s k hs hk).G.nbr
        ((graphAgentRun (gridInst s k hs hk) p
          ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1) q)) =
        (gridPG s).nbr (gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
          ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1)) q :=
      gridEquiv_gridPGF_nbr s _ q
    rw [hq, hq']
    rcases nbr_eq_or_adj (gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
        ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1)) q with hn | hn
    · left; exact hn.symm
    · right; exact hn

/-- Dispersed agents on the grid after `r` rounds: `k ≤ (r + 1)^2`. -/
theorem card_le_of_dispersed (axes : GraphAgentAxes) (p : GraphAgentProgram) (s k : ℕ)
    (hs : 0 < s) (hk : 1 ≤ k) (h : p.agents = (gridInst s k hs hk).team) (r : ℕ)
    (hdist : ∀ a b : Fin p.agents, a ≠ b →
      (graphAgentRun (gridInst s k hs hk) p
        ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) r a).1.1 ≠
      (graphAgentRun (gridInst s k hs hk) p
        ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) r b).1.1) :
    k ≤ (r + 1) ^ 2 := by
  have hcard := MobilityMatters.GridDispersionTime.card_le_square_time
    (s := s) (k := p.agents) (T := r)
    (x := fun t i => gridEquiv s ((graphAgentRun (gridInst s k hs hk) p
      ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) t i).1.1))
    (by
      intro i
      have hpos : (graphAgentRun (gridInst s k hs hk) p
          ((partsOf axes familyGoal).initialConf (gridInst s k hs hk) p h) 0 i).1.1 =
          (gridEquiv s).symm (corner s hs) := rfl
      rw [hpos, (gridEquiv s).apply_symm_apply]
      exact ⟨rfl, rfl⟩)
    (by intro t i; exact run_step axes p s k hs hk h t i)
    (by
      intro a b hab
      by_contra hne
      exact hdist a b hne ((gridEquiv s).injective hab))
  have hteam : (gridInst s k hs hk).team = k := rfl
  omega


/-! ## The bound in the generated model -/

/-- The time lower bound with **one constant for every algorithm** (`c = 2`, whatever the
team): the content of the bound.  The generated shape `NeedsOmega` lets the constant depend
on the algorithm, and the team of an algorithm is fixed (`assemble.admits`), so a bound in
the team alone is met by every measure (`FixedTeamShape.needsOmega_of_fixed_team`); this
form is the one that says the time grows with the team. -/
theorem time_lower_uniform (axes : GraphAgentAxes)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique) (hf : axes.faults = .none)
    (hin : axes.initial = .arbitrary) (ht : axes.topology = .grid)
    (hteam : axes.team = .any) (hsync : axes.timing = .sync)
    (hmem : axes.nodeMemory = .none)
    (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∃ c : ℕ, 0 < c ∧ ∀ alg : (compose axes familyGoal false (partsOf axes familyGoal)).Algo,
      (∀ w, (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w → (compose axes familyGoal false (partsOf axes familyGoal)).Solves alg w) →
      ∀ N : ℕ, ∃ w, (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w ∧ (compose axes familyGoal false (partsOf axes familyGoal)).size w ≥ N ∧
        Nat.sqrt ((compose axes familyGoal false (partsOf axes familyGoal)).team w) ≤
          c * (compose axes familyGoal false (partsOf axes familyGoal)).time alg w + c := by
  classical
  refine ⟨2, by norm_num, fun alg hsol N => ?_⟩
  set k := alg.1.program.agents with hkdef
  have hk : 1 ≤ k := alg.1.program.hagents
  let s := N + k
  have hs : 0 < s := by omega
  have hks : k ≤ s * s := by
    have hkS : k ≤ s := by dsimp [s]; omega
    nlinarith
  let w := gridInst s k hs hk
  have hadm : (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w :=
    ⟨rfl, gridInst_ok axes s k hs hk hks hc hi hf hin ht hteam hnode⟩
  refine ⟨w, hadm, ?_, ?_⟩
  · show N ≤ s * s
    have hNs : N ≤ s := by dsimp [s]; omega
    nlinarith
  · have h : alg.1.program.agents = w.team := rfl
    have hS := hsol w hadm
    change (partsOf axes familyGoal).graphTask axes alg.1 w
      (fun e => (partsOf axes familyGoal).read alg.1 w e) at hS
    set E := (graphAgentExecution w alg.1.program ((partsOf axes familyGoal).initialConf w alg.1.program h)).toRelaxed
    have hadmE := syncExecution_admitted axes familyGoal (a := alg.1) h hsync hf (by decide) hglob
    have hread := hS.2.2.2.2 h E hadmE.1 hadmE.2.1 hadmE.2.2
    change GoodDisperses (goodTeam (a := alg.1) (w := w)) (trajectory E) at hread
    obtain ⟨T, hdT, hstay⟩ := hread
    have hgood : ∀ a : Fin alg.1.program.agents, a ∈ goodTeam (a := alg.1) (w := w) := by
      intro a
      simp [goodTeam, goodTeamOf, w, gridInst]
      exact a.isLt
    -- the goal, read in a round
    have hholds_iff : ∀ (e : GraphAgentExecution alg.1 w) r,
        (partsOf axes familyGoal).holdsAt e r ↔
          ((∀ a b, a ≠ b → agentPosition e r a ≠ agentPosition e r b) ∧
            ∀ t' ≥ r, ∀ a, agentPosition e t' a = agentPosition e r a) := by
      intro e r
      change ((∀ a b, a ∈ goodTeamOf (p := alg.1.program) (w := w) →
          b ∈ goodTeamOf (p := alg.1.program) (w := w) → a ≠ b →
            agentPosition e r a ≠ agentPosition e r b) ∧
          ∀ t' ≥ r, ∀ a ∈ goodTeamOf (p := alg.1.program) (w := w),
            agentPosition e t' a = agentPosition e r a) ↔ _
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun a b hab => h1 a b (hgood a) (hgood b) hab,
          fun t' ht' a => h2 t' ht' a (hgood a)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun a b _ _ hab => h1 a b hab, fun t' ht' a _ => h2 t' ht' a⟩
    have hcongr : ∀ (e e' : GraphAgentExecution alg.1 w) r,
        (∀ t, e.conf t = e'.conf t) → (partsOf axes familyGoal).holdsAt e r →
          (partsOf axes familyGoal).holdsAt e' r := by
      intro e e' r hc he
      rw [hholds_iff] at he ⊢
      simpa only [agentPosition, hc] using he
    have hreach : (partsOf axes familyGoal).holdsAt E T := by
      rw [hholds_iff]
      exact ⟨fun a b hab => hdT a b (hgood a) (hgood b) hab,
        fun t' ht' a => hstay t' ht' a (hgood a)⟩
    have hlate : ∀ r < Nat.sqrt k / 2, ¬ (partsOf axes familyGoal).holdsAt E r := by
      intro r hr hhold
      rw [hholds_iff] at hhold
      have hcard := card_le_of_dispersed axes alg.1.program s k hs hk h r hhold.1
      have hsqrt : Nat.sqrt k ≤ r + 1 := by
        have hle := Nat.sqrt_le_sqrt hcard
        rwa [Nat.sqrt_eq'] at hle
      have h2 : 2 * (r + 1) ≤ Nat.sqrt k := by
        have h1 : r + 1 ≤ Nat.sqrt k / 2 := by omega
        have h3 := Nat.mul_div_le (Nat.sqrt k) 2
        omega
      omega
    have hge := instanceTime_ge_of_sync axes familyGoal alg.1 w h hsync hf hmem (by decide)
      hcongr T hreach (Nat.sqrt k / 2) hlate hglob
    change Nat.sqrt w.team ≤ 2 * leastTime ((partsOf axes familyGoal).TimeBound axes alg.1 w) + 2
    change Nat.sqrt k ≤ 2 * leastTime ((partsOf axes familyGoal).TimeBound axes alg.1 w) + 2
    have hfin : Nat.sqrt k ≤ 2 * (Nat.sqrt k / 2) + 2 := by
      have h3 := Nat.mul_div_le (Nat.sqrt k) 2
      omega
    omega


/-- The dispersion time lower bound for one model `compose axes familyGoal false (partsOf axes familyGoal)`, for the
axes of the variant `grid`. -/
theorem time_lower (axes : GraphAgentAxes)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique) (hf : axes.faults = .none)
    (hin : axes.initial = .arbitrary) (ht : axes.topology = .grid)
    (hteam : axes.team = .any) (hsync : axes.timing = .sync)
    (hmem : axes.nodeMemory = .none)
    (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    NeedsOmega (compose axes familyGoal false (partsOf axes familyGoal))
      (fun alg w => (compose axes familyGoal false (partsOf axes familyGoal)).time alg w)
      (fun w => Nat.sqrt ((compose axes familyGoal false (partsOf axes familyGoal)).team w)) := by
  obtain ⟨c₀, hc₀, h⟩ := time_lower_uniform axes hc hi hf hin ht hteam hsync hmem hnode hglob
  exact fun alg hsol => ⟨c₀, hc₀, h alg hsol⟩

/-- The bound of `time_lower_uniform` in the shape of `UniformTime`. -/
theorem time_uniformTimeLower (axes : GraphAgentAxes)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique) (hf : axes.faults = .none)
    (hin : axes.initial = .arbitrary) (ht : axes.topology = .grid)
    (hteam : axes.team = .any) (hsync : axes.timing = .sync)
    (hmem : axes.nodeMemory = .none)
    (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    UniformTime.UniformTimeLower axes familyGoal (fun w => Nat.sqrt w.team) :=
  UniformTime.UniformTimeLower.of_sized
    (time_lower_uniform axes hc hi hf hin ht hteam hsync hmem hnode hglob)

/-- **Kshemkalyani–Ali 2019, the grid time lower bound, generated model** (one program for
every team, `NeedsOmegaTimeT` with the growth clause; 6 Nov 2026). -/
theorem obligation_lb_Kshemkalyani2020Grids_grid_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_0 model_grid
      model_grid_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_grid_eq Nat.sqrt UniformTime.grow_sqrt
    (time_uniformTimeLower axes_grid rfl rfl rfl rfl rfl rfl rfl rfl)

/-- One agent disperses, over the parts: a private copy of
`RingTimeLower.compose_dispersion_one_agent_solver` (the legacy
`Assemble.GraphAgents.assemble_dispersion_one_agent_solver`, restated). -/
private theorem one_agent_solver (axes : GraphAgentAxes) :
    ∃ alg : (compose axes familyGoal false (partsOf axes familyGoal)).Algo,
      (compose axes familyGoal false (partsOf axes familyGoal)).agents alg = 1 ∧
      ∀ w, (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w →
        (compose axes familyGoal false (partsOf axes familyGoal)).Solves alg w := by
  refine ⟨⟨idleAlgorithm 1 le_rfl, fun _ => idleProgram_silent 1 le_rfl⟩, rfl, ?_⟩
  rintro w ⟨hteam, -⟩
  refine ⟨hteam.symm, ⟨fun _ => idleProgram_silent 1 le_rfl,
    Parts.regBoundedOn_of_not_usesReg _ axes w _ rfl⟩,
    fun h => absurd (show GraphAgentFamily.dispersion = .exploration from h) (by decide),
    fun h => absurd (show GraphAgentFamily.dispersion = .rendezvous from h) (by decide), ?_⟩
  intro _ e _ _ hok
  refine ⟨0, ?_, ?_⟩
  · intro a b _ _ hab
    have ha : a.val < 1 := a.isLt
    have hb : b.val < 1 := b.isLt
    exact absurd (Fin.ext (by omega)) hab
  · intro t _ a ha
    exact idle_position_const e a (RingTimeLower.execOk_good_follows_silent (idleProgram_silent 1 le_rfl) hok a ha) t

/-- **Non-vacuity of the fixed-team assembler** (not of the generated model): the one-agent
algorithm (`one_agent_solver`, the legacy `assemble_dispersion_one_agent_solver` over the parts) meets the goal in every instance it admits.
The generated model is the uniform one since 6 Nov 2026; its non-vacuity needs one program that
disperses every team, which is not formalised (`UniformTime`). -/
theorem nonvacuous (axes : GraphAgentAxes) :
    ∃ alg : (compose axes familyGoal false (partsOf axes familyGoal)).Algo,
      ∀ w, (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w → (compose axes familyGoal false (partsOf axes familyGoal)).Solves alg w := by
  obtain ⟨alg, -, h⟩ := one_agent_solver axes
  exact ⟨alg, h⟩

#print axioms obligation_lb_Kshemkalyani2020Grids_grid_0_generated
#print axioms nonvacuous

end MobilityMatters.Survey.Dispersion.GridTimeLower
