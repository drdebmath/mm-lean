module

public import MobilityMatters.Survey.MisAgents.Models.Assumptions.Rooted
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Techniques.GraphDFS.RootedMIS
public import MobilityMatters.Survey.MisAgents.Shared.ClogAddSqLe
public import MobilityMatters.Graphs.PortGraphMask
public import MobilityMatters.Assemble.GraphAgents.RootedEngineStep

@[expose] public section

/-!
# The rooted MIS row of [Pattanayak2024MIS] in `model_rooted` (hub task 898)

The row `obligation_Pattanayak2024MIS_rooted_0` ([Pattanayak2024MIS] Theorem 3.1, PDF p. 5,
Algorithm MIS-GraphRooted: rooted start, `k = n`, no knowledge, `O(log n)` bits, `O(n Δ)` rounds)
is proved at the variant's own model with its assumptions theorem, as
`Claims.mis_agents.obligation_Pattanayak2024MIS_rooted_0 (M := model_rooted)
(hassumptions := model_rooted_assumptions)`, which is the credited statement
`Claims.mis_agents.obligation_Pattanayak2024MIS_rooted_0_at_model` by definition
(`obligation_Pattanayak2024MIS_rooted_0_at_model_iff`, `Iff.rfl`); the file states it unfolded
so as not to import `Formalization/Bound/MisAgents/Rooted.lean` (import closure budget).

Quantifiers of the row (generated, `Formalization/Claims/MisAgents/Rooted.lean`): there is one
uniform algorithm and `C` such that on every instance it covers (admitted by `parts_rooted`, so a
connected undirected port graph, unique labels in `[0, k + k²)`, rooted start) with `k = n`, it
solves the goal (`misAgentsHoldsAt`: a maximal independent set of `w.H`, every node of which
carries an agent, every agent's flag saying whether its node is in the set, agents still, from
a round on), with memory `O(log₂ n)` bits (identifier charge of `.powTeam 2` included) and
time `O(n · D)`, and the class is inhabited.

**The program is an own program, not a formalisation of Algorithm MIS-GraphRooted.**
`misRootedAlg` runs `MdsAgents.RootedProgram.mdsProgram` (hub task 643): the rooted group DFS of
[Augustine2018Tradeoffs] §4 with a neighbourhood check; each new settler turns black unless a
black agent already sits on a neighbour, so the black nodes are the greedy maximal independent
set in the settling order.  It proves, in the model, the *result* of [Pattanayak2024MIS]
Theorem 3.1.

Route: as `Survey/MdsAgents/RootedBridge.lean` (`mds_rooted_bridge`), the engine runs of
`parts_rooted` (synchronous, fault-free, rooted, co-located lights visible) are runs `MRun`
(`toRun`); `MRun.final` gives the round `T ≤ 8 ∑ deg + 4 n + 8` after which the agents are
frozen on distinct nodes, the black ones pairwise non-adjacent and every white one adjacent to
a black one.  **Time is bounded through the true degrees**: on a connected graph with at least
two nodes every node has a port, so `n ≤ ∑ deg + 1` and `T ≤ 12 ∑ deg + 12 ≤ 12 n Δ + 12` with `Δ` the largest port count of the
graph (`mis_rooted_bridge`); only the final row weakens `Δ ≤ D` to meet the generated time
measure `size * degree` (`degree w = w.D`).  Neither the program nor the clock reads `D`
beyond the type of its ports.  Memory: a role in `Fin 9` and an optional port `< n`
(`MRun.ent_valid`), at most `log₂ n + 5` bits, plus the identifier charge
`⌈log₂ (n + n²)⌉ ≤ 2 log₂ n + 3` when `k = n`.

Model conventions (audits #125, #281): the program receives the degree bound `D` of the
instance (D4, NOT FAITHFUL in the model docstring); time is stabilisation, weaker than the
source's termination; only `c = 2` of the label range `[1, n^c]` is formalised.

| source | Lean name | status |
|---|---|---|
| rooted group DFS with a neighbourhood check (own program) | `misRootedAlg` | DEFINED |
| engine bridge: MIS goal, time `≤ 12 n Δ + 12`, bits `≤ log₂ n + 5` | `mis_rooted_bridge` | PROVED |
| [Pattanayak2024MIS] Theorem 3.1, PDF p. 5 (rooted, `k = n`, `O(log n)` bits, `O(n Δ)` rounds), under the model conventions above | `obligation_Pattanayak2024MIS_rooted_0` (the statement `..._rooted_0_at_model`, unfolded) | PROVED |
-/

namespace MobilityMatters.Survey.MisAgents.RowsRootedRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.MisAgents.Models
open MobilityMatters.Survey.MdsAgents.RootedProgram
open MobilityMatters.Survey.MdsAgents.RootedEngineStep

/-- The uniform algorithm of the rooted group DFS with a neighbourhood check for the variant
`rooted` of `mis-agents` (the communication of the variant is `local`). -/
noncomputable def misRootedAlg : parts_rooted.UniformAlgo :=
  ⟨mdsProgram, fun h => absurd h (by decide)⟩

/-- The graph `w.H` of an instance admitted by `parts_rooted` is connected. -/
theorem instance_connected (w : GraphAgentInstance)
    (hw : parts_rooted.instanceOk axes_rooted w) : w.H.Connected :=
  hw.2.2.2.2.2.2.1 True.intro

/-- The start of an admitted instance is rooted (the meaning `Initial.Rooted` of the variant). -/
theorem instance_rooted (w : GraphAgentInstance)
    (hw : parts_rooted.instanceOk axes_rooted w) : MobilityMatters.Graphs.Rooted w.start :=
  hw.2.2.2.2.1

open MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Schedule in
/-- The engine execution `e` of an admitted rooted instance (synchronous, fault-free, started in the initial configuration) is a run `MRun` of the rooted MDS program: it supplies the graph, positions, lights, observations, the one-step relation (`engine_step`), the injective labels, the initial roles and the common root. -/
noncomputable def toRun (w : GraphAgentInstance)
    (hw : parts_rooted.instanceOk axes_rooted w)
    (h : (bridgeAlgorithm w).program.agents = w.team)
    (e : BridgeExecution w) (htime : parts_rooted.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_rooted.initialConf w (bridgeAlgorithm w).program h)
    (hok : parts_rooted.execOk axes_rooted w h e) :
    MRun w.n w.D (bridgeAlgorithm w).program.agents := by
  have hfs : IsFSync e.sched := htime
  have hnf : MobilityMatters.Common.NoFaults e := hok.1
  have hids : Function.Injective w.labels := hw.2.1
  have hr : MobilityMatters.Graphs.Rooted w.start := instance_rooted w hw
  let root := w.start ⟨0, w.hteam⟩
  refine
    { G := w.G.mask
      pos := ePos e
      lt := eLt e
      O := eO e
      hO := mem_eO e
      hstep := ?_
      lab := fun i => w.labels (Fin.cast h i)
      hlab := ?_
      hlab0 := ?_
      hinit := ?_
      root := root
      hroot := ?_
      hk := (bridgeAlgorithm w).program.hagents
      hconn := ports_connected w (instance_connected w hw) }
  · intro t i
    have ha : i ∈ e.sched t := by
      rw [hfs t]
      exact Set.mem_univ i
    exact engine_step e t i ha (hnf t i)
  · intro i j hij
    exact Fin.cast_injective h (hids hij)
  · intro i
    change (e.conf 0 i).1.2.label = _
    rw [h0]
    rfl
  · intro i
    change role (e.conf 0 i).1.2 = .probe ∧ ent (e.conf 0 i).1.2 = none
    rw [h0]
    exact ⟨rfl, rfl⟩
  · intro i
    change (e.conf 0 i).1.1 = root
    rw [h0]
    exact hr (Fin.cast h i) ⟨0, w.hteam⟩

/-- A node has at most `n` ports: distinct ports lead to distinct neighbours. -/
private theorem degree_le_size (w : GraphAgentInstance) (v : Fin w.n) :
    w.G.degree v ≤ w.n := by
  let f : Fin (w.G.degree v) → Fin w.n :=
    fun i => w.G.nbr v ⟨i.val, lt_of_lt_of_le i.isLt (w.G.degree_le v)⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact w.G.nbr_inj v _ _ i.isLt j.isLt (fun h => hne (Fin.ext (by simpa using h))) hij
  simpa using Fintype.card_le_of_injective f hf

/-- On a connected graph with at least two nodes, every node has a port. -/
private theorem degree_pos (w : GraphAgentInstance) (hc : w.H.Connected) (hn : 2 ≤ w.n)
    (v : Fin w.n) : 1 ≤ w.G.degree v := by
  obtain ⟨u, hu⟩ : ∃ u : Fin w.n, u ≠ v := by
    by_cases h : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h (by rw [← h'])⟩
  obtain ⟨p⟩ := hc.preconnected v u
  cases p with
  | nil => exact absurd rfl hu
  | cons ha _ =>
    obtain ⟨q, hq, _⟩ := (w.compat _ _).mp ha
    omega

/-- On a connected graph, `n ≤ ∑ deg + 1`. -/
private theorem size_le_sum_degree (w : GraphAgentInstance) (hc : w.H.Connected) :
    w.n ≤ Finset.univ.sum w.G.degree + 1 := by
  by_cases hn : 2 ≤ w.n
  · have h := Finset.card_nsmul_le_sum Finset.univ w.G.degree 1
      (fun v _ => degree_pos w hc hn v)
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    omega
  · omega

/-- The port counts add up to at most `n Δ`, `Δ` the largest port count of the graph. -/
private theorem sum_degree_le_mul_max (w : GraphAgentInstance) :
    Finset.univ.sum w.G.degree ≤ w.n * Finset.univ.sup (fun v => w.G.degree v) := by
  have h := Finset.sum_le_card_nsmul Finset.univ w.G.degree
    (Finset.univ.sup (fun v => w.G.degree v))
    (fun v hv => Finset.le_sup (f := fun v => w.G.degree v) hv)
  simpa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h

/-- The largest port count is at most the degree bound of the instance. -/
private theorem max_degree_le (w : GraphAgentInstance) :
    Finset.univ.sup (fun v => w.G.degree v) ≤ w.D :=
  Finset.sup_le (fun v _ => w.G.degree_le v)

/-- On an admitted rooted instance with `k = n`, every execution reaches, by round `T ≤ 12 n Δ + 12` (`Δ` the largest port count), a stable state in which the black agents' nodes form a maximal independent set of `w.H`, every node carries an agent and the agents' flags tell whether their node is in the set, i.e. `misAgentsHoldsAt` holds. -/
private theorem run_holds (w : GraphAgentInstance)
    (hw : parts_rooted.instanceOk axes_rooted w) (hkn : w.team = w.n)
    (h : (bridgeAlgorithm w).program.agents = w.team) (e : BridgeExecution w)
    (htime : parts_rooted.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_rooted.initialConf w (bridgeAlgorithm w).program h)
    (hok : parts_rooted.execOk axes_rooted w h e) :
    ∃ T ≤ 12 * (w.n * Finset.univ.sup (fun v => w.G.degree v)) + 12,
      misAgentsHoldsAt (a := bridgeAlgorithm w) (w := w) e T := by
  let R := toRun w hw h e htime h0 hok
  obtain ⟨T, hT, hfreeze, hdec, hdistinct, hblack, hwhite⟩ := R.final (h.trans hkn)
  change T ≤ 8 * Finset.univ.sum w.G.degree + 4 * w.n + 8 at hT
  have hsur : Function.Surjective (R.pos T) :=
    fin_surjective (h.trans hkn) (fun a b hab => hdistinct a b hab)
  refine ⟨T, ?_, ?_⟩
  · have hn := size_le_sum_degree w (instance_connected w hw)
    have hΔ := sum_degree_le_mul_max w
    generalize Finset.univ.sum w.G.degree = S at hT hn hΔ
    generalize w.n * Finset.univ.sup (fun v => w.G.degree v) = P at hΔ ⊢
    omega
  let S : Set (Fin w.n) := {v | ∃ i, R.pos T i = v ∧ role (R.lt T i) = .black}
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · rintro u ⟨a, rfl, ha⟩ v ⟨b, rfl, hb⟩ hab
    have hne : a ≠ b := fun he => hab.ne (congrArg (R.pos T) he)
    exact hblack a b hne ((port_adj w _ _).mp hab) ha hb
  · intro v hv
    obtain ⟨a, rfl⟩ := hsur v
    rcases hdec a with ha | ha
    · exact absurd ⟨a, rfl, ha⟩ hv
    · obtain ⟨b, hb, hcol⟩ := hwhite a ha
      exact ⟨R.pos T b, ⟨b, rfl, hcol⟩, ((port_adj w _ _).mpr hb).symm⟩
  · intro t ht
    refine ⟨funext fun a => (hfreeze t ht a).1, ?_, ?_⟩
    · rintro v ⟨a, rfl, -⟩
      exact ⟨a, (hfreeze t ht a).1⟩
    · intro i
      change decide (role (R.lt t i) = Role.black) = true ↔ R.pos t i ∈ S
      rw [(hfreeze t ht i).1, (hfreeze t ht i).2]
      simp only [decide_eq_true_eq]
      constructor
      · intro hi
        exact ⟨i, rfl, hi⟩
      · rintro ⟨j, hji, hj⟩
        have he := hdistinct j i hji
        subst j
        exact hj

/-- The memory used by the program on an admitted instance is at most `log₂ n + 5` bits: the used memory states inject into `Fin 1 × Fin 9 × Option (Fin n)` (the entry port is below `n`), the registers need no bits, and `9 (n + 1) ≤ 2 ^ (log₂ n + 5)`. -/
private theorem bridge_bits (w : GraphAgentInstance)
    (hw : parts_rooted.instanceOk axes_rooted w) :
    parts_rooted.instanceBits axes_rooted w (bridgeAlgorithm w).program ≤
      Nat.log2 w.n + 5 := by
  classical
  let U := parts_rooted.usedMemory axes_rooted w (bridgeAlgorithm w).program
  have hsmall (x : ↥U) (q : Fin w.D) (hq : x.val.2.2 = some q) : q.val < w.n := by
    have hx : x.val ∈ parts_rooted.usedMemory axes_rooted w
        (bridgeAlgorithm w).program := x.property
    simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨h, e, t, i, ht, h0, hok, _, he⟩ := hx
    let R := toRun w hw h e ht h0 hok
    have hentry : ent (R.lt t i) = some q :=
      (congrArg Prod.snd (congrArg Prod.snd he)).trans hq
    exact (R.ent_valid t i q hentry).trans_le (degree_le_size w (R.pos t i))
  let entry (x : ↥U) : Option (Fin w.n) := smallEntry x.val.2.2 (hsmall x)
  have hentry (x : ↥U) : (entry x).map Fin.val = x.val.2.2.map Fin.val :=
    smallEntry_val x.val.2.2 (hsmall x)
  let encode (x : ↥U) : Fin 1 × Fin 9 × Option (Fin w.n) :=
    (x.val.1, x.val.2.1, entry x)
  have hencode : Function.Injective encode := by
    intro x y hxy
    have hstate := congrArg Prod.fst hxy
    have hdata := congrArg (fun p => p.2.1) hxy
    have he : entry x = entry y := congrArg (fun p => p.2.2) hxy
    have hv : x.val.2.2 = y.val.2.2 := by
      apply entry_values_injective w.D
      rw [← hentry x, ← hentry y, he]
    exact Subtype.ext (Prod.ext hstate (Prod.ext hdata hv))
  have hcard : U.card ≤ 9 * (w.n + 1) := by
    simpa [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using
      Fintype.card_le_of_injective encode hencode
  have hreg : parts_rooted.registerBits axes_rooted w (bridgeAlgorithm w).program = 0 :=
    parts_rooted.registerBits_eq_zero axes_rooted w (bridgeAlgorithm w).program
      (fun r => (bridgeAlgorithm w).program.regBits_of_not_usesReg rfl r)
  have hlog : w.n < 2 ^ (Nat.log2 w.n + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hpow : 9 * (w.n + 1) ≤ 2 ^ (Nat.log2 w.n + 5) := by
    calc
      9 * (w.n + 1) ≤ 9 * 2 ^ (Nat.log2 w.n + 1) :=
        Nat.mul_le_mul_left 9 (Nat.succ_le_of_lt hlog)
      _ ≤ 2 ^ (Nat.log2 w.n + 1) * 16 := by omega
      _ = 2 ^ (Nat.log2 w.n + 5) := by
        rw [show Nat.log2 w.n + 5 = (Nat.log2 w.n + 1) + 4 by omega,
          pow_add 2 (Nat.log2 w.n + 1) 4]
        norm_num
  unfold Parts.instanceBits
  rw [hreg, Nat.add_zero]
  change Nat.clog 2 U.card ≤ _
  exact Nat.clog_le_of_le_pow (hcard.trans hpow)

/-- **The engine bridge of the rooted MIS program** in `parts_rooted`: on every admitted
instance (rooted start) with `k = n`, the program solves the goal of `mis-agents`, within
`12 n Δ + 12` rounds in the **true** largest port count `Δ`, time-bounded, with at most
`log₂ n + 5` bits before the identifier charge. -/
theorem mis_rooted_bridge :
    ∀ w : GraphAgentInstance,
      parts_rooted.instanceOk axes_rooted w → w.team = w.n →
      (composeU axes_rooted familyGoal false parts_rooted).Solves misRootedAlg w ∧
      (composeU axes_rooted familyGoal false parts_rooted).time misRootedAlg w ≤
        12 * (w.n * Finset.univ.sup (fun v => w.G.degree v)) + 12 ∧
      (composeU axes_rooted familyGoal false parts_rooted).timeBounded misRootedAlg w ∧
      (composeU axes_rooted familyGoal false parts_rooted).bits misRootedAlg w ≤
        Nat.log2 w.n + 5 := by
  intro w hw hkn
  have h : (bridgeAlgorithm w).program.agents = w.team := Nat.max_eq_right w.hteam
  have hB : parts_rooted.TimeBound axes_rooted (bridgeAlgorithm w) w h
      (12 * (w.n * Finset.univ.sup (fun v => w.G.degree v)) + 12) := by
    intro e ht h0 hok
    obtain ⟨T, hT, hgoal⟩ := run_holds w hw hkn h e ht h0 hok
    exact ⟨T, le_trans hT (Nat.le_add_left _ _), hgoal⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change parts_rooted.graphTask axes_rooted (bridgeAlgorithm w) w
      (fun e => misAgentsRead (a := bridgeAlgorithm w) (w := w) e)
    refine ⟨h, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro hn
      exact (Assumptions.Model.Communication.Local.isNone_iff.mp hn).elim
    · exact parts_rooted.regBoundedOn_of_not_usesReg axes_rooted w _ rfl
    · intro he
      change GraphAgentFamily.misAgents = .exploration at he
      cases he
    · intro he
      change GraphAgentFamily.misAgents = .rendezvous at he
      cases he
    · intro h' e ht h0 hok
      obtain ⟨T, _, hgoal⟩ := hB e ht h0 hok
      exact ⟨T, hgoal⟩
  · change leastTime (parts_rooted.TimeBound axes_rooted (bridgeAlgorithm w) w) ≤ _
    exact leastTime_le h _ hB
  · change ∃ h' : (bridgeAlgorithm w).program.agents = w.team, ∃ t,
      parts_rooted.TimeBound axes_rooted (bridgeAlgorithm w) w h' t
    exact ⟨h, _, hB⟩
  · change parts_rooted.instanceBits axes_rooted w (bridgeAlgorithm w).program ≤ _
    exact bridge_bits w hw

/-! ## The row -/

/-- The port-labelled graph with one node and no port. -/
def onePG : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin 1) 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ p => p.elim0
  rev := fun _ p => p
  rev_valid := fun _ p => p.elim0
  rev_spec := fun _ p => p.elim0

/-- The instance with one node and one agent, labelled `0` (a rooted start). -/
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

/-- The one-node instance is admitted by `parts_rooted`. -/
theorem oneInst_ok : parts_rooted.instanceOk axes_rooted oneInst := by
  have hconn : (oneInst.H).Connected := by
    have : Nonempty (Fin oneInst.n) := ⟨(0 : Fin 1)⟩
    exact ⟨fun u v => by rw [Subsingleton.elim (α := Fin 1) u v]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [parts_rooted, Assumptions.Model.Count.KLeN.meaning, oneInst, Graphs.AtMostNodes]
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show (0 : ℕ) < 1 + _; omega
  · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
  · exact fun _ _ => rfl
  · exact hconn
  · exact fun _ => hconn
  · exact fun _ u v h => h.symm
  · show 1 ≤ 1; exact le_rfl
  · exact ComposeFacts.countable_ok oneInst
  · rfl
  · exact LabelSpaceOk.of_zero _ _ rfl

/-- `⌈log₂ (n + n²)⌉ ≤ 2 log₂ n + 3`. -/
theorem clog_add_sq_le (n : ℕ) : Nat.clog 2 (n + n ^ 2) ≤ 2 * Nat.log2 n + 3 :=
  MobilityMatters.Survey.MisAgents.Shared.clog_add_sq_le n

/-- On the instances with `k = n`, the identifier charge of `.powTeam 2` is `O(log n)`. -/
theorem labelCharge_le (w : GraphAgentInstance)
    (hw : parts_rooted.instanceOk axes_rooted w) (hkn : w.team = w.n) :
    labelCharge' axes_rooted.labelSpace w ≤ 2 * Nat.log2 w.n + 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hls⟩ := hw
  have hls : w.labelBound ≤ w.team ^ 2 := hls
  show Nat.clog 2 (w.team + w.labelBound) ≤ _
  calc Nat.clog 2 (w.team + w.labelBound) ≤ Nat.clog 2 (w.n + w.n ^ 2) :=
        Nat.clog_mono_right 2 (by rw [← hkn]; omega)
    _ ≤ _ := clog_add_sq_le w.n

/-- The one-node instance is covered by every program with the finite team bound. -/
theorem oneInst_covers (alg : parts_rooted.UniformAlgo) (C : ℕ) :
    Covers model_rooted .finite C alg oneInst :=
  (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2 oneInst_ok)

/-- A covered instance is admitted. -/
theorem admits_ok {alg : model_rooted.Algo} {C : ℕ} {w : model_rooted.World}
    (hw : Covers model_rooted .finite C alg w) :
    parts_rooted.instanceOk axes_rooted w :=
  (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)

/-- **Row `Pattanayak2024MIS_rooted_0`** ([Pattanayak2024MIS] Theorem 3.1, PDF p. 5): the
credited statement at the variant's own model `model_rooted`, with its assumptions theorem.
Memory `≤ 8 log₂ n + 8` bits (identifier charge included), time `≤ 12 n D + 12`, through
`12 n Δ + 12` in the true largest port count `Δ ≤ D`. -/
theorem obligation_Pattanayak2024MIS_rooted_0 :
    Claims.mis_agents.obligation_Pattanayak2024MIS_rooted_0 (M := model_rooted)
      (hassumptions := model_rooted_assumptions) := by
  unfold Claims.mis_agents.obligation_Pattanayak2024MIS_rooted_0
  refine ⟨misRootedAlg, 0, ⟨oneInst, oneInst_covers misRootedAlg 0, rfl⟩, trivial,
    ⟨8, fun w hw => ?_⟩, ⟨⟨12, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩
  · have h := (mis_rooted_bridge w (admits_ok hw.1) hw.2).2.2.2
    have h2 := labelCharge_le w (admits_ok hw.1) hw.2
    show (composeU axes_rooted familyGoal false parts_rooted).bits misRootedAlg w +
      labelCharge' axes_rooted.labelSpace w ≤ 8 * Nat.log2 (instanceSize w) + 8
    show _ ≤ 8 * Nat.log2 w.n + 8
    omega
  · have h1 := (mis_rooted_bridge w (admits_ok hw.1) hw.2).2.1
    have h2 : w.n * Finset.univ.sup (fun v => w.G.degree v) ≤ w.n * w.D :=
      Nat.mul_le_mul_left _ (max_degree_le w)
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 h2) 12)
  · exact (mis_rooted_bridge w (admits_ok hw.1) hw.2).2.2.1
  · exact (mis_rooted_bridge w (admits_ok hw.1) hw.2).1

end MobilityMatters.Survey.MisAgents.RowsRootedRemaining
