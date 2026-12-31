module

public import MobilityMatters.Survey.MdsAgents.Models.NoKnowledge
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.MdsAgents.RootedProgram
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Graphs.PortGraphMask
public import MobilityMatters.Assemble.GraphAgents.RootedEngineStep

@[expose] public section

/-!
# The rooted MDS program in the model `model_no_knowledge`: the engine bridge (subtask of 638)

`mdsAlg` is the program `RootedProgram.mdsProgram` (the group DFS with a neighbourhood check) as a
uniform algorithm of `parts_no_knowledge`.

**`mdsAlg` is an own program, not a formalisation of the algorithm of [Chand2023Cover] (its
Sec. 3).** It is the group DFS of [Augustine2018Tradeoffs] §4 with a neighbourhood check: each new
settler checks the ports of its node for a black agent, and the black nodes are the greedy maximal
independent set in the settling order. It proves, in the model, the *result* of [Chand2023Cover]
Theorem 1 (rooted, `k = n`, `O(m)` rounds, `O(log n)` bits).  The theorem `mds_rooted_bridge` gives, for it, the
statement of `RootedSolver.mds_rooted_solver` (hub task 638, [Chand2023Cover] Theorem 1, PDF
p. 11): on every admitted instance with a rooted start and `k = n`, `Solves` (the goal
`mdsAgentsHoldsAt`: one minimal dominating set `S`, an agent on every node and the flag of each
agent says whether its node is in `S`, from a round on), time `≤ K m + K`, `timeBounded`, and
`composeU` bits `≤ K log₂ n + K`.

Route: the engine runs (synchronous, fault-free, rooted, labels visible) are runs `MRun` of the rule
(`toRun`, as `Survey/Dispersion/GroupDFSRows.lean` does for `GroupDFS.Run`); `MRun.final` gives the
stabilisation round `T ≤ 8 ∑ deg + 4 n + 8 ≤ 16 m + 4 n + 8` with `n ≤ m + 1` (connected), the
black nodes are independent and dominating in `w.H` (port adjacency = `w.H.Adj`, `w.compat`), hence
minimal dominating (`Survey/MdsAgents/Goal.lean`, `independent_dominating_isMinimalDominating`);
the used memory is encoded by a role in `Fin 9` and an optional port of the agent's node
(`MRun.ent_valid`). This gives at most `Nat.log2 n + 5` bits before the identifier charge,
independently of `w.D`.

| source | Lean name | status |
|---|---|---|
| Rooted group DFS with a neighbourhood check | `mdsAlg` | DEFINED |
| [Chand2023Cover] Theorem 1, PDF p. 11, under the model conventions below | `mds_rooted_bridge` | PROVED (uses `MRun.final` and `MRun.ent_valid` of hub subtask 643) |
-/

/-!
Under the conventions recorded in audits #280 and #127, the program receives the instance degree
bound `D` and time measures stabilisation. The view exposes co-located lights (E4), and each round
provides one exchange (E3). The time estimate uses the connected graph bound `n ≤ m + 1`.
-/

namespace MobilityMatters.Survey.MdsAgents.RootedBridge

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.MdsAgents.Models
open MobilityMatters.Survey.MdsAgents.RootedProgram
open MobilityMatters.Survey.MdsAgents.RootedEngineStep

/-- The uniform algorithm of the MDS group DFS for the variant `no_knowledge` (the program reads
the co-located agents; the communication of the variant is `local`). -/
noncomputable def mdsAlg : parts_no_knowledge.UniformAlgo :=
  ⟨mdsProgram, fun h => absurd h (by decide)⟩

/-- An admitted instance of `parts_no_knowledge` has a connected graph `w.H` (extracted from `instanceOk`). -/
theorem instance_connected (w : GraphAgentInstance)
    (hw : parts_no_knowledge.instanceOk axes_no_knowledge w) : w.H.Connected :=
  hw.2.2.2.2.2.2.1 True.intro

open MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Schedule in
/-- Turns a fault-free, fully synchronous execution of the engine with a rooted start, injective identifiers and the initial configuration of the model into a run `MRun` of the rule of the MDS program (`RootedProgram`), the object to which `MRun.final` and `MRun.ent_valid` apply. The steps come from `engine_step`, the labels are the agent identifiers, and the initial state is the probe role with no entry, all at the root. -/
noncomputable def toRun (w : GraphAgentInstance)
    (hw : parts_no_knowledge.instanceOk axes_no_knowledge w)
    (hr : MobilityMatters.Graphs.Rooted w.start)
    (h : (bridgeAlgorithm w).program.agents = w.team)
    (e : BridgeExecution w) (htime : parts_no_knowledge.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_no_knowledge.initialConf w (bridgeAlgorithm w).program h)
    (hok : parts_no_knowledge.execOk axes_no_knowledge w h e) :
    MRun w.n w.D (bridgeAlgorithm w).program.agents := by
  have hfs : IsFSync e.sched := htime
  have hnf : MobilityMatters.Common.NoFaults e := hok.1
  have hids : Function.Injective w.labels := hw.2.1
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

/-- The degree of a node in `w.G` is at most the number of nodes `w.n` (a simple graph). -/
private theorem degree_le_size (w : GraphAgentInstance) (v : Fin w.n) :
    w.G.degree v ≤ w.n := by
  let := w.hAdj
  refine ((MobilityMatters.Survey.Dispersion.GraphFacts.degree_eq_H w v).le).trans ?_
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have hf : Function.Injective (fun u : w.H.neighborSet v => u.val) :=
    fun _ _ h => Subtype.ext h
  simpa using Fintype.card_le_of_injective _ hf

/-- For a connected instance, the number of nodes is at most the number of edges plus one. -/
private theorem size_le_edges_add_one (w : GraphAgentInstance) (hc : w.H.Connected) :
    w.n ≤ instanceEdges w + 1 := by
  let := w.hAdj
  have hcard := hc.card_vert_le_card_edgeSet_add_one
  unfold instanceEdges
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at hcard
  exact hcard

/-- For a rooted start with `k = n`, every execution of the model reaches the goal `mdsAgentsHoldsAt` at some round `T ≤ 20 m + 20`. The round comes from `MRun.final`, which bounds it by `8 ∑ deg + 4 n + 8`; the black nodes are independent and dominating in `w.H`, hence a minimal dominating set, and from round `T` on every node holds one agent whose flag says whether its node is black. -/
private theorem run_holds (w : GraphAgentInstance)
    (hw : parts_no_knowledge.instanceOk axes_no_knowledge w)
    (hr : MobilityMatters.Graphs.Rooted w.start) (hkn : w.team = w.n)
    (h : (bridgeAlgorithm w).program.agents = w.team) (e : BridgeExecution w)
    (htime : parts_no_knowledge.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_no_knowledge.initialConf w (bridgeAlgorithm w).program h)
    (hok : parts_no_knowledge.execOk axes_no_knowledge w h e) :
    ∃ T ≤ 20 * instanceEdges w + 20, mdsAgentsHoldsAt (a := bridgeAlgorithm w) (w := w) e T := by
  let R := toRun w hw hr h e htime h0 hok
  obtain ⟨T, hT, hfreeze, hdec, hdistinct, hblack, hwhite⟩ := R.final (h.trans hkn)
  change T ≤ 8 * Finset.univ.sum w.G.degree + 4 * w.n + 8 at hT
  have hs : Finset.univ.sum w.G.degree ≤ 2 * instanceEdges w :=
    MobilityMatters.Survey.Dispersion.GraphFacts.sum_degree_le w
  have hn := size_le_edges_add_one w (instance_connected w hw)
  have hsur : Function.Surjective (R.pos T) :=
    fin_surjective (h.trans hkn) (fun a b hab => hdistinct a b hab)
  let S : Set (Fin w.n) := {v | ∃ i, R.pos T i = v ∧ role (R.lt T i) = .black}
  have hind : ∀ u ∈ S, ∀ v ∈ S, ¬ w.H.Adj u v := by
    rintro u ⟨a, rfl, ha⟩ v ⟨b, rfl, hb⟩ hab
    have hne : a ≠ b := fun he => hab.ne (congrArg (R.pos T) he)
    exact hblack a b hne ((port_adj w _ _).mp hab) ha hb
  have hdom : MobilityMatters.Specs.IsDominating w.H S := by
    intro v
    obtain ⟨a, rfl⟩ := hsur v
    rcases hdec a with ha | ha
    · exact Or.inl ⟨a, rfl, ha⟩
    · obtain ⟨b, hb, hcol⟩ := hwhite a ha
      have hab := (port_adj w _ _).mpr hb
      exact Or.inr ⟨R.pos T b, ⟨b, rfl, hcol⟩, hab.symm⟩
  refine ⟨T, by omega, S, independent_dominating_isMinimalDominating hind hdom, ?_⟩
  intro t ht
  constructor
  · intro v
    obtain ⟨i, hi⟩ := hsur v
    exact ⟨i, (hfreeze t ht i).1.trans hi⟩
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

/-- The memory bits of the engine algorithm on an admitted rooted instance are at most `Nat.log2 w.n + 5`. The used memories are injectively encoded by a role in `Fin 9` and an optional port below `w.n` (using `MRun.ent_valid` and `degree_le_size`), so there are at most `9 (n+1) ≤ 2^(log₂ n + 5)` of them, and the register charge is zero. The bound does not depend on `w.D`. -/
private theorem bridge_bits (w : GraphAgentInstance)
    (hw : parts_no_knowledge.instanceOk axes_no_knowledge w)
    (hr : MobilityMatters.Graphs.Rooted w.start) :
    parts_no_knowledge.instanceBits axes_no_knowledge w (bridgeAlgorithm w).program ≤
      Nat.log2 w.n + 5 := by
  classical
  let U := parts_no_knowledge.usedMemory axes_no_knowledge w (bridgeAlgorithm w).program
  have hsmall (x : ↥U) (q : Fin w.D) (hq : x.val.2.2 = some q) : q.val < w.n := by
    have hx : x.val ∈ parts_no_knowledge.usedMemory axes_no_knowledge w
        (bridgeAlgorithm w).program := x.property
    simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨h, e, t, i, ht, h0, hok, _, he⟩ := hx
    let R := toRun w hw hr h e ht h0 hok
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
  have hreg : parts_no_knowledge.registerBits axes_no_knowledge w (bridgeAlgorithm w).program
      = 0 :=
    parts_no_knowledge.registerBits_eq_zero axes_no_knowledge w (bridgeAlgorithm w).program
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

/-- **The rooted MDS program meets the bounds of [Chand2023Cover] Theorem 1** in the model: on
every admitted instance with a rooted start and `k = n`, it solves the goal, within `K m + K`
rounds, time-bounded, with at most `K log₂ n + K` bits before the identifier charge. -/
theorem mds_rooted_bridge :
    ∃ K : ℕ,
      ∀ w : GraphAgentInstance,
        parts_no_knowledge.instanceOk axes_no_knowledge w →
        MobilityMatters.Graphs.Rooted w.start → w.team = w.n →
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).Solves mdsAlg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).time mdsAlg w ≤
          K * instanceEdges w + K ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).timeBounded mdsAlg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).bits mdsAlg w ≤
          K * Nat.log2 w.n + K := by
  refine ⟨20, ?_⟩
  intro w hw hr hkn
  have h : (bridgeAlgorithm w).program.agents = w.team := Nat.max_eq_right w.hteam
  have hB : parts_no_knowledge.TimeBound axes_no_knowledge (bridgeAlgorithm w) w h
      (20 * instanceEdges w + 20) := by
    intro e ht h0 hok
    obtain ⟨T, hT, hgoal⟩ := run_holds w hw hr hkn h e ht h0 hok
    exact ⟨T, by omega, hgoal⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change parts_no_knowledge.graphTask axes_no_knowledge (bridgeAlgorithm w) w
      (fun e => mdsAgentsRead (a := bridgeAlgorithm w) (w := w) e)
    refine ⟨h, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro hn
      exact (Assumptions.Model.Communication.Local.isNone_iff.mp hn).elim
    · exact parts_no_knowledge.regBoundedOn_of_not_usesReg axes_no_knowledge w _ rfl
    · intro he
      change GraphAgentFamily.mdsAgents = .exploration at he
      cases he
    · intro he
      change GraphAgentFamily.mdsAgents = .rendezvous at he
      cases he
    · intro h' e ht h0 hok
      obtain ⟨T, _, hgoal⟩ := hB e ht h0 hok
      exact ⟨T, hgoal⟩
  · change leastTime (parts_no_knowledge.TimeBound axes_no_knowledge (bridgeAlgorithm w) w) ≤ _
    exact leastTime_le h _ hB
  · change ∃ h' : (bridgeAlgorithm w).program.agents = w.team, ∃ t,
      parts_no_knowledge.TimeBound axes_no_knowledge (bridgeAlgorithm w) w h' t
    exact ⟨h, _, hB⟩
  · change parts_no_knowledge.instanceBits axes_no_knowledge w (bridgeAlgorithm w).program ≤ _
    have hb := bridge_bits w hw hr
    omega

end MobilityMatters.Survey.MdsAgents.RootedBridge
