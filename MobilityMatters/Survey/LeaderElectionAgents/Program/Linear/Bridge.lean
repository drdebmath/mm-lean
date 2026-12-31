module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.Linear.Mem
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Bridge

@[expose] public section

/-!
# The election program in the model `model_no_knowledge`: the engine bridge (hub task 445)

The program `linProgram` keeps the record of `rule` (`Defs.lean`) as one number in the register.  Its
engine runs on an admitted instance with `k = n` (synchronous, fault-free, labels visible) are runs
`LRun` of the rule (`toLRun`), as `K24.Bridge.toKRun` does for the program of hub task 2006.  So one
agent, always the same, has the leader flag from round `440352 n` on, and a register has at most
`172032 log₂ n + 172032` bits.  The entry port of the light is never written, so the memory contents
add no bits (`mem_card`).  **Our own algorithm, not the printed one of [Chand2026MDS] or
[Kshemkalyani2025NearLinear].**

Model conventions (audits #129, #271): time is stabilisation, not termination; the engine tells a
program the degree bound `D` (this one uses it only to turn port numbers into ports); labels are in
`[0, n + n²)`.

| source | Lean name | status |
|---|---|---|
| the program; the algorithm of the model | `linProgram`, `linAlg` | DEFINED |
| the instance as a graph on numbers | `pgOf` | DEFINED |
| the engine runs are runs of the rule | `engine_step`, `others_eq_obs`, `light_inv`, `toLRun` | PROVED |
| one stable leader from `O(n)` rounds on | `run_goal` | PROVED |
| `O(log n)` bits | `reg_size`, `mem_card` | PROVED |
| **the bridge**: solves, time `≤ K n + K`, time-bounded, bits `≤ K log₂ n + K` | `linear_bridge` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.Linear.Bridge

open MobilityMatters.Formalization
open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.LeaderElectionAgents.Models
open MobilityMatters.Survey.LeaderElectionAgents.K24.Bridge (maskG)
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv mv nb_back)
open MobilityMatters.Survey.Dispersion.CoverDFS (toAct arrN key noOutput)

attribute [local irreducible] MobilityMatters.Survey.Dispersion.SyncLinearDesign.core
  MobilityMatters.Survey.Dispersion.SyncLinearDesign.encode

/-! ## The program -/

/-- The action of an optional port. -/
def optAct : Option ℕ → AgentAct ℕ
  | some p => .leave p
  | none => .stay

/-- **The program**: one internal state, one value of carried data, the record in the register. -/
noncomputable def linProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, enc {}⟩
  compute := fun D s v =>
    let out := rule v.degree (arrN D v.arrival) (key v.own, dec v.own.reg)
      (v.others.map (fun m => (key m, dec m.reg)))
    (s, ⟨⟨none, 0⟩, v.own.label, enc out.1⟩, toAct D (optAct out.2))
  output := fun _ => ⟨fun _ v => { noOutput with flag := some (dec v.own.reg).lead }⟩

/-- **The algorithm of the model** `no_knowledge`: `linProgram`, admissible because the communication
is local (the silence guard is vacuous). -/
noncomputable def linAlg : parts_no_knowledge.UniformAlgo :=
  ⟨linProgram, fun h => absurd h (by decide)⟩

/-! ## The engine runs are runs of the rule -/

/-- The program run with `k` agents, as a program of the graph-agent engine. -/
noncomputable abbrev PP (k : ℕ) := linProgram.runProgram k

/-- The relaxed executions of the engine system of `PP k` on the instance `w`. -/
noncomputable abbrev Exec (w : GraphAgentInstance) (k : ℕ) :=
  RelaxedExecution (graphAgentSystem w (PP k)) ((PP k).toAlgorithm w)

/-- The node of agent `i` at round `t`. -/
noncomputable def ePos {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) : Fin w.n := (e.conf t i).1.1

/-- The light (label, memory and register) of agent `i` at round `t`. -/
noncomputable def eLight {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) := (e.conf t i).1.2

/-- The record of agent `i` at round `t`: its register, decoded. -/
noncomputable def eRec {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) : St := dec (eLight e t i).reg

/-- The engine view of agent `i` at round `t`. -/
noncomputable def eView {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) :=
  (graphAgentSystem w (PP k)).look (e.adv t) (fun j => (e.conf t j).1) i

/-- The lights the agent `i` sees at the other agents of its node at round `t`. -/
noncomputable def eOthers {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) :=
  (collapseView (eView e t i)).others

seal rule enc dec in
/-- One active engine step of an agent that follows the program. -/
theorem engine_step {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    ePos e (t+1) i = Dispersion.UniformRotor.moveTo (maskG w.G) (ePos e t i)
      (toAct w.D (optAct (rule (w.G.degree (ePos e t i))
        (arrN w.D ((maskG w.G).rev (ePos e t i))) (key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (key m, dec m.reg)))).2)) ∧
    (eLight e (t+1) i).reg = enc (rule (w.G.degree (ePos e t i))
        (arrN w.D ((maskG w.G).rev (ePos e t i))) (key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (key m, dec m.reg)))).1 ∧
    (eLight e (t+1) i).label = (eLight e t i).label ∧
    (eLight e (t+1) i).mem.entry = none := by
  unfold RelaxedExecution.FollowsStep at hf
  unfold ePos eRec eLight
  rw [hf, Common.step]
  simp only [ha, ↓reduceIte]
  simp only [eOthers, eView, graphAgentSystem, labelledAgentSystem,
    PP, GraphUniformProgram.runProgram, GraphAgentProgram.toAlgorithm, linProgram,
    Dispersion.UniformRotor.moveTo, GraphAgentProgram.computeFixed, collapseView]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | exact True.intro | rfl

set_option backward.isDefEq.respectTransparency false in
/-- The engine view is the multiset of co-located labelled records. -/
theorem others_eq_obs {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) (lab : Fin (PP k).agents → ℕ)
    (hl : ∀ a, (eLight e t a).label = some (lab a)) :
    (eOthers e t i).map (fun m => (key m, dec m.reg)) = obs lab (ePos e t) (eRec e t) i := by
  unfold eOthers eView collapseView obs graphAgentSystem labelledAgentSystem
  dsimp only
  rw [Multiset.map_filterMap, Multiset.filterMap_map]
  rw [Finset.filter_val, ← Multiset.filterMap_eq_map, Multiset.filterMap_filter]
  congr 1
  funext a
  by_cases ha : a = i
  · simp [ha]
  · by_cases hp : ePos e t a = ePos e t i
    · change (e.conf t a).1.1 = (e.conf t i).1.1 at hp
      have hl' := hl a
      change (e.conf t a).1.2.label = some (lab a) at hl'
      simp [ha, hp, ePos, eRec, eLight, key, hl']
    · change (e.conf t a).1.1 ≠ (e.conf t i).1.1 at hp
      simp [ha, hp, ePos]

/-- The labels of the agents. -/
noncomputable def labOf (w : GraphAgentInstance) (h : (PP w.team).agents = w.team) :
    Fin (PP w.team).agents → ℕ := fun i => w.labels (Fin.cast h i)

/-- **The lights of an engine run**: the label, no entry port, and the register is the code of the
record. -/
theorem light_inv (w : GraphAgentInstance) (h : (PP w.team).agents = w.team) (e : Exec w w.team)
    (hs : ∀ t, e.sched t = Set.univ) (hnf : NoFaults e)
    (h0 : e.conf 0 = parts_no_knowledge.initialConf w (PP w.team) h) :
    ∀ t i, (eLight e t i).label = some (labOf w h i) ∧ (eLight e t i).mem.entry = none ∧
      (eLight e t i).reg = enc (eRec e t i) := by
  intro t
  induction t with
  | zero =>
    intro i
    refine ⟨?_, ?_, ?_⟩
    · show (e.conf 0 i).1.2.label = _
      rw [h0]; rfl
    · show (e.conf 0 i).1.2.mem.entry = _
      rw [h0]; rfl
    · unfold eRec eLight
      rw [h0]
      show enc ({} : St) = enc (dec (enc {}))
      rw [dec_enc]
  | succ t ih =>
    intro i
    have hstep := engine_step e t i (hnf t i) (by rw [hs t]; trivial)
    refine ⟨by rw [hstep.2.2.1]; exact (ih i).1, hstep.2.2.2, ?_⟩
    unfold eRec
    rw [hstep.2.1, dec_enc]

/-- Adjacency in the instance is adjacency by a port that exists. -/
theorem adj_iff (w : GraphAgentInstance) (u v : Fin w.n) :
    w.H.Adj u v ↔ ∃ p, p < w.G.degree u ∧ nb (maskG w.G) u p = v := by
  rw [w.compat u v]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p.val, hp, by simp [nb, maskG, hp, h]⟩
  · rintro ⟨p, hp, h⟩
    have hD : p < w.D := hp.trans_le (w.G.degree_le u)
    exact ⟨⟨p, hD⟩, hp, by simpa [nb, maskG, hp, hD] using h⟩

/-- **The graph of an instance**, on numbers. -/
def pgOf (w : GraphAgentInstance) (hc : w.H.Connected) : PG w.n where
  deg := w.G.degree
  nb := nb (maskG w.G)
  rv := rv (maskG w.G)
  nb_out v p hp := by
    unfold nb
    split_ifs
    · simp [maskG, not_lt.2 hp]
    · rfl
  nb_inj v p q hp hq h := by
    have hpD := hp.trans_le (w.G.degree_le v)
    have hqD := hq.trans_le (w.G.degree_le v)
    by_contra hne
    refine w.G.nbr_inj v ⟨p, hpD⟩ ⟨q, hqD⟩ hp hq (fun e => hne (congrArg Fin.val e)) ?_
    simpa [nb, maskG, hp, hq, hpD, hqD] using h
  rv_lt v _ hp := (nb_back (maskG w.G) v hp).2
  nb_rv v _ hp := (nb_back (maskG w.G) v hp).1
  loop v p hp h := ((adj_iff w v v).2 ⟨p, hp, h⟩).ne rfl
  conn u v := by
    obtain ⟨p⟩ := hc.preconnected u v
    induction p with
    | nil => exact .refl
    | cons ha _ ih => exact .head ((adj_iff w _ _).1 ha) ih

/-- **The engine run is a run of the rule.** -/
noncomputable def toLRun (w : GraphAgentInstance)
    (hw : parts_no_knowledge.instanceOk axes_no_knowledge w) (hkn : w.team = w.n)
    (h : (PP w.team).agents = w.team) (e : Exec w w.team)
    (hs : ∀ t, e.sched t = Set.univ) (hnf : NoFaults e)
    (h0 : e.conf 0 = parts_no_knowledge.initialConf w (PP w.team) h) :
    LRun w.n (PP w.team).agents :=
  have hstep : ∀ t i,
      let y := rule (w.G.degree (ePos e t i)) (rv (maskG w.G) (ePos e t i))
        (labOf w h i, eRec e t i) (obs (labOf w h) (ePos e t) (eRec e t) i)
      ePos e (t + 1) i = (pgOf w (hw.2.2.2.2.2.2.1 True.intro)).mv (ePos e t i) y.2 ∧
        eRec e (t + 1) i = y.1 := by
    intro t i
    have hinv := light_inv w h e hs hnf h0 t
    have hstep := engine_step e t i (hnf t i) (by rw [hs t]; trivial)
    have hl : ∀ a, (eLight e t a).label = some (labOf w h a) := fun a => (hinv a).1
    rw [others_eq_obs e t i (labOf w h) hl] at hstep
    have hk : key (eLight e t i) = labOf w h i := by simp [key, hl i]
    rw [hk] at hstep
    refine ⟨?_, ?_⟩
    · rw [hstep.1, Dispersion.IDDFSEngine.moveTo_toAct]
      show mv _ _ (optAct (rule _ (rv (maskG w.G) (ePos e t i)) _ _).2) = PG.mv _ _ _
      generalize (rule _ (rv (maskG w.G) (ePos e t i)) _ _).2 = a
      cases a <;> rfl
    · unfold eRec
      rw [hstep.2.1, dec_enc]; rfl
  { G := pgOf w (hw.2.2.2.2.2.2.1 True.intro)
    pos := ePos e
    rc := eRec e
    lab := labOf w h
    hlab := by
      intro a b hab
      have hu : Function.Injective w.labels := hw.2.1
      exact Fin.cast_injective h (hu hab)
    hlabn := by
      intro a
      have h1 := hw.2.2.1 (Fin.cast h a)
      have h2 : w.labelBound ≤ w.team ^ 2 := hw.2.2.2.2.2.2.2.2.2.2.2
      rw [← hkn]
      unfold labOf
      omega
    hkn := h.trans hkn
    hinit := by
      intro i
      show dec (e.conf 0 i).1.2.reg = {}
      rw [h0]
      exact dec_enc {}
    hpos := fun t i => (hstep t i).1
    hrc := fun t i => (hstep t i).2 }

/-- The flag of an agent is the flag of its record. -/
theorem flag_iff {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) :
    flagOf (algorithmOutput (a := linProgram.runAlgorithm k) e t i) = true ↔
      (eRec e t i).lead = true := by
  simp [flagOf, algorithmOutput, GraphUniformProgram.runAlgorithm, linProgram, eRec,
    eLight, collapseView, graphAgentSystem, labelledAgentSystem]

/-- **Every admitted run elects one leader for good** from a round `≤ 440352 n` on. -/
theorem run_goal (w : GraphAgentInstance) (hw : parts_no_knowledge.instanceOk axes_no_knowledge w)
    (hkn : w.team = w.n) (h : (PP w.team).agents = w.team)
    (e : GraphAgentExecution (linProgram.runAlgorithm w.team) w)
    (ht : parts_no_knowledge.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_no_knowledge.initialConf w (PP w.team) h)
    (hok : parts_no_knowledge.execOk axes_no_knowledge w h e) :
    ∃ T ≤ 440352 * w.n,
      leaderElectionAgentsHoldsAt (a := linProgram.runAlgorithm w.team) (w := w) e T := by
  have hs : ∀ t, e.sched t = Set.univ := ht
  obtain ⟨z, T, hT, hall⟩ := (toLRun w hw hkn h e hs hok.1 h0).elect
    (by have := w.hteam; omega)
  refine ⟨T, hT, ?_⟩
  unfold leaderElectionAgentsHoldsAt StableFrom
  exact ⟨z, fun t' ht' b => (flag_iff (w := w) (k := w.team) e t' b).trans (hall t' ht' b)⟩

/-- **Every register the agents hold has `O(log n)` bits.** -/
theorem reg_size (w : GraphAgentInstance) (hw : parts_no_knowledge.instanceOk axes_no_knowledge w)
    (hkn : w.team = w.n) (r : (PP w.team).Reg)
    (hr : r ∈ parts_no_knowledge.usedRegs axes_no_knowledge w (PP w.team)) :
    (PP w.team).regBits r ≤ 172032 * Nat.log2 w.n + 172032 := by
  obtain ⟨h, e, t, i, htime, h0, hok, _, _, hr⟩ := hr
  have hs : ∀ t, e.sched t = Set.univ := htime
  have hb := (toLRun w hw hkn h e hs hok.1 h0).reg_le t i
  have hinv := (light_inv w h e hs hok.1 h0 t i).2.2
  change Nat.size r ≤ _
  rw [← hr]
  change Nat.size (eLight e t i).reg ≤ _
  rw [hinv]
  exact hb

/-- **The memory contents**: the entry port is never written, so there is one content. -/
theorem mem_card (w : GraphAgentInstance) :
    (parts_no_knowledge.usedMemory axes_no_knowledge w (PP w.team)).card ≤ 1 := by
  classical
  have hkey : ∀ z ∈ parts_no_knowledge.usedMemory axes_no_knowledge w (PP w.team),
      z.2.2 = none := by
    intro z hz
    simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨h, e, t, i, ht, h0, hok, _, he⟩ := hz
    have hs : ∀ t, e.sched t = Set.univ := ht
    have hm := (light_inv w h e hs hok.1 h0 t i).2.1
    rw [← he]
    exact hm
  apply Finset.card_le_one.2
  intro x hx y hy
  have a1 : x.1.val < 1 := x.1.isLt
  have a2 : y.1.val < 1 := y.1.isLt
  have b1 : x.2.1.val < 1 := x.2.1.isLt
  have b2 : y.2.1.val < 1 := y.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
    ((hkey x hx).trans (hkey y hy).symm))

/-- **The engine bridge**: on every admitted instance with `k = n`, `linAlg` solves the goal of the
family (one leader for good), within `K n + K` rounds, and with `K log₂ n + K` bits (before the
identifier charge). -/
theorem linear_bridge :
    ∃ K : ℕ,
      ∀ w : GraphAgentInstance,
        parts_no_knowledge.instanceOk axes_no_knowledge w → w.team = w.n →
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).Solves linAlg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).time linAlg w ≤
          K * w.n + K ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).timeBounded linAlg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).bits linAlg w ≤
          K * Nat.log2 w.n + K := by
  refine ⟨440352, ?_⟩
  intro w hw hkn
  have h : (PP w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hB : parts_no_knowledge.TimeBound axes_no_knowledge (linProgram.runAlgorithm w.team) w h
      (440352 * w.n) := by
    intro e ht h0 hok
    obtain ⟨T, hT, hgoal⟩ := run_goal w hw hkn h e ht h0 hok
    exact ⟨T, le_trans hT (Nat.le_add_left _ _), hgoal⟩
  have hreg : parts_no_knowledge.RegBoundedOn axes_no_knowledge w (PP w.team) ∧
      parts_no_knowledge.registerBits axes_no_knowledge w (PP w.team) ≤
        172032 * Nat.log2 w.n + 172032 := by
    have hb : ∀ z ∈ (PP w.team).regBits '' parts_no_knowledge.usedRegs axes_no_knowledge w
        (PP w.team), z ≤ 172032 * Nat.log2 w.n + 172032 := by
      rintro _ ⟨r, hr, rfl⟩
      exact reg_size w hw hkn r hr
    exact ⟨⟨_, hb⟩, csSup_le' hb⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change parts_no_knowledge.graphTask axes_no_knowledge (linProgram.runAlgorithm w.team) w
      (fun e => leaderElectionAgentsRead (a := linProgram.runAlgorithm w.team) (w := w) e)
    refine ⟨h, ⟨?_, hreg.1⟩, ?_, ?_, ?_⟩
    · intro hn
      exact (Assumptions.Model.Communication.Local.isNone_iff.mp hn).elim
    · intro he
      change GraphAgentFamily.leaderElectionAgents = .exploration at he
      cases he
    · intro he
      change GraphAgentFamily.leaderElectionAgents = .rendezvous at he
      cases he
    · intro h' e ht h0 hok
      obtain ⟨T, _, hgoal⟩ := hB e ht h0 hok
      exact (leaderElectionAgentsRead_iff e).2 ⟨T, hgoal⟩
  · change leastTime (parts_no_knowledge.TimeBound axes_no_knowledge
      (linProgram.runAlgorithm w.team) w) ≤ _
    exact (leastTime_le (B := parts_no_knowledge.TimeBound axes_no_knowledge
      (linProgram.runAlgorithm w.team) w) h _ hB).trans (Nat.le_add_right _ _)
  · change ∃ h' : (linProgram.runAlgorithm w.team).program.agents = w.team, ∃ t,
      parts_no_knowledge.TimeBound axes_no_knowledge (linProgram.runAlgorithm w.team) w h' t
    exact ⟨h, _, hB⟩
  · change parts_no_knowledge.instanceBits axes_no_knowledge w (PP w.team) ≤ _
    unfold Parts.instanceBits
    change Nat.clog 2 (parts_no_knowledge.usedMemory axes_no_knowledge w (PP w.team)).card +
      parts_no_knowledge.registerBits axes_no_knowledge w (PP w.team) ≤ _
    have hc : Nat.clog 2 (parts_no_knowledge.usedMemory axes_no_knowledge w (PP w.team)).card
        ≤ 0 := Nat.clog_le_of_le_pow (by simpa using mem_card w)
    have h2 := hreg.2
    omega

end MobilityMatters.Survey.LeaderElectionAgents.Linear.Bridge
