module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Mem
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.TeamLeMinedges
public import MobilityMatters.Techniques.GraphDFS.IDDFSEngine

@[expose] public section

/-!
# The K24 program in the model `model_no_knowledge` of leader-election-agents: the engine bridge
(hub task 2006, contract item (h))

The engine runs of `k24Program` on an admitted instance with `k = n` (synchronous, fault-free,
labels visible) are runs `KRun` of its rule (`toKRun`, as `MisAgents.Program.Bridge.toDRun`
does for `disperseMIS`).  `KRun.walk_elect` (`Walk.lean`) gives the round `TE` from which exactly
one agent, always the same, carries the leader flag (`leaderElectionAgentsHoldsAt`, the
`StableFrom` reading of the model, APPROVAL #129 D1).

**Time.** `TE ≤ TC + 12 + 9 Bd`, which is linear in `∑ deg ≤ 2 m` (`GraphFacts.sum_degree_le`), in
`n ≤ m + 1` (connected, `Shared.team_le_minEdges`) and in `per (k + k²)² ≤ 400 n + 400`
(`per_sq_le`: the schedule period is `O(log n)`): `TE ≤ 20000 m + 20000` (`te_time`).

**Memory.** Every register is `enc` of the record (`light_inv`); `KRun.reg_le` and `KRun.TE_le`
(`Mem.lean`) bound it by `16 · regB n (1000 (n + 1)⁴) ≤ 40000 n (log₂ n + 1) + 40000` bits
(`reg_arith`).  The entry port of the light is never written, so the memory contents add no bits
(`mem_card`).

| source | Lean name | status |
|---|---|---|
| the engine runs are runs of the rule | `engine_step`, `others_eq_obs`, `light_inv`, `toKRun` | PROVED |
| one stable leader from `TE = O(m)` ([Kshemkalyani2024AgentLE] Thm 2: `O(m)` rounds; stabilisation, D1/D5) | `run_goal`, `te_time`, `per_sq_le` | PROVED |
| `O(n log n)` bits ([Kshemkalyani2024AgentLE] Thm 2) | `reg_size`, `reg_arith`, `mem_card` | PROVED |
| the bridge: solves, time `≤ K m + K`, time-bounded, bits `≤ K n (log₂ n + 1) + K` | `k24_bridge` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24.Bridge

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.LeaderElectionAgents.Models
open MobilityMatters.Survey.LeaderElectionAgents.K24

/-! ## Arithmetic -/

/-- `s² ≤ 2 · 2^s` (and `2 s + 1 ≤ 2 · 2^s`). -/
theorem sq_le_pow : ∀ s : ℕ, s * s ≤ 2 * 2 ^ s ∧ 2 * s + 1 ≤ 2 * 2 ^ s
  | 0 => ⟨by decide, by decide⟩
  | s + 1 => by
    obtain ⟨h1, h2⟩ := sq_le_pow s
    have e1 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    have e2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    have e3 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    constructor <;> omega

/-- The period of the schedule in terms of the bit size of the label. -/
theorem per_le_size (x : ℕ) : per x ≤ 4 * (Nat.size x + 1) := by
  show 2 * 2 ^ Nat.size (Nat.size x + 1) ≤ 4 * (Nat.size x + 1)
  have := pow_size_le (y := Nat.size x + 1) (by omega)
  omega

/-- `n < 2 ^ (log₂ n + 1)`. -/
theorem lt_pow_log2 (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) _

/-- **The square of the schedule period is `O(n)`**, for the label bound `n + n²`. -/
theorem per_sq_le (n : ℕ) : per (n + n ^ 2) * per (n + n ^ 2) ≤ 400 * n + 400 := by
  have hlt := lt_pow_log2 n
  have hsz : Nat.size (n + n ^ 2) ≤ 2 * (Nat.log2 n + 1) := by
    apply Nat.size_le.mpr
    have h1 : (n + 1) * (n + 1) ≤ 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) :=
      Nat.mul_le_mul hlt hlt
    have h2 : 2 ^ (2 * (Nat.log2 n + 1)) = 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) := by
      ring
    have h3 : (n + 1) * (n + 1) = n + n ^ 2 + n + 1 := by ring
    omega
  have hp := per_le_size (n + n ^ 2)
  have hp' : per (n + n ^ 2) ≤ 4 * (2 * Nat.log2 n + 3) := by omega
  have hpp := Nat.mul_le_mul hp' hp'
  have hLL : Nat.log2 n * Nat.log2 n ≤ 2 * n ∧ Nat.log2 n ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have hz : Nat.log2 n = 0 := by rw [h0]; exact Nat.log2_zero
      rw [hz]
      omega
    · have h2L : 2 ^ Nat.log2 n ≤ n := by
        rw [Nat.log2_eq_log_two]
        exact Nat.pow_log_le_self 2 (by omega)
      have hs := (sq_le_pow (Nat.log2 n)).1
      have := Nat.lt_two_pow_self (n := Nat.log2 n)
      constructor <;> omega
  have e : (4 * (2 * Nat.log2 n + 3)) * (4 * (2 * Nat.log2 n + 3)) =
      64 * (Nat.log2 n * Nat.log2 n) + 192 * Nat.log2 n + 144 := by ring
  omega

/-- **The election time is `O(m)`.** -/
theorem te_time {n D k : ℕ} (R : KRun n D k) (m : ℕ) (hs : ∑ v, R.G.degree v ≤ 2 * m)
    (hnm : n ≤ m + 1) : R.TC + 12 + 9 * R.Bd ≤ 20000 * m + 20000 := by
  have hk := R.hkn
  have hBd : R.Bd = 2 * (∑ v, R.G.degree v + n + 1) := by
    show 2 * (∑ v, (R.G.degree v + 1) + 1) = _
    rw [Finset.sum_add_distrib]
    simp
  have hTC : R.TC = R.TS + 24 * (∑ v, R.G.degree v) +
      18 * (per (k + k ^ 2) * per (k + k ^ 2)) + 4 := rfl
  have hTS : R.TS = R.TD + 3 * (∑ v, R.G.degree v) + 4 := rfl
  have hTD : R.TD = 3 * (3 + 4 * (∑ v, R.G.degree v + k + 1)) := rfl
  have hpk : per (k + k ^ 2) * per (k + k ^ 2) = per (n + n ^ 2) * per (n + n ^ 2) := by
    rw [hk]
  have hpp := per_sq_le n
  omega

/-- A larger round bound gives a larger register bound. -/
theorem regB_mono {n T T' : ℕ} (h : T ≤ T') : regB n T ≤ regB n T' := by
  unfold regB
  have h1 : Nat.size (T + n + (n + n ^ 2) + 2) ≤ Nat.size (T' + n + (n + n ^ 2) + 2) :=
    Nat.size_le_size (by omega)
  have h2 := Nat.mul_le_mul_left (n + 2) (Nat.add_le_add_right h1 1)
  omega

/-- **The register bound in the form `O(n log n)`.** -/
theorem reg_arith (n : ℕ) :
    16 * regB n (1000 * (n + 1) ^ 4) ≤ 40000 * (n * (Nat.log2 n + 1)) + 40000 := by
  unfold regB
  have hlt := lt_pow_log2 n
  have h4 : (n + 1) ^ 4 ≤ (2 ^ (Nat.log2 n + 1)) ^ 4 :=
    Nat.pow_le_pow_left (show n + 1 ≤ 2 ^ (Nat.log2 n + 1) by omega) 4
  have hq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have hq4 : (n + 1) ^ 4 = (n + 1) ^ 2 * (n + 1) ^ 2 := by ring
  have hq0 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hq2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := by
    rw [hq4]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hpow : 2 ^ (4 * (Nat.log2 n + 1) + 10) = 1024 * (2 ^ (Nat.log2 n + 1)) ^ 4 := by ring
  have hS : Nat.size (1000 * (n + 1) ^ 4 + n + (n + n ^ 2) + 2) ≤ 4 * (Nat.log2 n + 1) + 10 := by
    apply Nat.size_le.mpr
    omega
  have hm : (n + 2) * (Nat.size (1000 * (n + 1) ^ 4 + n + (n + n ^ 2) + 2) + 1) ≤
      (n + 2) * (4 * (Nat.log2 n + 1) + 11) := Nat.mul_le_mul_left _ (by omega)
  have e1 : (n + 2) * (4 * (Nat.log2 n + 1) + 11) =
      4 * (n * Nat.log2 n) + 15 * n + 8 * Nat.log2 n + 30 := by ring
  have e2 : n * (Nat.log2 n + 1) = n * Nat.log2 n + n := by ring
  have hL : Nat.log2 n ≤ n * (Nat.log2 n + 1) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have : Nat.log2 n = 0 := by rw [h0]; exact Nat.log2_zero
      omega
    · have := Nat.le_mul_of_pos_left (Nat.log2 n + 1) h0
      omega
  omega

/-! ## The engine runs are runs of the rule -/

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The program `k24Program` run with `k` agents, as a program of the graph-agent engine. -/
noncomputable abbrev PP (k : ℕ) := k24Program.runProgram k

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The relaxed executions of the engine system of the program `PP k` on the instance `w`. -/
noncomputable abbrev Exec (w : GraphAgentInstance) (k : ℕ) :=
  RelaxedExecution (graphAgentSystem w (PP k)) ((PP k).toAlgorithm w)

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The node of agent `i` at round `t` of the execution `e`. -/
noncomputable def ePos {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) : Fin w.n := (e.conf t i).1.1

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The light (label, memory and register) of agent `i` at round `t` of the execution `e`. -/
noncomputable def eLight {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) := (e.conf t i).1.2

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The record of agent `i` at round `t` of `e`: the decoding of the register of its light. -/
noncomputable def eRec {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) : St := K24.dec (eLight e t i).reg

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The engine view of agent `i` at round `t` of `e`. -/
noncomputable def eView {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) :=
  (graphAgentSystem w (PP k)).look (e.adv t) (fun j => (e.conf t j).1) i

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The lights the agent `i` sees at the other agents of its node at round `t`. -/
noncomputable def eOthers {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) :=
  (collapseView (eView e t i)).others

open MobilityMatters.Graphs.AgentsRound in
/-- The port graph `G` with its invalid ports masked: leaving through a port `p ≥ degree v` stays
at `v`, and the arrival port read at such a port is `p` itself.  This is the graph the engine
moves on (`agentSystem`, engine finding of hub task #2389), so an engine run is a run of the rule
on `maskG G`. -/
def maskG {V : Type*} {D : ℕ} (G : PortGraph V D) : PortGraph V D where
  degree := G.degree
  degree_le := G.degree_le
  nbr v p := if p.val < G.degree v then G.nbr v p else v
  nbr_inj v p q hp hq hpq := by simpa [hp, hq] using G.nbr_inj v p q hp hq hpq
  rev v p := if p.val < G.degree v then G.rev v p else p
  rev_valid v p hp := by simpa [hp] using G.rev_valid v p hp
  rev_spec v p hp := by simp [hp, G.rev_valid v p hp, G.rev_spec v p hp]

/-- Adjacency in `w.H` is port adjacency in the masked graph `maskG w.G` (masking changes no
valid port). -/
private theorem compat_mask (w : GraphAgentInstance) (u v : Fin w.n) :
    w.H.Adj u v ↔ Dispersion.UniformRotor.PAdj (maskG w.G) u v := by
  rw [w.compat u v]
  exact exists_congr fun p => and_congr_right fun hp => by simp [maskG, hp]

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- One active engine step of an agent that follows the program. -/
theorem engine_step {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    ePos e (t+1) i = Dispersion.UniformRotor.moveTo (maskG w.G) (ePos e t i)
      (Dispersion.CoverDFS.toAct w.D (K24.rule (w.G.degree (ePos e t i))
        (Dispersion.CoverDFS.arrN w.D ((maskG w.G).rev (ePos e t i)))
        (Dispersion.CoverDFS.key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (Dispersion.CoverDFS.key m, K24.dec m.reg)))).2) ∧
    (eLight e (t+1) i).reg = K24.enc (K24.rule (w.G.degree (ePos e t i))
        (Dispersion.CoverDFS.arrN w.D ((maskG w.G).rev (ePos e t i)))
        (Dispersion.CoverDFS.key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (Dispersion.CoverDFS.key m, K24.dec m.reg)))).1 ∧
    (eLight e (t+1) i).label = (eLight e t i).label ∧
    (eLight e (t+1) i).mem.entry = none := by
  unfold RelaxedExecution.FollowsStep at hf
  unfold ePos eRec eLight
  rw [hf, Common.step]
  simp only [ha, ↓reduceIte]
  simp only [eOthers, eView, graphAgentSystem, labelledAgentSystem,
    PP, GraphUniformProgram.runProgram, GraphAgentProgram.toAlgorithm, k24Program,
    Dispersion.UniformRotor.moveTo, GraphAgentProgram.computeFixed, collapseView]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> trivial

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
set_option backward.isDefEq.respectTransparency false in
/-- The engine view is the multiset of co-located labelled records. -/
theorem others_eq_obs {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) (lab : Fin (PP k).agents → ℕ)
    (hl : ∀ a, (eLight e t a).label = some (lab a)) :
    (eOthers e t i).map (fun m => (Dispersion.CoverDFS.key m, K24.dec m.reg)) =
      kobs lab (ePos e t) (eRec e t) i := by
  unfold eOthers eView collapseView kobs graphAgentSystem labelledAgentSystem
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
      simp [ha, hp, ePos, eRec, eLight, Dispersion.CoverDFS.key, hl']
    · change (e.conf t a).1.1 ≠ (e.conf t i).1.1 at hp
      simp [ha, hp, ePos]

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The labels of the agents. -/
noncomputable def labOf (w : GraphAgentInstance) (h : (PP w.team).agents = w.team) :
    Fin (PP w.team).agents → ℕ := fun i => w.labels (Fin.cast h i)

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **The lights of an engine run**: the label, no entry port, and the register is the code of
the record. -/
theorem light_inv (w : GraphAgentInstance) (h : (PP w.team).agents = w.team) (e : Exec w w.team)
    (hs : ∀ t, e.sched t = Set.univ) (hnf : NoFaults e)
    (h0 : e.conf 0 = parts_no_knowledge.initialConf w (PP w.team) h) :
    ∀ t i, (eLight e t i).label = some (labOf w h i) ∧ (eLight e t i).mem.entry = none ∧
      (eLight e t i).reg = K24.enc (eRec e t i) := by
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
      show K24.enc ({} : St) = K24.enc (K24.dec (K24.enc {}))
      rw [dec_enc]
  | succ t ih =>
    intro i
    have hstep := engine_step e t i (hnf t i) (by rw [hs t]; trivial)
    refine ⟨by rw [hstep.2.2.1]; exact (ih i).1, hstep.2.2.2, ?_⟩
    unfold eRec
    rw [hstep.2.1, dec_enc]

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **The engine run is a `KRun`.** -/
noncomputable def toKRun (w : GraphAgentInstance)
    (hw : parts_no_knowledge.instanceOk axes_no_knowledge w) (hkn : w.team = w.n)
    (h : (PP w.team).agents = w.team) (e : Exec w w.team)
    (hs : ∀ t, e.sched t = Set.univ) (hnf : NoFaults e)
    (h0 : e.conf 0 = parts_no_knowledge.initialConf w (PP w.team) h) :
    KRun w.n w.D (PP w.team).agents where
  G := maskG w.G
  pos := ePos e
  rc := eRec e
  lab := labOf w h
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := hw.2.1
    exact Fin.cast_injective h (hu hab)
  hlabk := by
    intro a
    have h1 := hw.2.2.1 (Fin.cast h a)
    have h2 : w.labelBound ≤ w.team ^ 2 := hw.2.2.2.2.2.2.2.2.2.2.2
    rw [h]
    unfold labOf
    omega
  hstep := by
    intro t i
    have hinv := light_inv w h e hs hnf h0 t
    have hstep := engine_step e t i (hnf t i) (by rw [hs t]; trivial)
    have hl : ∀ a, (eLight e t a).label = some (labOf w h a) := fun a => (hinv a).1
    rw [others_eq_obs e t i (labOf w h) hl] at hstep
    have hk : Dispersion.CoverDFS.key (eLight e t i) = labOf w h i := by
      simp [Dispersion.CoverDFS.key, hl i]
    rw [hk] at hstep
    refine ⟨?_, ?_⟩
    · rw [hstep.1, Dispersion.IDDFSEngine.moveTo_toAct]; rfl
    · show eRec e (t + 1) i = _
      unfold eRec; rw [hstep.2.1, dec_enc]; rfl
  hinit := by
    intro i
    show K24.dec (e.conf 0 i).1.2.reg = {}
    rw [h0]
    exact dec_enc {}
  hloop := by
    intro v q hq heq
    have hqD : q < w.D := lt_of_lt_of_le hq (w.G.degree_le v)
    rw [Dispersion.IDDFS.nb, dite_eq_left_of_eq_true (eq_true hqD)] at heq
    have hadj : w.H.Adj v v := (compat_mask w v v).2 ⟨⟨q, hqD⟩, hq, heq⟩
    exact hadj.ne rfl
  hkn := h.trans hkn
  hconn := by
    intro u v
    obtain ⟨p⟩ := (hw.2.2.2.2.2.2.1 True.intro).preconnected u v
    induction p with
    | nil => exact .refl
    | cons ha _ ih => exact .head ((compat_mask w _ _).1 ha) ih

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The flag of an agent says whether its record is the leader's. -/
theorem flag_iff {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ)
    (i : Fin (PP k).agents) :
    flagOf (algorithmOutput (a := k24Program.runAlgorithm k) e t i) = true ↔
      (eRec e t i).sts = .lead := by
  simp [flagOf, algorithmOutput, GraphUniformProgram.runAlgorithm, k24Program, outOf, eRec,
    eLight, collapseView, graphAgentSystem, labelledAgentSystem]

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **Every admitted run elects one leader for good** from a round `≤ 20000 m + 20000`. -/
theorem run_goal (w : GraphAgentInstance) (hw : parts_no_knowledge.instanceOk axes_no_knowledge w)
    (hkn : w.team = w.n) (h : (PP w.team).agents = w.team)
    (e : GraphAgentExecution (k24Program.runAlgorithm w.team) w)
    (ht : parts_no_knowledge.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_no_knowledge.initialConf w (PP w.team) h)
    (hok : parts_no_knowledge.execOk axes_no_knowledge w h e) :
    ∃ T ≤ 20000 * instanceEdges w + 20000,
      leaderElectionAgentsHoldsAt (a := k24Program.runAlgorithm w.team) (w := w) e T := by
  have hs : ∀ t, e.sched t = Set.univ := ht
  let R := toKRun w hw hkn h e hs hok.1 h0
  have hc : w.H.Connected := hw.2.2.2.2.2.2.1 True.intro
  obtain ⟨v⟩ := hc.nonempty
  have hv := v.pos
  have a0 : Fin (PP w.team).agents := ⟨0, by omega⟩
  obtain ⟨Ws, TE, hTE, hall⟩ := R.walk_elect a0
  have hsum : ∑ u, R.G.degree u ≤ 2 * instanceEdges w :=
    Dispersion.GraphFacts.sum_degree_le w
  have hnm : w.n ≤ instanceEdges w + 1 := by
    have := Dispersion.Shared.team_le_minEdges w hc (le_of_eq hkn)
    have := min_le_left (instanceEdges w) (w.team * w.D)
    omega
  have htime := te_time R (instanceEdges w) hsum hnm
  refine ⟨TE, by omega, ?_⟩
  unfold leaderElectionAgentsHoldsAt StableFrom
  refine ⟨Ws, fun t' ht' b => ?_⟩
  refine (flag_iff (w := w) (k := w.team) e t' b).trans ?_
  change (R.rc t' b).sts = .lead ↔ b = Ws
  by_cases hb : b = Ws
  · subst hb
    simp [(hall t' ht').1]
  · rw [(hall t' ht').2 b hb]
    simp [hb]

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **Every register the agents hold has `O(n log n)` bits.** -/
theorem reg_size (w : GraphAgentInstance) (hw : parts_no_knowledge.instanceOk axes_no_knowledge w)
    (hkn : w.team = w.n) (r : (PP w.team).Reg)
    (hr : r ∈ parts_no_knowledge.usedRegs axes_no_knowledge w (PP w.team)) :
    (PP w.team).regBits r ≤ 16 * regB w.n (1000 * (w.n + 1) ^ 4) := by
  obtain ⟨h, e, t, i, htime, h0, hok, _, _, hr⟩ := hr
  have hs : ∀ t, e.sched t = Set.univ := htime
  have hnf : NoFaults e := hok.1
  let R := toKRun w hw hkn h e hs hnf h0
  have hb := R.reg_le t i
  have hm := regB_mono (n := w.n) R.TE_le
  have hinv := (light_inv w h e hs hnf h0 t i).2.2
  change Nat.size r ≤ _
  rw [← hr]
  change Nat.size (eLight e t i).reg ≤ _
  rw [hinv]
  change Nat.size (K24.enc (R.rc t i)) ≤ _
  omega

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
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

/-- **The engine bridge**: on every admitted instance with `k = n`, `k24Alg` solves the goal of
the family (one leader for good), within `K m + K` rounds, and with `K n (log₂ n + 1) + K` bits
(the `composeU` measure, before the identifier charge). -/
theorem k24_bridge :
    ∃ K : ℕ,
      ∀ w : GraphAgentInstance,
        parts_no_knowledge.instanceOk axes_no_knowledge w → w.team = w.n →
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).Solves k24Alg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).time k24Alg w ≤
          K * instanceEdges w + K ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).timeBounded k24Alg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).bits k24Alg w ≤
          K * (w.n * (Nat.log2 w.n + 1)) + K := by
  refine ⟨40000, ?_⟩
  intro w hw hkn
  have h : (PP w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hB : parts_no_knowledge.TimeBound axes_no_knowledge (k24Program.runAlgorithm w.team) w h
      (20000 * instanceEdges w + 20000) := by
    intro e ht h0 hok
    obtain ⟨T, hT, hgoal⟩ := run_goal w hw hkn h e ht h0 hok
    exact ⟨T, le_trans hT (Nat.le_add_left _ _), hgoal⟩
  have hreg : parts_no_knowledge.RegBoundedOn axes_no_knowledge w (PP w.team) ∧
      parts_no_knowledge.registerBits axes_no_knowledge w (PP w.team) ≤
        16 * regB w.n (1000 * (w.n + 1) ^ 4) := by
    have hb : ∀ z ∈ (PP w.team).regBits '' parts_no_knowledge.usedRegs axes_no_knowledge w
        (PP w.team), z ≤ 16 * regB w.n (1000 * (w.n + 1) ^ 4) := by
      rintro _ ⟨r, hr, rfl⟩
      exact reg_size w hw hkn r hr
    exact ⟨⟨_, hb⟩, csSup_le' hb⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change parts_no_knowledge.graphTask axes_no_knowledge (k24Program.runAlgorithm w.team) w
      (fun e => leaderElectionAgentsRead (a := k24Program.runAlgorithm w.team) (w := w) e)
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
      (k24Program.runAlgorithm w.team) w) ≤ _
    have := leastTime_le (B := parts_no_knowledge.TimeBound axes_no_knowledge
      (k24Program.runAlgorithm w.team) w) h _ hB
    omega
  · change ∃ h' : (k24Program.runAlgorithm w.team).program.agents = w.team, ∃ t,
      parts_no_knowledge.TimeBound axes_no_knowledge (k24Program.runAlgorithm w.team) w h' t
    exact ⟨h, _, hB⟩
  · change parts_no_knowledge.instanceBits axes_no_knowledge w (PP w.team) ≤ _
    unfold Parts.instanceBits
    change Nat.clog 2 (parts_no_knowledge.usedMemory axes_no_knowledge w (PP w.team)).card +
      parts_no_knowledge.registerBits axes_no_knowledge w (PP w.team) ≤ _
    have hc : Nat.clog 2 (parts_no_knowledge.usedMemory axes_no_knowledge w (PP w.team)).card
        ≤ 0 := Nat.clog_le_of_le_pow (by simpa using mem_card w)
    have h1 := reg_arith w.n
    have h2 := hreg.2
    omega

end MobilityMatters.Survey.LeaderElectionAgents.K24.Bridge
