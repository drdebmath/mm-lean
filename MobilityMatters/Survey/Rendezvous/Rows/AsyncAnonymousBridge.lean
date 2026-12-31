module

public import MobilityMatters.Survey.Rendezvous.Models.AsyncAnonymous
public import MobilityMatters.Survey.Rendezvous.Rows.AsyncAnonymousRouteDefs
public import Mathlib.Logic.Equiv.List

@[expose] public section

/-!
# Engine bridge: a universal strategy gives the row

STUB of a piece of hub task #2390 ([Guilbault2011Asynchronous] Thm 1 sufficiency at
`model_async_anonymous`). Statements fixed; status table filled in by the claimant.

Hub task #3161.  The program `bridgeProgram σ` (two agents, one state, one data state, a
register) keeps the code (`Encodable.encode`) of the history of its observations
`(degree, entry port)` in its register, takes in every activation the port `σ h` modulo the
degree, and writes the entry port of the node it moves to (`arrival`) into its light; it never
reads the co-located agents (`Silent`).  By induction on the rounds (`bridge_inv`) every agent
stands at its solo run (`soloPos`) read at its number of activations (`actCount`), which is a
`Progress` under the fair scheduler (`actCount_progress`).  The instance gives `PortConnected`
(`H` connected and `compat`) and `NoLoops` (`H` simple), and `StartsFeasible` gives the condition
of Theorem 1 at the two starts; a universal strategy then yields a D1 meeting (node or swap).
The admitted witness is the two-node path (a palindrome joins its ends).

| Source | Lean name | Status |
|---|---|---|
| [Guilbault2011Asynchronous] Thm 1 sufficiency (p.431), engine half: a universal route strategy, run with its history in the register, solves every admitted feasible two-agent instance of `model_async_anonymous` | `feasible_claimOn_of_universal` | PROVED (CONDITIONAL: on the hypothesis `Universal σ`, supplied by `exists_universal`) |
| the program's run is the solo run at the activation count | `bridge_inv`, `bridge_step` | PROVED |
| fair activation counts are `Progress` | `actCount_progress` | PROVED |
| connected simple instances give `PortConnected`, `NoLoops` | `portConnected_of`, `noLoops_of` | PROVED |

Import closure: 57 files (budget 60).  Memory and time are `Bound.finite` (no numeric
condition); traversal cost NOT STATED, as in the model.
-/

namespace MobilityMatters.Survey.Rendezvous.AsyncAnonymousRoutes

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Graphs.AgentsRound in
/-- The observation `(degree, entry port)` of a snapshot. -/
def bridgeObs {ι P W E : Type*} {D : ℕ} (v : AgentSnap ι (GraphAgentMem 1 D ℕ) P W E) : ℕ × ℕ :=
  (v.degree, (v.own.mem.entry.map Fin.val).getD 0)

open MobilityMatters.Graphs.AgentsRound in
/-- The history of a snapshot: the decoded register followed by the current observation. -/
def bridgeHist {ι P W E : Type*} {D : ℕ} (v : AgentSnap ι (GraphAgentMem 1 D ℕ) P W E) :
    List (ℕ × ℕ) :=
  ((Encodable.decode (v.own.reg : ℕ) : Option (List (ℕ × ℕ))).getD []) ++ [bridgeObs v]

open MobilityMatters.Graphs.AgentsRound in
/-- The program of a route strategy. -/
def bridgeProgram (σ : Strategy) : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := by decide
  dataStates := 1
  hdata := by decide
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (Encodable.encode ([] : List (ℕ × ℕ)) : ℕ)⟩
  compute := fun D s v =>
    if hd : 0 < v.degree ∧ σ (bridgeHist v) % v.degree < D then
      (s, ⟨⟨some (v.arrival ⟨σ (bridgeHist v) % v.degree, hd.2⟩), v.own.mem.data⟩, v.own.label,
        (Encodable.encode (bridgeHist v) : ℕ)⟩, .leave ⟨σ (bridgeHist v) % v.degree, hd.2⟩)
    else
      (s, ⟨⟨none, v.own.mem.data⟩, v.own.label, (Encodable.encode (bridgeHist v) : ℕ)⟩, .stay)

/-- The program of a route strategy is silent: its `compute` uses the degree, the arrival ports
and the agent's own light, but not the memories of the co-located agents. So forgetting them
does not change the result, by definition. It is the silence condition of the row in
`feasible_claimOn_of_universal`. -/
theorem bridgeProgram_silent (σ : Strategy) : (bridgeProgram σ).Silent := fun _ _ _ => rfl

/-- The algorithm of a route strategy: `bridgeProgram σ` with an output channel that produces
nothing (all four components are `none`). -/
def bridgeAlgorithm (σ : Strategy) : GraphAgentAlgorithm where
  program := bridgeProgram σ
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The number of activations of `i` before round `t`. -/
noncomputable def actCount {ι : Type*} (S : ℕ → Set ι) (i : ι) : ℕ → ℕ
  | 0 => 0
  | t + 1 => actCount S i t + (by classical exact if i ∈ S t then 1 else 0)

/-- If `i` is activated in round `t` (`h`), its activation count grows by one in that round. -/
theorem actCount_succ_of_mem {ι : Type*} {S : ℕ → Set ι} {i : ι} {t : ℕ} (h : i ∈ S t) :
    actCount S i (t + 1) = actCount S i t + 1 := by
  simp [actCount, h]

/-- If `i` is not activated in round `t` (`h`), its activation count stays the same. -/
theorem actCount_succ_of_not_mem {ι : Type*} {S : ℕ → Set ι} {i : ι} {t : ℕ} (h : i ∉ S t) :
    actCount S i (t + 1) = actCount S i t := by
  simp [actCount, h]

/-- If `i` is activated at or after every round `T` (`hf`, fairness towards `i`), its activation
count is a `Progress`: it starts at `0`, grows by `0` or `1` in every round, and is unbounded. The
last part is by induction on the bound `K`: after a round with count at least `K`, the next
activation makes it at least `K + 1`. In `feasible_claimOn_of_universal` it lets the universal
strategy be applied to the two activation counts. -/
theorem actCount_progress {ι : Type*} {S : ℕ → Set ι} {i : ι}
    (hf : ∀ T, ∃ t, T ≤ t ∧ i ∈ S t) : Progress (actCount S i) := by
  classical
  have hs : Steps (actCount S i) := by
    intro t
    by_cases h : i ∈ S t
    · exact Or.inr (actCount_succ_of_mem h)
    · exact Or.inl (actCount_succ_of_not_mem h)
  refine ⟨rfl, hs, fun K => ?_⟩
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', htt', hi⟩ := hf t
    refine ⟨t' + 1, ?_⟩
    rw [actCount_succ_of_mem hi]
    have := hs.monotone htt'
    omega

/-- At a node with at least one port (`h`), a move by `p` goes through the port `p` modulo the
degree: it gives the neighbour behind it and the port by which that neighbour is entered. Used in
the first case of `bridge_step`. -/
theorem stepNode_of_pos {V : Type*} {D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph V D)
    (x : V) (p : ℕ) (h : 0 < G.degree x) :
    stepNode G x p = (G.nbr x ⟨p % G.degree x, lt_of_lt_of_le (Nat.mod_lt p h) (G.degree_le x)⟩,
      (G.rev x ⟨p % G.degree x, lt_of_lt_of_le (Nat.mod_lt p h) (G.degree_le x)⟩).val) := by
  simp [stepNode, portAt, h]

/-- At a node without ports (`h`), a move stays at the node, with entry port `0`. Used in the
second case of `bridge_step`. -/
theorem stepNode_of_zero {V : Type*} {D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph V D)
    (x : V) (p : ℕ) (h : G.degree x = 0) : stepNode G x p = (x, 0) := by
  simp [stepNode, portAt, h]

open MobilityMatters.Graphs.AgentsRound in
/-- What the program computes at a node with ports. Here `R` is the history of the snapshot
(`hH`), `d > 0` its degree (`hd`, `h0`), and the port `σ R % d` is below `D` (`hD`; in
`bridge_step` this follows from `degree_le`). The agent leaves by this port, writes the matching
arrival port and the code of `R` into its light, and keeps its state, data and label. -/
theorem bridge_compute_pos (σ : Strategy) (D : ℕ) (s : Fin 1)
    (v : AgentSnap (Fin 2) (GraphAgentMem 1 D ℕ) (Fin D) ℕ ℕ) (R : List (ℕ × ℕ)) (d : ℕ)
    (hH : bridgeHist v = R) (hd : v.degree = d) (h0 : 0 < d) (hD : σ R % d < D) :
    (bridgeProgram σ).compute D s v =
      (s, ⟨⟨some (v.arrival ⟨σ R % d, hD⟩), v.own.mem.data⟩, v.own.label, (Encodable.encode R : ℕ)⟩,
        .leave ⟨σ R % d, hD⟩) := by
  subst hH hd
  exact dite_eq_left ⟨h0, hD⟩

open MobilityMatters.Graphs.AgentsRound in
/-- What the program computes at a node without ports (`hd`), where `R` is the history of the
snapshot (`hH`): the agent stays, erases its entry port, writes the code of `R` into its register,
and keeps its state, data and label. -/
theorem bridge_compute_zero (σ : Strategy) (D : ℕ) (s : Fin 1)
    (v : AgentSnap (Fin 2) (GraphAgentMem 1 D ℕ) (Fin D) ℕ ℕ) (R : List (ℕ × ℕ))
    (hH : bridgeHist v = R) (hd : v.degree = 0) :
    (bridgeProgram σ).compute D s v =
      (s, ⟨⟨none, v.own.mem.data⟩, v.own.label, (Encodable.encode R : ℕ)⟩, .stay) := by
  subst hH
  exact dite_eq_right (fun h => by omega)

/-- One active step of the program: the solo run's step. -/
theorem bridge_step (σ : Strategy) (w : GraphAgentInstance)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem w (bridgeProgram σ))
      (bridgeProgram σ).stateType)
    (act : Set (Fin 2)) (adv : (graphAgentSystem w (bridgeProgram σ)).Adv) (i : Fin 2)
    (hi : i ∈ act) (L : List (ℕ × ℕ)) (hreg : ((c i).1.2.reg : ℕ) = Encodable.encode L) :
    let x : Fin w.n := (c i).1.1
    let R := L ++ [(w.G.degree x, ((c i).1.2.mem.entry.map Fin.val).getD 0)]
    let c' := MobilityMatters.Common.step (graphAgentSystem w (bridgeProgram σ))
      ((bridgeProgram σ).toAlgorithm w) act adv c
    ((c' i).1.1 : Fin w.n) = (stepNode w.G x (σ R)).1 ∧
      ((c' i).1.2.reg : ℕ) = Encodable.encode R ∧
      (((c' i).1.2.mem.entry.map Fin.val).getD 0) = (stepNode w.G x (σ R)).2 := by
  intro x R c'
  have hp := MobilityMatters.Common.step_active_position (graphAgentSystem w (bridgeProgram σ))
    ((bridgeProgram σ).toAlgorithm w) act adv c hi
  have hl := MobilityMatters.Common.step_active_light (graphAgentSystem w (bridgeProgram σ))
    ((bridgeProgram σ).toAlgorithm w) act adv c hi
  have hown : ((graphAgentSystem w (bridgeProgram σ)).look adv (fun j => (c j).1) i).own =
      (c i).1.2 := rfl
  have hdeg : ((graphAgentSystem w (bridgeProgram σ)).look adv (fun j => (c j).1) i).degree =
      w.G.degree x := rfl
  have hh : bridgeHist ((graphAgentSystem w (bridgeProgram σ)).look adv (fun j => (c j).1) i) = R := by
    unfold bridgeHist bridgeObs
    rw [hown, hdeg, hreg, Encodable.encodek]
    rfl
  by_cases hd : 0 < w.G.degree x
  · have hD : σ R % w.G.degree x < w.D := lt_of_lt_of_le (Nat.mod_lt _ hd) (w.G.degree_le x)
    have hc := bridge_compute_pos σ w.D (c i).2
      ((graphAgentSystem w (bridgeProgram σ)).look adv (fun j => (c j).1) i) R _ hh hdeg hd hD
    rw [stepNode_of_pos w.G x _ hd]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (c' i).1.1 = _ from hp]
      show (graphAgentSystem w (bridgeProgram σ)).move adv (fun j => (c j).1) i
        ((bridgeProgram σ).compute w.D (c i).2
          ((graphAgentSystem w (bridgeProgram σ)).look adv (fun j => (c j).1) i)).2.2 = _
      rw [hc]
      exact ite_eq_left (Nat.mod_lt _ hd)
    · rw [show (c' i).1.2 = _ from hl]
      show ((bridgeProgram σ).compute w.D (c i).2
          ((graphAgentSystem w (bridgeProgram σ)).look adv (fun j => (c j).1) i)).2.1.reg = _
      rw [hc]
    · rw [show (c' i).1.2 = _ from hl]
      show (((bridgeProgram σ).compute w.D (c i).2
          ((graphAgentSystem w (bridgeProgram σ)).look adv (fun j => (c j).1) i)).2.1.mem.entry.map
            Fin.val).getD 0 = _
      rw [hc]
      exact congrArg Fin.val (ite_eq_left (Nat.mod_lt _ hd))
  · have h0 : w.G.degree x = 0 := by omega
    have hc := bridge_compute_zero σ w.D (c i).2
      ((graphAgentSystem w (bridgeProgram σ)).look adv (fun j => (c j).1) i) R hh (hdeg.trans h0)
    rw [stepNode_of_zero w.G x _ h0]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (c' i).1.1 = _ from hp]
      show (graphAgentSystem w (bridgeProgram σ)).move adv (fun j => (c j).1) i
        ((bridgeProgram σ).compute w.D (c i).2
          ((graphAgentSystem w (bridgeProgram σ)).look adv (fun j => (c j).1) i)).2.2 = _
      rw [hc]
      rfl
    · rw [show (c' i).1.2 = _ from hl]
      show ((bridgeProgram σ).compute w.D (c i).2
          ((graphAgentSystem w (bridgeProgram σ)).look adv (fun j => (c j).1) i)).2.1.reg = _
      rw [hc]
    · rw [show (c' i).1.2 = _ from hl]
      show (((bridgeProgram σ).compute w.D (c i).2
          ((graphAgentSystem w (bridgeProgram σ)).look adv (fun j => (c j).1) i)).2.1.mem.entry.map
            Fin.val).getD 0 = _
      rw [hc]
      rfl

/-- **The invariant**: each agent stands where its solo run is after as many moves as it had
activations, and its register holds the history of its observations before the current node. -/
theorem bridge_inv (σ : Strategy) (w : GraphAgentInstance)
    (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w (bridgeProgram σ))
      ((bridgeProgram σ).toAlgorithm w))
    (hstep : ∀ t i, e.FollowsStep t i) (h : (bridgeProgram σ).agents = w.team)
    (h0 : e.conf 0 = Compose.Parts.initialConf parts_async_anonymous w (bridgeProgram σ) h)
    (i : Fin (bridgeProgram σ).agents) (t : ℕ) :
    (e.conf t i).1.1 = soloPos w.G σ (w.start (Fin.cast h i)) (actCount e.sched i t) ∧
      ∃ L : List (ℕ × ℕ), ((e.conf t i).1.2.reg : ℕ) = Encodable.encode L ∧
        L ++ [(w.G.degree (e.conf t i).1.1, ((e.conf t i).1.2.mem.entry.map Fin.val).getD 0)] =
          (soloRun w.G σ (w.start (Fin.cast h i)) (actCount e.sched i t)).2 := by
  induction t with
  | zero =>
    rw [h0]
    exact ⟨rfl, [], rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hpos, L, hreg, hR⟩ := ih
    by_cases hi : i ∈ e.sched t
    · obtain ⟨a1, a2, a3⟩ := bridge_step σ w (e.conf t) (e.sched t) (e.adv t) i hi L hreg
      rw [show e.conf (t + 1) i = _ from hstep t i, actCount_succ_of_mem hi]
      rw [hR, hpos] at a1 a3
      rw [hR] at a2
      refine ⟨?_, _, a2, ?_⟩
      · rw [soloPos_succ]
        exact a1
      · rw [a3]
        show _ = (soloRun w.G σ _ _).2 ++ _
        rw [a1]
        rfl
    · rw [MobilityMatters.Common.RelaxedExecution.inactive_unchanged (hstep t i) hi, actCount_succ_of_not_mem hi]
      exact ⟨hpos, L, hreg, hR⟩

/-- A connected underlying graph gives port paths between all nodes. -/
theorem portConnected_of (w : GraphAgentInstance) (hc : w.H.Connected) : PortConnected w.G := by
  intro x y
  obtain ⟨q⟩ := hc.preconnected x y
  induction q with
  | nil => exact ⟨[], [], rfl⟩
  | @cons u v z hadj q ih =>
    obtain ⟨ps, tr, hps⟩ := ih
    obtain ⟨p, hp, hpn⟩ := (w.compat u v).1 hadj
    refine ⟨p :: ps, p.val :: (w.G.rev u p).val :: tr, ?_⟩
    simp [portPath, hp, hpn, hps]

/-- A simple underlying graph has no port loops. -/
theorem noLoops_of (w : GraphAgentInstance) : NoLoops w.G := by
  intro x p hp hx
  exact SimpleGraph.irrefl _ ((w.compat x x).2 ⟨p, hp, hx⟩)

/-- **Engine bridge**: a universal route strategy gives the row.  The program keeps the history
of observations in its register, moves by the strategy's port modulo the degree in every
activation, and ignores the co-located agents; each agent's positions are its solo run read at
its number of activations, which is a `Progress` under the fair scheduler. -/
theorem feasible_claimOn_of_universal (σ : Strategy) (hσ : Universal σ) :
    ClaimOn model_async_anonymous (fun w => w.team = 2 ∧ StartsFeasible w)
      Bound.finite Bound.finite Bound.finite Bound.finite := by
  classical
  refine ⟨⟨bridgeAlgorithm σ, fun _ => bridgeProgram_silent σ⟩, trivial, trivial, trivial, trivial,
    ⟨RendezvousAsyncMemory.twoNodePath,
      ⟨rfl, RendezvousAsyncMemory.twoNodePath_instanceOk axes_async_anonymous⟩, rfl,
      ⟨le_refl 2, Or.inr ⟨[⟨0, by decide⟩], [0, 0], rfl, rfl⟩⟩⟩, ?_⟩
  rintro w hadm ⟨hteam, hfeas⟩
  change RendezvousAsyncMemory.task axes_async_anonymous parts_async_anonymous (bridgeAlgorithm σ) w
  refine ⟨hteam.symm, fun _ => bridgeProgram_silent σ,
    fun h => absurd (h : GraphAgentFamily.rendezvous = .exploration) (by decide), fun _ => hteam, ?_⟩
  intro h e hf h0 hok
  have hstep : ∀ t i, e.FollowsStep t i := hok.1
  have hconn : w.H.Connected := hadm.2.2.2.2.2.2.2.1 trivial
  obtain ⟨h2, hF⟩ := hfeas
  have hfair : e.sched.Fair := hf
  obtain ⟨t, ht⟩ := hσ w.n w.D w.G _ _ (portConnected_of w hconn) (noLoops_of w) hF
    (actCount e.sched (0 : Fin 2)) (actCount e.sched (1 : Fin 2))
    (actCount_progress (fun T => hfair (0 : Fin 2) T))
    (actCount_progress (fun T => hfair (1 : Fin 2) T))
  have I0 := bridge_inv σ w e hstep h h0 (0 : Fin 2)
  have I1 := bridge_inv σ w e hstep h h0 (1 : Fin 2)
  refine ⟨t, (0 : Fin 2), (1 : Fin 2), (by decide : (0 : Fin 2) ≠ 1), ?_⟩
  rw [(I0 t).1, (I1 t).1, (I0 (t + 1)).1, (I1 (t + 1)).1]
  exact ht

end MobilityMatters.Survey.Rendezvous.AsyncAnonymousRoutes
