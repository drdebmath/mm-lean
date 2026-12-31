module

public import MobilityMatters.Formalization.Bound.DynamicExploration.V1Interval

@[expose] public section

/-!
# The survey rows of 1-interval connected exploration (hub task 6105)

| Source | Lean name | Status |
|---|---|---|
| Dobrev2020Exploration, Thm 1, p. 149, R8: `2m - n + 1` agents suffice, in the generated model | `obligation_Dobrev2020Exploration_v_1_interval_0_at_model` | PROVED (another algorithm; the agents read co-location counts) |
| Dobrev2020Exploration, Algorithm 1, p. 149, for agents that do not see each other | none | NOT FORMALISED |
| Dobrev2020Exploration, Thm 2, p. 150, as a uniform question | `uniform_lower_question` | PROVED, WEAKER THAN THE SOURCE |
| Dobrev2020Exploration, Thm 2, p. 150: `m - n + 1` agents are needed on every graph (the row R10) | `V1IntervalLowerSource.obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model` | PROVED there (hub task 7364) |
| the class of R10 is inhabited | `obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model_inhabited` | PROVED |

**The upper row.** Algorithm 1 keeps a counter per vertex under a local name, which the source gets
from its sense of direction (§2, p. 148).  The model has adversarial ports and no sense of direction,
so the proof uses another program, `sweepProgram`.  It needs no names; it compares the number of
agents at its node with the degree, which the model shows (§2, p. 148 also lets an agent observe that
number, but Algorithm 1 does not use it).  Its register stays at most `D`, the degree bound that the
engine gives to every program (a declared deviation of the engine).
The proof follows the source's cut argument: let `A` be the nodes with infinitely many arrivals.
Arriving agents wait, so each node of `A` starts sweeps again and again (`restart_of_arrivals`); from
then on each port that leads out of `A` is held at the end of every epoch (`held_forever`), and the
connected round graph has an edge out of `A` (`cut_false`).  If agents stop moving altogether, some
node has at least as many agents as ports, because the team exceeds `∑ (deg v - 1)`, and the same
argument applies to that node alone (`visits`).

**The uniform question.** Until 27 Dec 2026 the generated lower row was a uniform question: no single program explores every
rooted instance with at most `m - n` agents.  One failing instance per program is enough, and the
proof uses the same one for all programs: a lone agent on `K₄` (`m - n = 2`).  In every round the
adversary deletes the edge the agent asks for; `K₄` without one edge is connected, so the run is
admitted and the agent never leaves its start (`lone_agent_not_solves`).  The DFS-tree adversary of
Theorem 2 (Algorithm 2, p. 152), which gives the bound on each graph, is replaced by a simpler one in `V1IntervalLowerSource.lean`.

Deviations of the model (hub tasks 218 and 383): adversarial ports without sense of direction,
visible co-location counts, and a degree bound `D` known to the program.  The upper bound also uses
the engine's move reports, which tell an agent whether its edge was absent (`.absent`) or it was
blocked by another agent (`.collision`) (`Stat.settle`); whether the source's agents receive this
information is not checked here, so the row credits the bound in this model, not the source's
Algorithm 1.  `obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model_inhabited` repeats the
accepted result of `V1IntervalInhabited.lean` (hub task 1646) without importing it.
Import closure 61 files (allow-listed 22 Dec 2026, coordinator ruling on #6105).
-/

namespace MobilityMatters.Survey.DynamicExploration.RowsV1Interval

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.DynamicExploration.Models

noncomputable section

/-! ## The adversary against one agent -/

section Adversary

variable (X : Parts) (p : DynProgram) (w : GraphAgentInstance)

/-- The action of agent `i` in the configuration `c`, on blank boards.  The round graph and the
arbitration are not in the view, so any choice of them gives this action. -/
def soloAct (c : Common.Configuration (dynSystemC w p.base.program) p.base.program.stateType)
    (i : Fin p.base.program.agents) : AgentAct (Fin w.D) :=
  ((dynAlgorithmC p w).compute (c i).2
    ((dynSystemC w p.base.program).look
      (⟨fun _ => 0, ⟨w.H, fun _ _ => none⟩⟩ :
        AgentEnv (Fin w.n) ℕ (PortArbitration w p.base.program.agents))
      (fun j => (c j).1) i)).2.2

/-- The footprint without the edge that the action asks for at the node `v`. -/
def blockGraph (v : Fin w.n) : AgentAct (Fin w.D) → SimpleGraph (Fin w.n)
  | .leave q => w.H.deleteEdges {s(v, w.G.nbr v q)}
  | _ => w.H

/-- The adversary's round against agent `i`: blank boards, the requested edge is absent, and `i`
wins every port. -/
def blockEnv (i : Fin p.base.program.agents)
    (c : Common.Configuration (dynSystemC w p.base.program) p.base.program.stateType) :
    (dynSystemC w p.base.program).Adv :=
  (⟨fun _ => 0, ⟨blockGraph w (c i).1.1.1 (soloAct p w c i), fun _ _ => some i⟩⟩ :
    AgentEnv (Fin w.n) ℕ (PortArbitration w p.base.program.agents))

/-- The configurations of the synchronous run against that adversary. -/
def blockConf (h : p.base.program.agents = w.team) (i : Fin p.base.program.agents) :
    ℕ → Common.Configuration (dynSystemC w p.base.program) p.base.program.stateType
  | 0 => X.dynInitialConfC w p h
  | t + 1 => Common.step _ (dynAlgorithmC p w) Set.univ (blockEnv p w i (blockConf h i t))
      (blockConf h i t)

/-- The synchronous run against that adversary. -/
def blockRun (h : p.base.program.agents = w.team) (i : Fin p.base.program.agents) :
    DynRunC p w where
  conf := blockConf X p w h i
  sched := fun _ => Set.univ
  adv := fun t => blockEnv p w i (blockConf X p w h i t)

/-- Agent `i` never leaves its start. -/
theorem blockRun_position (h : p.base.program.agents = w.team) (i : Fin p.base.program.agents)
    (t : ℕ) : (blockRun X p w h i).position t i = w.start (Fin.cast h i) := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    refine Eq.trans ?_ ih
    have hs := Common.step_active_position (dynSystemC w p.base.program) (dynAlgorithmC p w)
      Set.univ (blockEnv p w i (blockConf X p w h i t)) (blockConf X p w h i t) (Set.mem_univ i)
    refine (congrArg Prod.fst hs).trans ?_
    change ((dynSystemC w p.base.program).move (blockEnv p w i (blockConf X p w h i t))
      (fun j => (blockConf X p w h i t j).1) i (soloAct p w (blockConf X p w h i t) i)).1 =
      (blockConf X p w h i t i).1.1.1
    unfold blockEnv
    generalize soloAct p w (blockConf X p w h i t) i = a
    cases a with
    | stay | terminate => rfl
    | leave q =>
      simp only [dynSystemC, blockGraph]
      split_ifs with h1 h2
      · exact absurd h2 (by simp [SimpleGraph.deleteEdges_adj])
      all_goals rfl

/-- The run is admitted when the team is one agent and no single edge disconnects the footprint. -/
theorem blockRun_ok (h : p.base.program.agents = w.team) (h1 : w.team = 1)
    (i : Fin p.base.program.agents) (hH : w.H.Connected)
    (hcut : ∀ a b, (w.H.deleteEdges {s(a, b)}).Connected) :
    X.DynExecOkC (dynamicsReading .oneInterval) w (blockRun X p w h i) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, ⟨fun t => ?_, fun t => ?_⟩, ?_⟩
  · change blockGraph w _ (soloAct p w (blockConf X p w h i t) i) ≤ w.H
    cases soloAct p w (blockConf X p w h i t) i with
    | stay | terminate => exact le_rfl
    | leave q => exact SimpleGraph.deleteEdges_le _
  · change (blockGraph w _ (soloAct p w (blockConf X p w h i t) i)).Connected
    cases soloAct p w (blockConf X p w h i t) i with
    | stay | terminate => exact hH
    | leave q => exact hcut _ _
  · rintro t v q _ ⟨j, hj⟩
    have hij : i = j := Fin.ext (by omega)
    exact ⟨i, rfl, hij ▸ hj⟩

/-- **One agent does not explore** a footprint with a second node that stays connected without any
single edge, whatever its program (the adversary removes the edge the agent asks for). -/
theorem lone_agent_not_solves (hT : X.termination =
      Assumptions.Family.Termination.Return.meaning)
    (hSync : X.timing = Assumptions.Model.Timing.Sync.meaning)
    (h1 : w.team = 1) (hH : w.H.Connected)
    (hcut : ∀ a b, (w.H.deleteEdges {s(a, b)}).Connected)
    (v : Fin w.n) (hv : ∀ j, w.start j ≠ v) :
    ¬ X.dynGoalTaskC (dynamicsReading .oneInterval) DynGoal.exploration p w := by
  rintro ⟨h, _, hall⟩
  let i : Fin p.base.program.agents := ⟨0, p.base.program.hagents⟩
  have hf := hall h (blockRun X p w h i) (by rw [hSync]; exact fun _ => rfl) rfl
    (blockRun_ok X p w h h1 i hH hcut)
  rw [hT] at hf
  obtain ⟨_, T, hcov⟩ := (show Specs.MovesAlongEdges _ _ ∧ ∃ T, Specs.TeamExploresBy _ T from hf)
  obtain ⟨t, _, j, hj⟩ := hcov v
  have hij : j = i := Fin.ext (by omega)
  rw [hij] at hj
  exact hv _ ((blockRun_position X p w h i t).symm.trans hj)

end Adversary

/-! ## The upper row: sweeping in epochs

Time is cut into epochs of `D + 1` rounds, which all agents count alike.  At the start of an epoch
every node `v` that holds at least `deg v` agents starts a **sweep**: all its agents request port `0`,
the ones that lose the port request port `1` in the next round, and so on.  An agent that wins a port
whose edge is absent **holds** the port: it requests it in every round until it crosses, or until a
new sweep starts at its node.  An agent that has just arrived **waits** for a sweep. -/

/-- What an agent is doing: waiting, sweeping, or holding a port. -/
inductive Stat (D : ℕ) where
  | wait
  | sweep
  | hold (q : Fin D)

namespace Stat

variable {D : ℕ}

/-- The status after the report on the previous round; `k` is the present round of the epoch. -/
def settle (k : ℕ) : DynMoveReport (Fin D) → Stat D → Stat D
  | .arrived _, _ => .wait
  | .absent, .sweep => if h : k - 1 < D then .hold ⟨k - 1, h⟩ else .sweep
  | .absent, .wait => .wait
  | .absent, .hold q => .hold q
  | .collision, s => s
  | .stayed, s => s

/-- A sweep that is over leaves a waiting agent. -/
def rest : Stat D → Stat D
  | .sweep => .wait
  | .wait => .wait
  | .hold q => .hold q

/-- The status in round `k` of the epoch, at a node of degree `d` with `c` agents. -/
def next (k : ℕ) (r : DynMoveReport (Fin D)) (s : Stat D) (d c : ℕ) : Stat D :=
  if k = 0 then (if d ≤ c then .sweep else (settle k r s).rest) else settle k r s

/-- The action in round `k` of the epoch at a node of degree `d`. -/
def act (k d : ℕ) : Stat D → AgentAct (Fin D)
  | .wait => .stay
  | .hold q => .leave q
  | .sweep => if h : k < D ∧ k < d then .leave ⟨k, h.1⟩ else .stay

/-- The control state that stores a status. -/
def ctl : Stat D → Fin 2
  | .sweep => 1
  | .wait => 0
  | .hold _ => 0

/-- The port that stores a status. -/
def port : Stat D → Option (Fin D)
  | .hold q => some q
  | .wait => none
  | .sweep => none

/-- The status stored by a control state and a port. -/
def dec (s : Fin 2) : Option (Fin D) → Stat D
  | some q => .hold q
  | none => if s = 1 then .sweep else .wait

/-- Decoding the stored form of a status recovers the status: the control state s.ctl and the stored port s.port jointly encode s, so dec inverts ctl and port. -/
theorem dec_enc (s : Stat D) : dec s.ctl s.port = s := by
  cases s <;> simp [dec, ctl, port]

end Stat

/-- **The sweeping program**: one control bit, one port and the round of the epoch.  It reads the
degree of its node, the number of agents there, and the report on its last move. -/
def sweepProgram : DynUniformProgram where
  base :=
    { states := 2, hstates := by decide, dataStates := 1, hdata := le_rfl
      usesReg := true
      init := 0
      initLight := fun _ => ⟨⟨none, 0⟩, none, (0 : ℕ)⟩
      compute := fun _ s v => (s, v.own, .stay)
      output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩ }
  compute := fun D s v r =>
    let k : ℕ := v.own.reg
    let st : Stat D := Stat.next k r (Stat.dec s v.own.mem.entry) v.degree v.extra
    (st.ctl, ⟨⟨st.port, 0⟩, v.own.label, ((k + 1) % (D + 1) : ℕ)⟩, st.act k v.degree)

/-- The sweeping program is silent: its output is constantly none, so it satisfies Silent definitionally. -/
theorem sweepProgram_silent : sweepProgram.Silent := fun _ _ _ _ => rfl

/-- The number of agents at the node `v`. -/
def countAt {n k : ℕ} (P : Fin k → Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun a => P a = v).card

/-- The outcome of an action: the new node and the report. -/
def outcome (w : GraphAgentInstance) {k : ℕ} (G : SimpleGraph (Fin w.n))
    (win : Fin w.n → Fin w.D → Option (Fin k)) (v : Fin w.n) (i : Fin k) :
    AgentAct (Fin w.D) → Fin w.n × DynMoveReport (Fin w.D) := by
  classical
  exact fun
    | .stay => (v, .stayed)
    | .terminate => (v, .stayed)
    | .leave q =>
      if q.val < w.G.degree v then
        if win v q = some i then
          if G.Adj v (w.G.nbr v q) then (w.G.nbr v q, .arrived (w.G.rev v q)) else (v, .absent)
        else (v, .collision)
      else (v, .stayed)

/-- A run of the sweeping program, without the engine. -/
structure SweepRun (w : GraphAgentInstance) (k : ℕ) where
  pos : ℕ → Fin k → Fin w.n
  rep : ℕ → Fin k → DynMoveReport (Fin w.D)
  now : ℕ → Fin k → Stat w.D
  graph : ℕ → SimpleGraph (Fin w.n)
  win : ℕ → Fin w.n → Fin w.D → Option (Fin k)
  now_succ : ∀ t i, now (t + 1) i = Stat.next ((t + 1) % (w.D + 1)) (rep (t + 1) i) (now t i)
    (w.G.degree (pos (t + 1) i)) (countAt (pos (t + 1)) (pos (t + 1) i))
  now_zero : ∀ i, w.G.degree (pos 0 i) ≤ countAt (pos 0) (pos 0 i) → now 0 i = .sweep
  move : ∀ t i, (pos (t + 1) i, rep (t + 1) i) = outcome w (graph t) (win t) (pos t i) i
    ((now t i).act (t % (w.D + 1)) (w.G.degree (pos t i)))
  arb : ∀ t v q, q.val < w.G.degree v →
    (∃ i, pos t i = v ∧ (now t i).act (t % (w.D + 1)) (w.G.degree v) = .leave q) →
    ∃ i, win t v q = some i ∧ pos t i = v ∧
      (now t i).act (t % (w.D + 1)) (w.G.degree v) = .leave q

namespace SweepRun

variable {w : GraphAgentInstance} {k : ℕ} (R : SweepRun w k)

/-- A sweep starts at `v` in round `t`. -/
def Restart (t : ℕ) (v : Fin w.n) : Prop :=
  t % (w.D + 1) = 0 ∧ w.G.degree v ≤ countAt (R.pos t) v

/-- Some agent at `v` holds port `q`. -/
def Held (t : ℕ) (v : Fin w.n) (q : Fin w.D) : Prop := ∃ i, R.pos t i = v ∧ R.now t i = .hold q

/-- Some agent crosses from `v` through port `q` in round `t`. -/
def Cross (t : ℕ) (v : Fin w.n) (q : Fin w.D) : Prop :=
  ∃ i, R.pos t i = v ∧ R.pos (t + 1) i = w.G.nbr v q ∧ (R.graph t).Adj v (w.G.nbr v q)

/-- At a restart round for agent i, namely when t is an epoch boundary and the degree of R.pos t i is at most the number of agents there, the agent is sweeping: R.now t i = .sweep. -/
theorem now_restart {t : ℕ} {i : Fin k} (h : R.Restart t (R.pos t i)) : R.now t i = .sweep := by
  cases t with
  | zero => exact R.now_zero i h.2
  | succ t => rw [R.now_succ, Stat.next, ite_eq_left h.1, ite_eq_left h.2]

/-- If there is no restart at the new position in round t + 1, and Stat.rest leaves the settled status unchanged, then the status in round t + 1 is exactly Stat.settle applied to the previous status and the report in round t + 1. -/
theorem now_rest {t : ℕ} {i : Fin k} (h : ¬ R.Restart (t + 1) (R.pos (t + 1) i))
    (hs : (Stat.settle ((t + 1) % (w.D + 1)) (R.rep (t + 1) i) (R.now t i)).rest =
      Stat.settle ((t + 1) % (w.D + 1)) (R.rep (t + 1) i) (R.now t i)) :
    R.now (t + 1) i = Stat.settle ((t + 1) % (w.D + 1)) (R.rep (t + 1) i) (R.now t i) := by
  rw [R.now_succ, Stat.next]
  by_cases h0 : (t + 1) % (w.D + 1) = 0
  · rw [ite_eq_left h0, ite_eq_right (fun h2 => h ⟨h0, h2⟩), hs]
  · rw [ite_eq_right h0]

/-- A waiting agent goes on waiting until a sweep starts. -/
theorem wait_succ {t : ℕ} {i : Fin k} (h : R.now t i = .wait)
    (hr : ¬ R.Restart (t + 1) (R.pos t i)) :
    R.pos (t + 1) i = R.pos t i ∧ R.now (t + 1) i = .wait := by
  have hm := R.move t i
  rw [h] at hm
  have hp : R.pos (t + 1) i = R.pos t i := congrArg Prod.fst hm
  have hq : R.rep (t + 1) i = .stayed := congrArg Prod.snd hm
  refine ⟨hp, ?_⟩
  rw [R.now_rest (by rw [hp]; exact hr) (by rw [hq, h]; rfl), hq, h]
  rfl

/-- An agent that arrives waits, unless a sweep starts. -/
theorem arrive_wait {t : ℕ} {i : Fin k} (h : R.pos t i ≠ R.pos (t + 1) i)
    (hr : ¬ R.Restart (t + 1) (R.pos (t + 1) i)) : R.now (t + 1) i = .wait := by
  classical
  have hrep : ∃ q, R.rep (t + 1) i = .arrived q := by
    have hm := R.move t i
    generalize (R.now t i).act (t % (w.D + 1)) (w.G.degree (R.pos t i)) = a at hm
    cases a with
    | stay | terminate => exact absurd (congrArg Prod.fst hm).symm h
    | leave q =>
      simp only [outcome] at hm
      split_ifs at hm
      · exact ⟨_, congrArg Prod.snd hm⟩
      all_goals exact absurd (congrArg Prod.fst hm).symm h
  obtain ⟨q, hq⟩ := hrep
  rw [R.now_rest hr (by rw [hq]; rfl), hq]
  rfl

/-- When the residue t % (D + 1) is still below D, incrementing t does not wrap around the epoch: (t + 1) % (D + 1) is the old residue plus one. -/
theorem mod_succ_of_lt {t D : ℕ} (h : t % (D + 1) < D) : (t + 1) % (D + 1) = t % (D + 1) + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < D + 1 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- All sweepers of a node but one go on sweeping there in the next round of the epoch. -/
theorem sweep_succ (t : ℕ) (v : Fin w.n) (h0 : (t + 1) % (w.D + 1) ≠ 0) :
    ∃ x : Option (Fin k), ∀ i, R.pos t i = v → R.now t i = .sweep → x ≠ some i →
      R.pos (t + 1) i = v ∧ R.now (t + 1) i = .sweep := by
  classical
  refine ⟨if h : t % (w.D + 1) < w.D then R.win t v ⟨_, h⟩ else none, fun i hi hs hx => ?_⟩
  have key : R.pos (t + 1) i = v ∧
      (R.rep (t + 1) i = .stayed ∨ R.rep (t + 1) i = .collision) := by
    have hm := R.move t i
    rw [hs, hi] at hm
    by_cases hk : t % (w.D + 1) < w.D ∧ t % (w.D + 1) < w.G.degree v
    · rw [dite_eq_left hk.1] at hx
      simp only [Stat.act, dite_eq_left hk, outcome, ite_eq_left hk.2, ite_eq_right hx] at hm
      exact ⟨congrArg Prod.fst hm, .inr (congrArg Prod.snd hm)⟩
    · simp only [Stat.act, dite_eq_right hk, outcome] at hm
      exact ⟨congrArg Prod.fst hm, .inl (congrArg Prod.snd hm)⟩
  refine ⟨key.1, ?_⟩
  rw [R.now_succ, Stat.next, ite_eq_right h0, hs]
  rcases key.2 with h | h <;> rw [h] <;> rfl

/-- A requested port is crossed, or its edge is absent and the port is held in the next round. -/
theorem request_succ {t : ℕ} {v : Fin w.n} {q : Fin w.D} (hq : q.val < w.G.degree v)
    (h : ∃ i, R.pos t i = v ∧ (R.now t i).act (t % (w.D + 1)) (w.G.degree v) = .leave q) :
    R.Cross t v q ∨ (¬ (R.graph t).Adj v (w.G.nbr v q) ∧
      (¬ R.Restart (t + 1) v → R.Held (t + 1) v q)) := by
  classical
  obtain ⟨i, hw, hi, ha⟩ := R.arb t v q hq h
  have hm := R.move t i
  rw [hi, ha] at hm
  simp only [outcome, ite_eq_left hq, ite_eq_left hw] at hm
  by_cases hadj : (R.graph t).Adj v (w.G.nbr v q)
  · rw [ite_eq_left hadj] at hm
    exact .inl ⟨i, hi, congrArg Prod.fst hm, hadj⟩
  · rw [ite_eq_right hadj] at hm
    have hp : R.pos (t + 1) i = v := congrArg Prod.fst hm
    have hr : R.rep (t + 1) i = .absent := congrArg Prod.snd hm
    refine .inr ⟨hadj, fun hres => ⟨i, hp, ?_⟩⟩
    have hset : Stat.settle ((t + 1) % (w.D + 1)) (R.rep (t + 1) i) (R.now t i) = .hold q := by
      rw [hr]
      generalize R.now t i = s at ha
      cases s with
      | wait => cases ha
      | hold q' =>
        cases ha
        rfl
      | sweep =>
        simp only [Stat.act] at ha
        split_ifs at ha with hk
        have hqk : (⟨t % (w.D + 1), hk.1⟩ : Fin w.D) = q := AgentAct.leave.inj ha
        subst hqk
        have hs := mod_succ_of_lt hk.1
        have hlt : (t + 1) % (w.D + 1) - 1 < w.D := by omega
        simp only [Stat.settle, dite_eq_left hlt]
        exact congrArg Stat.hold (Fin.ext (by simp only; omega))
    rw [R.now_rest (by rw [hp]; exact hres) (by rw [hset]; rfl), hset]

/-- A held port is requested by its holder: if some agent at v is in status .hold q in round t, that agent acts by leaving through q in the current epoch round. -/
theorem Held.request {t : ℕ} {v : Fin w.n} {q : Fin w.D} (h : R.Held t v q) :
    ∃ i, R.pos t i = v ∧ (R.now t i).act (t % (w.D + 1)) (w.G.degree v) = .leave q := by
  obtain ⟨i, hi, hs⟩ := h
  exact ⟨i, hi, by rw [hs]; rfl⟩

/-- A held port stays held in the next round when q is below the degree of v, the port is not crossed in round t, and no restart occurs at v in round t + 1. -/
theorem held_succ {t : ℕ} {v : Fin w.n} {q : Fin w.D} (hq : q.val < w.G.degree v)
    (h : R.Held t v q) (hc : ¬ R.Cross t v q) (hr : ¬ R.Restart (t + 1) v) :
    R.Held (t + 1) v q :=
  ((R.request_succ hq (Held.request R h)).resolve_left hc).2 hr

/-- The residue of the offset j, with j <= D, inside epoch e is j itself: (e * (D + 1) + j) % (D + 1) = j. -/
theorem epoch_mod (e : ℕ) {D j : ℕ} (hj : j ≤ D) : (e * (D + 1) + j) % (D + 1) = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Within an epoch a held port that is not crossed stays held. -/
theorem held_epoch {e : ℕ} {v : Fin w.n} {q : Fin w.D} (hq : q.val < w.G.degree v)
    (hd : ∀ t ≥ e * (w.D + 1), ¬ R.Cross t v q) {j : ℕ} (h : R.Held (e * (w.D + 1) + j) v q) :
    ∀ m, j + m ≤ w.D → R.Held (e * (w.D + 1) + (j + m)) v q := by
  intro m
  induction m with
  | zero => exact fun _ => h
  | succ m ih =>
    intro hm
    refine R.held_succ (t := e * (w.D + 1) + (j + m)) hq (ih (by omega)) (hd _ (by omega))
      (fun hr => ?_)
    have h1 := hr.1
    have h2 := epoch_mod e (D := w.D) (j := j + (m + 1)) hm
    rw [show e * (w.D + 1) + (j + m) + 1 = e * (w.D + 1) + (j + (m + 1)) by omega, h2] at h1
    omega

/-- **A sweep reaches every port**: a port that is never crossed is held at the end of the epoch. -/
theorem sweep_epoch {e : ℕ} {v : Fin w.n} {q : Fin w.D} (hq : q.val < w.G.degree v)
    (hd : ∀ t ≥ e * (w.D + 1), ¬ R.Cross t v q) (hr : R.Restart (e * (w.D + 1)) v) :
    R.Held (e * (w.D + 1) + w.D) v q := by
  classical
  have hqD := q.isLt
  let S : ℕ → Finset (Fin k) := fun t =>
    Finset.univ.filter fun i => R.pos t i = v ∧ R.now t i = .sweep
  have hS : ∀ j ≤ q.val, w.G.degree v ≤ (S (e * (w.D + 1) + j)).card + j := by
    intro j
    induction j with
    | zero =>
      intro _
      change w.G.degree v ≤ (S (e * (w.D + 1))).card
      refine hr.2.trans (Finset.card_le_card fun i hi => ?_)
      have hi' : R.pos (e * (w.D + 1)) i = v := (Finset.mem_filter.1 hi).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi', R.now_restart (by rw [hi']; exact hr)⟩
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have h2 := epoch_mod e (D := w.D) (j := j + 1) (by omega)
      obtain ⟨x, hx⟩ := R.sweep_succ (e * (w.D + 1) + j) v (by rw [Nat.add_assoc, h2]; omega)
      have hcard : (S (e * (w.D + 1) + j)).card ≤ (S (e * (w.D + 1) + (j + 1))).card + 1 := by
        cases x with
        | none =>
          refine (Finset.card_le_card fun i hi => ?_).trans (Nat.le_succ _)
          obtain ⟨_, h3, h4⟩ := Finset.mem_filter.1 hi
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx i h3 h4 (by simp)⟩
        | some a =>
          have hsub : (S (e * (w.D + 1) + j)).erase a ⊆ S (e * (w.D + 1) + (j + 1)) := by
            intro i hi
            obtain ⟨hne, hi⟩ := Finset.mem_erase.1 hi
            obtain ⟨_, h3, h4⟩ := Finset.mem_filter.1 hi
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
              hx i h3 h4 (fun h => hne (Option.some.inj h).symm)⟩
          have h5 := Finset.card_le_card hsub
          have h6 := Finset.pred_card_le_card_erase (s := S (e * (w.D + 1) + j)) (a := a)
          omega
      omega
  have hne : (S (e * (w.D + 1) + q.val)).Nonempty := by
    rw [← Finset.card_pos]
    have := hS q.val le_rfl
    omega
  obtain ⟨i, hi⟩ := hne
  obtain ⟨_, h3, h4⟩ := Finset.mem_filter.1 hi
  have hk := epoch_mod e (D := w.D) (j := q.val) hqD.le
  have hreq : (R.now (e * (w.D + 1) + q.val) i).act ((e * (w.D + 1) + q.val) % (w.D + 1))
      (w.G.degree v) = .leave q := by
    rw [h4, hk]
    exact dite_eq_left ⟨hqD, hq⟩
  have h1 := ((R.request_succ hq ⟨i, h3, hreq⟩).resolve_left (hd _ (by omega))).2 (fun hr' => by
    have h5 := hr'.1
    rw [Nat.add_assoc, epoch_mod e (D := w.D) (j := q.val + 1) hqD] at h5
    omega)
  have h6 := R.held_epoch hq hd (j := q.val + 1) h1 (w.D - (q.val + 1)) (by omega)
  rwa [show q.val + 1 + (w.D - (q.val + 1)) = w.D by omega] at h6

/-- After one sweep, a port that is never crossed is held at the end of every later epoch. -/
theorem held_forever {e₀ : ℕ} {v : Fin w.n} {q : Fin w.D} (hq : q.val < w.G.degree v)
    (hd : ∀ t ≥ e₀ * (w.D + 1), ¬ R.Cross t v q) (hr : R.Restart (e₀ * (w.D + 1)) v) :
    ∀ e ≥ e₀, R.Held (e * (w.D + 1) + w.D) v q := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => exact R.sweep_epoch hq hd hr
  | succ e he ih =>
    have hle : e₀ * (w.D + 1) ≤ e * (w.D + 1) := Nat.mul_le_mul_right _ he
    have heq : (e + 1) * (w.D + 1) = e * (w.D + 1) + w.D + 1 := by ring
    have hd' : ∀ t ≥ (e + 1) * (w.D + 1), ¬ R.Cross t v q := fun t ht => hd t (by omega)
    by_cases hr' : R.Restart ((e + 1) * (w.D + 1)) v
    · exact R.sweep_epoch hq hd' hr'
    · have h1 : R.Held ((e + 1) * (w.D + 1) + 0) v q := by
        rw [Nat.add_zero, heq]
        exact R.held_succ hq ih (hd _ (by omega)) (by rw [← heq]; exact hr')
      have h2 := R.held_epoch hq hd' h1 w.D (by omega)
      rwa [Nat.zero_add] at h2

/-- **The cut argument**: a proper set of nodes that all start sweeps cannot have all its outgoing
ports uncrossed for ever, because every round graph is connected. -/
theorem cut_false (hG : ∀ t, R.graph t ≤ w.H) (hC : ∀ t, (R.graph t).Connected)
    (B : Set (Fin w.n)) {a b : Fin w.n} (ha : a ∈ B) (hb : b ∉ B) (e₁ : ℕ)
    (hd : ∀ v ∈ B, ∀ q : Fin w.D, w.G.nbr v q ∉ B → ∀ t ≥ e₁ * (w.D + 1), ¬ R.Cross t v q)
    (hr : ∀ v ∈ B, ∃ e ≥ e₁, R.Restart (e * (w.D + 1)) v) : False := by
  classical
  have hr' : ∀ v, ∃ e, v ∈ B → e₁ ≤ e ∧ R.Restart (e * (w.D + 1)) v := by
    intro v
    by_cases hv : v ∈ B
    · obtain ⟨e, h⟩ := hr v hv
      exact ⟨e, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose f hf using hr'
  let e := Finset.univ.sup f
  obtain ⟨p⟩ := (hC (e * (w.D + 1) + w.D)).preconnected a b
  obtain ⟨d, _, h1, h2⟩ := p.exists_boundary_dart B ha hb
  obtain ⟨q, hq, hnbr⟩ := (w.compat _ _).1 (hG _ d.adj)
  have hadj := d.adj
  rw [← hnbr] at h2 hadj
  obtain ⟨h3, h4⟩ := hf d.fst h1
  have hle : e₁ * (w.D + 1) ≤ f d.fst * (w.D + 1) := Nat.mul_le_mul_right _ h3
  have hfe : f d.fst ≤ e := Finset.le_sup (Finset.mem_univ _)
  have hle' : f d.fst * (w.D + 1) ≤ e * (w.D + 1) := Nat.mul_le_mul_right _ hfe
  have hheld := R.held_forever hq (fun t ht => hd _ h1 q h2 t (hle.trans ht)) h4 e hfe
  rcases R.request_succ hq (Held.request R hheld) with h | h
  · exact hd _ h1 q h2 _ (by omega) h
  · exact h.1 hadj

/-- Some agent arrives at `v` at the end of round `t`. -/
def Arr (t : ℕ) (v : Fin w.n) : Prop := ∃ i, R.pos (t + 1) i = v ∧ R.pos t i ≠ v

/-- A crossing through port q from v in round t is an arrival at the neighbour w.G.nbr v q in that round. -/
theorem Cross.arr {t : ℕ} {v : Fin w.n} {q : Fin w.D} (h : R.Cross t v q) :
    R.Arr t (w.G.nbr v q) := by
  obtain ⟨i, h1, h2, h3⟩ := h
  exact ⟨i, h2, by rw [h1]; exact h3.ne⟩

/-- **A node with infinitely many arrivals starts sweeps again and again**: without a sweep the
arriving agents wait there, and their number grows. -/
theorem restart_of_arrivals {v : Fin w.n} (hv : ∀ s, ∃ t ≥ s, R.Arr t v) (e₁ : ℕ) :
    ∃ e ≥ e₁, R.Restart (e * (w.D + 1)) v := by
  classical
  by_contra hcon
  have hno : ∀ t ≥ e₁ * (w.D + 1), ¬ R.Restart t v := by
    intro t ht hr
    have hdiv : t / (w.D + 1) * (w.D + 1) = t := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hr.1)
    exact hcon ⟨t / (w.D + 1), (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 ht, by rw [hdiv]; exact hr⟩
  let W : ℕ → Finset (Fin k) := fun t =>
    Finset.univ.filter fun i => R.pos t i = v ∧ R.now t i = .wait
  have hstep : ∀ t ≥ e₁ * (w.D + 1), W t ⊆ W (t + 1) := by
    intro t ht i hi
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hi
    obtain ⟨h3, h4⟩ := R.wait_succ h2 (by rw [h1]; exact hno _ (by omega))
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3.trans h1, h4⟩
  have hmono : ∀ s ≥ e₁ * (w.D + 1), ∀ t ≥ s, W s ⊆ W t := by
    intro s hs t ht
    induction t, ht using Nat.le_induction with
    | base => exact subset_rfl
    | succ t ht ih => exact ih.trans (hstep t (hs.trans ht))
  have hgrow : ∀ m, ∃ t ≥ e₁ * (w.D + 1), m ≤ (W t).card := by
    intro m
    induction m with
    | zero => exact ⟨_, le_rfl, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨s, hs, hm⟩ := ih
      obtain ⟨t, ht, i, h1, h2⟩ := hv s
      have hts : e₁ * (w.D + 1) ≤ t := hs.trans ht
      have hi : i ∉ W t := fun h => h2 (Finset.mem_filter.1 h).2.1
      have hw : R.now (t + 1) i = .wait :=
        R.arrive_wait (by rw [h1]; exact h2) (by rw [h1]; exact hno _ (by omega))
      have hsub : insert i (W t) ⊆ W (t + 1) := Finset.insert_subset
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, hw⟩) (hstep t hts)
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hi] at h3
      have h4 := Finset.card_le_card (hmono s hs t ht)
      exact ⟨t + 1, by omega, by omega⟩
  obtain ⟨t, _, ht⟩ := hgrow (k + 1)
  have := (Finset.card_le_univ (W t)).trans_eq (Fintype.card_fin k)
  omega

/-- **Every node is visited** when the agents outnumber `∑ (deg v - 1)`. -/
theorem visits (hk : 0 < k) (hteam : ∑ v, w.G.degree v < k + w.n)
    (hG : ∀ t, R.graph t ≤ w.H) (hC : ∀ t, (R.graph t).Connected) (b : Fin w.n) :
    ∃ t i, R.pos t i = b := by
  classical
  by_contra hcon
  have hb : ∀ t i, R.pos t i ≠ b := fun t i h => hcon ⟨t, i, h⟩
  have hlast : ∀ v, ∃ s, ¬ (∀ s, ∃ t ≥ s, R.Arr t v) → ∀ t ≥ s, ¬ R.Arr t v := by
    intro v
    by_cases hv : ∀ s, ∃ t ≥ s, R.Arr t v
    · exact ⟨0, fun h => absurd hv h⟩
    · obtain ⟨s, hs⟩ := not_forall.1 hv
      exact ⟨s, fun _ t ht h => hs ⟨t, ht, h⟩⟩
  choose f hf using hlast
  let e₁ := Finset.univ.sup f
  have hquiet : ∀ v, ¬ (∀ s, ∃ t ≥ s, R.Arr t v) → ∀ t ≥ e₁ * (w.D + 1), ¬ R.Arr t v := by
    intro v hv t ht
    have h1 : f v ≤ e₁ := Finset.le_sup (Finset.mem_univ _)
    have h2 : e₁ ≤ e₁ * (w.D + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact hf v hv t (by omega)
  by_cases hA : ∃ a, ∀ s, ∃ t ≥ s, R.Arr t a
  · obtain ⟨a, ha⟩ := hA
    refine R.cut_false hG hC {v | ∀ s, ∃ t ≥ s, R.Arr t v} (a := a) (b := b) ha ?_ e₁ ?_ ?_
    · intro h
      obtain ⟨t, _, i, hi, _⟩ := h 0
      exact hb _ _ hi
    · exact fun v _ q hq t ht hc => hquiet _ hq t ht (Cross.arr R hc)
    · exact fun v hv => R.restart_of_arrivals hv e₁
  · have hno : ∀ v, ∀ t ≥ e₁ * (w.D + 1), ¬ R.Arr t v := fun v =>
      hquiet v (fun h => hA ⟨v, h⟩)
    have hstay : ∀ t ≥ e₁ * (w.D + 1), R.pos (t + 1) = R.pos t := by
      intro t ht
      funext i
      by_contra h
      exact hno _ t ht ⟨i, rfl, fun h' => h h'.symm⟩
    have hdeg : 0 < w.G.degree b := by
      obtain ⟨p⟩ := (hC 0).preconnected b (R.pos 0 ⟨0, hk⟩)
      obtain ⟨d, _, h1, _⟩ := p.exists_boundary_dart {b} rfl (hb 0 ⟨0, hk⟩)
      obtain ⟨q, hq, _⟩ := (w.compat _ _).1 (hG _ d.adj)
      rw [show d.fst = b from h1] at hq
      omega
    have hpig : ∃ v, w.G.degree v ≤ countAt (R.pos (e₁ * (w.D + 1))) v := by
      by_contra h
      have h1 : ∀ v, countAt (R.pos (e₁ * (w.D + 1))) v + 1 ≤ w.G.degree v := fun v =>
        Nat.lt_of_not_le fun h2 => h ⟨v, h2⟩
      have h2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h1 v
      have h3 : ∑ v, countAt (R.pos (e₁ * (w.D + 1))) v = k := by
        have := Finset.card_eq_sum_card_fiberwise (f := R.pos (e₁ * (w.D + 1)))
          (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact this.symm
      rw [Finset.sum_add_distrib, h3] at h2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
      omega
    obtain ⟨v, hv⟩ := hpig
    refine R.cut_false hG hC {v} (a := v) (b := b) rfl ?_ e₁ ?_ ?_
    · intro h
      have hbv : b = v := h
      have h0 : countAt (R.pos (e₁ * (w.D + 1))) v = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ => hbv ▸ hb _ i)
      rw [← hbv] at hv h0
      omega
    · rintro u _ q _ t ht hc
      exact hno _ t ht (Cross.arr R hc)
    · rintro u hu
      rw [show u = v from hu]
      exact ⟨e₁, le_rfl, by simp, hv⟩

end SweepRun

/-! ### The runs of the engine -/

section Engine

variable {w : GraphAgentInstance}

/-- The program of the team of `w`. -/
abbrev sweepTeam (w : GraphAgentInstance) : DynProgram := sweepProgram.run w.team

/-- The status of agent `i` in round `t`, as stored at the end of the round. -/
def statOf (e : DynRunC (sweepTeam w) w) (t : ℕ) (i : Fin (sweepTeam w).base.program.agents) :
    Stat w.D :=
  Stat.dec (e.conf (t + 1) i).2 (e.conf (t + 1) i).1.2.mem.entry

/-- What the engine computes for agent `i` in round `t`. -/
def outOf (e : DynRunC (sweepTeam w) w) (t : ℕ) (i : Fin (sweepTeam w).base.program.agents) :=
  (dynAlgorithmC (sweepTeam w) w).compute (e.conf t i).2
    ((dynSystemC w (sweepTeam w).base.program).look (e.adv t) (fun j => (e.conf t j).1) i)

/-- The status the program computes in round `t`. -/
def calcOf (e : DynRunC (sweepTeam w) w) (t : ℕ) (i : Fin (sweepTeam w).base.program.agents) :
    Stat w.D :=
  Stat.next (e.conf t i).1.2.reg (e.conf t i).1.1.2
    (Stat.dec (e.conf t i).2 (e.conf t i).1.2.mem.entry)
    (w.G.degree (e.position t i)) (countAt (e.position t) (e.position t i))

/-- The engine computation outOf e t i is the computation calcOf e t i in stored form: its control state is (calcOf e t i).ctl, its stored port is (calcOf e t i).port, its register advances by one modulo w.D + 1, and its action is (calcOf e t i).act at the current register and the degree of the agent's position. -/
theorem outOf_eq (e : DynRunC (sweepTeam w) w) (t : ℕ)
    (i : Fin (sweepTeam w).base.program.agents) :
    (outOf e t i).1 = (calcOf e t i).ctl ∧ (outOf e t i).2.1.mem.entry = (calcOf e t i).port ∧
      (outOf e t i).2.1.reg = ((show ℕ from (e.conf t i).1.2.reg) + 1) % (w.D + 1) ∧
      (outOf e t i).2.2 = (calcOf e t i).act (e.conf t i).1.2.reg (w.G.degree (e.position t i)) :=
  ⟨rfl, rfl, rfl, rfl⟩

variable (e : DynRunC (sweepTeam w) w) (hf : Common.NoFaults e)
  (hs : ∀ t, e.sched t = Set.univ)

include hf hs

/-- Under no faults (hf) and a full schedule (hs, every agent active in every round), the configuration in round t + 1 is obtained from outOf e t i: its state and light are the computed ones, and its position is the move of that computed action under the adversary's round t. -/
theorem conf_succ (t : ℕ) (i : Fin (sweepTeam w).base.program.agents) :
    (e.conf (t + 1) i).2 = (outOf e t i).1 ∧ (e.conf (t + 1) i).1.2 = (outOf e t i).2.1 ∧
      (e.conf (t + 1) i).1.1 = (dynSystemC w (sweepTeam w).base.program).move (e.adv t)
        (fun j => (e.conf t j).1) i (outOf e t i).2.2 := by
  have hi : i ∈ e.sched t := by rw [hs]; exact Set.mem_univ i
  have h : e.conf (t + 1) i = _ := hf t i
  rw [h]
  exact ⟨Common.step_active _ _ _ _ _ hi, Common.step_active_light _ _ _ _ _ hi,
    Common.step_active_position _ _ _ _ _ hi⟩

/-- The register holds the round of the epoch. -/
theorem reg_eq (h0 : ∀ i, (show ℕ from (e.conf 0 i).1.2.reg) = 0) (t : ℕ)
    (i : Fin (sweepTeam w).base.program.agents) :
    (show ℕ from (e.conf t i).1.2.reg) = t % (w.D + 1) := by
  induction t with
  | zero => rw [h0, Nat.zero_mod]
  | succ t ih =>
    have h1 := (congrArg (fun l => (show ℕ from l.reg)) (conf_succ e hf hs t i).2.1).trans
      (outOf_eq e t i).2.2.1
    refine h1.trans ?_
    rw [ih, Nat.mod_add_mod]

/-- The status stored at the end of round t, read back by statOf, equals the status computed during round t by calcOf, because the next configuration stores exactly the computed control state and port. -/
theorem statOf_eq (t : ℕ) (i : Fin (sweepTeam w).base.program.agents) :
    statOf e t i = calcOf e t i := by
  obtain ⟨h1, h2, _⟩ := conf_succ e hf hs t i
  unfold statOf
  rw [h1, h2, (outOf_eq e t i).1, (outOf_eq e t i).2.1]
  exact Stat.dec_enc _

theorem act_eq (h0 : ∀ i, (show ℕ from (e.conf 0 i).1.2.reg) = 0) (t : ℕ)
    (i : Fin (sweepTeam w).base.program.agents) : (outOf e t i).2.2 =
      (statOf e t i).act (t % (w.D + 1)) (w.G.degree (e.position t i)) := by
  rw [(outOf_eq e t i).2.2.2, statOf_eq e hf hs, ← reg_eq e hf hs h0 t i]

/-- An admitted run of the engine is a run of the sweeping program. -/
def toSweepRun (h0 : ∀ i, (show ℕ from (e.conf 0 i).1.2.reg) = 0) (harb : Arbitrates e) :
    SweepRun w (sweepTeam w).base.program.agents where
  pos := e.position
  rep := fun t i => (e.conf t i).1.1.2
  now := statOf e
  graph := e.graphs
  win := fun t => (e.adv t).extra.winner
  now_succ := fun t i => by
    rw [statOf_eq e hf hs (t + 1), ← reg_eq e hf hs h0 (t + 1) i]
    rfl
  now_zero := fun i h => by
    rw [statOf_eq e hf hs 0]
    have hr := reg_eq e hf hs h0 0 i
    rw [Nat.zero_mod] at hr
    unfold calcOf Stat.next
    rw [ite_eq_left hr, ite_eq_left h]
  move := fun t i => by
    classical
    refine Eq.trans ?_ ((conf_succ e hf hs t i).2.2.trans ?_)
    · rfl
    · rw [act_eq e hf hs h0]
      generalize (statOf e t i).act (t % (w.D + 1)) (w.G.degree (e.position t i)) = a
      cases a <;> rfl
  arb := by
    rintro t v q hq ⟨i, hi, ha⟩
    have hreq : ∀ j, e.requests t v q j ↔ e.position t j = v ∧
        (statOf e t j).act (t % (w.D + 1)) (w.G.degree v) = .leave q := by
      intro j
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨h1, by rw [← h1, ← act_eq e hf hs h0]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [hs]; exact Set.mem_univ j, h1, by
          rw [← h1, ← act_eq e hf hs h0] at h2; exact h2⟩
    obtain ⟨j, h1, h2⟩ := harb t v q hq ⟨i, (hreq i).2 ⟨hi, ha⟩⟩
    exact ⟨j, h1, (hreq j).1 h2⟩

end Engine

/-- The degrees sum to at most twice the number of edges. -/
theorem sum_degree_le_edges (w : GraphAgentInstance) :
    ∑ v, w.G.degree v ≤ 2 * instanceEdges w := by
  classical
  let := w.hAdj
  have h : ∀ v, w.G.degree v ≤ w.H.degree v := by
    intro v
    have hinj : Function.Injective fun q : Fin (w.G.degree v) =>
        w.G.nbr v ⟨q.val, q.isLt.trans_le (w.G.degree_le v)⟩ := by
      intro q q' hq
      by_contra hne
      exact w.G.nbr_inj v _ _ q.isLt q'.isLt
        (fun h => hne (Fin.ext (Fin.mk.inj h))) hq
    have h1 : (Finset.univ.image fun q : Fin (w.G.degree v) =>
        w.G.nbr v ⟨q.val, q.isLt.trans_le (w.G.degree_le v)⟩) ⊆ w.H.neighborFinset v := by
      intro u hu
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hu
      exact (w.H.mem_neighborFinset v _).2 ((w.compat _ _).2 ⟨_, q.isLt, rfl⟩)
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      SimpleGraph.card_neighborFinset_eq_degree] at h2
  refine (Finset.sum_le_sum fun v _ => h v).trans (le_of_eq ?_)
  rw [w.H.sum_degrees_eq_twice_card_edges]
  rfl

/-- **The sweeping program explores** every admitted instance with at least `2m - n + 1` agents. -/
theorem sweep_solves (X : Parts) (hT : X.termination =
      Assumptions.Family.Termination.Return.meaning)
    (hSync : X.timing = Assumptions.Model.Timing.Sync.meaning) (w : GraphAgentInstance)
    (hteam : 2 * instanceEdges w + 1 - w.n ≤ w.team) :
    X.dynGoalTaskC (dynamicsReading .oneInterval) DynGoal.exploration (sweepTeam w) w := by
  have hagents : (sweepTeam w).base.program.agents = w.team := Nat.max_eq_right w.hteam
  have hsched : ∀ e : DynRunC (sweepTeam w) w, X.timing.predicate e.sched →
      ∀ t, e.sched t = Set.univ := by
    intro e he
    rw [hSync] at he
    exact he
  have hreg : ∀ (h : (sweepTeam w).base.program.agents = w.team) (e : DynRunC (sweepTeam w) w),
      e.conf 0 = X.dynInitialConfC w (sweepTeam w) h →
      ∀ i, (show ℕ from (e.conf 0 i).1.2.reg) = 0 := by
    intro h e h0 i
    rw [h0]
    rfl
  refine ⟨hagents, ⟨fun _ => sweepProgram.run_silent sweepProgram_silent _, ?_⟩, ?_⟩
  · refine ⟨Nat.size w.D, ?_⟩
    rintro b ⟨m, ⟨h, e, t, i, ht, h0, hok, rfl⟩, rfl⟩
    change Nat.size (show ℕ from (e.conf t i).1.2.reg) ≤ _
    rw [reg_eq e hok.1 (hsched e ht) (hreg h e h0) t i]
    exact Nat.size_le_size (Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos _)))
  · intro h e ht h0 hok
    rw [hT]
    change Specs.MovesAlongEdges e.graphs e.position ∧ ∃ T, Specs.TeamExploresBy e.position T
    refine ⟨e.movesAlongEdges hok.1, ?_⟩
    have hvis := (toSweepRun e hok.1 (hsched e ht) (hreg h e h0) hok.2.2.2.2).visits
      (sweepTeam w).base.program.hagents
      (by have := sum_degree_le_edges w; omega) hok.2.2.2.1.1 hok.2.2.2.1.2
    choose f i hi using hvis
    exact ⟨Finset.univ.sup f, fun v => ⟨f v, Finset.le_sup (Finset.mem_univ v), i v, hi v⟩⟩

/-! ## The instances: agents on `K₄` -/

/-- The ports of the complete graph on four nodes: port `q` of `v` leads to `v + q + 1`. -/
def portsK4 : PortGraph (Fin 4) 3 where
  degree := fun _ => 3
  degree_le := fun _ => le_rfl
  nbr := fun v q => ⟨(v.val + q.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  nbr_inj := by decide
  rev := fun _ q => ⟨2 - q.val, by omega⟩
  rev_valid := by decide
  rev_spec := by decide

/-- A team of `k` agents at one node of the complete graph on four nodes. -/
def teamK4 (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := 4
  D := 3
  G := portsK4
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := k
  hteam := hk
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- One agent on `K₄`. -/
abbrev soloK4 : GraphAgentInstance := teamK4 1 le_rfl

theorem soloK4_connected : soloK4.H.Connected :=
  (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin 4)).Connected)

/-- `K₄` without one edge is connected: two nodes have a common neighbour outside the edge. -/
theorem soloK4_cut (a b : Fin 4) :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a, b)}).Connected := by
  have key : ∀ a b x y : Fin 4, x ≠ y → s(x, y) ≠ s(a, b) ∨
      ∃ z, x ≠ z ∧ z ≠ y ∧ s(x, z) ≠ s(a, b) ∧ s(z, y) ≠ s(a, b) := by decide
  have : Nonempty (Fin 4) := ⟨0⟩
  refine ⟨fun x y => ?_⟩
  by_cases hxy : x = y
  · exact hxy ▸ SimpleGraph.Reachable.refl _
  · have adj : ∀ u v : Fin 4, u ≠ v → s(u, v) ≠ s(a, b) →
        ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a, b)}).Reachable u v := fun u v h1 h2 =>
      SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨h1, h2⟩)
    rcases key a b x y hxy with h | ⟨z, h1, h2, h3, h4⟩
    · exact adj x y hxy h
    · exact (adj x z h1 h3).trans (adj z y h2 h4)

theorem teamK4_ok (k : ℕ) (hk : 1 ≤ k) :
    parts_v_1_interval.instanceOk axes_v_1_interval (teamK4 k hk) :=
  ⟨hk, trivial, fun _ => hk, ⟨hk, le_rfl, fun _ => rfl⟩, trivial, soloK4_connected,
    fun _ => soloK4_connected, fun _ _ _ h => h.symm, hk, (inferInstance : Countable (Fin 4)),
    rfl, LabelSpaceOk.of_zero _ _ rfl⟩

theorem teamK4_edges (k : ℕ) (hk : 1 ≤ k) : model_v_1_interval.edges (teamK4 k hk) = 6 := by
  change (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- Every program is covered on the instance: rooted start, one agent, `m - n = 2`. -/
theorem soloK4_covers (alg : model_v_1_interval.Algo) (C : ℕ) :
    Covers model_v_1_interval
      (Bound.atMost fun w => model_v_1_interval.edges w - model_v_1_interval.size w) C alg soloK4 := by
  refine ⟨(composeUDynGoalC_admits _ _ _ _ _ _ _).2 (teamK4_ok 1 le_rfl), ?_⟩
  change 1 ≤ model_v_1_interval.edges soloK4 - 4
  rw [teamK4_edges]
  decide

/-- No program explores the instance. -/
theorem soloK4_not_solves (alg : model_v_1_interval.Algo) :
    ¬ model_v_1_interval.Solves alg soloK4 :=
  lone_agent_not_solves parts_v_1_interval (alg.1.run soloK4.team) soloK4 rfl rfl rfl
    soloK4_connected soloK4_cut (1 : Fin 4) (fun _ => (by decide : (0 : Fin 4) ≠ 1))

/-! ## The rows -/

/-- **Row R8** ([Dobrev2020Exploration], Theorem 1, p. 149): one program explores every graph with
every team of at least `2m - n + 1` agents, from every start. -/
theorem obligation_Dobrev2020Exploration_v_1_interval_0_at_model :
    Claims.dynamic_exploration.obligation_Dobrev2020Exploration_v_1_interval_0_at_model := by
  refine ⟨⟨sweepProgram, fun _ => sweepProgram_silent⟩, 0,
    ⟨teamK4 9 (by decide), (composeUDynGoalC_admits _ _ _ _ _ _ _).2 (teamK4_ok _ _), ?_⟩,
    trivial, trivial, trivial, fun w hw => ?_⟩
  · change 2 * model_v_1_interval.edges (teamK4 9 (by decide)) + 1 - 4 ≤ 9
    rw [teamK4_edges]
  · exact sweep_solves parts_v_1_interval rfl rfl w hw.2

/-- **[Dobrev2020Exploration], Theorem 2, p. 150, as a uniform question** (weaker than the row): no program explores every rooted instance with at most `m - n` agents. -/
theorem uniform_lower_question :
    QuestionOnT model_v_1_interval
      (fun w => Assumptions.Model.Initial.Rooted.meaning.ok w.start)
      (Bound.atMost (fun w => model_v_1_interval.edges w - model_v_1_interval.size w))
      Bound.finite Bound.finite Bound.finite :=
  QuestionOnT.of_forall fun alg C _ =>
    ⟨soloK4, soloK4_covers alg C, fun _ _ => rfl, soloK4_not_solves alg⟩

/-- The class of row R10 is inhabited. -/
theorem obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model_inhabited :
    Claims.dynamic_exploration.obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model_inhabited :=
  ⟨⟨idleDynUniform, fun _ _ _ _ _ => rfl⟩, soloK4,
    (composeUDynGoalC_admits _ _ _ _ _ _ _).2 (teamK4_ok 1 le_rfl), fun _ _ => rfl⟩

end

end MobilityMatters.Survey.DynamicExploration.RowsV1Interval
