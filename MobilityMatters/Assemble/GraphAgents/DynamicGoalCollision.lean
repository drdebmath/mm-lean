module

public import MobilityMatters.Assemble.GraphAgents.DynamicGoal

@[expose] public section

/-!
# Collision runs and collision-free agreement of the dynamic builders (hub task 1642)

| Source | Lean name | Status |
|---|---|---|
| Dobrev2020Exploration, §2 p. 148, §3 p. 149 | `collisionRun_round0`, `collisionRun_winner_crosses`, `collisionRun_loser_reported` | PROVED |
| Dobrev2020Exploration, §2 p. 148 | `absentRun_winner_reported`, `absentRun_loser_reported` | PROVED |
| Model sanity | `collisionRunOn_ok` (admitted by `dynamicsReading .oneInterval`) | PROVED |
| Collision-free agreement | `DynRunC.toPlain_execOk`, `DynRun.toCollision_execOk` | PROVED |

**Collision runs.** On the triangle `K_3` with the ring ports, two agents start at node `0`
and both request port `0` in round `0` (`collisionProgram`).  The adversary's arbiter awards
the port to agent `0`.  With the full graph in round `0`, agent `0` crosses to node `1` and
agent `1` stays and reads the collision report at its next activation (round `1`).  With the
edge `{0, 1}` absent in round `0` (the round graph is the path `0 - 2 - 1`, still connected),
agent `0` stays and reads the absent-edge report, and agent `1` reads the collision report.
Both runs are runs of the engine `dynSystemC` / `dynAlgorithmC` of hub task 383 and are admitted
by `X.DynExecOkC (dynamicsReading .oneInterval)` for every parts record `X`.

**Collision-free agreement.** A plain program `a` runs in the collision engine as
`DynProgram.ofPlain a`, which ignores the report.  Two restrictions are needed, and stated:

* `ArrivalBlind`: the collision view hides the inherited reverse-port map
  (`arrival := id`, see `dynSystemC`), the plain view shows it; a program that reads it
  behaves differently in the two engines.
* in-range requests (`DynRunC.InRange`, `DynRun.InRange`): the plain engine moves an agent
  that requests an out-of-range port to the unconstrained `nbr` value, the collision engine
  keeps it in place.

Under these, on runs where no two active agents at one node request the same port in the same
round (`DynRunC.CollisionFree`, `DynRun.CollisionFree`), an admitted collision run projects to
an admitted plain run with the same positions and round graphs (`DynRunC.toPlain_execOk`), and
every admitted plain run lifts to an admitted collision run that projects back to it
(`DynRun.toCollision_execOk`, `DynRun.toCollision_toPlain`).  The projection is the one
`DynGoal` reads: positions and round graphs.
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

noncomputable section

/-! ## Collision-free agreement -/

/-- The plain program does not read the arrival ports of its view. -/
def ArrivalBlind (p : GraphAgentProgram) : Prop :=
  ∀ D (s : Fin p.states) (v : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ)
    (f : Fin D → Fin D), p.compute D s { v with arrival := f } = p.compute D s v

/-- A plain algorithm run in the collision engine: it ignores the move report. -/
abbrev DynProgram.ofPlain (a : GraphAgentAlgorithm) : DynProgram where
  base := a
  compute := fun D s v _ => a.program.compute D s v

theorem DynProgram.ofPlain_silent {a : GraphAgentAlgorithm} (h : a.program.Silent) :
    (DynProgram.ofPlain a).Silent :=
  fun D s v _ => h D s v

variable {a : GraphAgentAlgorithm} {w : GraphAgentInstance}

/-- Forget the reports of a collision configuration. -/
def projConfC (c : Common.Configuration (dynSystemC w a.program) a.program.stateType) :
    Common.Configuration (dynSystem w a.program) a.program.stateType :=
  fun i => (((c i).1.1.1, (c i).1.2), (c i).2)

/-- Forget the arbitration of a collision round. -/
def projAdv (env : (dynSystemC w a.program).Adv) : (dynSystem w a.program).Adv :=
  (⟨env.board, env.extra.graph⟩ : AgentEnv (Fin w.n) ℕ (SimpleGraph (Fin w.n)))

/-- The action computed by agent `i` in a collision round. -/
def actC {p : DynProgram} (env : (dynSystemC w p.base.program).Adv)
    (c : Common.Configuration (dynSystemC w p.base.program) p.base.program.stateType)
    (i : Fin p.base.program.agents) : AgentAct (Fin w.D) :=
  ((dynAlgorithmC p w).compute (c i).2
    ((dynSystemC w p.base.program).look env (fun j => (c j).1) i)).2.2

/-- The action computed by agent `i` in a plain dynamic round. -/
def actP (env : (dynSystem w a.program).Adv)
    (c : Common.Configuration (dynSystem w a.program) a.program.stateType)
    (i : Fin a.program.agents) : AgentAct (Fin w.D) :=
  ((dynAlgorithm a.program w).compute (c i).2
    ((dynSystem w a.program).look env (fun j => (c j).1) i)).2.2

/-- An arrival-blind program computes the same output in both engines. -/
theorem computeC_ofPlain (hb : ArrivalBlind a.program) (env : (dynSystemC w a.program).Adv)
    (c : Common.Configuration (dynSystemC w a.program) a.program.stateType)
    (i : Fin a.program.agents) :
    (dynAlgorithmC (DynProgram.ofPlain a) w).compute (c i).2
        ((dynSystemC w a.program).look env (fun j => (c j).1) i) =
      (dynAlgorithm a.program w).compute (projConfC c i).2
        ((dynSystem w a.program).look (projAdv env) (fun j => (projConfC c j).1) i) :=
  congrArg (fun out : Fin a.program.states × a.program.Mem w.D × AgentAct (Fin w.D) =>
      (out.1, ({ out.2.1 with
        label := ((dynSystem w a.program).look (projAdv env)
          (fun j => (projConfC c j).1) i).own.label } : a.program.Mem w.D), out.2.2))
    (hb w.D (c i).2 ((dynSystem w a.program).look (projAdv env)
      (fun j => (projConfC c j).1) i) id)

theorem actC_ofPlain (hb : ArrivalBlind a.program) (env : (dynSystemC w a.program).Adv)
    (c : Common.Configuration (dynSystemC w a.program) a.program.stateType)
    (i : Fin a.program.agents) :
    actC (p := DynProgram.ofPlain a) env c i = actP (projAdv env) (projConfC c) i :=
  congrArg (fun out => out.2.2) (computeC_ofPlain hb env c i)

/-- One round agrees under the projection when every request of `i` is valid and won by `i`. -/
theorem step_projC (hb : ArrivalBlind a.program) (A : Set (Fin a.program.agents))
    (env : (dynSystemC w a.program).Adv)
    (c : Common.Configuration (dynSystemC w a.program) a.program.stateType)
    (i : Fin a.program.agents)
    (hwin : i ∈ A → ∀ q, actC (p := DynProgram.ofPlain a) env c i = .leave q →
      q.val < w.G.degree (c i).1.1.1 ∧ env.extra.winner (c i).1.1.1 q = some i) :
    projConfC (Common.step (dynSystemC w a.program) (dynAlgorithmC (DynProgram.ofPlain a) w)
        A env c) i =
      Common.step (dynSystem w a.program) (dynAlgorithm a.program w) A (projAdv env)
        (projConfC c) i := by
  classical
  by_cases hi : i ∈ A
  · have hc := computeC_ofPlain hb env c i
    have hact := actC_ofPlain hb env c i
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change (Common.step (dynSystemC w a.program) (dynAlgorithmC (DynProgram.ofPlain a) w)
        A env c i).1.1.1 = _
      rw [Common.step_active_position _ _ _ _ _ hi, Common.step_active_position _ _ _ _ _ hi]
      have hw : ∀ q, ((dynAlgorithmC (DynProgram.ofPlain a) w).compute (c i).2
          ((dynSystemC w a.program).look env (fun j => (c j).1) i)).2.2 = .leave q →
          q.val < w.G.degree (c i).1.1.1 ∧ env.extra.winner (c i).1.1.1 q = some i := hwin hi
      have hact' := congrArg Prod.snd (congrArg Prod.snd hc)
      rw [← hact']
      clear hact hact' hc hwin
      revert hw
      generalize ((dynAlgorithmC (DynProgram.ofPlain a) w).compute (c i).2
        ((dynSystemC w a.program).look env (fun j => (c j).1) i)).2.2 = act
      intro hw
      cases act with
      | stay => simp [dynSystemC, dynSystem, dynMoveBlocked, projConfC, graphAgentSystem,
          labelledAgentSystem]
      | terminate => simp [dynSystemC, dynSystem, dynMoveBlocked, projConfC, graphAgentSystem,
          labelledAgentSystem]
      | leave q =>
        obtain ⟨hq, hwq⟩ := hw q rfl
        by_cases hadj : env.extra.graph.Adj (c i).1.1.1 (w.G.nbr (c i).1.1.1 q)
        · simp [dynSystemC, dynSystem, dynMoveBlocked, projConfC, projAdv, graphAgentSystem,
            labelledAgentSystem, hq, hwq, hadj]
        · simp [dynSystemC, dynSystem, dynMoveBlocked, projConfC, projAdv, graphAgentSystem,
            labelledAgentSystem, hq, hwq, hadj]
    · change (Common.step (dynSystemC w a.program) (dynAlgorithmC (DynProgram.ofPlain a) w)
        A env c i).1.2 = _
      rw [Common.step_active_light _ _ _ _ _ hi, Common.step_active_light _ _ _ _ _ hi]
      exact congrArg (fun out => out.2.1) hc
    · change (Common.step (dynSystemC w a.program) (dynAlgorithmC (DynProgram.ofPlain a) w)
        A env c i).2 = _
      rw [Common.step_active _ _ _ _ _ hi, Common.step_active _ _ _ _ _ hi]
      exact congrArg (fun out => out.1) hc
  · change (((Common.step (dynSystemC w a.program) (dynAlgorithmC (DynProgram.ofPlain a) w)
        A env c i).1.1.1, _), _) = _
    rw [Common.step_inactive _ _ _ _ _ hi, Common.step_inactive _ _ _ _ _ hi]
    rfl

/-! ### From collision runs to plain runs -/

/-- No two requesters of one port in one round. -/
def DynRunC.CollisionFree {p : DynProgram} (e : DynRunC p w) : Prop :=
  ∀ t v q i j, e.requests t v q i → e.requests t v q j → i = j

/-- Every request names a valid port of the requester's node. -/
def DynRunC.InRange {p : DynProgram} (e : DynRunC p w) : Prop :=
  ∀ t v q i, e.requests t v q i → q.val < w.G.degree v

/-- The plain run of a collision run: reports and arbitration forgotten. -/
def DynRunC.toPlain (e : DynRunC (DynProgram.ofPlain a) w) : DynRun a w where
  conf := fun t => projConfC (e.conf t)
  sched := e.sched
  adv := fun t => projAdv (e.adv t)

theorem DynRunC.toPlain_noFaults (hb : ArrivalBlind a.program)
    (e : DynRunC (DynProgram.ofPlain a) w) (hf : Common.NoFaults e) (harb : Arbitrates e)
    (hcf : e.CollisionFree) (hr : e.InRange) : Common.NoFaults e.toPlain := by
  intro t i
  show projConfC (e.conf (t + 1)) i = Common.step (dynSystem w a.program)
    (dynAlgorithm a.program w) (e.sched t) (projAdv (e.adv t)) (projConfC (e.conf t)) i
  rw [← step_projC hb (e.sched t) (e.adv t) (e.conf t) i ?_]
  · unfold projConfC
    rw [hf t i]
  · intro hi q hq
    have hreq : e.requests t (e.conf t i).1.1.1 q i := ⟨hi, rfl, hq⟩
    refine ⟨hr _ _ _ _ hreq, ?_⟩
    obtain ⟨j, hj, hreqj⟩ := harb t _ q (hr _ _ _ _ hreq) ⟨i, hreq⟩
    rw [hj, hcf _ _ _ _ _ hreqj hreq]

/-- **Collision-free agreement, forward.** An admitted collision run on a collision-free,
in-range schedule projects to an admitted plain run with the same positions and round graphs. -/
theorem DynRunC.toPlain_execOk (X : Parts) (graphs : GraphReading)
    (hb : ArrivalBlind a.program) (e : DynRunC (DynProgram.ofPlain a) w)
    (hok : X.DynExecOkC graphs w e) (hcf : e.CollisionFree) (hr : e.InRange) :
    X.DynExecOk graphs w e.toPlain ∧ e.toPlain.sched = e.sched ∧
      (∀ t i, (e.toPlain.conf t i).1.1 = e.position t i) ∧
      (fun t => (e.toPlain.adv t).extra) = e.graphs :=
  ⟨⟨e.toPlain_noFaults hb hok.1 hok.2.2.2.2 hcf hr, hok.2.1, hok.2.2.1, hok.2.2.2.1⟩,
    rfl, fun _ _ => rfl, rfl⟩

theorem DynRunC.toPlain_init (X : Parts) (e : DynRunC (DynProgram.ofPlain a) w)
    (h : a.program.agents = w.team) (h0 : e.conf 0 = X.dynInitialConfC w (DynProgram.ofPlain a) h) :
    e.toPlain.conf 0 = X.dynInitialConf w a.program h := by
  show projConfC (e.conf 0) = _
  rw [h0]
  rfl

/-! ### From plain runs to collision runs -/

/-- No two active agents at one node request the same port in one round. -/
def DynRun.CollisionFree (e : DynRun a w) : Prop :=
  ∀ t i j q, i ∈ e.sched t → j ∈ e.sched t → (e.conf t i).1.1 = (e.conf t j).1.1 →
    actP (e.adv t) (e.conf t) i = .leave q → actP (e.adv t) (e.conf t) j = .leave q → i = j

/-- Every request of an active agent names a valid port of its node. -/
def DynRun.InRange (e : DynRun a w) : Prop :=
  ∀ t i q, i ∈ e.sched t → actP (e.adv t) (e.conf t) i = .leave q →
    q.val < w.G.degree (e.conf t i).1.1

/-- Add reports to a plain configuration. -/
def liftConfC (c : Common.Configuration (dynSystem w a.program) a.program.stateType)
    (r : Fin a.program.agents → DynMoveReport (Fin w.D)) :
    Common.Configuration (dynSystemC w a.program) a.program.stateType :=
  fun i => ((((c i).1.1, r i), (c i).1.2), (c i).2)

/-- The arbiter awards each requested port to one of its requesters. -/
def plainWinner (e : DynRun a w) (t : ℕ) : Fin w.n → Fin w.D → Option (Fin a.program.agents) :=
  by
  classical
  exact fun v q =>
    if h : ∃ i, i ∈ e.sched t ∧ (e.conf t i).1.1 = v ∧ actP (e.adv t) (e.conf t) i = .leave q
    then some (Classical.choose h) else none

/-- The collision round of a plain round: its graph and the arbiter `plainWinner`. -/
def liftAdv (e : DynRun a w) (t : ℕ) : (dynSystemC w a.program).Adv :=
  (⟨(e.adv t).board, ⟨(e.adv t).extra, plainWinner e t⟩⟩ :
    AgentEnv (Fin w.n) ℕ (PortArbitration w a.program.agents))

/-- The reports of the lifted run, computed by the collision engine round by round. -/
def liftReports (e : DynRun a w) : ℕ → Fin a.program.agents → DynMoveReport (Fin w.D)
  | 0 => fun _ => .stayed
  | t + 1 => fun i => by
    classical
    exact if i ∈ e.sched t then
      ((dynSystemC w a.program).move (liftAdv e t)
        (fun j => (liftConfC (e.conf t) (liftReports e t) j).1) i
        (actC (p := DynProgram.ofPlain a) (liftAdv e t)
          (liftConfC (e.conf t) (liftReports e t)) i)).2
    else liftReports e t i

/-- The collision run of a plain run. -/
def DynRun.toCollision (e : DynRun a w) : DynRunC (DynProgram.ofPlain a) w where
  conf := fun t => liftConfC (e.conf t) (liftReports e t)
  sched := e.sched
  adv := liftAdv e

theorem DynRun.toCollision_toPlain (e : DynRun a w) : e.toCollision.toPlain = e := rfl

private theorem actP_of_lift (hb : ArrivalBlind a.program) (e : DynRun a w) (t : ℕ)
    (i : Fin a.program.agents) :
    actC (p := DynProgram.ofPlain a) (liftAdv e t) (liftConfC (e.conf t) (liftReports e t)) i =
      actP (e.adv t) (e.conf t) i :=
  actC_ofPlain hb _ _ i

private theorem plainWinner_eq (e : DynRun a w) (hcf : e.CollisionFree) {t : ℕ}
    {i : Fin a.program.agents} {q : Fin w.D} (hi : i ∈ e.sched t)
    (hq : actP (e.adv t) (e.conf t) i = .leave q) :
    plainWinner e t (e.conf t i).1.1 q = some i := by
  classical
  have hex : ∃ j, j ∈ e.sched t ∧ (e.conf t j).1.1 = (e.conf t i).1.1 ∧
      actP (e.adv t) (e.conf t) j = .leave q := ⟨i, hi, rfl, hq⟩
  unfold plainWinner
  rw [dite_eq_left hex]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
  exact congrArg some (hcf t _ _ q h1 hi h2 h3 hq)

theorem DynRun.toCollision_noFaults (hb : ArrivalBlind a.program) (e : DynRun a w)
    (hf : Common.NoFaults e) (hcf : e.CollisionFree) (hr : e.InRange) :
    Common.NoFaults e.toCollision := by
  classical
  intro t i
  show liftConfC (e.conf (t + 1)) (liftReports e (t + 1)) i =
    Common.step (dynSystemC w a.program) (dynAlgorithmC (DynProgram.ofPlain a) w) (e.sched t)
      (liftAdv e t) (liftConfC (e.conf t) (liftReports e t)) i
  by_cases hi : i ∈ e.sched t
  · have hp := step_projC hb (e.sched t) (liftAdv e t) (liftConfC (e.conf t) (liftReports e t)) i
      (fun _ q hq => by
        have hq' : actP (e.adv t) (e.conf t) i = .leave q := (actP_of_lift hb e t i).symm.trans hq
        exact ⟨hr t i q hi hq', plainWinner_eq e hcf hi hq'⟩)
    have hp' : projConfC (Common.step (dynSystemC w a.program)
        (dynAlgorithmC (DynProgram.ofPlain a) w) (e.sched t) (liftAdv e t)
        (liftConfC (e.conf t) (liftReports e t))) i = e.conf (t + 1) i :=
      hp.trans (hf t i).symm
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
    · exact (congrArg (fun x => x.1.1) hp').symm
    · show liftReports e (t + 1) i = _
      rw [Common.step_active_position _ _ _ _ _ hi]
      simp only [liftReports, ite_eq_left hi]
      rfl
    · exact (congrArg (fun x => x.1.2) hp').symm
    · exact (congrArg (fun x => x.2) hp').symm
  · rw [Common.step_inactive _ _ _ _ _ hi]
    have hu := Common.RelaxedExecution.inactive_unchanged (hf t i) hi
    simp only [liftConfC, liftReports, ite_eq_right hi, hu]

theorem DynRun.toCollision_arbitrates (hb : ArrivalBlind a.program) (e : DynRun a w)
    (hcf : e.CollisionFree) : Arbitrates e.toCollision := by
  rintro t v q _ ⟨i, hi, rfl, hq⟩
  have hq' : actP (e.adv t) (e.conf t) i = .leave q := (actP_of_lift hb e t i).symm.trans hq
  exact ⟨i, plainWinner_eq e hcf hi hq', hi, rfl, hq⟩

/-- **Collision-free agreement, converse.** An admitted plain run on a collision-free, in-range
schedule lifts to an admitted collision run with the same schedule, positions and round graphs,
which projects back to it. -/
theorem DynRun.toCollision_execOk (X : Parts) (graphs : GraphReading)
    (hb : ArrivalBlind a.program) (e : DynRun a w) (hok : X.DynExecOk graphs w e)
    (hcf : e.CollisionFree) (hr : e.InRange) :
    X.DynExecOkC graphs w e.toCollision ∧ e.toCollision.sched = e.sched ∧
      (∀ t i, e.toCollision.position t i = (e.conf t i).1.1) ∧
      e.toCollision.graphs = (fun t => (e.adv t).extra) ∧ e.toCollision.toPlain = e :=
  ⟨⟨e.toCollision_noFaults hb hok.1 hcf hr, hok.2.1, hok.2.2.1, hok.2.2.2,
    e.toCollision_arbitrates hb hcf⟩, rfl, fun _ _ => rfl, rfl, rfl⟩

theorem DynRun.toCollision_init (X : Parts) (e : DynRun a w) (h : a.program.agents = w.team)
    (h0 : e.conf 0 = X.dynInitialConf w a.program h) :
    e.toCollision.conf 0 = X.dynInitialConfC w (DynProgram.ofPlain a) h := by
  show liftConfC (e.conf 0) (fun _ => .stayed) = _
  rw [h0]
  rfl

/-! ## Collision runs -/

/-- The triangle `K_3` with the ring ports (port `0` to the next node, port `1` to the previous
one), two agents both starting at node `0`. -/
def collisionTriangle : GraphAgentInstance where
  n := 3
  D := 2
  G := ComposeFacts.ring3PortGraph
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 2
  hteam := by decide
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := 2
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

instance : NeZero collisionTriangle.n := ⟨by decide⟩

/-- Port `0` of the triangle. -/
def port0 : Fin collisionTriangle.D := ⟨0, by decide⟩

/-- Two agents: in state `0` an agent requests port `0`, then it is in state `1` and stays. -/
def collisionProgram : DynProgram where
  base :=
    { program :=
        { agents := 2, hagents := by decide, states := 2, hstates := by decide
          dataStates := 1, hdata := le_rfl
          init := 0
          initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
          compute := fun _ _ snap => (1, snap.own, .stay) }
      output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩ }
  compute := fun D s snap _ =>
    (1, snap.own, if h : s.val = 0 ∧ 0 < D then .leave ⟨0, h.2⟩ else .stay)

instance : NeZero collisionProgram.base.program.agents := ⟨by decide⟩

/-- The round graph of the absent-edge run: the triangle without the edge `{0, 1}`. -/
def absentGraph : SimpleGraph (Fin 3) where
  Adj u v := u ≠ v ∧ u.val + v.val ≠ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel absentGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ u.val + v.val ≠ 1))

theorem absentGraph_connected : absentGraph.Connected := by decide

/-- The adversary's round: blank boards, the round graph `G`, agent `0` wins every port. -/
def collisionEnv (G : SimpleGraph (Fin 3)) : (dynSystemC collisionTriangle
    collisionProgram.base.program).Adv :=
  (⟨fun _ => 0, ⟨G, fun _ _ => some 0⟩⟩ :
    AgentEnv (Fin 3) ℕ (PortArbitration collisionTriangle 2))

/-- The configurations of the synchronous run of the engine with round graph `G`. -/
def collisionConf (X : Parts) (G : SimpleGraph (Fin 3)) : ℕ →
    Common.Configuration (dynSystemC collisionTriangle collisionProgram.base.program)
      collisionProgram.base.program.stateType
  | 0 => X.dynInitialConfC collisionTriangle collisionProgram rfl
  | t + 1 => Common.step _ (dynAlgorithmC collisionProgram collisionTriangle) Set.univ
      (collisionEnv G) (collisionConf X G t)

/-- The synchronous run of the collision engine with round graph `G` in every round. -/
def collisionRunOn (X : Parts) (G : SimpleGraph (Fin 3)) :
    DynRunC collisionProgram collisionTriangle where
  conf := collisionConf X G
  sched := fun _ => Set.univ
  adv := fun _ => collisionEnv G

theorem collisionRunOn_noFaults (X : Parts) (G : SimpleGraph (Fin 3)) :
    Common.NoFaults (collisionRunOn X G) := fun _ _ => rfl

private theorem collision_state_succ (X : Parts) (G : SimpleGraph (Fin 3)) (t : ℕ) (i : Fin 2) :
    ((collisionRunOn X G).conf (t + 1) i).2 = (1 : Fin 2) :=
  Common.step_active _ _ _ _ _ (Set.mem_univ i)

private theorem collision_requests_zero (X : Parts) (G : SimpleGraph (Fin 3)) (i : Fin 2) :
    (collisionRunOn X G).requests 0 0 port0 i :=
  ⟨Set.mem_univ i, rfl, rfl⟩

private theorem collision_requests_iff (X : Parts) (G : SimpleGraph (Fin 3)) {t : ℕ}
    {v : Fin 3} {q : Fin 2} {i : Fin 2} (h : (collisionRunOn X G).requests t v q i) :
    t = 0 ∧ v = 0 ∧ q = port0 := by
  obtain ⟨_, hv, hq⟩ := h
  cases t with
  | zero =>
    refine ⟨rfl, hv.symm, ?_⟩
    have : (AgentAct.leave port0 : AgentAct (Fin 2)) = .leave q := hq
    exact (AgentAct.leave.inj this).symm
  | succ t =>
    have hs := collision_state_succ X G t i
    change (if h : ((collisionRunOn X G).conf (t + 1) i).2.val = 0 ∧ 0 < 2 then
      AgentAct.leave (⟨0, h.2⟩ : Fin 2) else .stay) = .leave q at hq
    rw [dite_eq_right (by rw [hs]; decide)] at hq
    cases hq

/-- **The collision runs are admitted** by the 1-interval reading, for every parts record, when the
round graph is a connected spanning subgraph of the triangle; they start at the parts' initial
configuration. -/
theorem collisionRunOn_ok (X : Parts) (G : SimpleGraph (Fin 3)) (hG : G.Connected) :
    X.DynExecOkC (dynamicsReading .oneInterval) collisionTriangle (collisionRunOn X G) ∧
      (collisionRunOn X G).conf 0 = X.dynInitialConfC collisionTriangle collisionProgram rfl ∧
      ∀ t, (collisionRunOn X G).sched t = Set.univ := by
  refine ⟨⟨collisionRunOn_noFaults X G, fun _ _ _ => rfl, fun _ => rfl,
    ⟨fun _ => le_top, fun _ => hG⟩, ?_⟩, rfl, fun _ => rfl⟩
  rintro t v q _ ⟨i, hi⟩
  obtain ⟨rfl, rfl, rfl⟩ := collision_requests_iff X G hi
  exact ⟨0, rfl, collision_requests_zero X G 0⟩

theorem collisionTriangle_full_connected : (⊤ : SimpleGraph (Fin 3)).Connected := by decide

open Classical in
/-- The positions and reports after round `0`. -/
private theorem collision_pos_one (X : Parts) (G : SimpleGraph (Fin 3)) (i : Fin 2) :
    ((collisionRunOn X G).conf 1 i).1.1 =
      if i = 0 then
        (if G.Adj 0 (collisionTriangle.G.nbr 0 port0) then
          (collisionTriangle.G.nbr 0 port0, DynMoveReport.arrived (collisionTriangle.G.rev 0 port0))
        else (0, .absent))
      else (0, .collision) := by
  classical
  have hpos := Common.step_active_position
    (dynSystemC collisionTriangle collisionProgram.base.program)
    (dynAlgorithmC collisionProgram collisionTriangle) Set.univ (collisionEnv G)
    (collisionConf X G 0) (Set.mem_univ i)
  show (collisionConf X G 1 i).1.1 = _
  rw [show collisionConf X G 1 = Common.step _ (dynAlgorithmC collisionProgram collisionTriangle)
    Set.univ (collisionEnv G) (collisionConf X G 0) from rfl, hpos]
  change (dynSystemC collisionTriangle collisionProgram.base.program).move (collisionEnv G)
    _ i (.leave port0) = _
  have h0 : ∀ j, (collisionConf X G 0 j).1.1.1 = 0 := fun _ => rfl
  have hd : ∀ v, ComposeFacts.ring3PortGraph.degree v = 2 := fun _ => rfl
  clear hpos
  dsimp only [dynSystemC, collisionEnv]
  rw [h0 i]
  rw [ite_eq_left (show port0.val < collisionTriangle.G.degree 0 by decide)]
  by_cases hi : i = 0
  · subst hi
    rw [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    exact ite_eq_left rfl
  · rw [ite_eq_right hi]
    exact ite_eq_right (fun h => hi (Option.some_inj.1 h).symm)

/-- **Round `0`**: both agents stand at node `0` and request port `0`, and the adversary's arbiter
awards the port to agent `0`. -/
theorem collisionRun_round0 (X : Parts) (G : SimpleGraph (Fin 3)) :
    (∀ i, (collisionRunOn X G).position 0 i = 0 ∧ (collisionRunOn X G).requests 0 0 port0 i) ∧
      ((collisionRunOn X G).adv 0).extra.winner 0 port0 = some 0 :=
  ⟨fun i => ⟨rfl, collision_requests_zero X G i⟩, rfl⟩

/-- **The winner crosses**: with the edge `{0, 1}` present in round `0`, agent `0` is at node `1`
after round `0` and reads the arrival report at its next activation. -/
theorem collisionRun_winner_crosses (X : Parts) :
    let e := collisionRunOn X ⊤
    (e.graphs 0).Adj 0 (collisionTriangle.G.nbr 0 port0) ∧
      e.position 1 0 = collisionTriangle.G.nbr 0 port0 ∧ e.position 1 0 = 1 ∧ 0 ∈ e.sched 1 ∧
      ((dynSystemC collisionTriangle collisionProgram.base.program).look (e.adv 1)
        (fun j => (e.conf 1 j).1) 0).2 = .arrived (collisionTriangle.G.rev 0 port0) := by
  have h := collision_pos_one X ⊤ 0
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 (collisionTriangle.G.nbr 0 port0) :=
    (SimpleGraph.top_adj _ _).2 (fun h => absurd (congrArg Fin.val h) (by decide))
  rw [ite_eq_left (rfl : (0 : Fin 2) = 0), ite_eq_left hadj] at h
  refine ⟨hadj, congrArg Prod.fst h, (congrArg Prod.fst h).trans (by decide), Set.mem_univ _,
    congrArg Prod.snd h⟩

/-- **The loser stays and is told**: agent `1` lost the arbitration of port `0` in round `0`, it
is still at node `0` and reads the collision report at its next activation. -/
theorem collisionRun_loser_reported (X : Parts) (G : SimpleGraph (Fin 3)) :
    let e := collisionRunOn X G
    e.position 1 1 = 0 ∧ 1 ∈ e.sched 1 ∧
      ((dynSystemC collisionTriangle collisionProgram.base.program).look (e.adv 1)
        (fun j => (e.conf 1 j).1) 1).2 = .collision := by
  have h := collision_pos_one X G 1
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h
  exact ⟨congrArg Prod.fst h, Set.mem_univ _, congrArg Prod.snd h⟩

/-- **The winner meets an absent edge**: with the edge `{0, 1}` absent in round `0` (the round
graph `absentGraph` is connected), agent `0` wins port `0`, stays at node `0`, and reads the
absent-edge report at its next activation. -/
theorem absentRun_winner_reported (X : Parts) :
    let e := collisionRunOn X absentGraph
    ¬ (e.graphs 0).Adj 0 (collisionTriangle.G.nbr 0 port0) ∧
      (e.adv 0).extra.winner 0 port0 = some 0 ∧ e.requests 0 0 port0 0 ∧
      e.position 1 0 = 0 ∧ 0 ∈ e.sched 1 ∧
      ((dynSystemC collisionTriangle collisionProgram.base.program).look (e.adv 1)
        (fun j => (e.conf 1 j).1) 0).2 = .absent := by
  have h := collision_pos_one X absentGraph 0
  have hadj : ¬ absentGraph.Adj 0 (collisionTriangle.G.nbr 0 port0) := fun h => h.2 (by decide)
  rw [ite_eq_left (rfl : (0 : Fin 2) = 0), ite_eq_right hadj] at h
  exact ⟨hadj, rfl, collision_requests_zero X _ 0, congrArg Prod.fst h, Set.mem_univ _,
    congrArg Prod.snd h⟩

/-- In the absent-edge run the loser still receives the collision report, not the absent one. -/
theorem absentRun_loser_reported (X : Parts) :
    let e := collisionRunOn X absentGraph
    e.position 1 1 = 0 ∧
      ((dynSystemC collisionTriangle collisionProgram.base.program).look (e.adv 1)
        (fun j => (e.conf 1 j).1) 1).2 = .collision :=
  ⟨(collisionRun_loser_reported X absentGraph).1, (collisionRun_loser_reported X absentGraph).2.2⟩

/-- Both concrete runs are admitted by the 1-interval reading. -/
theorem collision_absent_runs_ok (X : Parts) :
    X.DynExecOkC (dynamicsReading .oneInterval) collisionTriangle (collisionRunOn X ⊤) ∧
      X.DynExecOkC (dynamicsReading .oneInterval) collisionTriangle
        (collisionRunOn X absentGraph) :=
  ⟨(collisionRunOn_ok X ⊤ collisionTriangle_full_connected).1,
    (collisionRunOn_ok X absentGraph absentGraph_connected).1⟩


end

end MobilityMatters.Assemble.GraphAgents.Compose
