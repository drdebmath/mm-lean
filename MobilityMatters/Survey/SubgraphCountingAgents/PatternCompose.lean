module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Graphs.PortGraphMask

@[expose] public section

/-!
# The engine-bridge declarations shared by the butterfly and triangle rows

Declarations that `ButterflyBridge` and `TriangleBridge` each repeated word for word (hub task
6434). Nothing new is proved here. The repeated phase composition lives in `TriangleCompose`,
which `ButterflyCompose` imports.

| source | Lean name | status |
|---|---|---|
| engine run of the uniform program of a rule | `maskW`, `toProgram`, `Exec`, `ePos`, `eLt`, `eO`, `eO_eq`, `sys_move`, `engine_step` | PROVED |
| connected instances have a port | `degree_pos` | PROVED |
| the one-node instance | `onePG0`, `oneInst`, `oneInst_connected` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.PatternCompose

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The instance `w` on the masked graph `w.G.mask` (same nodes, underlying graph, team, labels:
the masked ports are not edges). -/
abbrev maskW (w : GraphAgentInstance) : GraphAgentInstance :=
  { w with
    G := w.G.mask
    compat := fun v u => by
      rw [w.compat v u]
      exact (MobilityMatters.Graphs.AgentsRound.PortGraph.mask_adj_iff w.G v u).symm }

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **The uniform program of a rule**: one control state, `ds` data values and a register; its
Compute applies the rule to the degree, the reverse ports (`arrival`), the own light and the
co-located lights of the view. -/
noncomputable def toProgram (ds : ℕ) (hds : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
    (out : ∀ D, TMem ds D → Option ℕ) :
    GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := ds
  hdata := hds
  usesReg := true
  init := 0
  initLight := init
  compute := fun D s v => (s, rule D v.degree v.arrival v.own v.others)
  output := fun D => ⟨fun _ v => ⟨none, none, none, out D v.own⟩⟩

/-! ## The engine run of the program -/

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The executions of the program run by a team of `k` agents on the instance `w`. -/
abbrev Exec (ds : ℕ) (hds : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
    (out : ∀ D, TMem ds D → Option ℕ)
    (w : GraphAgentInstance) (k : ℕ) : Type :=
  Common.RelaxedExecution (graphAgentSystem w ((toProgram ds hds rule init out).runProgram k))
    (((toProgram ds hds rule init out).runProgram k).toAlgorithm w)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The position of an agent in an engine run. -/
def ePos {ds : ℕ} {hds : 1 ≤ ds} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init out w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init out).runProgram k).agents) : Fin w.n :=
  (e.conf t i).1.1

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The light of an agent in an engine run. -/
def eLt {ds : ℕ} {hds : 1 ≤ ds} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init out w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init out).runProgram k).agents) : TMem ds w.D :=
  (e.conf t i).1.2

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The lights of the co-located agents, as the uniform view (`collapseView`) shows them. -/
noncomputable def eO {ds : ℕ} {hds : 1 ≤ ds} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init out w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init out).runProgram k).agents) : Multiset (TMem ds w.D) :=
  (collapseView ((graphAgentSystem w ((toProgram ds hds rule init out).runProgram k)).look (e.adv t)
    (fun j => (e.conf t j).1) i)).others

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- A `filterMap` by a guarded `some` is a `map` of a `filter`. -/
theorem filterMap_ite {α β : Type*} (s : Multiset α) (p : α → Prop) [DecidablePred p]
    (f : α → β) : s.filterMap (fun a => if p a then some (f a) else none) = (s.filter p).map f := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    by_cases ha : p a
    · simp [Multiset.filterMap_cons_some, Multiset.filter_cons_of_pos _ ha, ha, ih]
    · simp [Multiset.filter_cons_of_neg _ ha, ha, ih]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- For a program `p` on the instance `w`, the `others` entry of the `look` at agent `i` under environment `env` and configuration `c` is `some m` for agent `a` exactly when `a ≠ i`, `a` is co-located with `i` (`(c a).1 = (c i).1`), and `a`'s light is `m` (`(c a).2 = m`). -/
theorem look_others_some {w : GraphAgentInstance} (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i a : Fin p.agents) (m : (graphAgentSystem w p).Light) :
    ((graphAgentSystem w p).look env c i).others a = some m ↔
      a ≠ i ∧ (c a).1 = (c i).1 ∧ (c a).2 = m := by
  unfold graphAgentSystem labelledAgentSystem
  dsimp only
  split_ifs with h1 h2 <;> simp_all
  exact Option.some_inj

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **The uniform view shows the co-located lights** (`tCoLights`). -/
theorem eO_eq {ds : ℕ} {hds : 1 ≤ ds} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init out w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init out).runProgram k).agents) :
    eO e t i = tCoLights (ePos e t) (eLt e t) i := by
  classical
  have hf : (id ∘ ((graphAgentSystem w ((toProgram ds hds rule init out).runProgram k)).look (e.adv t)
      (fun j => (e.conf t j).1) i).others) =
      fun a => if (a ≠ i ∧ ePos e t a = ePos e t i) then some (eLt e t a) else none := by
    funext a
    show ((graphAgentSystem w ((toProgram ds hds rule init out).runProgram k)).look (e.adv t)
      (fun j => (e.conf t j).1) i).others a = _
    by_cases h1 : a ≠ i ∧ ePos e t a = ePos e t i
    · simp only [eq_true h1, ite_true]
      exact (look_others_some _ _ _ i a _).2 ⟨h1.1, h1.2, rfl⟩
    · simp only [eq_false h1, ite_false]
      cases hx : ((graphAgentSystem w ((toProgram ds hds rule init out).runProgram k)).look (e.adv t)
          (fun j => (e.conf t j).1) i).others a with
      | none => rfl
      | some m =>
        exact absurd ((look_others_some _ _ _ i a m).1 hx) (fun h => h1 ⟨h.1, h.2.1⟩)
  unfold eO tCoLights
  rw [show (collapseView ((graphAgentSystem w ((toProgram ds hds rule init out).runProgram k)).look
      (e.adv t) (fun j => (e.conf t j).1) i)).others = (Finset.univ.val.map
      ((graphAgentSystem w ((toProgram ds hds rule init out).runProgram k)).look
      (e.adv t) (fun j => (e.conf t j).1) i).others).filterMap id from rfl]
  rw [Multiset.filterMap_map, hf]
  refine (filterMap_ite (β := TMem ds w.D) Finset.univ.val _ (eLt e t)).trans ?_
  rw [Finset.filter_val]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- Moving in the engine system of `toProgram ds hds rule init out` run with `k` agents, under environment `env` and configuration `c`, sends agent `i` by the action `act` to `tStepTo (w.G.mask) (c i).1 act`: `.stay` and `.terminate` keep it at `(c i).1`, and `.leave q` moves it to `w.G.nbr (c i).1 q`. -/
theorem sys_move {ds : ℕ} {hds : 1 ≤ ds} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ}
    {w : GraphAgentInstance} {k : ℕ} (env : (graphAgentSystem w ((toProgram ds hds rule init out).runProgram k)).Adv)
    (c : Fin ((toProgram ds hds rule init out).runProgram k).agents →
      (graphAgentSystem w ((toProgram ds hds rule init out).runProgram k)).Pos ×
        (graphAgentSystem w ((toProgram ds hds rule init out).runProgram k)).Light)
    (i : Fin ((toProgram ds hds rule init out).runProgram k).agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w ((toProgram ds hds rule init out).runProgram k)).move env c i act =
      tStepTo (w.G.mask) (c i).1 act := by
  cases act <;> rfl

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **One engine round of an agent that follows the program.** -/
theorem engine_step {ds : ℕ} {hds : 1 ≤ ds} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ}
    {w : GraphAgentInstance} {k : ℕ} (e : Exec ds hds rule init out w k) (t : ℕ)
    (i : Fin ((toProgram ds hds rule init out).runProgram k).agents) (hf : e.FollowsStep t i) :
    (i ∈ e.sched t →
      ePos e (t + 1) i = tStepTo (w.G.mask) (ePos e t i)
        (rule w.D (w.G.degree (ePos e t i)) ((w.G.mask).rev (ePos e t i)) (eLt e t i) (eO e t i)).2 ∧
      eLt e (t + 1) i = { (rule w.D (w.G.degree (ePos e t i)) ((w.G.mask).rev (ePos e t i)) (eLt e t i)
          (eO e t i)).1 with label := (eLt e t i).label }) ∧
    (i ∉ e.sched t → ePos e (t + 1) i = ePos e t i ∧ eLt e (t + 1) i = eLt e t i) := by
  unfold Common.RelaxedExecution.FollowsStep at hf
  constructor
  · intro ha
    have hs : e.conf (t + 1) i =
        (((graphAgentSystem w ((toProgram ds hds rule init out).runProgram k)).move (e.adv t)
          (fun j => (e.conf t j).1) i
          (rule w.D (w.G.degree (ePos e t i)) ((w.G.mask).rev (ePos e t i)) (eLt e t i) (eO e t i)).2,
          ({ (rule w.D (w.G.degree (ePos e t i)) ((w.G.mask).rev (ePos e t i)) (eLt e t i)
              (eO e t i)).1 with label := (eLt e t i).label } : TMem ds w.D)), (e.conf t i).2) := by
      rw [hf, Common.step]
      simp only [ha, ↓reduceIte]
      rfl
    constructor
    · change (e.conf (t + 1) i).1.1 = _
      rw [hs, sys_move]
      rfl
    · change (e.conf (t + 1) i).1.2 = _
      rw [hs]
  · intro ha
    have hs := hf
    rw [Common.step] at hs
    simp only [ha, ↓reduceIte] at hs
    unfold ePos eLt
    rw [hs]
    exact ⟨rfl, rfl⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
theorem degree_pos {w : GraphAgentInstance} (hc : w.H.Connected) (hn : 2 ≤ w.n) : 1 ≤ w.D := by
  let u : Fin w.n := ⟨0, by omega⟩
  let v : Fin w.n := ⟨1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; simp [u, v] at this
  have walk_uses_port : ∀ {a b}, w.H.Walk a b → a ≠ b → 1 ≤ w.D := by
    intro a b p
    cases p with
    | nil => exact fun h => (h rfl).elim
    | cons ha _ =>
      obtain ⟨q, _, _⟩ := (w.compat _ _).1 ha
      have hq := q.isLt
      exact fun _ => by omega
  obtain ⟨p⟩ := hc.preconnected u v
  exact walk_uses_port p huv

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The port-labelled graph with one node and no port. -/
def onePG0 : PortGraph (Fin 1) 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ p => p.elim0
  rev := fun _ p => p
  rev_valid := fun _ p => p.elim0
  rev_spec := fun _ p => p.elim0

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The instance with one node and one agent (labelled `0`). -/
def oneInst : GraphAgentInstance where
  n := 1
  D := 0
  G := onePG0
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

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
theorem oneInst_connected : (oneInst.H).Connected := by
  have : Nonempty (Fin oneInst.n) := ⟨(0 : Fin 1)⟩
  exact ⟨fun u v => by rw [Subsingleton.elim (α := Fin 1) u v]⟩

end MobilityMatters.Survey.SubgraphCountingAgents.PatternCompose
