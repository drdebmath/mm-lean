module

public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Assemble.GraphAgents.Delay
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# The solo-run engine bridge, shared by the rendezvous rows of the labelled models

The run of a one-register program of two agents is the two solo runs of its decision rule until the
agents first occupy a common node (hub task #6725; the two copies were in
`Rows/LabelledInfiniteTreesUpper.lean` §8 and `Rows/LabelledTaShmaEngine.lean`).  The solo step is
a parameter `stp` with the hypothesis `hstp` that it is the step of the rule `dec` on the graph of
the instance, so each row keeps its own `step`.

| Source | Lean name | Status |
|---|---|---|
| engine bridge: the register program | `soloProgram`, `soloAlgorithm`, `stateAt` | DEFINED |
| one step of a lone active agent | `solo_step_walk` | PROVED |
| the run follows the solo runs until their first common node | `solo_run_eq` | PROVED |
| every agent has woken by the delay of an execution | `solo_wake_le_execDelay` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.Shared.SoloRun

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose

/-- A deterministic decision rule: label, port bound `D`, degree, arrival ports, state ↦ the next
state and the action. -/
abbrev Rule (St : Type) : Type :=
  ℕ → (D : ℕ) → ℕ → (Fin D → Fin D) → St → St × AgentAct (Fin D)

/-- Where an action takes the agent; a port the node does not have is a stay, as in the engine. -/
def actTo {V : Type*} {D : ℕ} (G : PortGraph V D) (u : V) : AgentAct (Fin D) → V
  | .leave p => if p.val < G.degree u then G.nbr u p else u
  | .stay => u
  | .terminate => u

/-- The arrival ports the engine shows at `v`. -/
def arrivalAt {V : Type*} {D : ℕ} (G : PortGraph V D) (v : V) : Fin D → Fin D :=
  fun q => if q.val < G.degree v then G.rev v q else q

/-- Of three agents of a team of two, two are equal. -/
theorem two_agents (a b i : Fin 2) (hab : a ≠ b) : i = a ∨ i = b := by
  have h4 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases Nat.lt_or_ge i.val a.val with h | h
  · exact Or.inr (Fin.ext (by omega))
  · by_cases h6 : i.val = a.val
    · exact Or.inl (Fin.ext h6)
    · exact Or.inr (Fin.ext (by omega))

/-- Encode the solo state in a register and stay once both agents occupy the same node. -/
def soloProgram {St : Type} [Denumerable St] (init : St) (dec : Rule St) : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (Encodable.encode init : ℕ)⟩
  compute := fun D _ snap =>
    if 2 ≤ snap.extra then (0, snap.own, .stay)
    else
      (0, { snap.own with
          reg := (Encodable.encode (dec (snap.own.label.getD 0) D snap.degree snap.arrival
            (Denumerable.ofNat St snap.own.reg)).1 : ℕ) },
        (dec (snap.own.label.getD 0) D snap.degree snap.arrival
          (Denumerable.ofNat St snap.own.reg)).2)

/-- The program, with an output channel that produces nothing. -/
abbrev soloAlgorithm {St : Type} [Denumerable St] (init : St) (dec : Rule St) :
    GraphAgentAlgorithm where
  program := soloProgram init dec
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The (node, state) of an agent. -/
def stateAt {St : Type} [Denumerable St] (init : St) (dec : Rule St) {w : GraphAgentInstance}
    (c : GraphAgentConf w (soloProgram init dec)) (i : Fin (soloProgram init dec).agents) :
    Fin w.n × St :=
  ((c i).1.1, Denumerable.ofNat St (c i).1.2.reg)

section lemmas

variable {St : Type} [Denumerable St] (init : St) (dec : Rule St) {w : GraphAgentInstance}

/-- For the adversary `adv`, configuration `c` and agent `i`, the `extra` count in the look of `i`
is the cardinality of the agents `a` whose node equals the node of `i`. -/
theorem solo_look_extra
    (adv : (graphAgentSystem w (soloProgram init dec)).Adv) (c : GraphAgentConf w (soloProgram init dec))
    (i : Fin (soloProgram init dec).agents) :
    ((graphAgentSystem w (soloProgram init dec)).look adv (fun j => (c j).1) i).extra =
      (@Finset.filter _ (fun a => @Eq (Fin w.n) (c a).1.1 (c i).1.1)
        (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card := rfl

/-- If `a` and `b` are distinct agents and their nodes in `c` differ, then the `extra` count in
the look of `b` is less than `2`: only `b` itself is at its node. -/
theorem solo_extra_lt_two
    (adv : (graphAgentSystem w (soloProgram init dec)).Adv) (c : GraphAgentConf w (soloProgram init dec))
    {a b : Fin (soloProgram init dec).agents} (hab : a ≠ b) (hne : (c a).1.1 ≠ (c b).1.1) :
    ((graphAgentSystem w (soloProgram init dec)).look adv (fun j => (c j).1) b).extra < 2 := by
  rw [solo_look_extra]
  have : (@Finset.filter _ (fun x => @Eq (Fin w.n) (c x).1.1 (c b).1.1)
      (fun _ => instDecidableEqFin w.n _ _) Finset.univ) = {b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hxb
      have hxa : x = a := (two_agents a b x hab).resolve_right hxb
      exact hne (hxa ▸ hx)
    · rintro rfl; rfl
  rw [this, Finset.card_singleton]
  omega

/-- If `a` and `b` are distinct agents occupying the same node in `c`, then the `extra` count in
the look of `b` is at least `2`, since both `a` and `b` are counted. -/
theorem solo_two_le_extra
    (adv : (graphAgentSystem w (soloProgram init dec)).Adv) (c : GraphAgentConf w (soloProgram init dec))
    {a b : Fin (soloProgram init dec).agents} (hab : a ≠ b) (heq : (c a).1.1 = (c b).1.1) :
    2 ≤ ((graphAgentSystem w (soloProgram init dec)).look adv (fun j => (c j).1) b).extra := by
  rw [solo_look_extra, ← Finset.card_pair hab]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl
  · exact heq
  · rfl

/-- One `Common.step` leaves the `label` component of agent `i` unchanged, whether or not `i` is
in `active`. -/
theorem solo_step_label
    (active : Set (Fin (soloProgram init dec).agents))
    (adv : (graphAgentSystem w (soloProgram init dec)).Adv) (c : GraphAgentConf w (soloProgram init dec))
    (i : Fin (soloProgram init dec).agents) :
    (Common.step (graphAgentSystem w (soloProgram init dec)) ((soloProgram init dec).toAlgorithm w)
      active adv c i).1.2.label = (c i).1.2.label := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    rfl
  · simp only [hi, ite_false]

/-- An agent that sees another agent at its node keeps its node and its light. -/
theorem solo_step_still
    (active : Set (Fin (soloProgram init dec).agents))
    (adv : (graphAgentSystem w (soloProgram init dec)).Adv) (c : GraphAgentConf w (soloProgram init dec))
    (i : Fin (soloProgram init dec).agents)
    (hs : 2 ≤ ((graphAgentSystem w (soloProgram init dec)).look adv (fun j => (c j).1) i).extra) :
    (Common.step (graphAgentSystem w (soloProgram init dec)) ((soloProgram init dec).toAlgorithm w)
      active adv c i).1 = (c i).1 := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    have hc : (soloProgram init dec).compute w.D (c i).2
        ((graphAgentSystem w (soloProgram init dec)).look adv (fun j => (c j).1) i) =
        (⟨0, (soloProgram init dec).hstates⟩,
          ((graphAgentSystem w (soloProgram init dec)).look adv (fun j => (c j).1) i).own, .stay) :=
      ite_eq_left hs
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
    rfl
  · simp only [hi, ite_false]

/-- Moving in the `graphAgentSystem` for `soloProgram init dec` agrees with `actTo w.G` on the
current position. -/
theorem solo_move_eq
    (adv : (graphAgentSystem w (soloProgram init dec)).Adv)
    (pos : Fin (soloProgram init dec).agents → (graphAgentSystem w (soloProgram init dec)).Pos ×
      (graphAgentSystem w (soloProgram init dec)).Light) (i : Fin (soloProgram init dec).agents)
    (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w (soloProgram init dec)).move adv pos i act = actTo w.G (pos i).1 act := by
  cases act <;> rfl

/-- An active agent that is alone makes one step of its solo run; `stp` is the solo step of the
rule `dec` on `w.G` (`hstp`). -/
theorem solo_step_walk (stp : ℕ → Fin w.n × St → Fin w.n × St)
    (hstp : ∀ lab x, stp lab x =
      (actTo w.G x.1 (dec lab w.D (w.G.degree x.1) (arrivalAt w.G x.1) x.2).2,
        (dec lab w.D (w.G.degree x.1) (arrivalAt w.G x.1) x.2).1))
    (active : Set (Fin (soloProgram init dec).agents))
    (adv : (graphAgentSystem w (soloProgram init dec)).Adv) (c : GraphAgentConf w (soloProgram init dec))
    (i : Fin (soloProgram init dec).agents) (hi : i ∈ active) (lab : ℕ)
    (hl : (c i).1.2.label = some lab)
    (hx : ((graphAgentSystem w (soloProgram init dec)).look adv (fun j => (c j).1) i).extra < 2) :
    stateAt init dec (Common.step (graphAgentSystem w (soloProgram init dec))
      ((soloProgram init dec).toAlgorithm w) active adv c) i = stp lab (stateAt init dec c i) := by
  unfold stateAt Common.step
  simp only [hi, ite_true]
  have hc : (soloProgram init dec).compute w.D (c i).2
      ((graphAgentSystem w (soloProgram init dec)).look adv (fun j => (c j).1) i) =
      (⟨0, (soloProgram init dec).hstates⟩, { (c i).1.2 with
          reg := (Encodable.encode (dec lab w.D (w.G.degree (c i).1.1) (arrivalAt w.G (c i).1.1)
            (Denumerable.ofNat St (c i).1.2.reg)).1 : ℕ) },
        (dec lab w.D (w.G.degree (c i).1.1) (arrivalAt w.G (c i).1.1)
          (Denumerable.ofNat St (c i).1.2.reg)).2) := by
    have h1 : ((graphAgentSystem w (soloProgram init dec)).look adv (fun j => (c j).1) i).own.label.getD 0
        = lab := by
      change (c i).1.2.label.getD 0 = lab
      rw [hl]; rfl
    refine (ite_eq_right (by omega)).trans ?_
    rw [h1]
    rfl
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  rw [hstp]
  rw [Denumerable.ofNat_encode, solo_move_eq]

/-- If `i` is not in `active`, then one `Common.step` returns the configuration entry `c i`
unchanged. -/
theorem solo_step_idle
    (active : Set (Fin (soloProgram init dec).agents))
    (adv : (graphAgentSystem w (soloProgram init dec)).Adv) (c : GraphAgentConf w (soloProgram init dec))
    (i : Fin (soloProgram init dec).agents) (hi : i ∉ active) :
    Common.step (graphAgentSystem w (soloProgram init dec)) ((soloProgram init dec).toAlgorithm w)
      active adv c i = c i := by
  unfold Common.step
  simp only [hi, ite_false]

/-- In an execution `e` following `Common.step` (`hfol`), the configuration at round `t + 1` is
the single `Common.step` from `e.conf t`. -/
theorem solo_conf_succ_eq
    (e : Common.RelaxedExecution (graphAgentSystem w (soloProgram init dec))
      ((soloProgram init dec).toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) (t : ℕ) :
    e.conf (t + 1) = Common.step (graphAgentSystem w (soloProgram init dec))
      ((soloProgram init dec).toAlgorithm w) (e.sched t) (e.adv t) (e.conf t) :=
  funext (hfol t)

/-- In an execution `e` following `Common.step` (`hfol`), the `label` of agent `i` at round `t`
equals its `label` at round `0`. -/
theorem solo_label_const
    (e : Common.RelaxedExecution (graphAgentSystem w (soloProgram init dec))
      ((soloProgram init dec).toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) (i : Fin (soloProgram init dec).agents) (t : ℕ) :
    (e.conf t i).1.2.label = (e.conf 0 i).1.2.label := by
  induction t with
  | zero => rfl
  | succ t ih => rw [solo_conf_succ_eq init dec e hfol, solo_step_label, ih]

/-- **The run follows the solo runs, each from its wake-up round, until their first common node,
and stays there.** -/
theorem solo_run_eq (stp : ℕ → Fin w.n × St → Fin w.n × St)
    (hstp : ∀ lab x, stp lab x =
      (actTo w.G x.1 (dec lab w.D (w.G.degree x.1) (arrivalAt w.G x.1) x.2).2,
        (dec lab w.D (w.G.degree x.1) (arrivalAt w.G x.1) x.2).1))
    (e : Common.RelaxedExecution (graphAgentSystem w (soloProgram init dec))
      ((soloProgram init dec).toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) (wake : Fin (soloProgram init dec).agents → ℕ)
    (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t) (a b : Fin (soloProgram init dec).agents) (hab : a ≠ b)
    (la lb : ℕ) (hla : (e.conf 0 a).1.2.label = some la) (hlb : (e.conf 0 b).1.2.label = some lb)
    (r0 : ℕ)
    (hr0 : ((stp la)^[r0 - wake a] (stateAt init dec (e.conf 0) a)).1 =
      ((stp lb)^[r0 - wake b] (stateAt init dec (e.conf 0) b)).1)
    (hmin : ∀ r < r0, ((stp la)^[r - wake a] (stateAt init dec (e.conf 0) a)).1 ≠
      ((stp lb)^[r - wake b] (stateAt init dec (e.conf 0) b)).1) (t : ℕ) :
    stateAt init dec (e.conf t) a = (stp la)^[min t r0 - wake a] (stateAt init dec (e.conf 0) a) ∧
    stateAt init dec (e.conf t) b = (stp lb)^[min t r0 - wake b] (stateAt init dec (e.conf 0) b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨ha, hb⟩ := ih
    have hla' : (e.conf t a).1.2.label = some la := (solo_label_const init dec e hfol a t).trans hla
    have hlb' : (e.conf t b).1.2.label = some lb := (solo_label_const init dec e hfol b t).trans hlb
    have hpa : (e.conf t a).1.1 = (stateAt init dec (e.conf t) a).1 := rfl
    have hpb : (e.conf t b).1.1 = (stateAt init dec (e.conf t) b).1 := rfl
    rw [solo_conf_succ_eq init dec e hfol]
    by_cases ht : t < r0
    · have hne : (e.conf t a).1.1 ≠ (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_left ht.le]; exact hmin t ht
      have one : ∀ (i j : Fin (soloProgram init dec).agents) (lab : ℕ), i ≠ j →
          (e.conf t i).1.2.label = some lab → (e.conf t i).1.1 ≠ (e.conf t j).1.1 →
          stateAt init dec (e.conf t) i = (stp lab)^[min t r0 - wake i] (stateAt init dec (e.conf 0) i) →
          stateAt init dec (Common.step (graphAgentSystem w (soloProgram init dec))
            ((soloProgram init dec).toAlgorithm w) (e.sched t) (e.adv t) (e.conf t)) i =
            (stp lab)^[min (t + 1) r0 - wake i] (stateAt init dec (e.conf 0) i) := by
        intro i j lab hij hl hn hi
        rw [min_eq_left (show t + 1 ≤ r0 by omega)]
        rw [min_eq_left ht.le] at hi
        by_cases hw : wake i ≤ t
        · rw [solo_step_walk init dec stp hstp _ _ _ i ((hds t i).2 hw) lab hl
            (solo_extra_lt_two init dec _ _ (Ne.symm hij) (Ne.symm hn)), hi,
            show t + 1 - wake i = (t - wake i) + 1 by omega, Function.iterate_succ_apply']
        · have hidle := solo_step_idle init dec (e.sched t) (e.adv t) (e.conf t) i
            (fun h => hw ((hds t i).1 h))
          unfold stateAt at hi ⊢
          rw [hidle, hi, show t + 1 - wake i = t - wake i by omega]
      exact ⟨one a b la hab hla' hne ha, one b a lb (Ne.symm hab) hlb' (Ne.symm hne) hb⟩
    · have heq : (e.conf t a).1.1 = (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_right (by omega)]; exact hr0
      have keep : ∀ (i j : Fin (soloProgram init dec).agents), i ≠ j →
          (e.conf t i).1.1 = (e.conf t j).1.1 →
          (Common.step (graphAgentSystem w (soloProgram init dec))
            ((soloProgram init dec).toAlgorithm w) (e.sched t) (e.adv t) (e.conf t) i).1 =
            (e.conf t i).1 := by
        intro i j hij hq
        exact solo_step_still init dec (e.sched t) (e.adv t) (e.conf t) i
          (solo_two_le_extra init dec _ _ (Ne.symm hij) hq.symm)
      rw [min_eq_right (show r0 ≤ t + 1 by omega)]
      rw [min_eq_right (show r0 ≤ t by omega)] at ha hb
      refine ⟨?_, ?_⟩
      · unfold stateAt at ha ⊢; rw [keep a b hab heq]; exact ha
      · unfold stateAt at hb ⊢; rw [keep b a (Ne.symm hab) heq.symm]; exact hb

/-- Every agent has woken by the delay assigned to an execution. -/
theorem solo_wake_le_execDelay
    (e : RelaxedExecution (graphAgentSystem w (soloProgram init dec))
      ((soloProgram init dec).toAlgorithm w))
    (wake : Fin (soloProgram init dec).agents → ℕ) (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t)
    (i : Fin (soloProgram init dec).agents) : wake i ≤ execDelay e := by
  have hex : ∃ t, ∀ j, ∃ t' ≤ t, j ∈ e.sched t' :=
    ⟨Finset.univ.sup wake, fun j => ⟨wake j, Finset.le_sup (Finset.mem_univ j),
      (hds _ j).2 le_rfl⟩⟩
  unfold execDelay
  rw [dite_eq_left hex]
  obtain ⟨t', ht', hj⟩ := @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex i
  exact le_trans ((hds t' i).1 hj) ht'

end lemmas

end MobilityMatters.Survey.Rendezvous.Shared.SoloRun
