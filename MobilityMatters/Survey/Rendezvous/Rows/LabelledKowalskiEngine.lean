module

public import MobilityMatters.Theorems.UniversalExploration.Definitions
public import MobilityMatters.Survey.Rendezvous.DelayRowsWalk
public import MobilityMatters.Formalization.Bound.Rendezvous.Labelled
public import MobilityMatters.Survey.Rendezvous.Shared.KInstancetimedLe

@[expose] public section

/-! Hub task #2136 piece: from the solo meeting bound to the row at `model_labelled` (engine bridge). -/

namespace MobilityMatters.Survey.Rendezvous.Rows.KowalskiEngine

open MobilityMatters.Survey.Rendezvous.Rows.KowalskiDefs

open MobilityMatters.Graphs.AgentsRound in
/-- `kDecide`, sealed so that the program's definitional checks do not unfold it. -/
@[irreducible] def kDec (U : ℕ → List ℕ) (lab D d : ℕ) (arr : Fin D → Fin D) (s : St) :
    St × AgentAct (Fin D) :=
  kDecide U lab D d arr s

/-- The sealed decision function `kDec` unfolds to the defining `kDecide`.
The arguments are passed through unchanged: the universal exploration sequence `U`, the
agent label `lab`, the degree bound `D`, the current degree `d`, the arrival map `arr`, and
the current state `s : St`. No hypothesis is needed; the equality holds by unfolding the
`irreducible` wrapper. -/
theorem kDec_eq (U : ℕ → List ℕ) (lab D d : ℕ) (arr : Fin D → Fin D) (s : St) :
    kDec U lab D d arr s = kDecide U lab D d arr s := by
  rw [kDec]

/-- The decision reads the arrival ports only below the degree `d`: two arrival functions that
agree there give the same decision.  (The engine masks the arrival port at ports `≥ d`.) -/
theorem kDec_congr (U : ℕ → List ℕ) (lab D d : ℕ) (arr arr' : Fin D → Fin D)
    (h : ∀ q : Fin D, q.val < d → arr q = arr' q) (s : St) :
    kDec U lab D d arr s = kDec U lab D d arr' s := by
  rw [kDec_eq, kDec_eq]
  obtain ⟨k, i, hh, l, st⟩ := s
  rcases l with _ | ⟨p, rest⟩
  · rcases st with _ | ⟨_ | r, st⟩ <;> rfl
  · simp only [kDecide]
    split_ifs with h1 h2
    · rw [h _ h2.1]
    · rfl
    · rfl

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- **The program** of the Kowalski–Malinowski schedule `kStep` (hub task #2141): two agents, one
state, one data value, a register holding the encoded state `St`; an agent that sees the other one
at its node stays for ever.  It is `DelayRows.dProgram` (`DelayRowsWalk.lean` §4) with `kDecide U`
and `kInit U` in place of `dDecide` and `sInit`.

| source | Lean name | status |
|---|---|---|
| [Kowalski2008Meet] Cor. 4.1, time `O(log³ λ + n¹⁵ log¹² n)` (engine half) | `claim_of_solo` | PROVED (CONDITIONAL: `SoloMeetBound U c`, the solo meeting bound of the sibling pieces of #2136; restricted: a dormant agent can be met, #310 M1) |

The time is counted from the wake-up of the later agent (`execDelay`); the constant of the `O` is
`2 c`; the register is bounded over every delayed run of an instance. -/
def kProgram (U : ℕ → List ℕ) : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (Encodable.encode (kInit U) : ℕ)⟩
  compute := fun D _ snap =>
    if 2 ≤ snap.extra then (0, snap.own, .stay)
    else
      (0, { snap.own with
          reg := (Encodable.encode (kDec U (snap.own.label.getD 0) D snap.degree snap.arrival
            (Denumerable.ofNat St snap.own.reg)).1 : ℕ) },
        (kDec U (snap.own.label.getD 0) D snap.degree snap.arrival
          (Denumerable.ofNat St snap.own.reg)).2)

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- The program, with an output channel that produces nothing. -/
def kAlgorithm (U : ℕ → List ℕ) : GraphAgentAlgorithm where
  program := kProgram U
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- The (node, state) of an agent. -/
def kpOf (U : ℕ → List ℕ) {w : GraphAgentInstance} (c : GraphAgentConf w (kProgram U))
    (i : Fin (kProgram U).agents) : Fin w.n × St :=
  ((c i).1.1, Denumerable.ofNat St (c i).1.2.reg)

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- The `extra` count seen by agent `i` in configuration `c` under adversary `adv` is the
number of agents co-located with `i`: the cardinality of the filter of `Finset.univ` keeping
exactly those `a` with `(c a).1.1 = (c i).1.1`, the node component of `a`'s position.
No hypothesis is needed; the equality is definitional (`rfl`). -/
theorem k_look_extra (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (adv : (graphAgentSystem w (kProgram U)).Adv) (c : GraphAgentConf w (kProgram U))
    (i : Fin (kProgram U).agents) :
    ((graphAgentSystem w (kProgram U)).look adv (fun j => (c j).1) i).extra =
      (@Finset.filter _ (fun a => @Eq (Fin w.n) (c a).1.1 (c i).1.1)
        (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card := rfl

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- If the two distinct agents `a` and `b` (`hab : a ≠ b`) are at different nodes
(`hne : (c a).1.1 ≠ (c b).1.1`), then `b`'s view in `c` under `adv` has `extra < 2`:
with only two agents, the co-located set collapses to `{b}` alone. -/
theorem k_extra_lt_two (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (adv : (graphAgentSystem w (kProgram U)).Adv) (c : GraphAgentConf w (kProgram U))
    {a b : Fin (kProgram U).agents} (hab : a ≠ b) (hne : (c a).1.1 ≠ (c b).1.1) :
    ((graphAgentSystem w (kProgram U)).look adv (fun j => (c j).1) b).extra < 2 := by
  rw [k_look_extra]
  have : (@Finset.filter _ (fun x => @Eq (Fin w.n) (c x).1.1 (c b).1.1)
      (fun _ => instDecidableEqFin w.n _ _) Finset.univ) = {b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hxb
      have hxa : x = a := by
        have h1 := x.isLt; have h2 := a.isLt; have h3 := b.isLt
        have h4 : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have h5 : x.val ≠ b.val := fun h => hxb (Fin.ext h)
        change x.val < 2 at h1; change a.val < 2 at h2; change b.val < 2 at h3
        exact Fin.ext (by omega)
      exact hne (hxa ▸ hx)
    · rintro rfl; rfl
  rw [this, Finset.card_singleton]
  omega

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- If the two distinct agents `a` and `b` (`hab : a ≠ b`) are at the same node
(`heq : (c a).1.1 = (c b).1.1`), then `b`'s view in `c` under `adv` has `2 ≤ extra`:
both `a` and `b` are counted in the co-located filter. -/
theorem k_two_le_extra (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (adv : (graphAgentSystem w (kProgram U)).Adv) (c : GraphAgentConf w (kProgram U))
    {a b : Fin (kProgram U).agents} (hab : a ≠ b) (heq : (c a).1.1 = (c b).1.1) :
    2 ≤ ((graphAgentSystem w (kProgram U)).look adv (fun j => (c j).1) b).extra := by
  rw [k_look_extra, ← Finset.card_pair hab]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl
  · exact heq
  · rfl

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- One `Common.step` of agent `i` in configuration `c` under adversary `adv` leaves
`i`'s label unchanged: the `.1.2.label` component of the stepped entry equals that of
`(c i)`. Whether `i ∈ active` or not, the program only updates the register, never
the label. No hypothesis on `active`, `adv` or `c` is needed. -/
theorem k_step_label (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (active : Set (Fin (kProgram U).agents))
    (adv : (graphAgentSystem w (kProgram U)).Adv) (c : GraphAgentConf w (kProgram U))
    (i : Fin (kProgram U).agents) :
    (Common.step (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w)
      active adv c i).1.2.label = (c i).1.2.label := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    rfl
  · simp only [hi, ite_false]

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- An agent that sees another agent at its node keeps its node and its light. -/
theorem k_step_still (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (active : Set (Fin (kProgram U).agents))
    (adv : (graphAgentSystem w (kProgram U)).Adv) (c : GraphAgentConf w (kProgram U))
    (i : Fin (kProgram U).agents)
    (hs : 2 ≤ ((graphAgentSystem w (kProgram U)).look adv (fun j => (c j).1) i).extra) :
    (Common.step (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w)
      active adv c i).1 = (c i).1 := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    have hc : (kProgram U).compute w.D (c i).2
        ((graphAgentSystem w (kProgram U)).look adv (fun j => (c j).1) i) =
        (⟨0, (kProgram U).hstates⟩,
          ((graphAgentSystem w (kProgram U)).look adv (fun j => (c j).1) i).own, .stay) :=
      ite_eq_left hs
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
    rfl
  · simp only [hi, ite_false]

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- Moving agent `i` from position pair `pos i` under adversary `adv` by action
`act` in the `kProgram U` system is the underlying graph move `DelayRows.actMove w.G`
applied to the node component `(pos i).1` and `act`. All of `U`, `adv`, `pos`, `i`
and `act` are arbitrary; the proof is by cases on `act`. -/
theorem k_move_eq (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (adv : (graphAgentSystem w (kProgram U)).Adv)
    (pos : Fin (kProgram U).agents → (graphAgentSystem w (kProgram U)).Pos ×
      (graphAgentSystem w (kProgram U)).Light) (i : Fin (kProgram U).agents)
    (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w (kProgram U)).move adv pos i act = DelayRows.actMove w.G (pos i).1 act := by
  cases act <;> rfl

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- An active agent that is alone makes one step of its solo run. -/
theorem k_step_walk (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (active : Set (Fin (kProgram U).agents))
    (adv : (graphAgentSystem w (kProgram U)).Adv) (c : GraphAgentConf w (kProgram U))
    (i : Fin (kProgram U).agents) (hi : i ∈ active) (lab : ℕ)
    (hl : (c i).1.2.label = some lab)
    (hx : ((graphAgentSystem w (kProgram U)).look adv (fun j => (c j).1) i).extra < 2) :
    kpOf U (Common.step (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w)
      active adv c) i = kStep w.G U lab (kpOf U c i) := by
  unfold kpOf Common.step
  simp only [hi, ite_true]
  have hc : (kProgram U).compute w.D (c i).2
      ((graphAgentSystem w (kProgram U)).look adv (fun j => (c j).1) i) =
      (⟨0, (kProgram U).hstates⟩, { (c i).1.2 with
          reg := (Encodable.encode (kDec U lab w.D (w.G.degree (c i).1.1) (w.G.rev (c i).1.1)
            (Denumerable.ofNat St (c i).1.2.reg)).1 : ℕ) },
        (kDec U lab w.D (w.G.degree (c i).1.1) (w.G.rev (c i).1.1)
          (Denumerable.ofNat St (c i).1.2.reg)).2) := by
    have h1 : ((graphAgentSystem w (kProgram U)).look adv (fun j => (c j).1) i).own.label.getD 0
        = lab := by
      change (c i).1.2.label.getD 0 = lab
      rw [hl]; rfl
    refine (ite_eq_right (by omega)).trans ?_
    rw [h1, kDec_congr U lab w.D
      ((graphAgentSystem w (kProgram U)).look adv (fun j => (c j).1) i).degree
      ((graphAgentSystem w (kProgram U)).look adv (fun j => (c j).1) i).arrival
      (w.G.rev (c i).1.1) (fun q hq => ite_eq_left hq)]
    rfl
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  unfold kStep
  rw [kDec_eq, Denumerable.ofNat_encode, k_move_eq]

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- An inactive agent does not change: if `hi : i ∉ active`, then one `Common.step`
with schedule `active`, adversary `adv` and configuration `c` returns `c i` unchanged
for agent `i`. -/
theorem k_step_idle (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (active : Set (Fin (kProgram U).agents))
    (adv : (graphAgentSystem w (kProgram U)).Adv) (c : GraphAgentConf w (kProgram U))
    (i : Fin (kProgram U).agents) (hi : i ∉ active) :
    Common.step (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w) active adv c i =
      c i := by
  unfold Common.step
  simp only [hi, ite_false]

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- In a relaxed execution `e` whose every step is followed (`hfol : ∀ t i, e.FollowsStep t i`),
the next configuration is exactly one `Common.step`: `e.conf (t + 1)` equals
`Common.step` applied to `e.sched t`, `e.adv t` and `e.conf t`, as functions of the
agent index. -/
theorem k_conf_succ_eq (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) (t : ℕ) :
    e.conf (t + 1) = Common.step (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w)
      (e.sched t) (e.adv t) (e.conf t) :=
  funext (hfol t)

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- Labels are constant along an execution `e` that follows every step
(`hfol : ∀ t i, e.FollowsStep t i`): for every agent `i` and round `t`, the label
of `i` in `e.conf t` equals its label in `e.conf 0`. This combines `k_conf_succ_eq`
with `k_step_label` by induction on `t`. -/
theorem k_label_const (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) (i : Fin (kProgram U).agents) (t : ℕ) :
    (e.conf t i).1.2.label = (e.conf 0 i).1.2.label := by
  induction t with
  | zero => rfl
  | succ t ih => rw [k_conf_succ_eq U e hfol, k_step_label, ih]

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- **The run follows the solo runs, each from its wake-up round, until their first common node,
and stays there.** -/
theorem k_run_eq (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) (wake : Fin (kProgram U).agents → ℕ)
    (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t) (a b : Fin (kProgram U).agents) (hab : a ≠ b)
    (la lb : ℕ) (hla : (e.conf 0 a).1.2.label = some la) (hlb : (e.conf 0 b).1.2.label = some lb)
    (r0 : ℕ)
    (hr0 : ((kStep w.G U la)^[r0 - wake a] (kpOf U (e.conf 0) a)).1 =
      ((kStep w.G U lb)^[r0 - wake b] (kpOf U (e.conf 0) b)).1)
    (hmin : ∀ r < r0, ((kStep w.G U la)^[r - wake a] (kpOf U (e.conf 0) a)).1 ≠
      ((kStep w.G U lb)^[r - wake b] (kpOf U (e.conf 0) b)).1) (t : ℕ) :
    kpOf U (e.conf t) a = (kStep w.G U la)^[min t r0 - wake a] (kpOf U (e.conf 0) a) ∧
    kpOf U (e.conf t) b = (kStep w.G U lb)^[min t r0 - wake b] (kpOf U (e.conf 0) b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨ha, hb⟩ := ih
    have hla' : (e.conf t a).1.2.label = some la := (k_label_const U e hfol a t).trans hla
    have hlb' : (e.conf t b).1.2.label = some lb := (k_label_const U e hfol b t).trans hlb
    have hpa : (e.conf t a).1.1 = (kpOf U (e.conf t) a).1 := rfl
    have hpb : (e.conf t b).1.1 = (kpOf U (e.conf t) b).1 := rfl
    rw [k_conf_succ_eq U e hfol]
    by_cases ht : t < r0
    · have hne : (e.conf t a).1.1 ≠ (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_left ht.le]; exact hmin t ht
      have one : ∀ (i j : Fin (kProgram U).agents) (lab : ℕ), i ≠ j →
          (e.conf t i).1.2.label = some lab → (e.conf t i).1.1 ≠ (e.conf t j).1.1 →
          kpOf U (e.conf t) i = (kStep w.G U lab)^[min t r0 - wake i] (kpOf U (e.conf 0) i) →
          kpOf U (Common.step (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w)
            (e.sched t) (e.adv t) (e.conf t)) i =
            (kStep w.G U lab)^[min (t + 1) r0 - wake i] (kpOf U (e.conf 0) i) := by
        intro i j lab hij hl hn hi
        rw [min_eq_left (show t + 1 ≤ r0 by omega)]
        rw [min_eq_left ht.le] at hi
        by_cases hw : wake i ≤ t
        · rw [k_step_walk U _ _ _ i ((hds t i).2 hw) lab hl
            (k_extra_lt_two U _ _ (Ne.symm hij) (Ne.symm hn)), hi,
            show t + 1 - wake i = (t - wake i) + 1 by omega, Function.iterate_succ_apply']
        · have hidle := k_step_idle U (e.sched t) (e.adv t) (e.conf t) i
            (fun h => hw ((hds t i).1 h))
          unfold kpOf at hi ⊢
          rw [hidle, hi, show t + 1 - wake i = t - wake i by omega]
      exact ⟨one a b la hab hla' hne ha, one b a lb (Ne.symm hab) hlb' (Ne.symm hne) hb⟩
    · have heq : (e.conf t a).1.1 = (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_right (by omega)]; exact hr0
      have keep : ∀ (i j : Fin (kProgram U).agents), i ≠ j →
          (e.conf t i).1.1 = (e.conf t j).1.1 →
          (Common.step (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w)
            (e.sched t) (e.adv t) (e.conf t) i).1 = (e.conf t i).1 := by
        intro i j hij hq
        by_cases hact : i ∈ e.sched t
        · exact k_step_still U (e.sched t) (e.adv t) (e.conf t) i
            (k_two_le_extra U _ _ (Ne.symm hij) hq.symm)
        · rw [k_step_idle U (e.sched t) (e.adv t) (e.conf t) i hact]
      rw [min_eq_right (show r0 ≤ t + 1 by omega)]
      rw [min_eq_right (show r0 ≤ t by omega)] at ha hb
      refine ⟨?_, ?_⟩
      · unfold kpOf at ha ⊢; rw [keep a b hab heq]; exact ha
      · unfold kpOf at hb ⊢; rw [keep b a (Ne.symm hab) heq.symm]; exact hb

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- **The two agents meet at the round `r0`.** -/
theorem k_meets (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) (wake : Fin (kProgram U).agents → ℕ)
    (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t) (a b : Fin (kProgram U).agents) (hab : a ≠ b)
    (la lb : ℕ) (hla : (e.conf 0 a).1.2.label = some la) (hlb : (e.conf 0 b).1.2.label = some lb)
    (r0 : ℕ)
    (hr0 : ((kStep w.G U la)^[r0 - wake a] (kpOf U (e.conf 0) a)).1 =
      ((kStep w.G U lb)^[r0 - wake b] (kpOf U (e.conf 0) b)).1)
    (hmin : ∀ r < r0, ((kStep w.G U la)^[r - wake a] (kpOf U (e.conf 0) a)).1 ≠
      ((kStep w.G U lb)^[r - wake b] (kpOf U (e.conf 0) b)).1) :
    (e.conf r0 a).1.1 = (e.conf r0 b).1.1 := by
  have h := k_run_eq U e hfol wake hds a b hab la lb hla hlb r0 hr0 hmin r0
  rw [min_self] at h
  change (kpOf U (e.conf r0) a).1 = (kpOf U (e.conf r0) b).1
  rw [h.1, h.2]; exact hr0

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- **The delay of a run is at least every wake-up round.** -/
theorem k_wake_le_execDelay (U : ℕ → List ℕ) {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w))
    (wake : Fin (kProgram U).agents → ℕ) (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t)
    (i : Fin (kProgram U).agents) : wake i ≤ execDelay e := by
  have hex : ∃ t, ∀ j, ∃ t' ≤ t, j ∈ e.sched t' :=
    ⟨Finset.univ.sup wake, fun j => ⟨wake j, Finset.le_sup (Finset.mem_univ j),
      (hds _ j).2 le_rfl⟩⟩
  unfold execDelay
  rw [dite_eq_left hex]
  obtain ⟨t', ht', hj⟩ := @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex i
  exact le_trans ((hds t' i).1 hj) ht'

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- The delayed time is at most every delayed time bound. -/
theorem k_instanceTimeD_le (X : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team) (t : ℕ)
    (ht : X.TimeBoundD axes a w h t) : X.instanceTimeD axes a w ≤ t :=
  Shared.instanceTimeD_le_of_timeBoundD X axes a w h t ht

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- The algorithm, in the generated model with a delay. -/
def kAlgoOf (U : ℕ → List ℕ) (axes : GraphAgentAxes) :
    (composeDelay axes familyGoal (partsOf axes familyGoal)).Algo :=
  ⟨kAlgorithm U, fun _ _ _ _ => rfl⟩

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- A run that is acceptable for the delayed family goal follows every step.
Given no faults (`hfaults : axes.faults = .none`), the team match
`h : (kProgram U).agents = w.team`, an execution `e` of `kProgram U`, and
`hok : (partsOf axes familyGoal).execOk axes w h e`, every round and agent satisfies
`e.FollowsStep t i`. `kProgram` is silent, so the local and global views take the
same step; the proof splits on whether the communication is global. -/
theorem k_follows_of_execOk (U : ℕ → List ℕ) (axes : GraphAgentAxes)
    (hfaults : axes.faults = .none)
    {w : GraphAgentInstance} (h : (kProgram U).agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w))
    (hok : (partsOf axes familyGoal).execOk axes w h e) : ∀ t i, e.FollowsStep t i := by
  -- `kProgram` is silent, so it takes the same step in the global view (hub task 362)
  cases hc : (communicationOf axes.communication).glob
  · exact execOk_noFaults hfaults hok hc
  · exact (noFaults_viewAs_of_silent (fun _ _ _ => rfl) true e).1
      (execOk_noFaults_global hfaults hok hc)

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- Under unique ids (`hids : axes.ids = .unique`), agent `i`'s initial label in
`(partsOf axes familyGoal).initialConf w (kProgram U) h` is `some (w.labels (Fin.cast h i))`:
the instance label of the agent index `Fin.cast h i`, where `h : (kProgram U).agents = w.team`.
The sequence `U` does not affect the initial label. -/
theorem k_initial_label (U : ℕ → List ℕ) (axes : GraphAgentAxes) (hids : axes.ids = .unique)
    (w : GraphAgentInstance) (h : (kProgram U).agents = w.team) (i : Fin (kProgram U).agents) :
    ((partsOf axes familyGoal).initialConf w (kProgram U) h i).1.2.label =
      some (w.labels (Fin.cast h i)) := by
  show (idsOf axes.ids).visible w (Fin.cast h i) = _
  rw [hids]
  rfl

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- The initial `(node, state)` of agent `i`, via `kpOf U`, is the pair of the
instance start node `w.start (Fin.cast h i)` and the initial state `kInit U`, where
`h : (kProgram U).agents = w.team`. The initial register encodes `kInit U`, and
`kpOf` decodes it. -/
theorem k_initial_dp (U : ℕ → List ℕ) (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (h : (kProgram U).agents = w.team) (i : Fin (kProgram U).agents) :
    kpOf U ((partsOf axes familyGoal).initialConf w (kProgram U) h) i =
      (w.start (Fin.cast h i), kInit U) := by
  have hreg : ((partsOf axes familyGoal).initialConf w (kProgram U) h i).1.2.reg =
      Encodable.encode (kInit U) := rfl
  have hpos : ((partsOf axes familyGoal).initialConf w (kProgram U) h i).1.1 =
      w.start (Fin.cast h i) := rfl
  unfold kpOf
  rw [hreg, hpos, Denumerable.ofNat_encode]

/-- The two agents of the team of two. -/
theorem k_two_agents (U : ℕ → List ℕ) (a b i : Fin (kProgram U).agents) (hab : a ≠ b) :
    i = a ∨ i = b := by
  have h1 := i.isLt; have h2 := a.isLt; have h3 := b.isLt
  have h4 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  change i.val < 2 at h1; change a.val < 2 at h2; change b.val < 2 at h3
  rcases Nat.lt_or_ge i.val 1 with h5 | h5
  · by_cases h6 : a.val = 0
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext (by omega))
  · by_cases h6 : a.val = 1
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext (by omega))

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- The smaller of the two labels of a two-agent instance is its `minLabel`. -/
theorem k_minLabel_pair (w : GraphAgentInstance) (hteam : w.team = 2) (ia ib : Fin w.team)
    (hiab : ia ≠ ib) :
    min (w.labels ia) (w.labels ib) = Assemble.GraphAgentsArbitraryLabels.minLabel w := by
  obtain ⟨k, hk⟩ := Assemble.GraphAgentsArbitraryLabels.minLabel_attained w
  have h1 := Assemble.GraphAgentsArbitraryLabels.minLabel_le w ia
  have h2 := Assemble.GraphAgentsArbitraryLabels.minLabel_le w ib
  have hk2 : k = ia ∨ k = ib := by
    have := k.isLt; have := ia.isLt; have := ib.isLt
    have h4 : ia.val ≠ ib.val := fun h => hiab (Fin.ext h)
    rcases Nat.lt_or_ge k.val 1 with h5 | h5
    · by_cases h6 : ia.val = 0
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by omega))
    · by_cases h6 : ia.val = 1
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by omega))
  rcases hk2 with rfl | rfl <;> omega

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- **The facts of a two-agent instance, for given wake-up rounds**: the first meeting round `r0`
of the solo runs, at most `kB c n λ` own rounds of each agent (`SoloMeetBound`). -/
theorem k_instance_facts (U : ℕ → List ℕ) (c : ℕ) (hS : SoloMeetBound U c)
    (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hpos : ∀ i, 0 < w.labels i) (hconn : w.H.Connected)
    (wake : Fin (kProgram U).agents → ℕ) :
    ∃ (a b : Fin (kProgram U).agents) (r0 : ℕ), a ≠ b ∧
      r0 - wake a ≤ kB c w.n (Assemble.GraphAgentsArbitraryLabels.minLabel w) ∧
      r0 - wake b ≤ kB c w.n (Assemble.GraphAgentsArbitraryLabels.minLabel w) ∧
      ((kStep w.G U (w.labels (Fin.cast hteam.symm a)))^[r0 - wake a]
          (w.start (Fin.cast hteam.symm a), kInit U)).1 =
        ((kStep w.G U (w.labels (Fin.cast hteam.symm b)))^[r0 - wake b]
          (w.start (Fin.cast hteam.symm b), kInit U)).1 ∧
      ∀ r < r0, ((kStep w.G U (w.labels (Fin.cast hteam.symm a)))^[r - wake a]
          (w.start (Fin.cast hteam.symm a), kInit U)).1 ≠
        ((kStep w.G U (w.labels (Fin.cast hteam.symm b)))^[r - wake b]
          (w.start (Fin.cast hteam.symm b), kInit U)).1 := by
  classical
  let a : Fin (kProgram U).agents := ⟨0, by show 0 < 2; omega⟩
  let b : Fin (kProgram U).agents := ⟨1, by show 1 < 2; omega⟩
  have hab : a ≠ b := fun h => absurd (congrArg Fin.val h) (by show (0 : ℕ) ≠ 1; omega)
  have hiab : Fin.cast hteam.symm a ≠ Fin.cast hteam.symm b :=
    fun he => hab (Fin.cast_injective _ he)
  have hne : w.labels (Fin.cast hteam.symm a) ≠ w.labels (Fin.cast hteam.symm b) :=
    fun he => hiab (hinj he)
  have hmin2 := k_minLabel_pair w hteam _ _ hiab
  obtain ⟨g, hga, hgb, hg⟩ := hS w.G w.H w.compat hconn _ _ (hpos _) (hpos _) hne
    (w.start (Fin.cast hteam.symm a)) (w.start (Fin.cast hteam.symm b)) (wake a) (wake b)
  rw [Fintype.card_fin, hmin2] at hga hgb
  have hex : ∃ t, ((kStep w.G U (w.labels (Fin.cast hteam.symm a)))^[t - wake a]
          (w.start (Fin.cast hteam.symm a), kInit U)).1 =
        ((kStep w.G U (w.labels (Fin.cast hteam.symm b)))^[t - wake b]
          (w.start (Fin.cast hteam.symm b), kInit U)).1 := ⟨g, hg⟩
  have hle := Nat.find_min' hex hg
  exact ⟨a, b, Nat.find hex, hab, le_trans (Nat.sub_le_sub_right hle _) hga,
    le_trans (Nat.sub_le_sub_right hle _) hgb, Nat.find_spec hex,
    fun r hr => Nat.find_min hex hr⟩

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- **The program solves every two-agent instance with distinct positive labels on a connected
graph, whatever the delay** (the register is bounded over the delayed runs). -/
theorem k_solves (U : ℕ → List ℕ) (c : ℕ) (hS : SoloMeetBound U c) (axes : GraphAgentAxes)
    (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
    (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hpos : ∀ i, 0 < w.labels i) (hconn : w.H.Connected) :
    (composeDelay axes familyGoal (partsOf axes familyGoal)).Solves (kAlgoOf U axes) w := by
  have hrun : ∀ (h' : (kProgram U).agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w (kProgram U)) ((kProgram U).toAlgorithm w))
      (wake : Fin (kProgram U).agents → ℕ), (∀ t i, i ∈ e.sched t ↔ wake i ≤ t) →
      e.conf 0 = (partsOf axes familyGoal).initialConf w (kProgram U) h' →
      (partsOf axes familyGoal).execOk axes w h' e →
      (∃ (a' b' : Fin (kProgram U).agents) (r0 : ℕ), a' ≠ b' ∧
          (e.conf r0 a').1.1 = (e.conf r0 b').1.1) ∧
        ∀ t i, ∃ j ≤ kB c w.n (Assemble.GraphAgentsArbitraryLabels.minLabel w),
          (e.conf t i).1.2.reg =
            Encodable.encode ((kStep w.G U (w.labels (Fin.cast hteam.symm i)))^[j]
              (w.start (Fin.cast hteam.symm i), kInit U)).2 := by
    intro h' e wake hds h0 hok
    obtain ⟨a', b', r0, hab', hka, hkb, hr0, hmin⟩ :=
      k_instance_facts U c hS w hteam hinj hpos hconn wake
    have hl : ∀ i, (e.conf 0 i).1.2.label = some (w.labels (Fin.cast hteam.symm i)) :=
      fun i => by rw [h0]; exact k_initial_label U axes hids w h' i
    have hp : ∀ i, kpOf U (e.conf 0) i = (w.start (Fin.cast hteam.symm i), kInit U) :=
      fun i => by rw [h0]; exact k_initial_dp U axes w h' i
    have hfol := k_follows_of_execOk U axes hfaults h' e hok
    have hR := k_run_eq U e hfol wake hds a' b' hab' _ _ (hl a') (hl b') r0
      (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin)
    refine ⟨⟨a', b', r0, hab', k_meets U e hfol wake hds a' b' hab' _ _ (hl a') (hl b') r0
      (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin)⟩, fun t i => ?_⟩
    have hreg : (e.conf t i).1.2.reg = Encodable.encode (kpOf U (e.conf t) i).2 :=
      (Denumerable.encode_ofNat _).symm
    rcases k_two_agents U a' b' i hab' with hi | hi
    · subst hi
      refine ⟨min t r0 - wake i, le_trans (Nat.sub_le_sub_right (min_le_right _ _) _) hka, ?_⟩
      rw [hreg, (hR t).1, hp]
    · subst hi
      refine ⟨min t r0 - wake i, le_trans (Nat.sub_le_sub_right (min_le_right _ _) _) hkb, ?_⟩
      rw [hreg, (hR t).2, hp]
  refine ⟨hteam.symm, ⟨fun _ _ _ _ => rfl, ?_⟩,
    fun h => absurd h (show ¬ (goalOf familyGoal).isExploration by decide), fun _ => hteam, ?_⟩
  · -- the register is bounded over the delayed runs
    refine ⟨Finset.univ.sup (fun i : Fin (kProgram U).agents =>
      (Finset.range (kB c w.n (Assemble.GraphAgentsArbitraryLabels.minLabel w) + 1)).sup
      (fun j => Nat.size (Encodable.encode ((kStep w.G U (w.labels (Fin.cast hteam.symm i)))^[j]
        (w.start (Fin.cast hteam.symm i), kInit U)).2))), ?_⟩
    rintro _ ⟨r, ⟨h', e, t, i, hT, h0, hok, -, -, rfl⟩, rfl⟩
    have hT' : Assemble.GraphAgentsDelay.IsDelayedFSync e.sched := hT
    obtain ⟨wake, hds⟩ := hT'
    obtain ⟨j, hjK, hjr⟩ := (hrun h' e wake hds h0 hok).2 t i
    show Nat.size (e.conf t i).1.2.reg ≤ _
    rw [hjr]
    refine le_trans ?_ (Finset.le_sup (f := fun i : Fin (kProgram U).agents =>
      (Finset.range (kB c w.n (Assemble.GraphAgentsArbitraryLabels.minLabel w) + 1)).sup (fun j =>
        Nat.size (Encodable.encode ((kStep w.G U (w.labels (Fin.cast hteam.symm i)))^[j]
          (w.start (Fin.cast hteam.symm i), kInit U)).2))) (Finset.mem_univ i))
    exact Finset.le_sup (f := fun j =>
      Nat.size (Encodable.encode ((kStep w.G U (w.labels (Fin.cast hteam.symm i)))^[j]
        (w.start (Fin.cast hteam.symm i), kInit U)).2)) (Finset.mem_range.2 (by omega))
  · intro h' e hT h0 hok
    obtain ⟨wake, hds⟩ := hT
    obtain ⟨⟨a', b', r0, hab', hmeet⟩, -⟩ := hrun h' e wake hds h0 hok
    exact ⟨r0, a', b', hab', hmeet⟩

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- **The time bound over the delayed runs**: the agents meet by `kB c n λ` rounds after the start
of the later agent (both agents good). -/
theorem k_timeBound (U : ℕ → List ℕ) (c : ℕ) (hS : SoloMeetBound U c) (axes : GraphAgentAxes)
    (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
    (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hpos : ∀ i, 0 < w.labels i) (hconn : w.H.Connected)
    (hgood : w.goodCount = 2) :
    (partsOf axes familyGoal).TimeBoundD axes (kAlgorithm U) w hteam.symm
      (kB c w.n (Assemble.GraphAgentsArbitraryLabels.minLabel w)) := by
  have h : (kProgram U).agents = w.team := hteam.symm
  intro e hT h0 hok
  obtain ⟨wake, hds⟩ := hT
  obtain ⟨a, b, r0, hab, hka, -, hr0, hmin⟩ := k_instance_facts U c hS w hteam hinj hpos hconn wake
  have hl : ∀ i, (e.conf 0 i).1.2.label = some (w.labels (Fin.cast h i)) := fun i => by
    rw [h0]; exact k_initial_label U axes hids w h i
  have hp : ∀ i, kpOf U (e.conf 0) i = (w.start (Fin.cast h i), kInit U) := fun i => by
    rw [h0]; exact k_initial_dp U axes w h i
  have hfol := k_follows_of_execOk U axes hfaults h e hok
  have hmeet := k_meets U e hfol wake hds a b hab _ _ (hl a) (hl b) r0
    (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin)
  have hda := k_wake_le_execDelay U e wake hds a
  refine ⟨r0, le_trans (show r0 ≤ wake a + kB c w.n (Assemble.GraphAgentsArbitraryLabels.minLabel w)
    by omega) (Nat.add_le_add_right hda _), a, b, ?_, ?_, hab, hmeet⟩
  · simp only [goodTeamOf]; rw [hgood]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.isLt⟩
  · simp only [goodTeamOf]; rw [hgood]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- **Admitted instances of `model_labelled`** have two agents with distinct positive labels on a
connected graph, both good. -/
theorem k_admitted_facts (U : ℕ → List ℕ) (w : GraphAgentInstance)
    (hw : model_labelled.admits (kAlgoOf U axes_labelled) w) :
    w.team = 2 ∧ Function.Injective w.labels ∧ (∀ i, 0 < w.labels i) ∧ w.H.Connected ∧
      w.goodCount = 2 := by
  obtain ⟨hteam, hinst⟩ := hw
  obtain ⟨-, hidsOk, hpos, hgood, -, -, hconn, -⟩ := hinst
  have hteam' : w.team = 2 := hteam
  exact ⟨hteam', hidsOk, hpos, hconn trivial, by rw [hgood.2.2 rfl, hteam']⟩

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- **The time is at most `kB c n λ`** on every admitted instance, and it is a uniform bound. -/
theorem k_time_le (U : ℕ → List ℕ) (c : ℕ) (hS : SoloMeetBound U c) (w : GraphAgentInstance)
    (hw : model_labelled.admits (kAlgoOf U axes_labelled) w) :
    model_labelled.time (kAlgoOf U axes_labelled) w ≤
        kB c (model_labelled.size w) (model_labelled.minLabel w) ∧
      model_labelled.timeBounded (kAlgoOf U axes_labelled) w := by
  obtain ⟨hteam, hinj, hpos, hconn, hgood⟩ := k_admitted_facts U w hw
  have hTB := k_timeBound U c hS axes_labelled rfl rfl w hteam hinj hpos hconn hgood
  exact ⟨k_instanceTimeD_le (partsOf axes_labelled familyGoal) axes_labelled (kAlgorithm U) w
    hteam.symm _ hTB, ⟨hteam.symm, _, hTB⟩⟩

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- The witness: the two-node path with the labels `1, 2` is admitted. -/
theorem k_admits_twoPathL (U : ℕ → List ℕ) :
    model_labelled.admits (kAlgoOf U axes_labelled) DelayRows.twoPathL :=
  ⟨rfl, DelayRows.twoPathL_ok axes_labelled rfl rfl rfl rfl rfl rfl rfl⟩

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule in
/-- **The row as a `ClaimT`**, from the solo meeting bound: the constant of the `O` is `2 c`. -/
theorem k_upper (U : ℕ → List ℕ) (c : ℕ) (hS : SoloMeetBound U c) :
    ClaimT model_labelled Bound.finite Bound.finite Bound.finite
      (Bound.bigO (fun w => (((Nat.log2 (model_labelled.minLabel w) + 1) ^ 3) +
        ((model_labelled.size w ^ 15) * (Nat.log2 (model_labelled.size w) ^ 12))))) := by
  refine ⟨kAlgoOf U axes_labelled, 0, ⟨⟨_, k_admits_twoPathL U, trivial⟩, trivial,
    trivial, ⟨⟨2 * c, fun w hw => ?_⟩, fun w hw => (k_time_le U c hS w hw.1).2⟩, fun w hw => ?_⟩⟩
  · dsimp only
    have h1 := (k_time_le U c hS w hw.1).1
    unfold kB at h1
    have hA : 1 ≤ (Nat.log2 (model_labelled.minLabel w) + 1) ^ 3 :=
      Nat.one_le_pow _ _ (Nat.succ_pos _)
    generalize (Nat.log2 (model_labelled.minLabel w) + 1) ^ 3 = A at h1 hA ⊢
    generalize model_labelled.size w ^ 15 * Nat.log2 (model_labelled.size w) ^ 12 = B at h1 ⊢
    generalize model_labelled.time (kAlgoOf U axes_labelled) w = T at h1 ⊢
    have h2 : c * 1 ≤ c * (A + B) := Nat.mul_le_mul_left c (by omega)
    nlinarith
  · obtain ⟨hteam, hinj, hpos, hconn, -⟩ := k_admitted_facts U w hw.1
    exact k_solves U c hS axes_labelled rfl rfl w hteam hinj hpos hconn

/-- **The engine bridge**: a solo meeting bound for `kStep` gives the row. -/
theorem claim_of_solo (U : ℕ → List ℕ) (c : ℕ) (h : SoloMeetBound U c) :
    Claims.rendezvous.obligation_Kowalski2008Meet_labelled_1_at_model := by
  exact k_upper U c h

end MobilityMatters.Survey.Rendezvous.Rows.KowalskiEngine
