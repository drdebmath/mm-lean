module

public import MobilityMatters.Survey.Rendezvous.LabelledRingsTrees
public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabels
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Labelled
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Async
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.InfiniteDegrees
public import MobilityMatters.Theorems.UniversalExploration.RetraceWalk

@[expose] public section

/-!
# Labelled rendezvous in every connected graph, over the generated models (6 Nov 2026)

The rows of the variants `labelled` (arbitrary finite graphs, FSYNC), `infinite-degrees`
(the same axes with `graph-size = countable`) and `async` (arbitrary graphs, the fair
asynchronous schedule of the engine) of the family `rendezvous` are generated `Claim`s with
every bound `Bound.finite`: **some algorithm of the generated model meets the goal in every
instance it admits**.  Rows 5, 6, 16-18 were discharged with CHOOSE-NEXT, which explores only
trees and graphs of maximum degree two.  With the **register** of the engine (commit 2d14d64:
a natural number in the light, `GraphAgentProgram.usesReg`), an agent can explore every
connected graph, and the same waiting strategy works on every connected graph.

**The program `rwProgram`** (two agents, one state, one data value, a register):

* the agent whose label is `0` waits forever;
* the other agent (the **walker**) stops for good as soon as it sees another agent at its node
  (the view carries the number of agents at the node, `extra`); otherwise it runs the
  **enumerating walk** `wStep`: in phase `k` it follows the `k`-th list of natural numbers
  (`portList k`, the inverse of the coding `Denumerable (List ℕ)`), reading the number `p` at a
  node of degree `d` as the port `p mod d`, pushes the port it arrives by on a stack, and then
  walks back along the stack to the node it started from.  The register holds the code of the
  triple (phase, list still to follow, stack).

Every list of ports is the list of some phase, so the walker passes through every node of a
connected graph (`wStep_reaches`); the waiter never moves, so the walker reaches it.  Before
the meeting the walker's state is an iterate `wStep^[j]` with `j` at most the first iterate that
stands on the waiter's node, and after the meeting it never changes: the register is bounded
on every instance (`RegBoundedOn`), as the task asks.

**What is lost** (the qualifiers of rows 5 and 6): the generator dropped the time bounds of the
rows it could not read (`Dessmark2006Deterministic`, `Kowalski2008Meet`, `TaShma2014Deterministic`,
`Pattanayak2024Treasure`, `Dieudonne2015Polynomial`); the **bounded-label** models
(`model_<v>_bounded_labels`) draw the labels from `{0, 1}` (`LabelsOk`), so "the agent labelled
`0` waits" is available and `λ` is a constant.  **Since 6 Nov 2026 the generated models
`model_<v>` admit arbitrary distinct positive labels** (`Compose.composeArbitrary`):
the `rwProgram` results below are facts about the bounded-label submodels, and the synchronous
rows are proved over the generated models by `lbProgram` (namespace `LabelBits`, at the end of
this file), which breaks the symmetry with the bits of the label;
the walk takes time exponential in `n` (the paper algorithms are polynomial).  The `async`
timing of the engine is the **fair round schedule** (atomic moves, meetings at nodes only), not
the continuous adversary of [DeMarco2006Asynchronous]; the instances of `infinite-degrees` are
finite (`GraphAgentInstance.n`).
-/

namespace MobilityMatters.Survey.Rendezvous.LabelledArbitrary

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Schedule

export MobilityMatters.Survey.Rendezvous.RetraceWalk
  (portList portList_encode actMove follow fwdStack retrace retrace_append retrace_fwd retrace_zeros fwdStack_length follow_append follow_single exists_follow)

/-! ## The enumerating walk, on a port-labelled graph -/

/-- The state of the walker: the phase `k`, the ports still to follow, and the stack of the
ports to walk back by (`r + 1` for "leave by `r`", `0` for "stay"). -/
abbrev WSt : Type := ℕ × List ℕ × List ℕ

/-- The state before the first round: phase `0`, its list to follow, an empty stack. -/
def wInit : WSt := (0, portList 0, [])

/-- **One decision of the walker**, from the degree `d` of its node, the arrival ports `arr` of
the node and its state: the new state and the action. -/
def wDecide (D d : ℕ) (arr : Fin D → Fin D) : WSt → WSt × AgentAct (Fin D)
  | (k, p :: rest, st) =>
    if h : p % d < d ∧ p % d < D then
      ((k, rest, ((arr ⟨p % d, h.2⟩).val + 1) :: st), .leave ⟨p % d, h.2⟩)
    else ((k, rest, 0 :: st), .stay)
  | (k, [], (r + 1) :: st) =>
    if h : r < D then ((k, [], st), .leave ⟨r, h⟩) else ((k, [], st), .stay)
  | (k, [], 0 :: st) => ((k, [], st), .stay)
  | (k, [], []) => ((k + 1, portList (k + 1), []), .stay)

/-- A decision of the walker reads the arrival ports only below the degree `d`: two arrival
functions that agree there give the same decision.  (The engine masks the arrival port at
ports `≥ d`.) -/
theorem wDecide_congr (D d : ℕ) (arr arr' : Fin D → Fin D)
    (h : ∀ q : Fin D, q.val < d → arr q = arr' q) (s : WSt) :
    wDecide D d arr s = wDecide D d arr' s := by
  obtain ⟨k, l, st⟩ := s
  rcases l with _ | ⟨p, rest⟩
  · rcases st with _ | ⟨_ | r, st⟩ <;> rfl
  · simp only [wDecide]
    split_ifs with h1
    · rw [h _ h1.1]
    · rfl

section walker

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- **One step of the enumerating walk**, on the graph. -/
def wStep (x : V × WSt) : V × WSt :=
  (actMove G x.1 (wDecide D (G.degree x.1) (G.rev x.1) x.2).2,
    (wDecide D (G.degree x.1) (G.rev x.1) x.2).1)

/-- One step of the enumerating walk from `(u, (k, p :: rest, st))`, with the head port `p` still to follow. If `p % G.degree u < G.degree u` and `p % G.degree u < D`, the walker moves to `G.nbr u ⟨p % G.degree u, _⟩`, drops `p`, and pushes the return port `(G.rev u ⟨p % G.degree u, _⟩).val + 1` onto the stack. Otherwise it stays at `u`, drops `p`, and pushes `0` onto the stack. In both cases the phase `k`, the remaining list `rest`, and the tail of the stack `st` are unchanged. -/
theorem wStep_fwd (u : V) (k p : ℕ) (rest st : List ℕ) :
    wStep G (u, (k, p :: rest, st)) =
      if h : p % G.degree u < G.degree u ∧ p % G.degree u < D then
        (G.nbr u ⟨p % G.degree u, h.2⟩,
          (k, rest, ((G.rev u ⟨p % G.degree u, h.2⟩).val + 1) :: st))
      else (u, (k, rest, 0 :: st)) := by
  unfold wStep
  simp only [wDecide]
  split_ifs with h
  · exact Prod.ext (ite_eq_left h.1) rfl
  · rfl

/-- One step of the enumerating walk from `(x, (k, [], (r + 1) :: st))`, with the forward part exhausted and a return port `r + 1` on top of the stack. If `r < D` and `r` is a port of `x` (`r < G.degree x`), the walker moves to `G.nbr x ⟨r, _⟩`; otherwise it stays at `x`. In both cases the entry is popped, leaving `(k, [], st)`. -/
theorem wStep_back_succ (x : V) (k r : ℕ) (st : List ℕ) :
    wStep G (x, (k, [], (r + 1) :: st)) =
      if h : r < D ∧ r < G.degree x then (G.nbr x ⟨r, h.1⟩, (k, [], st))
      else (x, (k, [], st)) := by
  unfold wStep
  simp only [wDecide]
  by_cases hD : r < D
  · rw [dite_eq_left hD]
    by_cases hd : r < G.degree x
    · rw [dite_eq_left ⟨hD, hd⟩]
      exact Prod.ext (ite_eq_left hd) rfl
    · rw [dite_eq_right (fun h => hd h.2)]
      exact Prod.ext (ite_eq_right hd) rfl
  · rw [dite_eq_right hD, dite_eq_right (fun h => hD h.1)]
    rfl

/-- One step of the enumerating walk from `(x, (k, [], 0 :: st))`: the `0` on top of the stack records a stay, so the walker remains at `x` and pops it, leaving `(k, [], st)`. -/
theorem wStep_back_zero (x : V) (k : ℕ) (st : List ℕ) :
    wStep G (x, (k, [], 0 :: st)) = (x, (k, [], st)) := rfl

/-- One step of the enumerating walk from `(x, (k, [], []))`, with the forward list and the stack both exhausted: the walker stays at `x` and starts the next phase, `(k + 1, portList (k + 1), [])`. -/
theorem wStep_next (x : V) (k : ℕ) :
    wStep G (x, (k, [], [])) = (x, (k + 1, portList (k + 1), [])) := rfl

/-- **The forward part of a phase**: after `|ℓ|` steps the walker stands where `ℓ` leads. -/
theorem iterate_fwd (k : ℕ) : ∀ (ℓ : List ℕ) (u : V) (st : List ℕ),
    (wStep G)^[ℓ.length] (u, (k, ℓ, st)) = (follow G u ℓ, (k, [], fwdStack G u ℓ ++ st))
  | [], u, st => rfl
  | p :: ℓ, u, st => by
    rw [List.length_cons, Function.iterate_succ_apply, wStep_fwd]
    by_cases h : p % G.degree u < G.degree u ∧ p % G.degree u < D
    · rw [dite_eq_left h, iterate_fwd k ℓ, follow, fwdStack, dite_eq_left h, dite_eq_left h]
      simp
    · rw [dite_eq_right h, iterate_fwd k ℓ, follow, fwdStack, dite_eq_right h, dite_eq_right h]
      simp

/-- **The backward part of a phase**: the walker walks the stack back. -/
theorem iterate_back (k : ℕ) : ∀ (st : List ℕ) (x : V) (rest : List ℕ),
    (wStep G)^[st.length] (x, (k, [], st ++ rest)) = (retrace G x st, (k, [], rest))
  | [], x, rest => rfl
  | 0 :: st, x, rest => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, wStep_back_zero,
      iterate_back k st, retrace]
  | (r + 1) :: st, x, rest => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, wStep_back_succ]
    by_cases h : r < D ∧ r < G.degree x
    · rw [dite_eq_left h, iterate_back k st, retrace, dite_eq_left h]
    · rw [dite_eq_right h, iterate_back k st, retrace, dite_eq_right h]

/-- The number of steps of the phase `k` started at `u`. -/
def phaseLen (u : V) (k : ℕ) : ℕ :=
  1 + (fwdStack G u (portList k)).length + (portList k).length

/-- **A phase returns to its start**, and the next phase begins there. -/
theorem iterate_phase (u : V) (k : ℕ) :
    (wStep G)^[phaseLen G u k] (u, (k, portList k, [])) =
      (u, (k + 1, portList (k + 1), [])) := by
  unfold phaseLen
  rw [Function.iterate_add_apply, Function.iterate_add_apply, iterate_fwd]
  have h := iterate_back G k (fwdStack G u (portList k)) (follow G u (portList k)) []
  rw [List.append_nil] at h
  rw [List.append_nil, h, retrace_fwd]
  rfl

/-- **Every phase is reached**, at its start node. -/
theorem iterate_reaches_phase (u : V) : ∀ k : ℕ, ∃ j,
    (wStep G)^[j] (u, wInit) = (u, (k, portList k, []))
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨j, hj⟩ := iterate_reaches_phase u k
    exact ⟨phaseLen G u k + j, by rw [Function.iterate_add_apply, hj, iterate_phase]⟩

/-- **The walk stands, at some step, where any list of ports leads.** -/
theorem iterate_reaches_follow (u : V) (ℓ : List ℕ) :
    ∃ j, ((wStep G)^[j] (u, wInit)).1 = follow G u ℓ := by
  obtain ⟨j, hj⟩ := iterate_reaches_phase G u (Encodable.encode ℓ)
  refine ⟨ℓ.length + j, ?_⟩
  rw [Function.iterate_add_apply, hj, portList_encode, iterate_fwd]

/-- **The enumerating walk passes through every node of a connected graph.** -/
theorem wStep_reaches (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (s v : V) : ∃ j, ((wStep G)^[j] (s, wInit)).1 = v := by
  obtain ⟨ℓ, hℓ⟩ := exists_follow G H compat hconn s v
  obtain ⟨j, hj⟩ := iterate_reaches_follow G s ℓ
  exact ⟨j, hj.trans hℓ⟩

end walker

/-! ## The program of the agents -/

/-- **Wait, or walk until you meet**: two agents, one state, one data value, a register.  The
agent labelled `0` stays forever; the other one stays for good once it sees another agent at
its node, and otherwise makes one step of the enumerating walk, whose state it keeps in its
register. -/
def rwProgram : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (Encodable.encode wInit : ℕ)⟩
  compute := fun D _ snap =>
    if snap.own.label = some 0 then (0, snap.own, .stay)
    else if 2 ≤ snap.extra then (0, snap.own, .stay)
    else
      (0, { snap.own with
          reg := (Encodable.encode
            (wDecide D snap.degree snap.arrival (Denumerable.ofNat WSt snap.own.reg)).1 : ℕ) },
        (wDecide D snap.degree snap.arrival (Denumerable.ofNat WSt snap.own.reg)).2)

/-- The program, with an output channel that produces nothing. -/
def rwAlgorithm : GraphAgentAlgorithm where
  program := rwProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program does not read the co-located agents (it reads only their number). -/
theorem rw_admissible (axes : GraphAgentAxes) :
    axes.communication = .none → rwProgram.Silent :=
  fun _ _ _ _ => rfl

/-! ## One round -/

section step

variable {w : GraphAgentInstance} (active : Set (Fin rwProgram.agents))
  (adv : (graphAgentSystem w rwProgram).Adv) (c : GraphAgentConf w rwProgram)

/-- The (node, walk state) of an agent. -/
def wpOf (c : GraphAgentConf w rwProgram) (i : Fin rwProgram.agents) : Fin w.n × WSt :=
  ((c i).1.1, Denumerable.ofNat WSt (c i).1.2.reg)

/-- The number of agents an agent sees at its node. -/
theorem look_extra (i : Fin rwProgram.agents) :
    ((graphAgentSystem w rwProgram).look adv (fun j => (c j).1) i).extra =
      (@Finset.filter _ (fun a => @Eq (Fin w.n) (c a).1.1 (c i).1.1)
        (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card := rfl

/-- Alone at its node, an agent of the team of two sees one agent. -/
theorem extra_lt_two {a b : Fin rwProgram.agents} (hab : a ≠ b) (hne : (c a).1.1 ≠ (c b).1.1) :
    ((graphAgentSystem w rwProgram).look adv (fun j => (c j).1) b).extra < 2 := by
  rw [look_extra]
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

/-- With another agent at its node, an agent sees two agents. -/
theorem two_le_extra {a b : Fin rwProgram.agents} (hab : a ≠ b) (heq : (c a).1.1 = (c b).1.1) :
    2 ≤ ((graphAgentSystem w rwProgram).look adv (fun j => (c j).1) b).extra := by
  rw [look_extra, ← Finset.card_pair hab]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl
  · exact heq
  · rfl

/-- A round keeps the label of every agent. -/
theorem step_label (i : Fin rwProgram.agents) :
    (Common.step (graphAgentSystem w rwProgram) (rwProgram.toAlgorithm w)
      active adv c i).1.2.label = (c i).1.2.label := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    rfl
  · simp only [hi, ite_false]

/-- An agent that does not move (it is the waiter, or it has met) keeps its node and its
light. -/
theorem step_still (i : Fin rwProgram.agents)
    (hs : (c i).1.2.label = some 0 ∨
      2 ≤ ((graphAgentSystem w rwProgram).look adv (fun j => (c j).1) i).extra) :
    (Common.step (graphAgentSystem w rwProgram) (rwProgram.toAlgorithm w)
      active adv c i).1 = (c i).1 := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    have hc : rwProgram.compute w.D (c i).2
        ((graphAgentSystem w rwProgram).look adv (fun j => (c j).1) i) =
        (rwProgram.zeroState, ((graphAgentSystem w rwProgram).look adv (fun j => (c j).1) i).own, .stay) := by
      rcases hs with hl | hx
      · exact ite_eq_left hl
      · by_cases hl : (c i).1.2.label = some 0
        · exact ite_eq_left hl
        · exact (ite_eq_right hl).trans (ite_eq_left hx)
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
    rfl
  · simp only [hi, ite_false]

/-- The move of the system is `actMove`. -/
theorem move_eq (pos : Fin rwProgram.agents → (graphAgentSystem w rwProgram).Pos ×
      (graphAgentSystem w rwProgram).Light) (i : Fin rwProgram.agents)
    (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w rwProgram).move adv pos i act = actMove w.G (pos i).1 act := by
  cases act <;> rfl

/-- An active walker that is alone makes one step of the enumerating walk. -/
theorem step_walk (i : Fin rwProgram.agents) (hi : i ∈ active)
    (hl : (c i).1.2.label ≠ some 0)
    (hx : ((graphAgentSystem w rwProgram).look adv (fun j => (c j).1) i).extra < 2) :
    wpOf (Common.step (graphAgentSystem w rwProgram) (rwProgram.toAlgorithm w)
      active adv c) i = wStep w.G (wpOf c i) := by
  unfold wpOf Common.step
  simp only [hi, ite_true]
  have hc : rwProgram.compute w.D (c i).2
      ((graphAgentSystem w rwProgram).look adv (fun j => (c j).1) i) =
      (rwProgram.zeroState, { (c i).1.2 with
          reg := (Encodable.encode (wDecide w.D (w.G.degree (c i).1.1) (w.G.rev (c i).1.1)
            (Denumerable.ofNat WSt (c i).1.2.reg)).1 : ℕ) },
        (wDecide w.D (w.G.degree (c i).1.1) (w.G.rev (c i).1.1)
          (Denumerable.ofNat WSt (c i).1.2.reg)).2) := by
    refine (ite_eq_right hl).trans ((ite_eq_right (by omega)).trans ?_)
    rw [wDecide_congr w.D
      ((graphAgentSystem w rwProgram).look adv (fun j => (c j).1) i).degree
      ((graphAgentSystem w rwProgram).look adv (fun j => (c j).1) i).arrival
      (w.G.rev (c i).1.1) (fun q hq => ite_eq_left hq)]
    rfl
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  unfold wStep
  rw [Denumerable.ofNat_encode, move_eq]

end step

/-! ## The runs -/

open Classical in
/-- The number of rounds before `t` in which the schedule activates `b`. -/
noncomputable def actCount {ι : Type*} (σ : RoundSchedule ι) (b : ι) : ℕ → ℕ
  | 0 => 0
  | t + 1 => actCount σ b t + if b ∈ σ t then 1 else 0

/-- The activation count of agent `b` under the schedule `σ` is monotone in time: for every offset `d`, `actCount σ b t ≤ actCount σ b (t + d)`. No fairness hypothesis is needed. -/
theorem actCount_mono {ι : Type*} (σ : RoundSchedule ι) (b : ι) (t : ℕ) :
    ∀ d, actCount σ b t ≤ actCount σ b (t + d)
  | 0 => le_rfl
  | d + 1 => (actCount_mono σ b t d).trans (by rw [← Nat.add_assoc, actCount]; omega)

/-- **A fair schedule activates `b` as often as one likes.** -/
theorem actCount_unbounded {ι : Type*} (σ : RoundSchedule ι) (hf : σ.Fair) (b : ι) :
    ∀ M, ∃ t, M ≤ actCount σ b t
  | 0 => ⟨0, le_rfl⟩
  | M + 1 => by
    obtain ⟨t, ht⟩ := actCount_unbounded σ hf b M
    obtain ⟨t', ht', hb⟩ := hf b t
    refine ⟨t' + 1, ?_⟩
    have h1 := actCount_mono σ b t (t' - t)
    rw [Nat.add_sub_cancel' ht'] at h1
    rw [actCount, ite_eq_left hb]
    omega

section run

variable {w : GraphAgentInstance}
  (e : Common.RelaxedExecution (graphAgentSystem w rwProgram) (rwProgram.toAlgorithm w))
  (hfol : ∀ t i, e.FollowsStep t i)
include hfol

/-- The configuration at round `t + 1` is one step of `Common.step` applied to the configuration at round `t`, with the schedule `e.sched t`, the adversary `e.adv t`, and the program `rwProgram.toAlgorithm w`. This uses `hfol`, the hypothesis that every step of `e` follows a program step. -/
theorem conf_succ_eq (t : ℕ) :
    e.conf (t + 1) = Common.step (graphAgentSystem w rwProgram) (rwProgram.toAlgorithm w)
      (e.sched t) (e.adv t) (e.conf t) :=
  funext (hfol t)

/-- An agent keeps its label throughout a run: for every agent `i` and every round `t`, the label of `i` in `e.conf t` equals its label in `e.conf 0`. This uses `hfol` through `conf_succ_eq` and `step_label`. -/
theorem label_const (i : Fin rwProgram.agents) :
    ∀ t, (e.conf t i).1.2.label = (e.conf 0 i).1.2.label
  | 0 => rfl
  | t + 1 => by rw [conf_succ_eq e hfol, step_label, label_const i t]

/-- **The waiter never changes**: neither its node nor its light. -/
theorem waiter_still (i : Fin rwProgram.agents) (hl : (e.conf 0 i).1.2.label = some 0) :
    ∀ t, (e.conf t i).1 = (e.conf 0 i).1
  | 0 => rfl
  | t + 1 => by
    rw [conf_succ_eq e hfol, step_still _ _ _ i (Or.inl ((label_const e hfol i t).trans hl)),
      waiter_still i hl t]

open Classical in
/-- **One round of the walker**: it makes a step of the walk when it is activated and alone,
and it does not change otherwise. -/
theorem walker_succ (a b : Fin rwProgram.agents) (hab : a ≠ b)
    (hlb : (e.conf 0 b).1.2.label ≠ some 0) (t : ℕ) :
    wpOf (e.conf (t + 1)) b =
      if b ∈ e.sched t ∧ (e.conf t a).1.1 ≠ (e.conf t b).1.1 then wStep w.G (wpOf (e.conf t) b)
      else wpOf (e.conf t) b := by
  have hl : (e.conf t b).1.2.label ≠ some 0 := by rw [label_const e hfol]; exact hlb
  rw [conf_succ_eq e hfol]
  by_cases hb : b ∈ e.sched t
  · by_cases hm : (e.conf t a).1.1 = (e.conf t b).1.1
    · rw [ite_eq_right (fun h => h.2 hm)]
      unfold wpOf
      rw [step_still _ _ _ b (Or.inr (two_le_extra _ _ hab hm))]
    · rw [ite_eq_left ⟨hb, hm⟩]
      exact step_walk _ _ _ b hb hl (extra_lt_two _ _ hab hm)
  · rw [ite_eq_right (fun h => hb h.1)]
    unfold wpOf
    rw [step_inactive _ _ _ _ _ hb]

variable (a b : Fin rwProgram.agents) (hab : a ≠ b)
  (hla : (e.conf 0 a).1.2.label = some 0) (hlb : (e.conf 0 b).1.2.label ≠ some 0)
  (K : ℕ) (hK : ((wStep w.G)^[K] (wpOf (e.conf 0) b)).1 = (e.conf 0 a).1.1)
include hab hla hlb hK

/-- **The walker's state is an iterate of the walk, at most the `K`-th**: before the meeting it
cannot pass the iterate that stands on the waiter's node, and after it, it does not change. -/
theorem walker_bounded : ∀ t, ∃ j ≤ K, wpOf (e.conf t) b = (wStep w.G)^[j] (wpOf (e.conf 0) b)
  | 0 => ⟨0, Nat.zero_le _, rfl⟩
  | t + 1 => by
    obtain ⟨j, hjK, hj⟩ := walker_bounded t
    rw [walker_succ e hfol a b hab hlb t]
    split_ifs with h
    · have hjK' : j < K := by
        rcases Nat.lt_or_ge j K with hlt | hge
        · exact hlt
        · exfalso
          have hjeq : j = K := le_antisymm hjK hge
          apply h.2
          have hpa : (e.conf t a).1.1 = (e.conf 0 a).1.1 := by
            rw [waiter_still e hfol a hla t]
          have hpb : (e.conf t b).1.1 = (wpOf (e.conf t) b).1 := rfl
          rw [hpa, hpb, hj, hjeq, hK]
      exact ⟨j + 1, hjK', by rw [hj, Function.iterate_succ_apply']⟩
    · exact ⟨j, hjK, hj⟩

/-- **The two agents meet**, under a fair schedule. -/
theorem walker_meets (hfair : e.sched.Fair) : ∃ t, (e.conf t a).1.1 = (e.conf t b).1.1 := by
  by_contra hnm'
  have hnm : ∀ t, (e.conf t a).1.1 ≠ (e.conf t b).1.1 := fun t h => hnm' ⟨t, h⟩
  have hiter : ∀ t, wpOf (e.conf t) b = (wStep w.G)^[actCount e.sched b t] (wpOf (e.conf 0) b) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [walker_succ e hfol a b hab hlb t, actCount]
      by_cases hb : b ∈ e.sched t
      · rw [ite_eq_left ⟨hb, hnm t⟩, ite_eq_left hb, ih, ← Function.iterate_succ_apply' (wStep w.G)]
      · rw [ite_eq_right (fun h => hb h.1), ite_eq_right hb, ih, Nat.add_zero]
  have hne : ∀ t, actCount e.sched b t ≠ K := by
    intro t ht
    apply hnm t
    have hpa : (e.conf t a).1.1 = (e.conf 0 a).1.1 := by rw [waiter_still e hfol a hla t]
    have hpb : (e.conf t b).1.1 = (wpOf (e.conf t) b).1 := rfl
    rw [hpa, hpb, hiter t, ht, hK]
  have hlt : ∀ t, actCount e.sched b t < K := by
    intro t
    induction t with
    | zero => exact Nat.pos_of_ne_zero (fun h => hne 0 h.symm)
    | succ t ih =>
      have h1 := hne (t + 1)
      have h2 : actCount e.sched b (t + 1) ≤ actCount e.sched b t + 1 := by
        rw [actCount]; split_ifs <;> omega
      omega
  obtain ⟨t, ht⟩ := actCount_unbounded e.sched hfair b K
  exact absurd ht (Nat.not_le.2 (hlt t))

/-- **Under FSYNC the two agents meet by the round `K`.** -/
theorem walker_meets_by (hfs : IsFSync e.sched) :
    ∃ r ≤ K, (e.conf r a).1.1 = (e.conf r b).1.1 := by
  by_contra hnm'
  have hnm : ∀ r ≤ K, (e.conf r a).1.1 ≠ (e.conf r b).1.1 := fun r hr h => hnm' ⟨r, hr, h⟩
  have hiter : ∀ t ≤ K, wpOf (e.conf t) b = (wStep w.G)^[t] (wpOf (e.conf 0) b) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hb : b ∈ e.sched t := by rw [hfs t]; trivial
      rw [walker_succ e hfol a b hab hlb t, ite_eq_left ⟨hb, hnm t (by omega)⟩, ih (by omega),
        ← Function.iterate_succ_apply' (wStep w.G)]
  apply hnm K le_rfl
  have hpa : (e.conf K a).1.1 = (e.conf 0 a).1.1 := by rw [waiter_still e hfol a hla K]
  have hpb : (e.conf K b).1.1 = (wpOf (e.conf K) b).1 := rfl
  rw [hpa, hpb, hiter K le_rfl, hK]

end run

/-! ## The discharge, for any axes with unique labels, fault budget `0` and a fair timing -/

section generic

variable (axes : GraphAgentAxes)

/-- The algorithm `rwAlgorithm`, in the generated model of the axes. -/
def rwAlgoOf : (compose axes familyGoal false (partsOf axes familyGoal)).Algo :=
  ⟨rwAlgorithm, fun hc => rw_admissible axes (cast (communicationOf_isNone _) hc)⟩

/-- With the fault budget `0`, every agent of an admitted run follows the program. -/
theorem follows_of_execOk (hfaults : axes.faults = .none) (hcr : axes.crashes = 0)
    {w : GraphAgentInstance} (h : rwProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w rwProgram) (rwProgram.toAlgorithm w))
    (hok : (partsOf axes familyGoal).execOk axes w h e)
    (hglob : (communicationOf axes.communication).glob = false := by decide) : ∀ t i, e.FollowsStep t i := by
  exact execOk_noFaults hfaults hok hglob

/-- Under the hypothesis `hids : axes.ids = .unique`, the label seen by agent `i` in the initial configuration `(partsOf axes familyGoal).initialConf w rwProgram h` is `some (w.labels (Fin.cast h i))`, where `h : rwProgram.agents = w.team` casts `i` to an index of the team. Uniqueness of the ids is what makes the visible label the instance label. -/
theorem initial_label (hids : axes.ids = .unique) (w : GraphAgentInstance)
    (h : rwProgram.agents = w.team) (i : Fin rwProgram.agents) :
    ((partsOf axes familyGoal).initialConf w rwProgram h i).1.2.label = some (w.labels (Fin.cast h i)) := by
  show (idsOf axes.ids).visible w (Fin.cast h i) = _
  rw [hids]
  rfl

theorem initial_wp (w : GraphAgentInstance) (h : rwProgram.agents = w.team)
    (i : Fin rwProgram.agents) :
    wpOf ((partsOf axes familyGoal).initialConf w rwProgram h) i = (w.start (Fin.cast h i), wInit) :=
  Prod.ext rfl (Denumerable.ofNat_encode wInit)

/-- The two labels of an admitted instance of the team of two are `0` and `1`. -/
theorem labels_split {w : GraphAgentInstance} (h : rwProgram.agents = w.team)
    (hinj : Function.Injective w.labels) (hlt : ∀ i, w.labels i < w.team) :
    ∃ a b : Fin rwProgram.agents, a ≠ b ∧ w.labels (Fin.cast h a) = 0 ∧
      w.labels (Fin.cast h b) ≠ 0 := by
  have h2 : w.team = 2 := h.symm
  let a0 : Fin rwProgram.agents := ⟨0, by decide⟩
  let a1 : Fin rwProgram.agents := ⟨1, by decide⟩
  have hne : a0 ≠ a1 := by decide
  have hne' : Fin.cast h a0 ≠ Fin.cast h a1 := fun he => hne (Fin.cast_injective h he)
  by_cases h0 : w.labels (Fin.cast h a0) = 0
  · exact ⟨a0, a1, hne, h0, fun h1 => hne' (hinj (h0.trans h1.symm))⟩
  · have h1 : w.labels (Fin.cast h a1) = 0 := by
      by_contra h1
      have e0 : w.labels (Fin.cast h a0) = 1 := by have := hlt (Fin.cast h a0); omega
      have e1 : w.labels (Fin.cast h a1) = 1 := by have := hlt (Fin.cast h a1); omega
      exact hne' (hinj (e0.trans e1.symm))
    exact ⟨a1, a0, hne.symm, h1, h0⟩

/-- The schedule the register is read on is the raw schedule (the family is not
`black-hole-search`). -/
theorem taskSchedule_eq {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w rwProgram) (rwProgram.toAlgorithm w)) :
    (partsOf axes familyGoal).schedule e = e.sched :=
  rfl

variable (hids : axes.ids = .unique) (hls : axes.labelSpace = .team)
  (hfaults : axes.faults = .none) (hcr : axes.crashes = 0)
  (hfair : ∀ σ : RoundSchedule (Fin rwProgram.agents), (timingOf axes.timing).predicate σ → σ.Fair)
  (hconn : ∀ w : GraphAgentInstance, (partsOf axes familyGoal).instanceOk axes w → w.H.Connected)
include hids hls hfaults hcr hfair hconn

/-- **The generic discharge**: on a variant with unique labels, fault budget `0` and a fair
timing (FSYNC, or the fair schedule of `async`), whose instances are connected, `rwAlgorithm`
solves every admitted instance -- the two agents meet in every admitted run, and the register
is bounded on the instance. -/
theorem rw_solves (w : GraphAgentInstance)
    (hw : (compose axes familyGoal false (partsOf axes familyGoal)).admits (rwAlgoOf axes) w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (compose axes familyGoal false (partsOf axes familyGoal)).Solves (rwAlgoOf axes) w := by
  obtain ⟨hteam, hinst⟩ := hw
  have hteam2 : w.team = 2 := hteam
  have h : rwProgram.agents = w.team := hteam.symm
  have hlabels := Parts.instanceOk_labels_lt_team hinst hls
  have hinst' := hinst
  obtain ⟨-, hidsOk, -, -⟩ := hinst'
  have hinj : Function.Injective w.labels := by
    have : (idsOf axes.ids).admits w.labels := hidsOk
    rw [hids] at this
    exact this
  obtain ⟨a, b, hab, ha, hb⟩ := labels_split h hinj hlabels
  obtain ⟨K, hK⟩ := wStep_reaches w.G w.H w.compat (hconn w hinst) (w.start (Fin.cast h b))
    (w.start (Fin.cast h a))
  -- the facts every admitted run has
  have hrun : ∀ (h' : rwProgram.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w rwProgram) (rwProgram.toAlgorithm w)),
      e.conf 0 = (partsOf axes familyGoal).initialConf w rwProgram h' → (partsOf axes familyGoal).execOk axes w h' e →
      (∀ t i, e.FollowsStep t i) ∧ (e.conf 0 a).1.2.label = some 0 ∧
        (e.conf 0 b).1.2.label ≠ some 0 ∧
        ((wStep w.G)^[K] (wpOf (e.conf 0) b)).1 = (e.conf 0 a).1.1 ∧
        wpOf (e.conf 0) b = (w.start (Fin.cast h b), wInit) := by
    intro h' e h0 hok
    refine ⟨follows_of_execOk axes hfaults hcr h' e hok hglob, ?_, ?_, ?_, ?_⟩
    · rw [h0, initial_label axes hids]; exact congrArg some ha
    · rw [h0, initial_label axes hids]; exact fun he => hb (Option.some_injective _ he)
    · rw [h0, initial_wp]; exact hK
    · rw [h0, initial_wp]
  refine ⟨h, ⟨(rwAlgoOf axes).2, ?_⟩,
    fun h => absurd h (show ¬ (goalOf familyGoal).isExploration by decide), fun _ => hteam2, ?_⟩
  · -- the register is bounded on the instance
    refine ⟨(Finset.range (K + 1)).sup fun j =>
      Nat.size (Encodable.encode ((wStep w.G)^[j] (w.start (Fin.cast h b), wInit)).2), ?_⟩
    rintro _ ⟨r, ⟨h', e, t, i, -, h0, hok, -, -, rfl⟩, rfl⟩
    obtain ⟨hfol, hla, hlb, hK', hwp0⟩ := hrun h' e h0 hok
    show Nat.size (e.conf t i).1.2.reg ≤ _
    have hi : i = a ∨ i = b := by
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
    rcases hi with rfl | rfl
    · -- the waiter keeps its initial register
      have hreg : (e.conf t i).1.2.reg = Encodable.encode wInit := by
        rw [waiter_still e hfol i hla t, h0]
        rfl
      rw [hreg]
      exact Finset.le_sup (f := fun j =>
        Nat.size (Encodable.encode ((wStep w.G)^[j] (w.start (Fin.cast h b), wInit)).2))
        (Finset.mem_range.2 (Nat.succ_pos K))
    · -- the walker's register is the code of an iterate `j ≤ K`
      obtain ⟨j, hjK, hj⟩ := walker_bounded e hfol a i hab hla hlb K hK' t
      have hreg : (e.conf t i).1.2.reg = Encodable.encode (wpOf (e.conf t) i).2 :=
        (Denumerable.encode_ofNat _).symm
      rw [hreg, hj, hwp0]
      exact Finset.le_sup (f := fun j =>
        Nat.size (Encodable.encode ((wStep w.G)^[j] (w.start (Fin.cast h i), wInit)).2))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hjK))
  · -- the two agents meet in every admitted run
    intro h' e hT h0 hok
    obtain ⟨hfol, hla, hlb, hK', -⟩ := hrun h' e h0 hok
    obtain ⟨t, ht⟩ := walker_meets e hfol a b hab hla hlb K hK' (hfair _ hT)
    exact ⟨t, a, b, hab, ht⟩

omit hfair in
/-- **A uniform time bound under FSYNC, when both agents are good**: the meeting round is at
most the first iterate `K` of the walk that stands on the waiter's node, whatever the run. -/
theorem rw_timeBounded (htime : axes.timing = .sync) (w : GraphAgentInstance)
    (hw : (compose axes familyGoal false (partsOf axes familyGoal)).admits (rwAlgoOf axes) w) (hgood : w.goodCount = 2)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (compose axes familyGoal false (partsOf axes familyGoal)).timeBounded (rwAlgoOf axes) w := by
  obtain ⟨hteam, hinst⟩ := hw
  have h : rwProgram.agents = w.team := hteam.symm
  have hlabels := Parts.instanceOk_labels_lt_team hinst hls
  have hinst' := hinst
  obtain ⟨-, hidsOk, -, -⟩ := hinst'
  have hinj : Function.Injective w.labels := by
    have : (idsOf axes.ids).admits w.labels := hidsOk
    rw [hids] at this
    exact this
  obtain ⟨a, b, hab, ha, hb⟩ := labels_split h hinj hlabels
  obtain ⟨K, hK⟩ := wStep_reaches w.G w.H w.compat (hconn w hinst) (w.start (Fin.cast h b))
    (w.start (Fin.cast h a))
  refine ⟨h, K, fun e hT h0 hok => ?_⟩
  have hfs : IsFSync e.sched := by
    have hT' : (timingOf axes.timing).predicate e.sched := hT
    rw [htime] at hT'
    exact hT'
  have hfol := follows_of_execOk axes hfaults hcr h e hok hglob
  have hla : (e.conf 0 a).1.2.label = some 0 := by
    rw [h0]; exact (initial_label axes hids w h a).trans (congrArg some ha)
  have hlb : (e.conf 0 b).1.2.label ≠ some 0 := by
    rw [h0]
    exact fun he => hb (Option.some_injective _ ((initial_label axes hids w h b).symm.trans he))
  have hK' : ((wStep w.G)^[K] (wpOf (e.conf 0) b)).1 = (e.conf 0 a).1.1 := by
    rw [h0]; exact (congrArg (fun x => ((wStep w.G)^[K] x).1) (initial_wp axes w h b)).trans hK
  obtain ⟨r, hr, hmeet⟩ := walker_meets_by e hfol a b hab hla hlb K hK' hfs
  refine ⟨r, hr.trans (Nat.le_add_left _ _), a, b, ?_, ?_, hab, hmeet⟩
  · simp only [goodTeamOf]
    rw [hgood]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.isLt⟩
  · simp only [goodTeamOf]
    rw [hgood]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩

end generic

/-! ## The variants -/

/-- FSYNC is fair. -/
theorem fsync_fair : ∀ σ : RoundSchedule (Fin rwProgram.agents),
    (timingOf Timing.sync).predicate σ → σ.Fair :=
  fun σ hσ b t => ⟨t, le_rfl, by rw [hσ t]; trivial⟩

/-- The fair schedule of `async` is fair. -/
theorem async_fair : ∀ σ : RoundSchedule (Fin rwProgram.agents),
    (timingOf Timing.async).predicate σ → σ.Fair :=
  fun _ hσ => hσ

/-- The instances of an arbitrary topology are connected. -/
theorem conn_of_arbitrary (axes : GraphAgentAxes) (htopo : axes.topology = .arbitrary)
    (w : GraphAgentInstance) (hinst : (partsOf axes familyGoal).instanceOk axes w) : w.H.Connected := by
  obtain ⟨-, -, -, -, -, -, hc, -⟩ := hinst
  exact hc (by show (topologyOf axes.topology).connected; rw [htopo]; trivial)

/-- The two-node path, with the agents labelled `0` and `1` on its two nodes, is well formed
for the axes of `labelled`, `infinite-degrees` and `async` (unique labels, arbitrary topology,
any start, any team, fault budget `0`). -/
theorem twoPath_ok (axes : GraphAgentAxes) (hcount : axes.count = .any)
    (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
    (hinit : axes.initial = .arbitrary) (htopo : axes.topology = .arbitrary)
    (hteam : axes.team = .any) (hnode : axes.nodeIds = .anonymous := by rfl) :
    (partsOf axes familyGoal).instanceOk axes ComposeFacts.twoPathInstance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (countOf axes.count).ok ComposeFacts.twoPathInstance.team ComposeFacts.twoPathInstance.n
    rw [hcount]
    exact (by decide : 1 ≤ 2)
  · show (idsOf axes.ids).admits ComposeFacts.twoPathInstance.labels
    rw [hids]
    show Graphs.UniqueIds ComposeFacts.twoPathInstance.labels
    simp [ComposeFacts.twoPathInstance, Graphs.UniqueIds]
    intro a b hab
    exact Fin.val_injective (by simpa using hab)
  · intro i
    exact i.isLt
  · show 1 ≤ _ ∧ _ ∧ ((faultsOf axes.faults).isNone → _)
    rw [hfaults]
    exact ⟨by decide, by decide, fun _ => rfl⟩
  · show (initialOf axes.initial).ok ComposeFacts.twoPathInstance.start
    rw [hinit]
    show Graphs.ArbitraryStart ComposeFacts.twoPathInstance.start
    simp [Graphs.ArbitraryStart]
  · show (topologyOf axes.topology).ok ComposeFacts.twoPathInstance
    rw [htopo]
    exact ComposeFacts.twoPath_connected
  · intro _
    exact ComposeFacts.twoPath_connected
  · intro _ u v huv
    exact huv.symm
  · show (teamOf axes.team).ok ComposeFacts.twoPathInstance.team ComposeFacts.twoPathInstance.n
    rw [hteam]
    exact (by decide : 1 ≤ 2)
  · exact ⟨partsOf_graphSize_ok _ _ _,
      by show (nodeIdsOf axes.nodeIds).ok ComposeFacts.twoPathInstance; rw [hnode]; rfl,
      LabelSpaceOk.of_zero _ _ rfl⟩

/-! ### `labelled`: arbitrary finite graphs, FSYNC -/

theorem rw_solves_labelled (w : GraphAgentInstance)
    (hw : model_labelled_bounded_labels.admits (rwAlgoOf axes_labelled) w) :
    model_labelled_bounded_labels.Solves (rwAlgoOf axes_labelled) w :=
  rw_solves axes_labelled rfl rfl rfl rfl fsync_fair (conn_of_arbitrary _ rfl) w hw

/-- **Not vacuous** (`labelled`): admitted on the two-node path with the agents apart, solved,
and its time there is a uniform bound. -/
theorem rw_admits_twoPath_labelled :
    model_labelled_bounded_labels.admits (rwAlgoOf axes_labelled) ComposeFacts.twoPathInstance ∧
      model_labelled_bounded_labels.Solves (rwAlgoOf axes_labelled) ComposeFacts.twoPathInstance ∧
      model_labelled_bounded_labels.timeBounded (rwAlgoOf axes_labelled) ComposeFacts.twoPathInstance ∧
      ComposeFacts.twoPathInstance.start ⟨0, by decide⟩ ≠ ComposeFacts.twoPathInstance.start ⟨1, by decide⟩ := by
  have hadm : model_labelled_bounded_labels.admits (rwAlgoOf axes_labelled) ComposeFacts.twoPathInstance :=
    ⟨rfl, twoPath_ok axes_labelled rfl rfl rfl rfl rfl rfl⟩
  exact ⟨hadm, rw_solves_labelled _ hadm,
    rw_timeBounded axes_labelled rfl rfl rfl rfl (conn_of_arbitrary _ rfl) rfl _ hadm rfl,
    by decide⟩

/-- **The generated claim of `labelled`.** -/
theorem labelled_claim :
    Claim model_labelled_bounded_labels Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨rwAlgoOf axes_labelled, trivial, trivial, trivial, trivial,
    ⟨_, rw_admits_twoPath_labelled.1⟩, rw_solves_labelled⟩

/-- [Dessmark2006Deterministic] Theorem 4.3 **without its time bound**, over the bounded-label submodel (the row
states a time since 27 Dec 2026; it is proved in `StartupRows.lean`). -/
theorem obligation_Dessmark2006Deterministic_labelled_0_generated_finite_time :
    Claim model_labelled_bounded_labels Bound.finite Bound.finite Bound.finite Bound.finite :=
  labelled_claim

/-! **Not the survey's rows any more (10 Nov 2026, fix queue).**  Since 10 Nov 2026 the
generator states the sources' time bounds in the smaller label `λ` and the initial distance `d`
in the synchronous variants `labelled`, `labelled-trees` and `labelled-rings-simultaneous`
(`scripts/formalize.py`, `RENDEZVOUS_LABEL_VARIANTS`): `O(log³ λ + n¹⁵ log¹² n)`
[Kowalski2008Meet], `Õ(n⁵ log λ)` [TaShma2014Deterministic], `O(n + log λ)` and `O(d log λ)`
[Dessmark2006Deterministic], where `log λ` is the length of `λ`, `⌊log₂ λ⌋ + 1`.  The theorems
named `…_finite_time` are the **weaker** claims without a time bound, which is all they prove;
the rows are STATED ONLY.  The bounded-label models `model_…_bounded_labels` are sub-families
(labels `{0, 1}`), and their walker `rwProgram` enumerates every list of ports, so its time is
not polynomial in `n`. -/

/-- [Kowalski2008Meet] Corollary 4.1 **without its time bound**, over the bounded-label
submodel (the row `obligation_Kowalski2008Meet_labelled_1` states `O(log³ λ + n¹⁵ log¹² n)`
since 10 Nov 2026). -/
theorem obligation_Kowalski2008Meet_labelled_1_generated_finite_time :
    Claim model_labelled_bounded_labels Bound.finite Bound.finite Bound.finite Bound.finite :=
  labelled_claim

/-- [TaShma2014Deterministic] **without its time bound**, over the bounded-label submodel (the
row `obligation_TaShma2014Deterministic_labelled_2` states `Õ(n⁵ log λ)` since 10 Nov 2026). -/
theorem obligation_TaShma2014Deterministic_labelled_2_generated_finite_time :
    Claim model_labelled_bounded_labels Bound.finite Bound.finite Bound.finite Bound.finite :=
  labelled_claim

/-- **The non-vacuity witness of the time lower bound of `labelled`**
(`obligation_lb_Dessmark2006Deterministic_labelled_2`, `Ω(n²)`): an algorithm of the model meets
the goal in every instance it admits, and admits one.  So the lower bound, which quantifies over
such algorithms, is not vacuous.  (The lower bound itself is not proved here.) -/
theorem lb_Dessmark2006Deterministic_labelled_0_solver :
    ∃ alg : model_labelled_bounded_labels.Algo, (∃ w, model_labelled_bounded_labels.admits alg w) ∧
      ∀ w, model_labelled_bounded_labels.admits alg w → model_labelled_bounded_labels.Solves alg w :=
  ⟨rwAlgoOf axes_labelled, ⟨_, rw_admits_twoPath_labelled.1⟩, rw_solves_labelled⟩

/-! ### `infinite-degrees`: the finite instances the model has -/

theorem rw_solves_infinite_degrees (w : GraphAgentInstance)
    (hw : model_infinite_degrees_bounded_labels.admits (rwAlgoOf axes_infinite_degrees) w) :
    model_infinite_degrees_bounded_labels.Solves (rwAlgoOf axes_infinite_degrees) w :=
  rw_solves axes_infinite_degrees rfl rfl rfl rfl fsync_fair (conn_of_arbitrary _ rfl) w hw

/-- **Not vacuous** (`infinite-degrees`). -/
theorem rw_admits_twoPath_infinite_degrees :
    model_infinite_degrees_bounded_labels.admits (rwAlgoOf axes_infinite_degrees) ComposeFacts.twoPathInstance ∧
      model_infinite_degrees_bounded_labels.Solves (rwAlgoOf axes_infinite_degrees) ComposeFacts.twoPathInstance ∧
      model_infinite_degrees_bounded_labels.timeBounded (rwAlgoOf axes_infinite_degrees) ComposeFacts.twoPathInstance := by
  have hadm : model_infinite_degrees_bounded_labels.admits (rwAlgoOf axes_infinite_degrees) ComposeFacts.twoPathInstance :=
    ⟨rfl, twoPath_ok axes_infinite_degrees rfl rfl rfl rfl rfl rfl⟩
  exact ⟨hadm, rw_solves_infinite_degrees _ hadm,
    rw_timeBounded axes_infinite_degrees rfl rfl rfl rfl (conn_of_arbitrary _ rfl) rfl _
      hadm rfl⟩

/-- **The generated claim of `infinite-degrees`**, on the finite graphs the model has. -/
theorem infinite_degrees_claim :
    Claim model_infinite_degrees_bounded_labels Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨rwAlgoOf axes_infinite_degrees, trivial, trivial, trivial, trivial,
    ⟨_, rw_admits_twoPath_infinite_degrees.1⟩, rw_solves_infinite_degrees⟩

/-- [Pattanayak2024Treasure] Theorem 3.1, over the generated model (finite graphs only, time
bound lost). -/
theorem obligation_Pattanayak2024Treasure_infinite_degrees_0_generated :
    Claims.rendezvous.obligation_Pattanayak2024Treasure_infinite_degrees_0
      model_infinite_degrees_bounded_labels model_infinite_degrees_bounded_labels_assumptions :=
  infinite_degrees_claim

/-! ### `async`: arbitrary finite graphs, the fair schedule of the engine -/

theorem rw_solves_async (w : GraphAgentInstance)
    (hw : model_async_bounded_labels.admits (rwAlgoOf axes_async) w) :
    model_async_bounded_labels.Solves (rwAlgoOf axes_async) w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from
    rw_solves axes_async rfl rfl rfl rfl async_fair (conn_of_arbitrary _ rfl) w hw)
  refine (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨h1, h2, h3, h4, fun h e hs h0 hok => ?_⟩)
  obtain ⟨t, i, j, hij, hpos⟩ := h5 h e hs h0 hok
  exact ⟨t, i, j, hij, Or.inl hpos⟩

/-- **Not vacuous** (`async`): admitted on the two-node path with the agents apart, and solved. -/
theorem rw_admits_twoPath_async :
    model_async_bounded_labels.admits (rwAlgoOf axes_async) ComposeFacts.twoPathInstance ∧
      model_async_bounded_labels.Solves (rwAlgoOf axes_async) ComposeFacts.twoPathInstance := by
  have hadm : model_async_bounded_labels.admits (rwAlgoOf axes_async) ComposeFacts.twoPathInstance :=
    ⟨rfl, twoPath_ok axes_async rfl rfl rfl rfl rfl rfl⟩
  exact ⟨hadm, rw_solves_async _ hadm⟩

/-- **The generated claim of `async`.** -/
theorem async_claim :
    Claim model_async_bounded_labels Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨rwAlgoOf axes_async, trivial, trivial, trivial, trivial,
    ⟨_, rw_admits_twoPath_async.1⟩, rw_solves_async⟩

/-- [DeMarco2006Asynchronous], over the generated model (the engine's fair round schedule). -/
theorem obligation_DeMarco2006Asynchronous_async_0_generated :
    Claims.rendezvous.obligation_DeMarco2006Asynchronous_async_0 model_async_bounded_labels
      model_async_bounded_labels_assumptions :=
  async_claim

/-- [Czyzowicz2012Everywhere], over the generated model (the engine's fair round schedule; the
finite graphs the model has). -/
theorem obligation_Czyzowicz2012Everywhere_async_1_generated :
    Claims.rendezvous.obligation_Czyzowicz2012Everywhere_async_1 model_async_bounded_labels
      model_async_bounded_labels_assumptions :=
  async_claim

/-- [Dieudonne2015Polynomial], over the generated model (the engine's fair round schedule; the
polynomial cost lost by the generator). -/
theorem obligation_Dieudonne2015Polynomial_async_2_generated :
    Claims.rendezvous.obligation_Dieudonne2015Polynomial_async_2 model_async_bounded_labels
      model_async_bounded_labels_assumptions :=
  async_claim

end MobilityMatters.Survey.Rendezvous.LabelledArbitrary

/-!
# Labelled rendezvous with arbitrary distinct labels, under FSYNC (6 Nov 2026)

The generated labelled rendezvous models draw the two labels from all positive naturals
(`Assemble.GraphAgentsArbitraryLabels`), so "the agent labelled `0` waits" (`rwProgram`) is not
available.  **The program `lbProgram`** breaks the symmetry with the **bits of the label**:

* the run is cut into **blocks** `m = 0, 1, 2, …`; block `m` belongs to the list of ports
  `blockList m = portList (unpair m).1` and to the bit position `(unpair m).2`;
* in block `m` an agent whose label has the bit `(unpair m).2` set **walks** the list (as a
  phase of the enumerating walk `wStep`: forward along the list, then back along the stack),
  and an agent whose bit is clear **waits** for exactly as long (`2 |list| + 1` steps);
* an agent stops for good as soon as it sees another agent at its node.

The length of a block does not depend on the graph, the start or the label, so under FSYNC
the blocks of the two agents are aligned, and both agents are back at their starts at every
block boundary.  Two distinct labels differ at some bit `j`; let `A` be the agent whose bit
`j` is set and `ℓ` a list of ports that leads from `A`'s start to `B`'s (the graph is
connected).  In the block `pair (encode ℓ) j`, `A` walks `ℓ` while `B` waits at its start, so
the two meet.  The meeting round depends only on the instance: the register is bounded on the
instance, and the time is a uniform bound.

What this does **not** cover: the `async` rows (the engine's fair round schedule lets the
adversary shift the blocks of the two agents against each other); see the tracker.
-/

namespace MobilityMatters.Survey.Rendezvous.LabelBits

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.LabelledArbitrary
open MobilityMatters.Schedule

/-! ## The block automaton -/

/-- The list of ports of the block `m`. -/
def blockList (m : ℕ) : List ℕ := portList (Nat.unpair m).1

/-- Whether the agent labelled `lab` walks in the block `m` (else it waits). -/
def walkBit (lab m : ℕ) : Bool := Nat.testBit lab (Nat.unpair m).2

/-- The state before the first round: block `0`, its list, an empty stack. -/
def lInit : WSt := (0, blockList 0, [])

/-- **One decision**: walk forward (`wDecide`) or wait (push `0`), walk the stack back
(`wDecide`), or start the next block. -/
def lDecide (lab D d : ℕ) (arr : Fin D → Fin D) : WSt → WSt × AgentAct (Fin D)
  | (m, p :: rest, st) =>
    if walkBit lab m then wDecide D d arr (m, p :: rest, st) else ((m, rest, 0 :: st), .stay)
  | (m, [], []) => ((m + 1, blockList (m + 1), []), .stay)
  | (m, [], r :: st) => wDecide D d arr (m, [], r :: st)

/-- A decision reads the arrival ports only below the degree `d` (as `wDecide_congr`). -/
theorem lDecide_congr (lab D d : ℕ) (arr arr' : Fin D → Fin D)
    (h : ∀ q : Fin D, q.val < d → arr q = arr' q) (s : WSt) :
    lDecide lab D d arr s = lDecide lab D d arr' s := by
  obtain ⟨m, l, st⟩ := s
  rcases l with _ | ⟨p, rest⟩
  · rcases st with _ | ⟨r, st⟩
    · rfl
    · exact wDecide_congr D d arr arr' h _
  · simp only [lDecide]
    split_ifs
    · exact wDecide_congr D d arr arr' h _
    · rfl

section walker

variable {V : Type*} {D : ℕ} (G : PortGraph V D) (lab : ℕ)

/-- **One step of the block walk**, on the graph. -/
def lStep (x : V × WSt) : V × WSt :=
  (actMove G x.1 (lDecide lab D (G.degree x.1) (G.rev x.1) x.2).2,
    (lDecide lab D (G.degree x.1) (G.rev x.1) x.2).1)

theorem lStep_walk (u : V) (m p : ℕ) (rest st : List ℕ) (hw : walkBit lab m = true) :
    lStep G lab (u, (m, p :: rest, st)) = wStep G (u, (m, p :: rest, st)) := by
  unfold lStep wStep
  simp only [lDecide, hw, ite_true]

theorem lStep_wait (u : V) (m p : ℕ) (rest st : List ℕ) (hw : walkBit lab m = false) :
    lStep G lab (u, (m, p :: rest, st)) = (u, (m, rest, 0 :: st)) := by
  unfold lStep
  simp only [lDecide, hw]
  rfl

theorem lStep_back (x : V) (m r : ℕ) (st : List ℕ) :
    lStep G lab (x, (m, [], r :: st)) = wStep G (x, (m, [], r :: st)) := by
  unfold lStep wStep
  simp only [lDecide]

theorem lStep_next (x : V) (m : ℕ) :
    lStep G lab (x, (m, [], [])) = (x, (m + 1, blockList (m + 1), [])) := rfl

/-- **The forward part of a walking block.** -/
theorem iterate_fwd_walk (m : ℕ) (hw : walkBit lab m = true) :
    ∀ (ℓ : List ℕ) (u : V) (st : List ℕ),
    (lStep G lab)^[ℓ.length] (u, (m, ℓ, st)) = (follow G u ℓ, (m, [], fwdStack G u ℓ ++ st))
  | [], u, st => rfl
  | p :: ℓ, u, st => by
    rw [List.length_cons, Function.iterate_succ_apply, lStep_walk G lab u m p ℓ st hw, wStep_fwd]
    by_cases h : p % G.degree u < G.degree u ∧ p % G.degree u < D
    · rw [dite_eq_left h, iterate_fwd_walk m hw ℓ, follow, fwdStack, dite_eq_left h,
        dite_eq_left h]
      simp
    · rw [dite_eq_right h, iterate_fwd_walk m hw ℓ, follow, fwdStack, dite_eq_right h,
        dite_eq_right h]
      simp

/-- **The forward part of a waiting block**: the agent does not move. -/
theorem iterate_fwd_wait (m : ℕ) (hw : walkBit lab m = false) :
    ∀ (ℓ : List ℕ) (u : V) (st : List ℕ),
    (lStep G lab)^[ℓ.length] (u, (m, ℓ, st)) = (u, (m, [], List.replicate ℓ.length 0 ++ st))
  | [], u, st => rfl
  | p :: ℓ, u, st => by
    rw [List.length_cons, Function.iterate_succ_apply, lStep_wait G lab u m p ℓ st hw,
      iterate_fwd_wait m hw ℓ, List.replicate_succ']
    simp

/-- **The backward part of a block**: the stack is walked back. -/
theorem iterate_back (m : ℕ) : ∀ (st : List ℕ) (x : V) (rest : List ℕ),
    (lStep G lab)^[st.length] (x, (m, [], st ++ rest)) = (retrace G x st, (m, [], rest))
  | [], x, rest => rfl
  | 0 :: st, x, rest => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, lStep_back,
      wStep_back_zero, iterate_back m st, retrace]
  | (r + 1) :: st, x, rest => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, lStep_back,
      wStep_back_succ]
    by_cases h : r < D ∧ r < G.degree x
    · rw [dite_eq_left h, iterate_back m st, retrace, dite_eq_left h]
    · rw [dite_eq_right h, iterate_back m st, retrace, dite_eq_right h]

/-- The number of steps of the block `m`: it depends on `m` only. -/
def blockLen (m : ℕ) : ℕ := 1 + (blockList m).length + (blockList m).length

/-- **A block returns to its start**, and the next block begins there. -/
theorem iterate_block (u : V) (m : ℕ) :
    (lStep G lab)^[blockLen m] (u, (m, blockList m, [])) =
      (u, (m + 1, blockList (m + 1), [])) := by
  unfold blockLen
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  cases hw : walkBit lab m
  · rw [iterate_fwd_wait G lab m hw]
    have h := iterate_back G lab m (List.replicate (blockList m).length 0) u []
    rw [List.length_replicate, List.append_nil] at h
    rw [List.append_nil, h, retrace_zeros]
    rfl
  · rw [iterate_fwd_walk G lab m hw]
    have h := iterate_back G lab m (fwdStack G u (blockList m)) (follow G u (blockList m)) []
    rw [fwdStack_length, List.append_nil] at h
    rw [List.append_nil, h, retrace_fwd]
    rfl

/-- The step at which the block `m` begins: the same for every agent and every graph. -/
def blockStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => blockLen m + blockStart m

/-- **Every block begins at its start step**, at the start node. -/
theorem iterate_blockStart (u : V) : ∀ m : ℕ,
    (lStep G lab)^[blockStart m] (u, lInit) = (u, (m, blockList m, []))
  | 0 => rfl
  | m + 1 => by
    rw [blockStart, Function.iterate_add_apply, iterate_blockStart u m, iterate_block]

end walker

/-! ## The program -/

/-- **Walk or wait by the bits of the label, until you meet**: two agents, one state, one data
value, a register. -/
def lbProgram : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (Encodable.encode lInit : ℕ)⟩
  compute := fun D _ snap =>
    if 2 ≤ snap.extra then (0, snap.own, .stay)
    else
      (0, { snap.own with
          reg := (Encodable.encode (lDecide (snap.own.label.getD 0) D snap.degree snap.arrival
            (Denumerable.ofNat WSt snap.own.reg)).1 : ℕ) },
        (lDecide (snap.own.label.getD 0) D snap.degree snap.arrival
          (Denumerable.ofNat WSt snap.own.reg)).2)

/-- The program, with an output channel that produces nothing. -/
def lbAlgorithm : GraphAgentAlgorithm where
  program := lbProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program does not read the co-located agents (it reads only their number). -/
theorem lb_admissible (axes : GraphAgentAxes) :
    axes.communication = .none → lbProgram.Silent :=
  fun _ _ _ _ => rfl

/-! ## One round -/

section step

variable {w : GraphAgentInstance} (active : Set (Fin lbProgram.agents))
  (adv : (graphAgentSystem w lbProgram).Adv) (c : GraphAgentConf w lbProgram)

/-- The (node, block state) of an agent. -/
def lpOf (c : GraphAgentConf w lbProgram) (i : Fin lbProgram.agents) : Fin w.n × WSt :=
  ((c i).1.1, Denumerable.ofNat WSt (c i).1.2.reg)

theorem look_extra (i : Fin lbProgram.agents) :
    ((graphAgentSystem w lbProgram).look adv (fun j => (c j).1) i).extra =
      (@Finset.filter _ (fun a => @Eq (Fin w.n) (c a).1.1 (c i).1.1)
        (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card := rfl

theorem extra_lt_two {a b : Fin lbProgram.agents} (hab : a ≠ b) (hne : (c a).1.1 ≠ (c b).1.1) :
    ((graphAgentSystem w lbProgram).look adv (fun j => (c j).1) b).extra < 2 := by
  rw [look_extra]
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

theorem two_le_extra {a b : Fin lbProgram.agents} (hab : a ≠ b) (heq : (c a).1.1 = (c b).1.1) :
    2 ≤ ((graphAgentSystem w lbProgram).look adv (fun j => (c j).1) b).extra := by
  rw [look_extra, ← Finset.card_pair hab]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl
  · exact heq
  · rfl

theorem step_label (i : Fin lbProgram.agents) :
    (Common.step (graphAgentSystem w lbProgram) (lbProgram.toAlgorithm w)
      active adv c i).1.2.label = (c i).1.2.label := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    rfl
  · simp only [hi, ite_false]

/-- An agent that sees another agent at its node keeps its node and its light. -/
theorem step_still (i : Fin lbProgram.agents)
    (hs : 2 ≤ ((graphAgentSystem w lbProgram).look adv (fun j => (c j).1) i).extra) :
    (Common.step (graphAgentSystem w lbProgram) (lbProgram.toAlgorithm w)
      active adv c i).1 = (c i).1 := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    have hc : lbProgram.compute w.D (c i).2
        ((graphAgentSystem w lbProgram).look adv (fun j => (c j).1) i) =
        (⟨0, lbProgram.hstates⟩,
          ((graphAgentSystem w lbProgram).look adv (fun j => (c j).1) i).own, .stay) :=
      ite_eq_left hs
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
    rfl
  · simp only [hi, ite_false]

theorem move_eq (pos : Fin lbProgram.agents → (graphAgentSystem w lbProgram).Pos ×
      (graphAgentSystem w lbProgram).Light) (i : Fin lbProgram.agents)
    (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w lbProgram).move adv pos i act = actMove w.G (pos i).1 act := by
  cases act <;> rfl

/-- An active agent that is alone makes one step of the block walk of its label. -/
theorem step_walk (i : Fin lbProgram.agents) (hi : i ∈ active) (lab : ℕ)
    (hl : (c i).1.2.label = some lab)
    (hx : ((graphAgentSystem w lbProgram).look adv (fun j => (c j).1) i).extra < 2) :
    lpOf (Common.step (graphAgentSystem w lbProgram) (lbProgram.toAlgorithm w)
      active adv c) i = lStep w.G lab (lpOf c i) := by
  unfold lpOf Common.step
  simp only [hi, ite_true]
  have hc : lbProgram.compute w.D (c i).2
      ((graphAgentSystem w lbProgram).look adv (fun j => (c j).1) i) =
      (⟨0, lbProgram.hstates⟩, { (c i).1.2 with
          reg := (Encodable.encode (lDecide lab w.D (w.G.degree (c i).1.1) (w.G.rev (c i).1.1)
            (Denumerable.ofNat WSt (c i).1.2.reg)).1 : ℕ) },
        (lDecide lab w.D (w.G.degree (c i).1.1) (w.G.rev (c i).1.1)
          (Denumerable.ofNat WSt (c i).1.2.reg)).2) := by
    have h1 : ((graphAgentSystem w lbProgram).look adv (fun j => (c j).1) i).own.label.getD 0
        = lab := by
      change (c i).1.2.label.getD 0 = lab
      rw [hl]; rfl
    refine (ite_eq_right (by omega)).trans ?_
    rw [h1, lDecide_congr lab w.D
      ((graphAgentSystem w lbProgram).look adv (fun j => (c j).1) i).degree
      ((graphAgentSystem w lbProgram).look adv (fun j => (c j).1) i).arrival
      (w.G.rev (c i).1.1) (fun q hq => ite_eq_left hq)]
    rfl
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  unfold lStep
  rw [Denumerable.ofNat_encode, move_eq]

end step

/-! ## The runs, under FSYNC -/

section run

variable {w : GraphAgentInstance}
  (e : Common.RelaxedExecution (graphAgentSystem w lbProgram) (lbProgram.toAlgorithm w))
  (hfol : ∀ t i, e.FollowsStep t i) (hfs : IsFSync e.sched)
include hfol

theorem conf_succ_eq (t : ℕ) :
    e.conf (t + 1) = Common.step (graphAgentSystem w lbProgram) (lbProgram.toAlgorithm w)
      (e.sched t) (e.adv t) (e.conf t) :=
  funext (hfol t)

theorem label_const (i : Fin lbProgram.agents) :
    ∀ t, (e.conf t i).1.2.label = (e.conf 0 i).1.2.label
  | 0 => rfl
  | t + 1 => by rw [conf_succ_eq e hfol, step_label, label_const i t]

variable (a b : Fin lbProgram.agents) (hab : a ≠ b) (la lb : ℕ)
  (hla : (e.conf 0 a).1.2.label = some la) (hlb : (e.conf 0 b).1.2.label = some lb)
  (r0 : ℕ)
  (hr0 : ((lStep w.G la)^[r0] (lpOf (e.conf 0) a)).1 = ((lStep w.G lb)^[r0] (lpOf (e.conf 0) b)).1)
  (hmin : ∀ r < r0, ((lStep w.G la)^[r] (lpOf (e.conf 0) a)).1 ≠
    ((lStep w.G lb)^[r] (lpOf (e.conf 0) b)).1)
include hfs hab hla hlb hr0 hmin

/-- **The run follows the solo block walks until their first common node, and stays there.** -/
theorem run_eq : ∀ t, lpOf (e.conf t) a = (lStep w.G la)^[min t r0] (lpOf (e.conf 0) a) ∧
    lpOf (e.conf t) b = (lStep w.G lb)^[min t r0] (lpOf (e.conf 0) b)
  | 0 => by simp
  | t + 1 => by
    obtain ⟨ha, hb⟩ := run_eq t
    have hla' : (e.conf t a).1.2.label = some la := (label_const e hfol a t).trans hla
    have hlb' : (e.conf t b).1.2.label = some lb := (label_const e hfol b t).trans hlb
    have hpa : (e.conf t a).1.1 = (lpOf (e.conf t) a).1 := rfl
    have hpb : (e.conf t b).1.1 = (lpOf (e.conf t) b).1 := rfl
    rw [conf_succ_eq e hfol]
    by_cases ht : t < r0
    · have hne : (e.conf t a).1.1 ≠ (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_left ht.le]; exact hmin t ht
      have hact : ∀ i, i ∈ e.sched t := fun i => by rw [hfs t]; trivial
      rw [step_walk _ _ _ a (hact a) la hla' (extra_lt_two _ _ hab.symm (Ne.symm hne)),
        step_walk _ _ _ b (hact b) lb hlb' (extra_lt_two _ _ hab hne), ha, hb,
        min_eq_left ht.le, min_eq_left (show t + 1 ≤ r0 by omega),
        Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨rfl, rfl⟩
    · have heq : (e.conf t a).1.1 = (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_right (by omega)]; exact hr0
      have hsa := step_still (e.sched t) (e.adv t) (e.conf t) a (two_le_extra _ _ hab.symm heq.symm)
      have hsb := step_still (e.sched t) (e.adv t) (e.conf t) b (two_le_extra _ _ hab heq)
      rw [min_eq_right (show r0 ≤ t + 1 by omega)]
      rw [min_eq_right (show r0 ≤ t by omega)] at ha hb
      refine ⟨?_, ?_⟩
      · unfold lpOf at ha ⊢; rw [hsa]; exact ha
      · unfold lpOf at hb ⊢; rw [hsb]; exact hb

/-- **The two agents meet at the round `r0`.** -/
theorem meets : (e.conf r0 a).1.1 = (e.conf r0 b).1.1 := by
  have h := run_eq e hfol hfs a b hab la lb hla hlb r0 hr0 hmin r0
  rw [min_self] at h
  change (lpOf (e.conf r0) a).1 = (lpOf (e.conf r0) b).1
  rw [h.1, h.2]; exact hr0

end run

/-! ## The solo walks meet -/

/-- **Distinct labels differ at some bit.** -/
theorem exists_bit {x y : ℕ} (h : x ≠ y) : ∃ j, Nat.testBit x j ≠ Nat.testBit y j := by
  by_contra hc
  push Not at hc
  exact h (Nat.eq_of_testBit_eq hc)

section solo

variable {V : Type*} {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
  (hconn : H.Connected)
include compat hconn

/-- **One walking agent meets one waiting agent**: if `A`'s bit `j` is set and `B`'s is clear,
then in the block `pair (encode ℓ) j`, where `ℓ` leads from `A`'s start to `B`'s, the two solo
block walks stand on one node. -/
theorem solo_meet_dir (la lb : ℕ) (sa sb : V) (j : ℕ)
    (hja : Nat.testBit la j = true) (hjb : Nat.testBit lb j = false) :
    ∃ r, ((lStep G la)^[r] (sa, lInit)).1 = ((lStep G lb)^[r] (sb, lInit)).1 := by
  obtain ⟨ℓ, hℓ⟩ := exists_follow G H compat hconn sa sb
  set m := Nat.pair (Encodable.encode ℓ) j
  have hbl : blockList m = ℓ := by
    simp only [blockList, m, Nat.unpair_pair, portList_encode]
  have hwa : walkBit la m = true := by simp only [walkBit, m, Nat.unpair_pair, hja]
  have hwb : walkBit lb m = false := by simp only [walkBit, m, Nat.unpair_pair, hjb]
  refine ⟨ℓ.length + blockStart m, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, iterate_blockStart,
    iterate_blockStart, hbl]
  rw [iterate_fwd_walk G la m hwa, iterate_fwd_wait G lb m hwb]
  exact hℓ

/-- **The solo block walks of two distinct labels meet**, from any two starts. -/
theorem solo_meet (la lb : ℕ) (hne : la ≠ lb) (sa sb : V) :
    ∃ r, ((lStep G la)^[r] (sa, lInit)).1 = ((lStep G lb)^[r] (sb, lInit)).1 := by
  obtain ⟨j, hj⟩ := exists_bit hne
  cases hja : Nat.testBit la j
  · have hjb : Nat.testBit lb j = true := by rw [hja] at hj; simpa using hj.symm
    obtain ⟨r, hr⟩ := solo_meet_dir G H compat hconn lb la sb sa j hjb hja
    exact ⟨r, hr.symm⟩
  · have hjb : Nat.testBit lb j = false := by rw [hja] at hj; simpa using hj.symm
    exact solo_meet_dir G H compat hconn la lb sa sb j hja hjb

end solo

/-! ## The discharge, for any synchronous axes with unique labels and fault budget `0` -/

section generic

variable (axes : GraphAgentAxes)

/-- The algorithm `lbAlgorithm`, in the generated model of the axes. -/
def lbAlgoOf : (compose axes familyGoal false (partsOf axes familyGoal)).Algo :=
  ⟨lbAlgorithm, fun hc => lb_admissible axes (cast (communicationOf_isNone _) hc)⟩

theorem follows_of_execOk (hfaults : axes.faults = .none)
    {w : GraphAgentInstance} (h : lbProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w lbProgram) (lbProgram.toAlgorithm w))
    (hok : (partsOf axes familyGoal).execOk axes w h e)
    (hglob : (communicationOf axes.communication).glob = false := by decide) : ∀ t i, e.FollowsStep t i := by
  exact execOk_noFaults hfaults hok hglob

theorem initial_label (hids : axes.ids = .unique) (w : GraphAgentInstance)
    (h : lbProgram.agents = w.team) (i : Fin lbProgram.agents) :
    ((partsOf axes familyGoal).initialConf w lbProgram h i).1.2.label = some (w.labels (Fin.cast h i)) := by
  show (idsOf axes.ids).visible w (Fin.cast h i) = _
  rw [hids]
  rfl

theorem initial_lp (w : GraphAgentInstance) (h : lbProgram.agents = w.team)
    (i : Fin lbProgram.agents) :
    lpOf ((partsOf axes familyGoal).initialConf w lbProgram h) i = (w.start (Fin.cast h i), lInit) :=
  Prod.ext rfl (Denumerable.ofNat_encode lInit)

/-- The two agents of the team of two. -/
theorem two_agents (a b i : Fin lbProgram.agents) (hab : a ≠ b) : i = a ∨ i = b := by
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

variable (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
  (htime : axes.timing = .sync)
include hids hfaults htime

/-- **The facts of a two-agent instance**: the meeting round `r0` of the solo walks, the first
one, which depends only on the instance. -/
theorem instance_facts (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hconn : w.H.Connected) :
    ∃ (a b : Fin lbProgram.agents) (r0 : ℕ), a ≠ b ∧
      ((lStep w.G (w.labels (Fin.cast hteam.symm a)))^[r0]
          (w.start (Fin.cast hteam.symm a), lInit)).1 =
        ((lStep w.G (w.labels (Fin.cast hteam.symm b)))^[r0]
          (w.start (Fin.cast hteam.symm b), lInit)).1 ∧
      ∀ r < r0, ((lStep w.G (w.labels (Fin.cast hteam.symm a)))^[r]
          (w.start (Fin.cast hteam.symm a), lInit)).1 ≠
        ((lStep w.G (w.labels (Fin.cast hteam.symm b)))^[r]
          (w.start (Fin.cast hteam.symm b), lInit)).1 := by
  classical
  let a : Fin lbProgram.agents := ⟨0, by decide⟩
  let b : Fin lbProgram.agents := ⟨1, by decide⟩
  have hab : a ≠ b := by decide
  have hne : w.labels (Fin.cast hteam.symm a) ≠ w.labels (Fin.cast hteam.symm b) :=
    fun he => hab (Fin.cast_injective _ (hinj he))
  have hex := solo_meet w.G w.H w.compat hconn _ _ hne (w.start (Fin.cast hteam.symm a))
    (w.start (Fin.cast hteam.symm b))
  exact ⟨a, b, Nat.find hex, hab, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩

/-- **The generic discharge**: on a synchronous variant with unique labels and fault budget
`0`, `lbAlgorithm` solves every instance of two agents with distinct labels on a connected
graph -- the agents meet in every admitted run, and the register is bounded on the instance.
The labels are any distinct naturals. -/
theorem lb_solves (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hconn : w.H.Connected)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (compose axes familyGoal false (partsOf axes familyGoal)).Solves (lbAlgoOf axes) w := by
  have h : lbProgram.agents = w.team := hteam.symm
  obtain ⟨a, b, r0, hab, hr0, hmin⟩ := instance_facts axes hids hfaults htime w hteam hinj hconn
  -- every admitted run follows the solo walks until `r0`
  have hrun : ∀ (h' : lbProgram.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w lbProgram) (lbProgram.toAlgorithm w)),
      (timingOf axes.timing).predicate e.sched →
      e.conf 0 = (partsOf axes familyGoal).initialConf w lbProgram h' → (partsOf axes familyGoal).execOk axes w h' e →
      ∀ t, lpOf (e.conf t) a = (lStep w.G (w.labels (Fin.cast h a)))^[min t r0]
          (w.start (Fin.cast h a), lInit) ∧
        lpOf (e.conf t) b = (lStep w.G (w.labels (Fin.cast h b)))^[min t r0]
          (w.start (Fin.cast h b), lInit) := by
    intro h' e hT h0 hok t
    have hfs : IsFSync e.sched := by
      have hT' : (timingOf axes.timing).predicate e.sched := hT
      rw [htime] at hT'; exact hT'
    have hl : ∀ i, (e.conf 0 i).1.2.label = some (w.labels (Fin.cast h i)) := fun i => by
      rw [h0]; exact initial_label axes hids w h' i
    have hp : ∀ i, lpOf (e.conf 0) i = (w.start (Fin.cast h i), lInit) := fun i => by
      rw [h0]; exact initial_lp axes w h' i
    have := run_eq e (follows_of_execOk axes hfaults h' e hok hglob) hfs a b hab _ _ (hl a) (hl b) r0
      (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin) t
    rw [hp, hp] at this
    exact this
  refine ⟨h, ⟨(lbAlgoOf axes).2, ?_⟩,
    fun h => absurd h (show ¬ (goalOf familyGoal).isExploration by decide), fun _ => hteam, ?_⟩
  · -- the register is bounded on the instance
    refine ⟨(Finset.range (r0 + 1)).sup (fun j =>
      Nat.size (Encodable.encode ((lStep w.G (w.labels (Fin.cast h a)))^[j]
        (w.start (Fin.cast h a), lInit)).2)) ⊔
      (Finset.range (r0 + 1)).sup (fun j =>
      Nat.size (Encodable.encode ((lStep w.G (w.labels (Fin.cast h b)))^[j]
        (w.start (Fin.cast h b), lInit)).2)), ?_⟩
    rintro _ ⟨r, ⟨h', e, t, i, hT, h0, hok, -, -, rfl⟩, rfl⟩
    have hT' : (timingOf axes.timing).predicate e.sched := by
      exact hT
    obtain ⟨hA, hB⟩ := hrun h' e hT' h0 hok t
    show Nat.size (e.conf t i).1.2.reg ≤ _
    have hreg : (e.conf t i).1.2.reg = Encodable.encode (lpOf (e.conf t) i).2 :=
      (Denumerable.encode_ofNat _).symm
    have hmem : min t r0 ∈ Finset.range (r0 + 1) := Finset.mem_range.2 (by omega)
    rcases two_agents a b i hab with rfl | rfl
    · rw [hreg, hA]
      exact le_sup_of_le_left (Finset.le_sup (f := fun j =>
        Nat.size (Encodable.encode ((lStep w.G (w.labels (Fin.cast h i)))^[j]
          (w.start (Fin.cast h i), lInit)).2)) hmem)
    · rw [hreg, hB]
      exact le_sup_of_le_right (Finset.le_sup (f := fun j =>
        Nat.size (Encodable.encode ((lStep w.G (w.labels (Fin.cast h i)))^[j]
          (w.start (Fin.cast h i), lInit)).2)) hmem)
  · -- the two agents meet in every admitted run
    intro h' e hT h0 hok
    obtain ⟨hA, hB⟩ := hrun h' e hT h0 hok r0
    rw [min_self] at hA hB
    refine ⟨r0, a, b, hab, ?_⟩
    change (lpOf (e.conf r0) a).1 = (lpOf (e.conf r0) b).1
    rw [hA, hB]
    exact hr0

/-- **A uniform time bound**, when both agents are good: the meeting round `r0` depends only
on the instance. -/
theorem lb_timeBounded (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hconn : w.H.Connected) (hgood : w.goodCount = 2)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (compose axes familyGoal false (partsOf axes familyGoal)).timeBounded (lbAlgoOf axes) w := by
  have h : lbProgram.agents = w.team := hteam.symm
  obtain ⟨a, b, r0, hab, hr0, hmin⟩ := instance_facts axes hids hfaults htime w hteam hinj hconn
  refine ⟨h, r0, fun e hT h0 hok => ?_⟩
  have hfs : IsFSync e.sched := by
    have hT' : (timingOf axes.timing).predicate e.sched := hT
    rw [htime] at hT'; exact hT'
  have hl : ∀ i, (e.conf 0 i).1.2.label = some (w.labels (Fin.cast h i)) := fun i => by
    rw [h0]; exact initial_label axes hids w h i
  have hp : ∀ i, lpOf (e.conf 0) i = (w.start (Fin.cast h i), lInit) := fun i => by
    rw [h0]; exact initial_lp axes w h i
  have hmeet := meets e (follows_of_execOk axes hfaults h e hok hglob) hfs a b hab _ _ (hl a) (hl b)
    r0 (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin)
  refine ⟨r0, Nat.le_add_left _ _, a, b, ?_, ?_, hab, hmeet⟩
  · simp only [goodTeamOf]
    rw [hgood]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.isLt⟩
  · simp only [goodTeamOf]
    rw [hgood]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩

end generic

/-! ## Over the generated models, whose labels are arbitrary distinct positive naturals -/

section arbitrary

/-- The arbitrary-label model of the axes (the composed arbitrary-label model
`Compose.composeArbitrary` at the parts of the axes; task 90: the legacy
`GraphAgentsArbitraryLabels.assemble axes familyGoal`). -/
noncomputable abbrev arbModel (axes : GraphAgentAxes) : Model :=
  composeArbitrary axes familyGoal false (partsOf axes familyGoal)

/-- The instance with its two labels replaced by `1` and `2` (positive, distinct). -/
def relabel (w : GraphAgentInstance) : GraphAgentInstance :=
  { w with labels := fun i => i.val + 1 }

/-- **A bounded-label instance, relabelled `1, 2`, is an instance of the arbitrary-label model**
(the other conditions do not read the labels). -/
theorem relabel_ok (axes : GraphAgentAxes) (hids : axes.ids = .unique) (w : GraphAgentInstance)
    (hw : (partsOf axes familyGoal).instanceOk axes w) :
    (partsOf axes familyGoal).arbitraryInstanceOk axes (relabel w) := by
  obtain ⟨hcount, -, -, hgood, hinit, htop, hconn, hdir, hteam, hsize⟩ := hw
  have hnode : (nodeIdsOf axes.nodeIds).ok (relabel w) := by
    have h2 : (nodeIdsOf axes.nodeIds).ok w := hsize.2.1
    revert h2
    cases axes.nodeIds <;> exact id
  have htop' : (topologyOf axes.topology).ok (relabel w) := by
    have h2 : (topologyOf axes.topology).ok w := htop
    revert h2
    cases axes.topology <;> exact id
  refine ⟨hcount, ?_, fun i => Nat.succ_pos _, hgood, hinit, htop', hconn, hdir, hteam,
    partsOf_graphSize_ok _ _ _, hnode,
    by cases h : axes.labelSpace <;> simpa [LabelSpaceOk, relabel, h] using hsize.2.2⟩
  show (idsOf axes.ids).admits (relabel w).labels
  rw [hids]
  show Graphs.UniqueIds (relabel w).labels
  intro i j hij
  exact Fin.ext (by simpa [relabel] using hij)

variable (axes : GraphAgentAxes) (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
  (htime : axes.timing = .sync) (htopo : (topologyOf axes.topology).connected)
include hids hfaults htime htopo

/-- **`lbAlgorithm` solves every instance the arbitrary-label model admits.** -/
theorem arb_solves (w : GraphAgentInstance) (hw : (arbModel axes).admits (lbAlgoOf axes) w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (arbModel axes).Solves (lbAlgoOf axes) w := by
  obtain ⟨hteam, hinst⟩ := hw
  obtain ⟨-, hidsOk, -, -, -, -, hconn, -⟩ := hinst
  have hinj : Function.Injective w.labels := by
    have : (idsOf axes.ids).admits w.labels := hidsOk; rw [hids] at this; exact this
  exact lb_solves axes hids hfaults htime w hteam hinj (hconn htopo) hglob

/-- **The time is a uniform bound** on every admitted instance whose two agents are good. -/
theorem arb_timeBounded (w : GraphAgentInstance) (hw : (arbModel axes).admits (lbAlgoOf axes) w)
    (hgood : w.goodCount = 2)
    (hglob : (communicationOf axes.communication).glob = false := by decide) : (arbModel axes).timeBounded (lbAlgoOf axes) w := by
  obtain ⟨hteam, hinst⟩ := hw
  obtain ⟨-, hidsOk, -, -, -, -, hconn, -⟩ := hinst
  have hinj : Function.Injective w.labels := by
    have : (idsOf axes.ids).admits w.labels := hidsOk; rw [hids] at this; exact this
  exact lb_timeBounded axes hids hfaults htime w hteam hinj (hconn htopo) hgood hglob

omit hfaults htime htopo in
/-- **Not vacuous**: a bounded-label instance of the team of two, relabelled `1, 2`, is
admitted. -/
theorem arb_admits (w : GraphAgentInstance) (hteam : w.team = 2) (hw : (partsOf axes familyGoal).instanceOk axes w) :
    (arbModel axes).admits (lbAlgoOf axes) (relabel w) :=
  ⟨hteam, relabel_ok axes hids w hw⟩

/-- **The generated claim** (every bound `finite`), over the arbitrary-label model. -/
theorem arb_claim (w : GraphAgentInstance) (hteam : w.team = 2) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    Claim (arbModel axes) Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨lbAlgoOf axes, trivial, trivial, trivial, trivial,
    ⟨_, arb_admits axes hids w hteam hw⟩, fun w hw => arb_solves axes hids hfaults htime htopo w hw hglob⟩

/-- **The non-vacuity witness of a lower bound**: an algorithm that solves every instance it
admits, and admits one. -/
theorem arb_solver (w : GraphAgentInstance) (hteam : w.team = 2) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∃ alg : (arbModel axes).Algo, (∃ w, (arbModel axes).admits alg w) ∧
      ∀ w, (arbModel axes).admits alg w → (arbModel axes).Solves alg w :=
  ⟨lbAlgoOf axes, ⟨_, arb_admits axes hids w hteam hw⟩, fun w hw => arb_solves axes hids hfaults htime htopo w hw hglob⟩

end arbitrary

/-! ### The rows -/

/-- **Not vacuous** (`labelled`): admitted on the two-node path labelled `1, 2` with the agents
apart, solved, and its time there is a uniform bound. -/
theorem lb_admits_twoPath_labelled :
    (arbModel axes_labelled).admits (lbAlgoOf axes_labelled) (relabel ComposeFacts.twoPathInstance) ∧
      (arbModel axes_labelled).Solves (lbAlgoOf axes_labelled) (relabel ComposeFacts.twoPathInstance) ∧
      (arbModel axes_labelled).timeBounded (lbAlgoOf axes_labelled) (relabel ComposeFacts.twoPathInstance) ∧
      (relabel ComposeFacts.twoPathInstance).start ⟨0, by decide⟩ ≠
        (relabel ComposeFacts.twoPathInstance).start ⟨1, by decide⟩ := by
  have hadm := arb_admits axes_labelled rfl ComposeFacts.twoPathInstance rfl
    (twoPath_ok _ rfl rfl rfl rfl rfl rfl)
  exact ⟨hadm, arb_solves axes_labelled rfl rfl rfl trivial _ hadm,
    arb_timeBounded axes_labelled rfl rfl rfl trivial _ hadm rfl, by decide⟩

/-- [Dessmark2006Deterministic] Theorem 4.3, **for simultaneous starts only**: over the
arbitrary-label model without a start delay (time bound lost by the generator).  Since
12 Nov 2026 the generated model of `labelled` has the start delay of the survey's `start` axis
(`Assemble.GraphAgentsDelay`, defect queue item 31), which `lbProgram` is not shown to meet. -/
theorem obligation_Dessmark2006Deterministic_labelled_0_sync_only :
    Claim (arbModel axes_labelled) Bound.finite Bound.finite Bound.finite Bound.finite :=
  arb_claim axes_labelled rfl rfl rfl trivial ComposeFacts.twoPathInstance rfl
    (twoPath_ok _ rfl rfl rfl rfl rfl rfl)

/-! **Rows 2, 3, 5 and 6 of the tracker are not proved here any more (10 Nov 2026, fix
queue).**  Their generated statements carry the sources' time bounds in the smaller label `λ`
(its length `⌊log₂ λ⌋ + 1`) and the initial distance `d` since 10 Nov 2026; the theorems named
`…_finite_time` below are the **weaker** claims without a time bound, over the same generated
arbitrary-label models.  `lbProgram` does not meet those bounds.  Informally: it meets in the
first block `pair (encode ℓ) j` in which exactly one agent walks a list `ℓ` that reaches the
other, after every block of smaller index; on the two-node graph with labels `2^k` and `2^(k+1)`
the only bits that differ are `k` and `k + 1`, so the meeting block index is at least `k²`
(`Nat.pair a b ≥ b²`), that is `Ω(log² λ)` rounds, not `O(n + log λ)`. -/

/-- [Kowalski2008Meet] **without its time bound**, over the generated model with arbitrary
labels (the row states `O(log³ λ + n¹⁵ log¹² n)` since 10 Nov 2026). -/
theorem obligation_Kowalski2008Meet_labelled_1_finite_time :
    Claim (arbModel axes_labelled) Bound.finite Bound.finite Bound.finite Bound.finite :=
  obligation_Dessmark2006Deterministic_labelled_0_sync_only

/-- [TaShma2014Deterministic] **without its time bound**, over the generated model with
arbitrary labels (the row states `Õ(n⁵ log λ)` since 10 Nov 2026). -/
theorem obligation_TaShma2014Deterministic_labelled_2_finite_time :
    Claim (arbModel axes_labelled) Bound.finite Bound.finite Bound.finite Bound.finite :=
  obligation_Dessmark2006Deterministic_labelled_0_sync_only

/-- **The non-vacuity witness of the time lower bound of `labelled`** (row 4), with arbitrary
labels: `lbAlgorithm` solves every admitted instance and admits one. -/
theorem lb_Dessmark2006Deterministic_labelled_0_solver :
    ∃ alg : (arbModel axes_labelled).Algo, (∃ w, (arbModel axes_labelled).admits alg w) ∧
      ∀ w, (arbModel axes_labelled).admits alg w → (arbModel axes_labelled).Solves alg w :=
  arb_solver axes_labelled rfl rfl rfl trivial ComposeFacts.twoPathInstance rfl
    (twoPath_ok _ rfl rfl rfl rfl rfl rfl)

/-- [Pattanayak2024Treasure] Theorem 3.1 (`infinite-degrees`), on the finite instances, with
arbitrary labels, **for simultaneous starts only** (the generated model has the start delay since
12 Nov 2026, defect queue item 31). -/
theorem obligation_Pattanayak2024Treasure_infinite_degrees_0_sync_only :
    Claim (arbModel axes_infinite_degrees) Bound.finite Bound.finite Bound.finite Bound.finite :=
  arb_claim axes_infinite_degrees rfl rfl rfl trivial ComposeFacts.twoPathInstance rfl
    (twoPath_ok _ rfl rfl rfl rfl rfl rfl)

/-- [Dessmark2006Deterministic] Theorem 2.2 (`labelled-trees`) **without its time bound**, with
arbitrary labels (the row states `O(n + log λ)` since 10 Nov 2026). -/
theorem obligation_Dessmark2006Deterministic_labelled_trees_0_finite_time :
    Claim (arbModel axes_labelled_trees) Bound.finite Bound.finite Bound.finite Bound.finite :=
  arb_claim axes_labelled_trees rfl rfl rfl trivial ComposeFacts.twoPathInstance rfl
    LabelledTrees.twoPathInstance_ok_trees

/-- [Dessmark2006Deterministic] Theorem 3.1 (`labelled-rings-simultaneous`) **without its time
bound**, with arbitrary labels (the row states `O(d log λ)` since 10 Nov 2026). -/
theorem obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0_finite_time :
    Claim model_labelled_rings_simultaneous Bound.finite Bound.finite Bound.finite Bound.finite :=
  arb_claim axes_labelled_rings_simultaneous rfl rfl rfl trivial LabelledRingsTrees.ring4Labelled
    rfl LabelledRingsTrees.ring4Labelled_ok

/-- [Bhagat2024Deterministic] Theorem 2.1 (`labelled-infinite-trees`), on the finite trees,
with arbitrary labels, **for simultaneous starts only** (the generated model has the start delay
since 12 Nov 2026; the row is proved with the delay by `TreeUpper`). -/
theorem obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_sync_only :
    Claim (arbModel axes_labelled_infinite_trees) Bound.finite Bound.finite Bound.finite
      Bound.finite :=
  arb_claim axes_labelled_infinite_trees rfl rfl rfl trivial ComposeFacts.twoPathInstance rfl
    LabelledRingsTrees.twoPath_ok_infinite_trees

/-- Solvability on the original finite-tree model (`model_labelled_infinite_trees_simultaneous`).
Replaces the earlier placeholder wrappers once [Bhagat2024Deterministic] Thms 3.1–3.3 were restated
over the oriented root-marked sibling (`model_labelled_infinite_trees_simultaneous_oriented`, hub
task #2381). -/
theorem itrees_sim_finite_solvability :
    Claim model_labelled_infinite_trees_simultaneous .finite .finite .finite .finite :=
  arb_claim axes_labelled_infinite_trees_simultaneous rfl rfl rfl trivial
    ComposeFacts.twoPathInstance rfl LabelledRingsTrees.twoPath_ok_infinite_trees_simultaneous

end MobilityMatters.Survey.Rendezvous.LabelBits
