module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic
public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Graphs.Topology

@[expose] public section

/-!
# Delays Induce an Exponential Memory Gap for Rendezvous in Trees (Fraigniaud, Pelc, 2013)

Pierre Fraigniaud and Andrzej Pelc, *Delays Induce an Exponential Memory Gap for Rendezvous in
Trees*, ACM Transactions on Algorithms 9(2), article 17, 2013 (arXiv:1102.0467; conference
versions DISC 2008 and SPAA 2010).  PDF of the project:
`MobilityMatters/papers/Fraigniaud2013Delays.pdf`.

## What is formalised

* The model of §2.1: the agent `A = (S, π, λ, s₀)` (`Agent`), its rounds (`Agent.step`, `traj`)
  on a port-labelled graph (`PortGraph` of the library: ports `0, …, deg v - 1`, the two ends of
  an edge numbered independently), rendezvous with simultaneous start (`Meets`), and
  labelling-preserving maps (`PortSym`).  The rule is the paper's: the agent in state `s` acts
  by `λ (s)` (null move if negative, else the port `λ (s) mod d`), and on arrival (or after a
  null move) its new state is `π (s, (i, d))` with `i` the port of entry (`-1` after a null
  move) and `d` the degree of the node.  The delay `θ` of §2.1 is **not** modelled: only
  simultaneous start is.
* **Fact 1.1, "only if" direction**, in full: from perfectly symmetrizable positions, two copies
  of any agent never meet (`fact1_1_only_if`), for every connected port-labelled graph, with a
  non-vacuity instance on the line (`fact1_1_line_example`).
* **Lemma 4.4 (Parity Lemma) on the line** (`parity_lemma_line`), the case used for
  Theorem 4.2; the general form `parity_lemma` is for any port graph on `ℤ` whose moves are by
  `±1` (the hypothesis `hstep`, which is a property of the graph, proved for the line).
* **Lemma 4.5**, CONDITIONAL on the hypothesis `hsame` (the two agents have the same number of
  idle rounds), which is the step of the paper that depends on the construction of
  Theorem 4.2.

The upper bounds (Theorem 4.1, Lemma 4.1 with the protocol `prime`, Claims 4.1–4.4,
Lemmas 4.2–4.3) and the lower bounds Theorems 3.1, 4.2, 4.3 (with Lemmas 4.6–4.8) are **not**
formalised.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §2.1, p. 4: the agent `(S, π, λ, s₀)`, `Θ(log K)` bits | `Agent`, `Agent.states`, `Agent.bits` | DEFINED |
| §2.1, p. 4: the rounds of an agent | `Agent.step`, `traj`, `pos`, `state` | DEFINED |
| §1, p. 1: local port labelling of a tree | `PortGraph` (library); `PAdj`, `PConnected` | DEFINED (any connected port graph; trees are a special case) |
| Def. 1.1, p. 1: rendezvous (simultaneous start) | `Meets` | DEFINED (the delay `θ` is not modelled) |
| §1, p. 1: automorphism preserving the labelling | `PortSym` | DEFINED (bijectivity not required, which only strengthens the lemmas) |
| Fact 1.1, p. 2, "only if": perfectly symmetrizable ⇒ no rendezvous | `fact1_1_only_if` (via `traj_mirror`, `no_meeting_of_mirror_agents`, `fixedPoint_is_id`); instance `fact1_1_line_example` | PROVED |
| Fact 1.1, p. 2, "if": otherwise some pair of agents meets | — | NOT STATED (the paper cites [14]) |
| Fact 2.1, p. 5: Procedure `Explo` with `O(log m)` bits | — | NOT STATED (cited from [27]) |
| §3, p. 6: the trees `T_n` need `Ω(log n)` bits | — | NOT STATED |
| Theorem 3.1, p. 6: `Ω(log n)` bits with arbitrary delay, on the line | — | NOT STATED (the auxiliary facts `lineInfPortSym`, `no_meeting_on_infinite_line`, `exists_state_repeat` are proved but do not state the theorem; the delay is not modelled) |
| Theorem 4.1, p. 7: `O(log ℓ + log log n)` bits, simultaneous start | — | NOT STATED |
| Claims 4.1–4.4, Lemmas 4.1–4.3, pp. 8–16 (`Explo-bis`, `prime`) | — | NOT STATED |
| Theorem 4.2, p. 17: `Ω(log log n)` bits on the line, simultaneous start | — | NOT STATED |
| Lemma 4.4 (Parity Lemma), p. 18 | `parity_lemma_line` (the line); `parity_lemma` (port graphs on `ℤ` with `±1` moves) | PROVED for the line, the case the paper uses; the statement for trees is NOT STATED |
| Lemma 4.5, p. 19 | `no_meeting_during_first_period` | PROVED (CONDITIONAL: `hsame`, the equal numbers of idle rounds, which the paper derives from the construction of Theorem 4.2) |
| Lemmas 4.6, 4.7, 4.8, pp. 19–20 | — | NOT STATED |
| Theorem 4.3, p. 21: `Ω(log ℓ)` bits for infinitely many `ℓ` | — | NOT STATED |

Auxiliary (not statements of the paper): `step_mirror`, `traj_mirror`, `no_meeting_of_mirror_agents`,
`fixed_of_reachable`, `fixedPoint_is_id`, `lineInfPortGraph` and its lemmas, `lineInfPortSym`,
`lineInf_connected`, `no_meeting_on_infinite_line`, `exists_state_repeat` (a pigeonhole over
rounds), `lineInf_hstep`, the counting lemmas of the parity argument.

## Remarks on the paper (gaps in rigour, not errors)

* **Theorem 3.1, the parity of `d`.**  In the construction (p. 6) the second agent's start `v`
  is the image of `u` by the reflection `x ↦ x₁ + y₀ - x`.  On the alternating labelling of the
  line, a reflection preserves the labelling exactly when its centre is the middle of an edge,
  i.e. when `x₁ + y₀` is odd; with `y₁ = 2c + 1 - x₁` (`e = {c, c+1}`) and `y₀ = y₁ + d` this is
  `2c + 1 + d`, odd iff `d` is even.  So the construction as written needs `d` even, which the
  paper does not say.  The case `d` odd is easily repaired: then the reflection about the middle
  of `[x₁, x₂]` preserves the labelling, so the agent oscillates between `x₁` and `x₂` and stays
  in a bounded region, and the agents can be placed far apart.  (Checked twice by hand; not
  formalised.)
* **Theorem 3.1, "before time `t`".**  The paper only invokes `δ + d ≤ 2(K + 1)`; the full
  argument also uses that each agent moves during at most `2K` rounds before time `t`.  Terse,
  not wrong.
* Earlier versions of this file listed two further "gaps" (the second occurrence of the
  repeated state might not exist; Fact 1.1 needs a fixed-point argument).  They are withdrawn:
  on the alternating line the input symbol `(λ (s) mod 2, 2)` depends on the state only, so the
  state sequence is eventually periodic through the first repeated state; and Fact 1.1 is
  quoted by the paper as well known, the fixed-point step being routine (`fixedPoint_is_id`).

## Notes on the model

* `Agent.bits` is `⌊log₂ K⌋`; only the order `Θ (log K)` matters.
* `PortSym` does not require bijectivity; its field `rev` follows from the others.
* `parity_lemma` measures distance on `ℤ` (`lineParity`, the parity of `i + j`); an agent is
  "idle" in a round when its node does not change, which on the line is a null move.
-/

namespace MobilityMatters.Papers.Fraigniaud2013Delays

open Classical

/-! ## §2.1 The agent -/

/-- **An agent** is the abstract state machine `A = (S, π, λ, s₀)` of the paper (§2.1).

* `S` is the set of states;
* `s₀` is the initial state;
* `π : S × ℤ² → S` is the transition function: it is applied when the agent arrives at a node
  `v` (or makes a null move at `v`), and reads the pair `(i, d)` made of the port `i` through
  which the agent entered `v` and the degree `d` of `v` (`i = -1` after a null move);
* `λ : S → ℤ` is the output function: `λ (s) = -1` (in Lean: any negative value) means a null
  move, and `λ (s) ≥ 0` means that the agent leaves the node by the port `λ (s) mod d`.

The **memory** of the agent is the number of its states: an automaton with `K` states needs
`Θ (log K)` bits (§2.1). -/
structure Agent where
  /-- The state set `S`. -/
  State : Type
  /-- The initial state `s₀`. -/
  init : State
  /-- The transition function `π`, curried: `trans s i d = π (s, (i, d))`. -/
  trans : State → ℤ → ℤ → State
  /-- The output function `λ`. -/
  out : State → ℤ
  /-- The state set is finite. -/
  [fintypeState : Fintype State]

attribute [instance] Agent.fintypeState

namespace Agent

/-- The number `K` of states of the agent (§2.1). -/
def states (A : Agent) : ℕ := Fintype.card A.State

/-- `⌊log₂ K⌋`, the order of the number of memory bits of the agent (§2.1: "an automaton with
`K` states requires `Θ (log K)` bits of memory"). -/
def bits (A : Agent) : ℕ := Nat.log2 (A.states)

end Agent

/-! ## §2.1 The trajectory of an agent -/

open MobilityMatters.Graphs.AgentsRound

/-- The **situation** of an agent at the beginning of a round: the node it is on, the state it
is in (the state `s` whose output `λ (s)` decides the next action), and the port through which
it entered that node (`-1` at the start and after a null move; it is recorded for the reader,
the agent itself only sees it through its state). -/
structure Sit {V : Type*} {D : ℕ} (G : PortGraph V D) (A : Agent) where
  /-- The node the agent is on. -/
  node : V
  /-- The state the agent is in. -/
  st : A.State
  /-- The port through which the agent entered the node. -/
  entry : ℤ

/-- The port the agent leaves a node of degree `d` by, when its output is `o ≥ 0`: the port
`o mod d` (§2.1). -/
def Agent.outPort {D : ℕ} (o : ℤ) (d : ℕ) (hd : 0 < d) (hD : d ≤ D) : Fin D :=
  ⟨(o.natAbs) % d, by
    have h1 := Nat.mod_lt (o.natAbs) hd
    omega⟩

/-- **One round** of the agent `A` (§2.1).  The agent at node `v` in state `s`:

* if `λ (s) < 0` it makes a null move, and its new state is `π (s, (-1, d))`, `d` the degree of
  `v`;
* otherwise it leaves `v` by the port `p = λ (s) mod d`, enters the neighbour `w` by the port
  `i` (the port of the edge at `w`), and its new state is `π (s, (i, deg w))`.

The hypothesis `hdeg` says that every node has at least one port (every node of a tree with at
least two nodes). -/
def Agent.step {V : Type*} {D : ℕ} (G : PortGraph V D) (A : Agent) (hdeg : ∀ v : V, 1 ≤ G.degree v)
    (x : Sit G A) : Sit G A :=
  if A.out x.st < 0 then
    ⟨x.node, A.trans x.st (-1) (G.degree x.node : ℤ), -1⟩
  else
    let hd : 0 < G.degree x.node := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (hdeg x.node)
    let p : Fin D := Agent.outPort (A.out x.st) (G.degree x.node) hd (G.degree_le x.node)
    ⟨G.nbr x.node p, A.trans x.st (G.rev x.node p : ℤ) (G.degree (G.nbr x.node p) : ℤ),
      (G.rev x.node p : ℤ)⟩

/-- The **trajectory** of the agent `A` on the port-labelled graph `G`, started at the node
`v₀` in the initial state `s₀` (§2.1: "Initially the agent is at some node `u₀` in the initial
state `s₀`"; its first action is `λ (s₀)`). -/
def traj {V : Type*} {D : ℕ} (G : PortGraph V D) (A : Agent) (hdeg : ∀ v : V, 1 ≤ G.degree v)
    (v₀ : V) : ℕ → Sit G A
  | 0 => ⟨v₀, A.init, -1⟩
  | t + 1 => Agent.step G A hdeg (traj G A hdeg v₀ t)

/-- The trajectory of the agent follows the rule of the agent, round after round. -/
theorem traj_succ {V : Type*} {D : ℕ} (G : PortGraph V D) (A : Agent) (hdeg : ∀ v : V, 1 ≤ G.degree v)
    (v₀ : V) (t : ℕ) :
    traj G A hdeg v₀ (t + 1) = Agent.step G A hdeg (traj G A hdeg v₀ t) := rfl

/-- The node the agent is on at time `t`. -/
def pos {V : Type*} {D : ℕ} (G : PortGraph V D) (A : Agent) (hdeg : ∀ v : V, 1 ≤ G.degree v)
    (v₀ : V) (t : ℕ) : V := (traj G A hdeg v₀ t).node

/-- The state the agent is in at time `t`. -/
def state {V : Type*} {D : ℕ} (G : PortGraph V D) (A : Agent) (hdeg : ∀ v : V, 1 ≤ G.degree v)
    (v₀ : V) (t : ℕ) : A.State := (traj G A hdeg v₀ t).st

/-- **Rendezvous with simultaneous start** (Definition 1.1, with delay `θ = 0`): two copies of
the same agent `A`, started at `u` and `v` in the same round, are at the same node in the same
round. -/
def Meets {V : Type*} {D : ℕ} (G : PortGraph V D) (A : Agent) (hdeg : ∀ v : V, 1 ≤ G.degree v)
    (u v : V) : Prop :=
  ∃ t : ℕ, pos G A hdeg u t = pos G A hdeg v t

/-- **An automorphism preserving the port labelling** (§1).  The map `σ` preserves the degrees
and the port numbers: the port `p` of `σ v` leads to the image of the neighbour reached by the
port `p` of `v`.  The field `rev` (the port at the other end is preserved too) follows from the
two others and `nbr_inj`; it is kept for convenience.  Bijectivity is not required: a lemma
proved for every `PortSym` holds in particular for every automorphism of the paper. -/
structure PortSym {V : Type*} {D : ℕ} (G : PortGraph V D) (σ : V → V) : Prop where
  /-- The degrees are preserved. -/
  degree : ∀ v : V, G.degree (σ v) = G.degree v
  /-- The port numbers are preserved. -/
  nbr : ∀ (v : V) (p : Fin D), p.val < G.degree v → G.nbr (σ v) p = σ (G.nbr v p)
  /-- The port at the other end of the edge is preserved. -/
  rev : ∀ (v : V) (p : Fin D), p.val < G.degree v → G.rev v p = G.rev (σ v) p

/-- **The mirror lemma, one round.**  Two copies of the agent, at `v` and at `σ v`, in the same
state, are after one round at `w` and at `σ w`, in the same state, having entered by the same
port. -/
theorem step_mirror {V : Type*} {D : ℕ} {G : PortGraph V D} {A : Agent} (σ : V → V)
    (hs : PortSym G σ) (hdeg : ∀ v : V, 1 ≤ G.degree v) (v : V) (s : A.State) (i j : ℤ) :
    Agent.step G A hdeg ⟨σ v, s, j⟩
      = ⟨σ (Agent.step G A hdeg ⟨v, s, i⟩).node, (Agent.step G A hdeg ⟨v, s, i⟩).st,
        (Agent.step G A hdeg ⟨v, s, i⟩).entry⟩ := by
  have hdeg' : G.degree (σ v) = G.degree v := hs.degree v
  by_cases hnull : A.out s < 0
  · simp only [Agent.step, hnull, if_true, hdeg']
  · simp only [Agent.step, hnull, if_false]
    have hpos : 0 < G.degree v := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (hdeg v)
    have hp : ∀ (h1 : 0 < G.degree (σ v)) (h2 : G.degree (σ v) ≤ D),
        Agent.outPort (A.out s) (G.degree (σ v)) h1 h2
          = Agent.outPort (A.out s) (G.degree v) hpos (G.degree_le v) := by
      intro h1 h2
      exact Fin.ext (by simp [Agent.outPort, hdeg'])
    rw [hp]
    have hvalid : (Agent.outPort (A.out s) (G.degree v) hpos (G.degree_le v)).val < G.degree v :=
      Nat.mod_lt _ hpos
    rw [hs.nbr v _ hvalid, ← hs.rev v _ hvalid, hs.degree]

/-- **The mirror lemma.**  The two copies of the agent, one started at `v₀` and the other at
`σ v₀` in the same round, are at mirror-image positions, in the same state, at every time. -/
theorem traj_mirror {V : Type*} {D : ℕ} {G : PortGraph V D} (A : Agent) (σ : V → V)
    (hs : PortSym G σ) (hdeg : ∀ v : V, 1 ≤ G.degree v) (v₀ : V) (t : ℕ) :
    (traj G A hdeg (σ v₀) t).node = σ ((traj G A hdeg v₀ t).node) ∧
      (traj G A hdeg (σ v₀) t).st = (traj G A hdeg v₀ t).st ∧
      (traj G A hdeg (σ v₀) t).entry = (traj G A hdeg v₀ t).entry := by
  induction t with
  | zero => simp [traj]
  | succ t ih =>
    rw [traj_succ, traj_succ]
    obtain ⟨h1, h2, _⟩ := ih
    have hsub : traj G A hdeg (σ v₀) t
        = ⟨σ (traj G A hdeg v₀ t).node, (traj G A hdeg v₀ t).st,
            (traj G A hdeg (σ v₀) t).entry⟩ := by
      cases htr : traj G A hdeg (σ v₀) t with
      | mk node st entry =>
        simp only [htr] at h1 h2
        simp only [h1, h2]
    rw [hsub]
    have hm := step_mirror σ hs hdeg (traj G A hdeg v₀ t).node (traj G A hdeg v₀ t).st
      (traj G A hdeg v₀ t).entry (traj G A hdeg (σ v₀) t).entry
    exact ⟨by rw [hm], by rw [hm], by rw [hm]⟩

/-- **Two mirror-image agents never meet.**  If the second copy is started at the image of the
first one by a labelling-preserving map `σ` without fixed point, the two copies are never at
the same node. -/
theorem no_meeting_of_mirror_agents {V : Type*} {D : ℕ} {G : PortGraph V D} {A : Agent}
    (σ : V → V) (hs : PortSym G σ) (hfix : ∀ v : V, σ v ≠ v) (hdeg : ∀ v : V, 1 ≤ G.degree v)
    (v₀ : V) (t : ℕ) :
    (traj G A hdeg v₀ t).node ≠ (traj G A hdeg (σ v₀) t).node := by
  have hm := traj_mirror A σ hs hdeg v₀ t
  intro h
  have : σ ((traj G A hdeg v₀ t).node) = (traj G A hdeg v₀ t).node := by rw [← hm.1, ← h]
  exact hfix _ this

/-! ## Fact 1.1, the "only if" direction -/

/-- Two nodes are **adjacent** in the port-labelled graph: some port of `x` leads to `y`. -/
def PAdj {V : Type*} {D : ℕ} (G : PortGraph V D) (x y : V) : Prop :=
  ∃ p : Fin D, p.val < G.degree x ∧ G.nbr x p = y

/-- The port-labelled graph is **connected** (as every tree is). -/
def PConnected {V : Type*} {D : ℕ} (G : PortGraph V D) : Prop :=
  ∀ x y : V, Relation.ReflTransGen (PAdj G) x y

/-- A labelling-preserving map that fixes `w` fixes every node reachable from `w`. -/
theorem fixed_of_reachable {V : Type*} {D : ℕ} {G : PortGraph V D} {σ : V → V}
    (hs : PortSym G σ) {w x : V} (hw : σ w = w) (h : Relation.ReflTransGen (PAdj G) w x) :
    σ x = x := by
  induction h with
  | refl => exact hw
  | tail _ hxy ih =>
    obtain ⟨p, hp, rfl⟩ := hxy
    rw [← hs.nbr _ p hp, ih]

/-- **A labelling-preserving map of a connected port-labelled graph that fixes a node is the
identity.** -/
theorem fixedPoint_is_id {V : Type*} {D : ℕ} {G : PortGraph V D} {σ : V → V}
    (hconn : PConnected G) (hs : PortSym G σ) {w : V} (hw : σ w = w) (x : V) : σ x = x :=
  fixed_of_reachable hs hw (hconn w x)

/-- **Fact 1.1, "only if" direction** (p. 2).  If the initial positions `u ≠ v` are perfectly
symmetrizable — there is a port labelling (here: the port-labelled graph `G`) and a map `σ`
preserving it with `σ u = v` — then two copies of any agent, started simultaneously at `u` and
`v`, never meet.  Since the adversary chooses the labelling (Definition 1.1) and may choose the
delay `θ = 0`, no pair of agents solves rendezvous from perfectly symmetrizable positions.  The
graph only needs to be connected; trees are a special case. -/
theorem fact1_1_only_if {V : Type*} {D : ℕ} {G : PortGraph V D} (hconn : PConnected G)
    (σ : V → V) (hs : PortSym G σ) {u v : V} (huv : σ u = v) (hne : u ≠ v) (A : Agent)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) : ¬ Meets G A hdeg u v := by
  have hfix : ∀ x, σ x ≠ x := by
    intro x hx
    exact hne (by rw [← huv]; exact (fixedPoint_is_id hconn hs hx u).symm)
  rintro ⟨t, ht⟩
  subst huv
  exact no_meeting_of_mirror_agents σ hs hfix hdeg u t ht

/-! ## §3 The port-labelled line -/

/-- The **infinite line** with the alternating port numbering of the paper (§3: "the infinite
line where each edge has the same port number at its two extremities"): the edge `{j, j+1}`
carries the number `j % 2` at both of its extremities.  Hence the port `p` of the node `v`
leads to `v + 1` when `v + p` is even, and to `v - 1` otherwise. -/
def lineInfNbr (v : ℤ) (p : Fin 2) : ℤ :=
  if (v + (p.val : ℤ)) % 2 = 0 then v + 1 else v - 1

/-- The neighbour reached through the port `p` is one step away. -/
theorem lineInfNbr_step (v : ℤ) (p : Fin 2) :
    lineInfNbr v p = v + 1 ∨ lineInfNbr v p = v - 1 := by
  by_cases h : (v + (p.val : ℤ)) % 2 = 0
  · rw [lineInfNbr, if_pos h]; omega
  · rw [lineInfNbr, if_neg h]; omega

/-- The two ports of a node lead to two distinct neighbours. -/
theorem lineInfNbr_inj (v : ℤ) (p q : Fin 2) (hp : p.val < 2) (hq : q.val < 2) (hne : p ≠ q) :
    lineInfNbr v p ≠ lineInfNbr v q := by
  have hpi : p.val = 0 ∨ p.val = 1 := by omega
  have hqi : q.val = 0 ∨ q.val = 1 := by omega
  rcases hpi with hpi | hpi <;> rcases hqi with hqi | hqi
  · exact absurd (Fin.ext (by simp [hpi, hqi])) hne
  · have hp' : p = ⟨0, by omega⟩ := Fin.ext (by simp [hpi])
    have hq' : q = ⟨1, by omega⟩ := Fin.ext (by simp [hqi])
    rw [hp', hq']
    simp only [lineInfNbr]
    split_ifs <;> omega
  · have hp' : p = ⟨1, by omega⟩ := Fin.ext (by simp [hpi])
    have hq' : q = ⟨0, by omega⟩ := Fin.ext (by simp [hqi])
    rw [hp', hq']
    simp only [lineInfNbr]
    split_ifs <;> omega
  · exact absurd (Fin.ext (by simp [hpi, hqi])) hne

/-- The two ends of an edge are reached through each other: the port of entry of the neighbour
is the port of departure. -/
theorem lineInfNbr_rev (v : ℤ) (p : Fin 2) : lineInfNbr (lineInfNbr v p) p = v := by
  by_cases h : (v + (p.val : ℤ)) % 2 = 0
  · have hne : lineInfNbr v p = v + 1 := by rw [lineInfNbr, if_pos h]
    have h2 : ¬ ((v + 1 + (p.val : ℤ)) % 2 = 0) := by omega
    rw [hne]
    rw [lineInfNbr, if_neg h2]
    omega
  · have h1 : (v + (p.val : ℤ)) % 2 = 1 := by omega
    have hne : lineInfNbr v p = v - 1 := by rw [lineInfNbr, if_neg h]
    have h2 : (v - 1 + (p.val : ℤ)) % 2 = 0 := by omega
    rw [hne]
    rw [lineInfNbr, if_pos h2]
    omega

/-- The port-labelled **infinite line**: every node has two ports, numbered as in §3. -/
def lineInfPortGraph : PortGraph ℤ 2 where
  degree := fun _ => 2
  degree_le := by intro v; simp
  nbr := lineInfNbr
  nbr_inj := by
    intro v p q hp hq hne
    exact lineInfNbr_inj v p q hp hq hne
  rev := fun _ p => p
  rev_valid := by
    intro v p hp
    exact hp
  rev_spec := by
    intro v p hp
    exact lineInfNbr_rev v p

/-- **The reflection of the infinite line** about the middle of the edge `{-1, 0}`: it is the
automorphism of the port-labelled line that the paper uses (the colouring of the line is
symmetric about an edge, not about a node). -/
def lineInfReflection (v : ℤ) : ℤ := -1 - v

/-- The reflection of the infinite line preserves the degrees, the neighbourhoods and the
port numbers: it is a `PortSym`. -/
theorem lineInfPortSym : PortSym lineInfPortGraph lineInfReflection := by
  refine ⟨?_, ?_, ?_⟩
  · intro v; rfl
  · intro v p hp
    show lineInfNbr (-1 - v) p = -1 - lineInfNbr v p
    by_cases h : (v + (p.val : ℤ)) % 2 = 0
    · have hne : lineInfNbr v p = v + 1 := by rw [lineInfNbr, if_pos h]
      have h2 : ¬ ((-1 - v + (p.val : ℤ)) % 2 = 0) := by omega
      rw [hne]
      rw [lineInfNbr, if_neg h2]
      omega
    · have h1 : (v + (p.val : ℤ)) % 2 = 1 := by omega
      have hne : lineInfNbr v p = v - 1 := by rw [lineInfNbr, if_neg h]
      have h2 : (-1 - v + (p.val : ℤ)) % 2 = 0 := by omega
      rw [hne]
      rw [lineInfNbr, if_pos h2]
      omega
  · intro v p hp
    rfl

/-- The reflection of the infinite line has no fixed point: it is the reflection about the
middle of an edge. -/
theorem lineInfReflection_ne (v : ℤ) : lineInfReflection v ≠ v := by
  simp [lineInfReflection]
  omega

/-- **Two agents of the infinite line, started at mirror-image nodes, never meet.** -/
theorem no_meeting_on_infinite_line (A : Agent) (v₀ : ℤ) (t : ℕ) :
    (traj lineInfPortGraph A (fun _ => by simp [lineInfPortGraph]) v₀ t).node
      ≠ (traj lineInfPortGraph A (fun _ => by simp [lineInfPortGraph]) (lineInfReflection v₀) t).node :=
  no_meeting_of_mirror_agents lineInfReflection lineInfPortSym lineInfReflection_ne
    (fun _ => by simp [lineInfPortGraph]) v₀ t

/-- Every node of the infinite line has two ports. -/
theorem lineInfDeg : ∀ v : ℤ, 1 ≤ lineInfPortGraph.degree v := fun _ => by simp [lineInfPortGraph]

/-- Some port of `v` leads to `v + 1`. -/
theorem lineInf_adj_succ (v : ℤ) : PAdj lineInfPortGraph v (v + 1) := by
  by_cases h : v % 2 = 0
  · refine ⟨⟨0, by omega⟩, by show 0 < 2; omega, ?_⟩
    show lineInfNbr v _ = v + 1
    rw [lineInfNbr, if_pos (by simp; omega)]
  · refine ⟨⟨1, by omega⟩, by show 1 < 2; omega, ?_⟩
    show lineInfNbr v _ = v + 1
    rw [lineInfNbr, if_pos (by simp; omega)]

/-- Some port of `v` leads to `v - 1`. -/
theorem lineInf_adj_pred (v : ℤ) : PAdj lineInfPortGraph v (v - 1) := by
  by_cases h : v % 2 = 0
  · refine ⟨⟨1, by omega⟩, by show 1 < 2; omega, ?_⟩
    show lineInfNbr v _ = v - 1
    rw [lineInfNbr, if_neg (by simp; omega)]
  · refine ⟨⟨0, by omega⟩, by show 0 < 2; omega, ?_⟩
    show lineInfNbr v _ = v - 1
    rw [lineInfNbr, if_neg (by simp; omega)]

/-- The infinite line is connected. -/
theorem lineInf_connected : PConnected lineInfPortGraph := by
  have up : ∀ (x : ℤ) (n : ℕ), Relation.ReflTransGen (PAdj lineInfPortGraph) x (x + n) := by
    intro x n
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      have := ih.tail (lineInf_adj_succ (x + n))
      simpa [add_assoc] using this
  have down : ∀ (x : ℤ) (n : ℕ), Relation.ReflTransGen (PAdj lineInfPortGraph) x (x - n) := by
    intro x n
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      have := ih.tail (lineInf_adj_pred (x - n))
      have e : x - (n : ℤ) - 1 = x - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [e] at this
  intro x y
  rcases le_total x y with hxy | hxy
  · have := up x (y - x).toNat
    rwa [show x + ((y - x).toNat : ℤ) = y by omega] at this
  · have := down x (x - y).toNat
    rwa [show x - ((x - y).toNat : ℤ) = y by omega] at this

/-- **Fact 1.1 on the infinite line (the hypotheses are satisfiable).**  The nodes `0` and `-1`
are perfectly symmetrizable (the reflection about the middle of the edge `{-1, 0}`), so two
copies of any agent started there never meet. -/
theorem fact1_1_line_example (A : Agent) : ¬ Meets lineInfPortGraph A lineInfDeg 0 (-1) :=
  fact1_1_only_if lineInf_connected lineInfReflection lineInfPortSym (u := 0) (v := -1)
    (by simp [lineInfReflection]) (by decide) A lineInfDeg

/-! ## §3 The pigeonhole on the states -/

/-- **The pigeonhole on the states (auxiliary).**  An agent with `K` states on the infinite
line is in the same state at two times `t₁ < t₂ ≤ K`.  This is a pigeonhole over *rounds*; the
first step of the proof of Theorem 3.1 is a pigeonhole over the *nodes* of an interval of length
`K + 1` ("there exist two nodes at which the agent is in the same state"), which is a different
statement and is not formalised.  Not a statement of the paper. -/
theorem exists_state_repeat (A : Agent) (v₀ : ℤ) :
    ∃ t1 t2 : ℕ, t1 < t2 ∧ t2 ≤ A.states ∧
      (traj lineInfPortGraph A (fun _ => by simp [lineInfPortGraph]) v₀ t1).st
        = (traj lineInfPortGraph A (fun _ => by simp [lineInfPortGraph]) v₀ t2).st := by
  classical
  have hlt : Fintype.card (Fin (A.states + 1)) > Fintype.card A.State := by
    unfold Agent.states
    simp only [Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (A.states + 1) => (traj lineInfPortGraph A (fun _ => by simp [lineInfPortGraph]) v₀ t.1).st) hlt
  rcases lt_trichotomy a.1 b.1 with hlt' | heq' | hgt'
  · exact ⟨a.1, b.1, hlt', by omega, heq⟩
  · exact absurd (Fin.ext heq') hab
  · exact ⟨b.1, a.1, hgt', by omega, heq.symm⟩


/-! ## §4.2 The Parity Lemma (Lemma 4.4) -/

/-- `1` if the agent did not move during the round `t`, `0` otherwise. -/
noncomputable def idleFlag {V : Type*} {D : ℕ} (G : PortGraph V D) (A : Agent)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) (v₀ : V) (t : ℕ) : ℕ :=
  if (traj G A hdeg v₀ (t + 1)).node = (traj G A hdeg v₀ t).node then 1 else 0

/-- The number of rounds of `[1, t]` during which the agent did not move. -/
noncomputable def idleCount {V : Type*} {D : ℕ} (G : PortGraph V D) (A : Agent)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) (v₀ : V) : ℕ → ℕ
  | 0 => 0
  | t + 1 => idleCount G A hdeg v₀ t + idleFlag G A hdeg v₀ t

/-- `1` if exactly one of the two agents moved during the round `t`, `0` otherwise. -/
noncomputable def oneMovedFlag {V : Type*} {D : ℕ} (G : PortGraph V D) (A A' : Agent)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) (v₀ w₀ : V) (t : ℕ) : ℕ :=
  if idleFlag G A hdeg v₀ t = idleFlag G A' hdeg w₀ t then 0 else 1

/-- The number of rounds of `[1, t]` during which exactly one of the two agents moved. -/
noncomputable def oneMovedCount {V : Type*} {D : ℕ} (G : PortGraph V D) (A A' : Agent)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) (v₀ w₀ : V) : ℕ → ℕ
  | 0 => 0
  | t + 1 => oneMovedCount G A A' hdeg v₀ w₀ t + oneMovedFlag G A A' hdeg v₀ w₀ t

/-- The number of rounds of `[1, t]` during which *both* agents were idle. -/
noncomputable def bothIdleCount {V : Type*} {D : ℕ} (G : PortGraph V D) (A A' : Agent)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) (v₀ w₀ : V) : ℕ → ℕ
  | 0 => 0
  | t + 1 => bothIdleCount G A A' hdeg v₀ w₀ t
      + (if idleFlag G A hdeg v₀ t = 1 ∧ idleFlag G A' hdeg w₀ t = 1 then 1 else 0)

/-- The **parity of the distance** between two nodes `i` and `j` of the line: `true` when the
distance between them is odd, that is when `i` and `j` have different parities. -/
def lineParity (i j : ℤ) : Bool := (i + j) % 2 == 1

/-- The flag "the agent did not move" is `1` when the agent stayed on its node. -/
theorem idleFlag_eq {V : Type*} {D : ℕ} (G : PortGraph V D) (A : Agent)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) (v₀ : V) (t : ℕ)
    (h : (traj G A hdeg v₀ (t + 1)).node = (traj G A hdeg v₀ t).node) :
    idleFlag G A hdeg v₀ t = 1 := by
  unfold idleFlag
  rw [if_pos h]

/-- The flag "the agent did not move" is `0` when the agent moved. -/
theorem idleFlag_ne {V : Type*} {D : ℕ} (G : PortGraph V D) (A : Agent)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) (v₀ : V) (t : ℕ)
    (h : (traj G A hdeg v₀ (t + 1)).node ≠ (traj G A hdeg v₀ t).node) :
    idleFlag G A hdeg v₀ t = 0 := by
  unfold idleFlag
  rw [if_neg h]

/-- The flag "exactly one of the two agents moved" is `0` when the two flags are equal. -/
theorem oneMovedFlag_eq {V : Type*} {D : ℕ} (G : PortGraph V D) (A A' : Agent)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) (v₀ w₀ : V) (t : ℕ)
    (h : idleFlag G A hdeg v₀ t = idleFlag G A' hdeg w₀ t) :
    oneMovedFlag G A A' hdeg v₀ w₀ t = 0 := by
  unfold oneMovedFlag
  rw [if_pos h]

/-- The flag "exactly one of the two agents moved" is `1` when the two flags differ. -/
theorem oneMovedFlag_ne {V : Type*} {D : ℕ} (G : PortGraph V D) (A A' : Agent)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) (v₀ w₀ : V) (t : ℕ)
    (h : idleFlag G A hdeg v₀ t ≠ idleFlag G A' hdeg w₀ t) :
    oneMovedFlag G A A' hdeg v₀ w₀ t = 1 := by
  unfold oneMovedFlag
  rw [if_neg h]

/-- The parity of the distance does not depend on the order of the two nodes. -/
theorem lineParity_comm (i j : ℤ) : lineParity i j = lineParity j i := by
  unfold lineParity
  rw [add_comm]

/-- **Moving an agent by one edge flips the parity of the distance.** -/
theorem lineParity_flip (i j δ : ℤ) (hδ : δ = 1 ∨ δ = -1) :
    lineParity (i + δ) j = Bool.not (lineParity i j) := by
  rcases hδ with hδ | hδ
  · subst hδ
    have h : (i + 1 + j) % 2 = ((i + j) % 2 + 1) % 2 := by omega
    unfold lineParity
    rw [h]
    by_cases hc : (i + j) % 2 = 0
    · rw [hc]; simp
    · have hc' : (i + j) % 2 = 1 := by omega
      rw [hc']; simp
  · subst hδ
    have h : (i + -1 + j) % 2 = ((i + j) % 2 + 1) % 2 := by omega
    unfold lineParity
    rw [h]
    by_cases hc : (i + j) % 2 = 0
    · rw [hc]; simp
    · have hc' : (i + j) % 2 = 1 := by omega
      rw [hc']; simp

/-- **Moving the second agent by one edge flips the parity of the distance.** -/
theorem lineParity_flipR (i j δ : ℤ) (hδ : δ = 1 ∨ δ = -1) :
    lineParity i (j + δ) = Bool.not (lineParity i j) := by
  have h1 : lineParity i (j + δ) = lineParity (j + δ) i := lineParity_comm i (j + δ)
  have h2 : Bool.not (lineParity i j) = Bool.not (lineParity j i) :=
    congrArg Bool.not (lineParity_comm i j)
  rw [h1, h2]
  exact lineParity_flip j i δ hδ

/-- **The Parity Lemma, one round** (Lemma 4.4 of the paper): the parity of the distance
between the two agents changes exactly when exactly one of them moves.

The hypothesis `hstep` says that each agent moves by at most one edge per round, which is
what the model of the paper guarantees (§2.1: an agent either stays or traverses an edge). -/
theorem parity_step {D : ℕ} (G : PortGraph ℤ D) (A A' : Agent)
    (hdeg : ∀ v : ℤ, 1 ≤ G.degree v)
    (hstep : ∀ (B : Agent) (w : ℤ) (t : ℕ),
      (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = 1
        ∨ (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = 0
        ∨ (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = -1)
    (v₀ w₀ : ℤ) (t : ℕ) :
    lineParity (traj G A hdeg v₀ (t + 1)).node (traj G A' hdeg w₀ (t + 1)).node
      = Bool.xor (lineParity (traj G A hdeg v₀ t).node (traj G A' hdeg w₀ t).node)
          (oneMovedFlag G A A' hdeg v₀ w₀ t == 1) := by
  by_cases hm1 : (traj G A hdeg v₀ (t + 1)).node = (traj G A hdeg v₀ t).node
  · by_cases hm2 : (traj G A' hdeg w₀ (t + 1)).node = (traj G A' hdeg w₀ t).node
    · -- neither of the two agents moved: the parity does not change
      have hfl : (oneMovedFlag G A A' hdeg v₀ w₀ t : ℕ) = 0 := by
        have h1 := idleFlag_eq G A hdeg v₀ t hm1
        have h2 := idleFlag_eq G A' hdeg w₀ t hm2
        rw [oneMovedFlag_eq G A A' hdeg v₀ w₀ t (h1.trans h2.symm)]
      have hne : (oneMovedFlag G A A' hdeg v₀ w₀ t == 1) = false := by
        rw [hfl]; rfl
      rw [hm1, hm2, hne]
      simp
    · -- only the second agent moved: the parity changes
      have hfl : (oneMovedFlag G A A' hdeg v₀ w₀ t : ℕ) = 1 := by
        have h1 := idleFlag_eq G A hdeg v₀ t hm1
        have h2 := idleFlag_ne G A' hdeg w₀ t hm2
        rw [oneMovedFlag_ne G A A' hdeg v₀ w₀ t (by omega)]
      have hδ : (traj G A' hdeg w₀ (t + 1)).node - (traj G A' hdeg w₀ t).node = 1
          ∨ (traj G A' hdeg w₀ (t + 1)).node - (traj G A' hdeg w₀ t).node = -1 := by
        rcases hstep A' w₀ t with hδ | hδ | hδ
        · exact Or.inl hδ
        · omega
        · exact Or.inr hδ
      obtain ⟨δ, hj', hδ'⟩ : ∃ δ : ℤ,
          (traj G A' hdeg w₀ (t + 1)).node = (traj G A' hdeg w₀ t).node + δ
            ∧ (δ = 1 ∨ δ = -1) := by
        rcases hδ with hδ | hδ
        · exact ⟨1, by omega, Or.inl rfl⟩
        · exact ⟨-1, by omega, Or.inr rfl⟩
      rw [hm1, hj', hfl]
      rw [lineParity_flipR _ _ δ hδ']
      simp
  · by_cases hm2 : (traj G A' hdeg w₀ (t + 1)).node = (traj G A' hdeg w₀ t).node
    · -- only the first agent moved: the parity changes
      have hfl : (oneMovedFlag G A A' hdeg v₀ w₀ t : ℕ) = 1 := by
        have h1 := idleFlag_ne G A hdeg v₀ t hm1
        have h2 := idleFlag_eq G A' hdeg w₀ t hm2
        rw [oneMovedFlag_ne G A A' hdeg v₀ w₀ t (by omega)]
      have hδ : (traj G A hdeg v₀ (t + 1)).node - (traj G A hdeg v₀ t).node = 1
          ∨ (traj G A hdeg v₀ (t + 1)).node - (traj G A hdeg v₀ t).node = -1 := by
        rcases hstep A v₀ t with hδ | hδ | hδ
        · exact Or.inl hδ
        · omega
        · exact Or.inr hδ
      obtain ⟨δ, hi', hδ'⟩ : ∃ δ : ℤ,
          (traj G A hdeg v₀ (t + 1)).node = (traj G A hdeg v₀ t).node + δ
            ∧ (δ = 1 ∨ δ = -1) := by
        rcases hδ with hδ | hδ
        · exact ⟨1, by omega, Or.inl rfl⟩
        · exact ⟨-1, by omega, Or.inr rfl⟩
      rw [hm2, hi', hfl]
      rw [lineParity_flip _ _ δ hδ']
      simp
    · -- both agents moved: the parity does not change
      have hfl : (oneMovedFlag G A A' hdeg v₀ w₀ t : ℕ) = 0 := by
        have h1 := idleFlag_ne G A hdeg v₀ t hm1
        have h2 := idleFlag_ne G A' hdeg w₀ t hm2
        rw [oneMovedFlag_eq G A A' hdeg v₀ w₀ t (by omega)]
      have hne : (oneMovedFlag G A A' hdeg v₀ w₀ t == 1) = false := by
        rw [hfl]; rfl
      have hδ1 : (traj G A hdeg v₀ (t + 1)).node - (traj G A hdeg v₀ t).node = 1
          ∨ (traj G A hdeg v₀ (t + 1)).node - (traj G A hdeg v₀ t).node = -1 := by
        rcases hstep A v₀ t with hδ | hδ | hδ
        · exact Or.inl hδ
        · omega
        · exact Or.inr hδ
      have hδ2 : (traj G A' hdeg w₀ (t + 1)).node - (traj G A' hdeg w₀ t).node = 1
          ∨ (traj G A' hdeg w₀ (t + 1)).node - (traj G A' hdeg w₀ t).node = -1 := by
        rcases hstep A' w₀ t with hδ | hδ | hδ
        · exact Or.inl hδ
        · omega
        · exact Or.inr hδ
      obtain ⟨δ1, hi', hδ1'⟩ : ∃ δ1 : ℤ,
          (traj G A hdeg v₀ (t + 1)).node = (traj G A hdeg v₀ t).node + δ1
            ∧ (δ1 = 1 ∨ δ1 = -1) := by
        rcases hδ1 with hδ1 | hδ1
        · exact ⟨1, by omega, Or.inl rfl⟩
        · exact ⟨-1, by omega, Or.inr rfl⟩
      obtain ⟨δ2, hj', hδ2'⟩ : ∃ δ2 : ℤ,
          (traj G A' hdeg w₀ (t + 1)).node = (traj G A' hdeg w₀ t).node + δ2
            ∧ (δ2 = 1 ∨ δ2 = -1) := by
        rcases hδ2 with hδ2 | hδ2
        · exact ⟨1, by omega, Or.inl rfl⟩
        · exact ⟨-1, by omega, Or.inr rfl⟩
      rw [hi', hj', hne]
      rw [lineParity_flip _ _ δ1 hδ1', lineParity_flipR _ _ δ2 hδ2']
      simp

/-- The parity of the number of rounds in which exactly one of the two agents moved: the
exclusive disjunction of the flags. -/
noncomputable def flipParity {D : ℕ} (G : PortGraph ℤ D) (A A' : Agent)
    (hdeg : ∀ v : ℤ, 1 ≤ G.degree v) (v₀ w₀ : ℤ) : ℕ → Bool
  | 0 => false
  | t + 1 => Bool.xor (flipParity G A A' hdeg v₀ w₀ t) (oneMovedFlag G A A' hdeg v₀ w₀ t == 1)

/-- The parity of the distance at time `t` is the parity at time `0` toggled by the parity of
the number of rounds in which exactly one of the two agents moved. -/
theorem parity_accumulate {D : ℕ} (G : PortGraph ℤ D) (A A' : Agent)
    (hdeg : ∀ v : ℤ, 1 ≤ G.degree v)
    (hstep : ∀ (B : Agent) (w : ℤ) (t : ℕ),
      (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = 1
        ∨ (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = 0
        ∨ (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = -1)
    (v₀ w₀ : ℤ) (t : ℕ) :
    lineParity (traj G A hdeg v₀ t).node (traj G A' hdeg w₀ t).node
      = Bool.xor (lineParity (traj G A hdeg v₀ 0).node (traj G A' hdeg w₀ 0).node)
          (flipParity G A A' hdeg v₀ w₀ t) := by
  have key : ∀ s, lineParity (traj G A hdeg v₀ (s + 1)).node (traj G A' hdeg w₀ (s + 1)).node
      = Bool.xor (lineParity (traj G A hdeg v₀ s).node (traj G A' hdeg w₀ s).node)
          (Bool.xor (flipParity G A A' hdeg v₀ w₀ (s + 1))
            (flipParity G A A' hdeg v₀ w₀ s)) := by
    intro s
    have hs := parity_step G A A' hdeg hstep v₀ w₀ s
    have hf : flipParity G A A' hdeg v₀ w₀ (s + 1)
        = Bool.xor (flipParity G A A' hdeg v₀ w₀ s) (oneMovedFlag G A A' hdeg v₀ w₀ s == 1) := rfl
    rw [hs, hf]
    simp [Bool.xor_comm]
  induction t with
  | zero => simp [flipParity]
  | succ t ih =>
    rw [key, ih]
    simp [flipParity, Bool.xor_left_comm, Bool.xor_comm]

/-- The number of rounds in which exactly one of the two agents moved has the parity of the
sum of the two numbers of idle rounds. -/
theorem oneMovedCount_mod {V : Type*} {D : ℕ} (G : PortGraph V D) (A A' : Agent)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) (v₀ w₀ : V) (t : ℕ) :
    oneMovedCount G A A' hdeg v₀ w₀ t % 2
      = (idleCount G A hdeg v₀ t + idleCount G A' hdeg w₀ t) % 2 := by
  have hcount : ∀ s, oneMovedCount G A A' hdeg v₀ w₀ s
      + 2 * bothIdleCount G A A' hdeg v₀ w₀ s
      = idleCount G A hdeg v₀ s + idleCount G A' hdeg w₀ s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      have hf1 : idleFlag G A hdeg v₀ s = 0 ∨ idleFlag G A hdeg v₀ s = 1 := by
        unfold idleFlag; split <;> omega
      have hf2 : idleFlag G A' hdeg w₀ s = 0 ∨ idleFlag G A' hdeg w₀ s = 1 := by
        unfold idleFlag; split <;> omega
      have hper : (oneMovedFlag G A A' hdeg v₀ w₀ s : ℕ)
          + 2 * (if idleFlag G A hdeg v₀ s = 1 ∧ idleFlag G A' hdeg w₀ s = 1 then 1 else 0)
          = idleFlag G A hdeg v₀ s + idleFlag G A' hdeg w₀ s := by
        rcases hf1 with hf1 | hf1 <;> rcases hf2 with hf2 | hf2
        · have hfl : (oneMovedFlag G A A' hdeg v₀ w₀ s : ℕ) = 0 := by
            unfold oneMovedFlag; rw [if_pos (by simp [hf1, hf2])]
          have hb : (if idleFlag G A hdeg v₀ s = 1 ∧ idleFlag G A' hdeg w₀ s = 1
              then 1 else 0) = 0 := by rw [if_neg (by simp [hf1, hf2])]
          omega
        · have hfl : (oneMovedFlag G A A' hdeg v₀ w₀ s : ℕ) = 1 := by
            unfold oneMovedFlag; rw [if_neg (by simp [hf1, hf2])]
          have hb : (if idleFlag G A hdeg v₀ s = 1 ∧ idleFlag G A' hdeg w₀ s = 1
              then 1 else 0) = 0 := by rw [if_neg (by simp [hf1, hf2])]
          omega
        · have hfl : (oneMovedFlag G A A' hdeg v₀ w₀ s : ℕ) = 1 := by
            unfold oneMovedFlag; rw [if_neg (by simp [hf1, hf2])]
          have hb : (if idleFlag G A hdeg v₀ s = 1 ∧ idleFlag G A' hdeg w₀ s = 1
              then 1 else 0) = 0 := by rw [if_neg (by simp [hf1, hf2])]
          omega
        · have hfl : (oneMovedFlag G A A' hdeg v₀ w₀ s : ℕ) = 0 := by
            unfold oneMovedFlag; rw [if_pos (by simp [hf1, hf2])]
          have hb : (if idleFlag G A hdeg v₀ s = 1 ∧ idleFlag G A' hdeg w₀ s = 1
              then 1 else 0) = 1 := by rw [if_pos (by simp [hf1, hf2])]
          omega
      rw [oneMovedCount, bothIdleCount, idleCount, idleCount]
      linear_combination ih + hper
  have hct := hcount t
  omega

/-- **The Parity Lemma** (Lemma 4.4 of the paper).  Two agents that start at odd distance and
that are idle `q` and `q'` times during the rounds `1, …, t` are at odd distance at time `t`,
provided `|q - q'|` is even.

The paper states the lemma for a tree; the line is the case used in the proof of Theorem 4.2. -/
theorem parity_lemma {D : ℕ} (G : PortGraph ℤ D) (A A' : Agent)
    (hdeg : ∀ v : ℤ, 1 ≤ G.degree v)
    (hstep : ∀ (B : Agent) (w : ℤ) (t : ℕ),
      (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = 1
        ∨ (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = 0
        ∨ (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = -1)
    (v₀ w₀ : ℤ) (t : ℕ) (q q' : ℕ)
    (hodd : lineParity (traj G A hdeg v₀ 0).node (traj G A' hdeg w₀ 0).node = true)
    (hq : idleCount G A hdeg v₀ t = q) (hq' : idleCount G A' hdeg w₀ t = q')
    (heven : (q + q') % 2 = 0) :
    lineParity (traj G A hdeg v₀ t).node (traj G A' hdeg w₀ t).node = true := by
  have hcnt : oneMovedCount G A A' hdeg v₀ w₀ t % 2 = 0 := by
    rw [oneMovedCount_mod, hq, hq']
    omega
  have hflip : flipParity G A A' hdeg v₀ w₀ t = false := by
    have hrec : ∀ s, flipParity G A A' hdeg v₀ w₀ s
        = (oneMovedCount G A A' hdeg v₀ w₀ s % 2 == 1) := by
      intro s
      induction s with
      | zero => simp [flipParity, oneMovedCount]
      | succ s ih =>
        rw [flipParity, oneMovedCount, ih]
        have hf : oneMovedFlag G A A' hdeg v₀ w₀ s = 0 ∨ oneMovedFlag G A A' hdeg v₀ w₀ s = 1 := by
          unfold oneMovedFlag; split <;> omega
        rcases hf with hf | hf
        · rw [hf]; simp
        · rw [hf]
          by_cases hc : oneMovedCount G A A' hdeg v₀ w₀ s % 2 = 0
          · rw [hc]
            have : (oneMovedCount G A A' hdeg v₀ w₀ s + 1) % 2 = 1 := by omega
            rw [this]
            simp
          · have hc' : oneMovedCount G A A' hdeg v₀ w₀ s % 2 = 1 := by omega
            rw [hc']
            have : (oneMovedCount G A A' hdeg v₀ w₀ s + 1) % 2 = 0 := by omega
            rw [this]
            simp
    rw [hrec, hcnt]
    rfl
  have hacc := parity_accumulate G A A' hdeg hstep v₀ w₀ t
  rw [hflip] at hacc
  simp only [Bool.xor_false] at hacc
  rw [hodd] at hacc
  exact hacc

/-- **Lemma 4.5 of the paper, CONDITIONAL on `hsame`.**  Two agents started at odd distance
that have been idle the same number of times during the rounds `1, …, t` are not at the same
node at time `t`.  The paper's Lemma 4.5 is about the agents `A`, `A'` of the construction of
Theorem 4.2 during their first `τ` rounds; the step "the agents perform the same sequence of
actions in `[1, τ]`" (whence `hsame`) is the hypothesis `hsame` here, and the construction is
not formalised.  The rest is the Parity Lemma with `q = q'`. -/
theorem no_meeting_during_first_period {D : ℕ} (G : PortGraph ℤ D) (A A' : Agent)
    (hdeg : ∀ v : ℤ, 1 ≤ G.degree v)
    (hstep : ∀ (B : Agent) (w : ℤ) (t : ℕ),
      (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = 1
        ∨ (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = 0
        ∨ (traj G B hdeg w (t + 1)).node - (traj G B hdeg w t).node = -1)
    (v₀ w₀ : ℤ) (t : ℕ)
    (hodd : lineParity (traj G A hdeg v₀ 0).node (traj G A' hdeg w₀ 0).node = true)
    (hsame : idleCount G A hdeg v₀ t = idleCount G A' hdeg w₀ t) :
    (traj G A hdeg v₀ t).node ≠ (traj G A' hdeg w₀ t).node := by
  have hp := parity_lemma G A A' hdeg hstep v₀ w₀ t (idleCount G A hdeg v₀ t)
    (idleCount G A' hdeg w₀ t) hodd rfl rfl (by
      have h2 : idleCount G A hdeg v₀ t + idleCount G A' hdeg w₀ t
          = 2 * idleCount G A' hdeg w₀ t := by omega
      rw [h2]
      omega)
  intro h
  have h2 : lineParity (traj G A hdeg v₀ t).node (traj G A' hdeg w₀ t).node = false := by
    simp only [← h]
    unfold lineParity
    have : ((traj G A hdeg v₀ t).node + (traj G A hdeg v₀ t).node) % 2 = 0 := by omega
    rw [this]
    rfl
  rw [hp] at h2
  exact Bool.noConfusion h2

/-- Each round, an agent of the infinite line stays or moves by one edge. -/
theorem lineInf_hstep (B : Agent) (w : ℤ) (t : ℕ) :
    (traj lineInfPortGraph B lineInfDeg w (t + 1)).node - (traj lineInfPortGraph B lineInfDeg w t).node = 1
      ∨ (traj lineInfPortGraph B lineInfDeg w (t + 1)).node - (traj lineInfPortGraph B lineInfDeg w t).node = 0
      ∨ (traj lineInfPortGraph B lineInfDeg w (t + 1)).node - (traj lineInfPortGraph B lineInfDeg w t).node = -1 := by
  rw [traj_succ]
  have key : ∀ x : Sit lineInfPortGraph B, (Agent.step lineInfPortGraph B lineInfDeg x).node = x.node
      ∨ ∃ p : Fin 2, (Agent.step lineInfPortGraph B lineInfDeg x).node = lineInfNbr x.node p := by
    intro x
    unfold Agent.step
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  rcases key (traj lineInfPortGraph B lineInfDeg w t) with h | ⟨p, h⟩
  · right; left; rw [h]; ring
  · rw [h]
    rcases lineInfNbr_step (traj lineInfPortGraph B lineInfDeg w t).node p with h' | h'
    · left; rw [h']; ring
    · right; right; rw [h']; ring

/-- **The Parity Lemma on the line** (Lemma 4.4, in the case of the line, which is the case
used in the proof of Theorem 4.2): two agents of the line, started simultaneously at odd
distance, idle `q` and `q'` times during the rounds `1, …, t`, with `q + q'` even (equivalently
`|q - q'|` even), are at odd distance at time `t`.  No hypothesis is left: the step property
`hstep` of `parity_lemma` is proved for the line (`lineInf_hstep`). -/
theorem parity_lemma_line (A A' : Agent) (v₀ w₀ : ℤ) (t q q' : ℕ)
    (hodd : lineParity v₀ w₀ = true)
    (hq : idleCount lineInfPortGraph A lineInfDeg v₀ t = q)
    (hq' : idleCount lineInfPortGraph A' lineInfDeg w₀ t = q')
    (heven : (q + q') % 2 = 0) :
    lineParity (traj lineInfPortGraph A lineInfDeg v₀ t).node
      (traj lineInfPortGraph A' lineInfDeg w₀ t).node = true :=
  parity_lemma lineInfPortGraph A A' lineInfDeg lineInf_hstep v₀ w₀ t q q' hodd hq hq' heven

end MobilityMatters.Papers.Fraigniaud2013Delays
