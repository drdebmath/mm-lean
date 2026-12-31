module

public import MobilityMatters.Papers.GatheringModel
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section

/-!
# A faithful model of deterministic rendezvous of two labelled agents in a graph

The model of [Dessmark2006Deterministic] §1.1 (and of the later papers on deterministic
rendezvous of two labelled agents, e.g. [Kowalski2008Meet], [TaShma2014Deterministic]).

* **Network.**  An anonymous port-labelled graph (`PortGraph` of `Graphs/AgentsRound.lean`):
  the edges at a node of degree `d` carry the ports `0, …, d-1` (the paper's `1, …, d`);
  "no coherence between those local labelings is assumed".  The port numbering is part of the
  instance, so it is chosen by the adversary ("if the agent decides to traverse such a new
  edge, the choice of the actual edge belongs to an adversary").  The paper's graphs are
  connected (`Admissible`, through `GatheringModel.Connected`).
* **Agents and labels.**  Two agents, with distinct labels (`Admissible`: labels are
  "two different integers", "larger than 1").  "The only initial input of a (deterministic)
  rendezvous algorithm executed by an agent is the agent's label": a program (`Algo`) is one
  deterministic automaton with an arbitrary memory type, run by both agents; its initial
  memory reads the label (and the degree of the start node, which the agent sees there).
  An agent does not know the other label, the graph, `n`, the distance or the delay.
* **Perception.**  "During the execution of the algorithm, an agent learns the local port
  number by which it enters a node and the degree of the node": after each step the memory is
  updated with the degree of the current node and the port of entry (`none` if it stayed).
* **Steps.**  "In every step an agent may either remain in the same node or move to an
  adjacent node" (`act`: `none` = stay, `some p` = leave by port `p`; a port that does not
  exist at the node is treated as "stay" -- the agent knows the degree, so this adds no
  behaviour).
* **Startup.**  The adversary chooses the startup time `wake i` of each agent.  "Each of them
  starts executing the rendezvous algorithm and counting steps since its own startup", and
  "agents are created at their startup time and not waiting in the node before it": before
  its startup an agent is nowhere, so a visit of its start node by the other agent is not a
  meeting.
* **Meeting.**  "If agents get to the same node in the same step, they become aware of it
  and rendezvous is achieved.  However, if agents cross each other along an edge … they do not
  notice this fact."  Before rendezvous the perception of an agent never depends on the other
  agent, so each agent follows its **solo run** (`solo`) until the meeting: an agent at global
  time `T ≥ wake i` stands where its solo run is after `T - wake i` steps (`posAt`).
* **Cost.**  "The number of steps since the startup of the later agent until rendezvous is
  achieved", in the worst case over the adversary's choices: `MeetsAt A I t` says that the
  two agents stand on one node `t` steps after the startup of the later agent, and
  `MeetsWithin A I c` that this happens for some `t ≤ c`.  A lower bound is an instance
  (an adversary's choice) with `¬ MeetsWithin A I c`; an upper bound is `MeetsWithin` for every
  admissible instance.

**Why not `GatheringModel`.**  `GatheringModel.lean` (the faithful gathering model) wakes a
dormant agent when another agent visits its node, counts a dormant agent as present at its
start node, and makes every agent spend its wake-up round in place.  The paper's agents are
"created at their startup time and not waiting in the node before it", so those semantics
differ from the paper's for the arbitrary startup.  This file reuses `GatheringModel`'s walks
(`reach`, `ValidWalk`, `Connected`) only.

## The concrete networks

* `k2`: the two-node graph `K₂` (nodes `ZMod 2`), the network of Theorem 2.1 and of the
  `Ω(log l)` part of Theorem 2.3;
* `ring n`: the `n`-node ring (nodes `ZMod n`, `n ≥ 3`) whose ports "yield an orientation of
  the ring" (port `0` leads to `v + 1`, port `1` to `v - 1`), the network of §3; with the ring
  distance `rdist` (`ZMod.valMinAbs`).

## Status

Everything in this file is DEFINED (the model) or a lemma about the model; the paper's
statements are in `Dessmark2006Deterministic.lean`.
-/

set_option linter.unusedSectionVars false

namespace MobilityMatters.Papers.RendezvousModel

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.GatheringModel (reach ValidWalk Connected)

/-! ## The model -/

/-- A deterministic rendezvous **program** with memory type `Mem`. -/
structure Algo (Mem : Type) where
  /-- the memory at startup, from the agent's own label and the degree of its start node -/
  init : ℕ → ℕ → Mem
  /-- the port the agent leaves by in the next step (`none`: it stays) -/
  act : Mem → Option ℕ
  /-- the memory after a step, from the degree of the node reached and the port of entry
  (`none`: the agent stayed) -/
  update : Mem → ℕ → Option ℕ → Mem

variable {V : Type} {D : ℕ} {Mem : Type}

/-- One step of an agent: its node and its memory before and after the step. -/
def soloStep (A : Algo Mem) (G : PortGraph V D) (s : V × Mem) : V × Mem :=
  match A.act s.2 with
  | some p =>
    if h : p < G.degree s.1 then
      (G.nbr s.1 ⟨p, lt_of_lt_of_le h (G.degree_le s.1)⟩,
        A.update s.2 (G.degree (G.nbr s.1 ⟨p, lt_of_lt_of_le h (G.degree_le s.1)⟩))
          (some (G.rev s.1 ⟨p, lt_of_lt_of_le h (G.degree_le s.1)⟩).val))
    else (s.1, A.update s.2 (G.degree s.1) none)
  | none => (s.1, A.update s.2 (G.degree s.1) none)

/-- The **solo run** of an agent with label `label` started at `v`: its node and memory after
`k` of its own steps. -/
def solo (A : Algo Mem) (G : PortGraph V D) (label : ℕ) (v : V) : ℕ → V × Mem
  | 0 => (v, A.init label (G.degree v))
  | k + 1 => soloStep A G (solo A G label v k)

/-- An **instance**: the network with its port numbering, and the adversary's choices of the
start nodes, of the labels and of the startup times. -/
structure Instance (V : Type) (D : ℕ) where
  /-- the network -/
  G : PortGraph V D
  /-- the start node of each agent -/
  start : Fin 2 → V
  /-- the label of each agent -/
  label : Fin 2 → ℕ
  /-- the startup time of each agent -/
  wake : Fin 2 → ℕ

/-- The startup time of the later agent. -/
def Instance.later (I : Instance V D) : ℕ := max (I.wake 0) (I.wake 1)

/-- The delay `τ` between the startups. -/
def Instance.delay (I : Instance V D) : ℕ := I.later - min (I.wake 0) (I.wake 1)

/-- Simultaneous startup. -/
def Instance.Simultaneous (I : Instance V D) : Prop := I.wake 0 = I.wake 1

/-- The admissible instances of the paper: a connected graph, two distinct labels larger
than `1`. -/
def Admissible (I : Instance V D) : Prop :=
  Connected I.G ∧ I.label 0 ≠ I.label 1 ∧ 1 < I.label 0 ∧ 1 < I.label 1

/-- The node of agent `i` at global time `T ≥ wake i`. -/
def posAt (A : Algo Mem) (I : Instance V D) (i : Fin 2) (T : ℕ) : V :=
  (solo A I.G (I.label i) (I.start i) (T - I.wake i)).1

/-- **Rendezvous `t` steps after the startup of the later agent**. -/
def MeetsAt (A : Algo Mem) (I : Instance V D) (t : ℕ) : Prop :=
  posAt A I 0 (I.later + t) = posAt A I 1 (I.later + t)

/-- **Cost at most `c`**: rendezvous within `c` steps of the startup of the later agent. -/
def MeetsWithin (A : Algo Mem) (I : Instance V D) (c : ℕ) : Prop :=
  ∃ t ≤ c, MeetsAt A I t

/-- **Rendezvous** is achieved at all. -/
def Meets (A : Algo Mem) (I : Instance V D) : Prop := ∃ t, MeetsAt A I t

theorem wake_le_later (I : Instance V D) (i : Fin 2) : I.wake i ≤ I.later := by
  unfold Instance.later
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The local step of agent `i` at `t` steps after the later startup. -/
theorem later_add_sub (I : Instance V D) (i : Fin 2) (t : ℕ) :
    I.later + t - I.wake i = (I.later - I.wake i) + t := by
  have := wake_le_later I i
  omega

/-- One of the agents is the later one: its local clock is the global clock since the later
startup. -/
theorem later_sub_eq_zero (I : Instance V D) :
    I.later - I.wake 0 = 0 ∨ I.later - I.wake 1 = 0 := by
  unfold Instance.later
  rcases le_total (I.wake 0) (I.wake 1) with h | h
  · right; rw [max_eq_right h]; omega
  · left; rw [max_eq_left h]; omega

/-- The step of a solo run either stays or crosses one edge. -/
theorem soloStep_fst (A : Algo Mem) (G : PortGraph V D) (s : V × Mem) :
    (soloStep A G s).1 = s.1 ∨ ∃ q : Fin D, (soloStep A G s).1 = G.nbr s.1 q := by
  unfold soloStep
  split
  · split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

/-! ## The two-node graph `K₂` -/

/-- The two-node graph `K₂`: nodes `0, 1` of `ZMod 2`, one port at each node. -/
def k2 : PortGraph (ZMod 2) 1 where
  degree _ := 1
  degree_le _ := le_rfl
  nbr v _ := v + 1
  nbr_inj _ p q _ _ hpq := absurd (Subsingleton.elim p q) hpq
  rev _ _ := 0
  rev_valid _ _ _ := Nat.one_pos
  rev_spec v _ _ := by
    show v + 1 + 1 = v
    rw [add_assoc]
    have : (1 : ZMod 2) + 1 = 0 := rfl
    rw [this, add_zero]

theorem k2_connected : Connected k2 := by
  intro v w
  by_cases h : w = v
  · exact ⟨[], trivial, h.symm⟩
  · refine ⟨[0], ⟨Nat.one_pos, trivial⟩, ?_⟩
    show v + 1 = w
    revert h; revert v w; decide

/-- The moves of an agent on `K₂`: it crosses the edge in its step `k` iff its program says
"port 0" (the only port). -/
def k2Move (A : Algo Mem) (label : ℕ) (k : ℕ) : ZMod 2 :=
  if A.act (solo A k2 label 0 k).2 = some 0 then 1 else 0

/-- One step on `K₂` commutes with the translation `v ↦ v + 1` (the nontrivial automorphism
of `K₂`). -/
theorem k2_soloStep (A : Algo Mem) (x v : ZMod 2) (m : Mem) :
    soloStep A k2 (x + v, m) = ((soloStep A k2 (x, m)).1 + v, (soloStep A k2 (x, m)).2) := by
  rcases h : A.act m with _ | p
  · simp [soloStep, h, k2]
  · by_cases hp : p < 1
    · have : p = 0 := by omega
      subst this
      simp only [soloStep, h, k2]
      ext <;> simp; ring
    · simp [soloStep, h, k2, hp]

/-- On `K₂` the run does not depend on the start node, up to translation. -/
theorem k2_solo (A : Algo Mem) (label : ℕ) (v : ZMod 2) (k : ℕ) :
    solo A k2 label v k = ((solo A k2 label 0 k).1 + v, (solo A k2 label 0 k).2) := by
  induction k with
  | zero => simp [solo, k2]
  | succ k ih =>
    simp only [solo]
    rw [ih, k2_soloStep]

/-- On `K₂`, a step crosses the edge iff the program says "port 0" (the only port). -/
theorem k2_soloStep_fst (A : Algo Mem) (x : ZMod 2) (m : Mem) :
    (soloStep A k2 (x, m)).1 = x + (if A.act m = some 0 then 1 else 0) := by
  rcases h : A.act m with _ | p
  · simp [soloStep, h]
  · by_cases hp : p < 1
    · have : p = 0 := by omega
      subst this
      simp [soloStep, h, k2]
    · have : p ≠ 0 := by omega
      simp [soloStep, h, k2, hp, this]

/-- On `K₂`, the node after `k` steps (from `0`) is the parity of the number of moves. -/
theorem k2_solo_fst (A : Algo Mem) (label : ℕ) (k : ℕ) :
    (solo A k2 label 0 (k + 1)).1 = (solo A k2 label 0 k).1 + k2Move A label k := by
  show (soloStep A k2 (solo A k2 label 0 k)).1 = _
  rw [k2Move]
  exact k2_soloStep_fst A _ _

theorem k2_pos0 (A : Algo Mem) (label : ℕ) (k : ℕ) :
    (solo A k2 label 0 k).1 = ∑ j ∈ Finset.range k, k2Move A label j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [k2_solo_fst, Finset.sum_range_succ, ih]

/-- The node after `k` steps from `v`: `v` plus the number of moves. -/
theorem k2_pos (A : Algo Mem) (label : ℕ) (v : ZMod 2) (k : ℕ) :
    (solo A k2 label v k).1 = v + ∑ j ∈ Finset.range k, k2Move A label j := by
  rw [k2_solo, k2_pos0, add_comm]

/-! ## The oriented ring -/

theorem two_ne_zero_zmod {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- The `n`-node ring with an orientation: port `0` leads to `v + 1`, port `1` to `v - 1`
("for any node `v`, the left neighbor of the right neighbor of `v` is `v`"). -/
def ring (n : ℕ) (hn : 3 ≤ n) : PortGraph (ZMod n) 2 where
  degree _ := 2
  degree_le _ := le_rfl
  nbr v p := if p = 0 then v + 1 else v - 1
  nbr_inj v p q _ _ hpq := by
    fin_cases p <;> fin_cases q <;> simp_all
    · intro h
      apply two_ne_zero_zmod hn
      have : (v + 1) - (v - 1) = 2 := by ring
      rw [h] at this; simp at this; exact this.symm
    · intro h
      apply two_ne_zero_zmod hn
      have : (v + 1) - (v - 1) = 2 := by ring
      rw [h] at this; simp at this; exact this.symm
  rev _ p := if p = 0 then 1 else 0
  rev_valid _ p _ := by split <;> simp
  rev_spec v p _ := by
    fin_cases p <;> simp

theorem ring_nbr {n : ℕ} (hn : 3 ≤ n) (v : ZMod n) (p : Fin 2) :
    (ring n hn).nbr v p = v + 1 ∨ (ring n hn).nbr v p = v - 1 := by
  show (if p = 0 then v + 1 else v - 1) = _ ∨ (if p = 0 then v + 1 else v - 1) = _
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem ring_reach_replicate {n : ℕ} (hn : 3 ≤ n) (v : ZMod n) (k : ℕ) :
    reach (ring n hn) v (List.replicate k 0) = v + k ∧
      ValidWalk (ring n hn) v (List.replicate k 0) := by
  induction k generalizing v with
  | zero => exact ⟨by simp, trivial⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (v + 1)
    refine ⟨?_, ?_⟩
    · rw [List.replicate_succ, GatheringModel.reach_cons]
      have : (ring n hn).nbr v 0 = v + 1 := by simp [ring]
      rw [this, h1]; push_cast; ring
    · rw [List.replicate_succ]
      refine ⟨by simp [ring], ?_⟩
      have : (ring n hn).nbr v 0 = v + 1 := by simp [ring]
      rw [this]; exact h2

theorem ring_connected {n : ℕ} (hn : 3 ≤ n) : Connected (ring n hn) := by
  have : NeZero n := ⟨by omega⟩
  intro v w
  obtain ⟨h1, h2⟩ := ring_reach_replicate hn v (w - v).val
  refine ⟨_, h2, ?_⟩
  rw [h1, ZMod.natCast_zmod_val]; ring

/-- The **distance** on the ring `ZMod n`. -/
def rdist {n : ℕ} (x y : ZMod n) : ℕ := (x - y).valMinAbs.natAbs

theorem rdist_comm {n : ℕ} (x y : ZMod n) : rdist x y = rdist y x := by
  unfold rdist
  rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]

theorem rdist_triangle {n : ℕ} (x y z : ZMod n) : rdist x z ≤ rdist x y + rdist y z := by
  unfold rdist
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

theorem rdist_eq_zero {n : ℕ} {x y : ZMod n} : rdist x y = 0 ↔ x = y := by
  unfold rdist
  rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero]

theorem rdist_self {n : ℕ} (x : ZMod n) : rdist x x = 0 := rdist_eq_zero.2 rfl

/-- The distance from `x` to `x + d` is `d` when `d ≤ n / 2`. -/
theorem rdist_add_nat {n : ℕ} (x : ZMod n) (d : ℕ) (hd : d ≤ n / 2) :
    rdist (x + (d : ZMod n)) x = d := by
  unfold rdist
  rw [add_sub_cancel_left, ZMod.valMinAbs_natCast_of_le_half hd, Int.natAbs_natCast]

theorem rdist_ring_step {n : ℕ} (hn : 3 ≤ n) (v : ZMod n) (p : Fin 2) :
    rdist ((ring n hn).nbr v p) v ≤ 1 := by
  rcases ring_nbr hn v p with h | h <;> rw [h]
  · have := rdist_add_nat v 1 (by omega)
    simpa using this.le
  · have := rdist_add_nat (v - 1) 1 (by omega)
    rw [rdist_comm] at this
    simpa using this.le

/-- An agent on the ring moves by at most one node per step. -/
theorem ring_solo_step {n : ℕ} (hn : 3 ≤ n) (A : Algo Mem) (label : ℕ) (v : ZMod n) (k : ℕ) :
    rdist (solo A (ring n hn) label v (k + 1)).1 (solo A (ring n hn) label v k).1 ≤ 1 := by
  show rdist (soloStep A (ring n hn) _).1 _ ≤ 1
  rcases soloStep_fst A (ring n hn) (solo A (ring n hn) label v k) with h | ⟨q, h⟩ <;> rw [h]
  · rw [rdist_self]; omega
  · exact rdist_ring_step hn _ q

/-- In `t` steps an agent on the ring moves by at most `t` nodes. -/
theorem ring_solo_dist {n : ℕ} (hn : 3 ≤ n) (A : Algo Mem) (label : ℕ) (v : ZMod n)
    (k t : ℕ) :
    rdist (solo A (ring n hn) label v (k + t)).1 (solo A (ring n hn) label v k).1 ≤ t := by
  induction t with
  | zero => rw [Nat.add_zero, rdist_self]
  | succ t ih =>
    calc _ ≤ rdist (solo A (ring n hn) label v (k + t + 1)).1
              (solo A (ring n hn) label v (k + t)).1 +
            rdist (solo A (ring n hn) label v (k + t)).1 (solo A (ring n hn) label v k).1 :=
          rdist_triangle _ _ _
      _ ≤ 1 + t := Nat.add_le_add (ring_solo_step hn A label v _) ih
      _ = t + 1 := by omega

end MobilityMatters.Papers.RendezvousModel
