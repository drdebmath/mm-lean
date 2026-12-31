module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.NeZero

@[expose] public section

/-!
# Dynamic exploration, variant `ring` (1-interval-connected rings)

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), the paper's model of its own for `m = 1`. Catalogue record `dynamic-exploration/ring/lower_bound/DiLuna2020Dynamic`, row `Claims.dynamic_exploration.obligation_lb_DiLuna2020Dynamic_ring_0`, which is PROVED over the generated model independently of this file in `Survey/DynamicExploration/RingRows.lean` (`lb_DiLuna2020Dynamic_ring_0`, through `Assemble/DynamicRing.lean`).

Survey: `problems/dynamic-exploration.json`, variant `ring`. Source: `DiLuna2020Dynamic`
(Di Luna, Dobrev, Flocchini, Santoro, *Distributed exploration of dynamic rings*).

## Model (paper, Section 2.1)

A ring of `n` nodes `0, ..., n-1` (edge `i` joins node `i` and node `i+1`). In every round an
adversary removes at most one edge; a ring minus one edge is a path, so every round graph is
connected (1-interval connectivity). Here the removed edge of round `t` is `miss t : Option (Fin n)`,
so "at most one" is built into the type. An agent is deterministic with a state, sees a snapshot
(`Obs`, for example whether its node is the landmark), and chooses `left`, `right` or to wait; its
private orientation `ori` may differ from the ring's. If the chosen edge is present, it crosses it,
otherwise it stays and learns `moved = false`. A lone agent has nobody to meet, so a one-agent
team is the specialisation of the paper's model to `m = 1`. Exploration means every node is
visited; every termination notion (explicit, partial, unconscious) requires it, so a lower
bound for exploration covers all of them. Memory is unbounded (`S` is arbitrary).

## Status table

| source | Lean name | status |
|---|---|---|
| Observation 1, p. 6 (the adversary keeps an agent on its start node) | `lone_agent_stays` | PROVED |
| Corollary 1, p. 6 (one agent cannot explore the ring; so two agents are needed) | `single_agent_cannot_explore` | PROVED (the paper's model for `m = 1`; the matching two-agent algorithm of Theorem 3 is STATED ONLY, so non-vacuity is argued from the paper, not in Lean) |
| Observation 2, p. 6 (two agents on different nodes can be kept from meeting) | none | STATED ONLY |
| Theorem 1, p. 6 (no partially terminating algorithm for two agents when `n` is unknown) | none | STATED ONLY |
| Theorem 2, p. 7 (same for any number of anonymous agents) | none | STATED ONLY |
| Theorem 3, 6, 7, 8, 12, 13, 14, 16 (algorithms with bound `N`, landmark) | none | STATED ONLY |
| Theorems 9, 10, 11, 15 (NS, PT lower bounds) | none | STATED ONLY |
| Mandal2023Live, Das2022Landmark (results) | none | STATED ONLY |
-/

namespace MobilityMatters.Variants.DynamicExploration.Ring

variable {n : ℕ} [NeZero n]

/-- A deterministic agent with state `S` and snapshots `Obs`: `act s o = some d` tries to move in
its local direction `d`, `none` waits; `next s o moved` is the new state. -/
structure Agent (S Obs : Type) where
  init : S
  act : S → Obs → Option Bool
  next : S → Obs → Bool → S

/-- The edge an agent at `p` uses to go clockwise (`cw = true`) or counter-clockwise. -/
def edgeOf (p : Fin n) (cw : Bool) : Fin n := if cw then p else p - 1

/-- The node reached by crossing that edge. -/
def target (p : Fin n) (cw : Bool) : Fin n := if cw then p + 1 else p - 1

/-- One round: the adversary removes the edge `m` (if any). The local direction `d` is clockwise
iff `d = ori` (the agent's private orientation). -/
def stepCfg {S Obs : Type} (A : Agent S Obs) (obsAt : Fin n → Obs) (ori : Bool)
    (m : Option (Fin n)) (c : Fin n × S) : Fin n × S :=
  stepR (A.act c.2 (obsAt c.1)) c
where
  /-- the round, given the agent's decision `r` -/
  stepR (r : Option Bool) (c : Fin n × S) : Fin n × S :=
    match r with
    | none => (c.1, A.next c.2 (obsAt c.1) false)
    | some d =>
      if m = some (edgeOf c.1 (d == ori)) then (c.1, A.next c.2 (obsAt c.1) false)
      else (target c.1 (d == ori), A.next c.2 (obsAt c.1) true)

/-- The run of the agent from `start` against the dynamic ring `miss`. -/
def run {S Obs : Type} (A : Agent S Obs) (obsAt : Fin n → Obs) (ori : Bool)
    (start : Fin n) (miss : ℕ → Option (Fin n)) : ℕ → Fin n × S
  | 0 => (start, A.init)
  | t + 1 => stepCfg A obsAt ori (miss t) (run A obsAt ori start miss t)

/-- Exploration: every node is visited at some round. -/
def Explores {S Obs : Type} (A : Agent S Obs) (obsAt : Fin n → Obs) (ori : Bool)
    (start : Fin n) (miss : ℕ → Option (Fin n)) : Prop :=
  ∀ v : Fin n, ∃ t, (run A obsAt ori start miss t).1 = v

/-- States of the agent when it never moves. -/
def idleState {S Obs : Type} (A : Agent S Obs) (o : Obs) : ℕ → S
  | 0 => A.init
  | t + 1 => A.next (idleState A o t) o false

/-- The adversary of Observation 1: remove exactly the edge the agent wants to cross. -/
def blockAdversary {S Obs : Type} (A : Agent S Obs) (o : Obs) (ori : Bool) (start : Fin n)
    (t : ℕ) : Option (Fin n) :=
  (A.act (idleState A o t) o).map (fun d => edgeOf start (d == ori))

/-- Observation 1 (`DiLuna2020Dynamic`, p. 6): the adversary can keep the agent on its start node
forever, removing in each round the edge it wants to cross. -/
theorem lone_agent_stays {S Obs : Type} (A : Agent S Obs) (obsAt : Fin n → Obs) (ori : Bool)
    (start : Fin n) :
    ∃ miss : ℕ → Option (Fin n), ∀ t, run A obsAt ori start miss t = (start, idleState A (obsAt start) t) := by
  refine ⟨blockAdversary A (obsAt start) ori start, fun t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepCfg A obsAt ori _ _ = _
    rw [ih]
    simp only [stepCfg, blockAdversary, idleState]
    rcases h : A.act (idleState A (obsAt start) t) (obsAt start) with _ | d <;> simp [stepCfg.stepR]

/-- Corollary 1 (`DiLuna2020Dynamic`, p. 6): on a ring with at least two nodes, no single agent
(unbounded memory, any snapshot, any orientation, any start) explores the dynamic ring; hence no
termination variant is possible either. -/
theorem single_agent_cannot_explore (hn : 2 ≤ n) {S Obs : Type} (A : Agent S Obs)
    (obsAt : Fin n → Obs) (ori : Bool) (start : Fin n) :
    ∃ miss : ℕ → Option (Fin n), ¬ Explores A obsAt ori start miss := by
  obtain ⟨miss, h⟩ := lone_agent_stays A obsAt ori start
  refine ⟨miss, fun hex => ?_⟩
  have hne : ∃ v : Fin n, v ≠ start := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    have h0 := hc ⟨0, by omega⟩
    have h1 := hc ⟨1, by omega⟩
    have := h0.trans h1.symm
    simp [Fin.ext_iff] at this
  obtain ⟨v, hv⟩ := hne
  obtain ⟨t, ht⟩ := hex v
  rw [h t] at ht
  exact hv ht.symm

end MobilityMatters.Variants.DynamicExploration.Ring
