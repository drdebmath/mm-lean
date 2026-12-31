module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option linter.style.haveILetI false

/-!
# Exploration with stop when the number of nodes is known: `n` states are necessary

This file formalises the main results of `proof/exploration-known-n.md` (the report "Is
Omega(log n) memory necessary for exploration with stop when n is known?", which answers the
question left open in the survey's variant `known-n` of the problem *Exploration*).

The report's verdict is:

> **Yes.** The lower bound is Theta(log n) bits, and in fact at least n states.

Two facts give this. The first is a counting argument: *stopping alone forces the agent to
count*. The second is a trap argument: *traps work at every fixed size n*. This file
formalises the first fact in full, together with the matching upper bound on cycles.

## Linkage (audit task 327)

Class (c): a result in its own model, with no bridge from it to the generated model. It is the
foundation of the exploration family (`PortGraph`, `MooreAgent`,
`ExploresWithStop`, `theorem1`, `bits_lower_bound`, `clockwiseAgent`, `orientedCycle_explored`).
Its users in the variant `exploration/known-n` are `cycle_needs_n_states` (by `theorem1`) and
`cycle_needs_log_bits` (by `bits_lower_bound`) in `Variants/Exploration/KnownN.lean`, and
`known_n_needs_log_bits` in `Survey/Exploration/Proofs.lean`. All three are stated over this
file's `MooreAgent`, not over the generated model. The generated declaration
`Claims.exploration.open_known_n_exploration_0` (catalogue record
`exploration/known-n/open/content-26086b0b1d49728af154298fb4be6bba05609fec9f630413b967748e98efce34`) is proved over `model_known_n` by
`KnownMemoryBridge.known_n_needsOmega_bits`, which does not use this file. The file is also
imported by
`Variants/Exploration/{Model,Stop,PathSweep}.lean`, `Survey/Exploration/Proofs.lean`,
`Survey/CollaborativeExploration/Proofs.lean`, `Theorems/MooreTransport.lean`,
`Theorems/TreesKnownN.lean` and `Theorems/IncreasingDFSStack.lean`.

## The model (Section 1 of the report)

* **Graph.** A connected, undirected, anonymous, port-labelled graph. The nodes are `Fin n`;
  the node `v` has `deg v` ports, numbered `0, …, deg v - 1`. There is no consistency
  between the two ends of an edge beyond the pairing of the ports: the port `p` at `v`
  leads to the node `w` and to the port `q` at `w`, and the port `q` at `w` leads back to
  the node `v` and to the port `p` at `v` (the involution property). This is `PortGraph`.
* **Agent.** One deterministic Moore automaton `A = (S, s0, lambda, delta, H)`: a finite set
  `S` of states, an initial state, an exit-port output `lambda`, a transition `delta` on the
  input (entry port, degree), and a set `H` of halting states. The agent stops when it enters
  a state of `H`. This is `MooreAgent`; the run is `MooreAgent.run`. The set `H` is stored
  as a Boolean predicate (`A.halt s = true` is the statement `A.IsHalt s`).
* **Exploration with stop.** From *every* start node the run reaches a halting state, and
  every node is visited at or before the halting time. This is `ExploresWithStop`.
* **Memory.** `ceil (log2 |S|)` bits, the size of the state set.

## What is proved here

* `theorem1`: for `n ≥ 3`, an agent that explores with stop the oriented `n`-cycle has at
  least `n` states. This is Theorem 1 of the report.
* `bits_lower_bound`: the same, in bits: `Nat.clog 2 n ≤ b` whenever the state set has at
  most `2 ^ b` elements.
* `clockwiseAgent`, `orientedCycle_explored`: the matching upper bound of Section 4.1 of the
  report ("Matching upper bound on cycles"): an agent with exactly `n` states explores with
  stop the oriented `n`-cycle. Together with `theorem1` this is tight: the oriented `n`-cycle
  is explored with stop by an agent with `n` states, and by no agent with fewer.

## What is not proved here

* The report's Theorem 2 (traps padded to exactly `n` nodes) is **not** formalised. It
  builds a trap of maximum degree `d ≥ 3` and at most `2 (d - 1) K + 2` nodes, using the
  Cayley graph of the free product of `d` copies of `Z/2` and a quotient by a normal
  subgroup; that construction is a substantial piece of group theory and is out of reach
  here. The counting argument of `theorem1` also needs the halting state, so it does not
  apply to perpetual exploration. What the report's Theorem 2 adds to `theorem1` is the
  statement that *perpetual* exploration of `n`-node graphs with `n` known also needs
  `Omega (log n)` bits; the formalisation below leaves that open.
* The report's upper bound `O(log n)` bits for exploration of *arbitrary* graphs, by
  Reingold's universal exploration sequences, is not formalised (this is a lower bound
  paper).
-/

namespace MobilityMatters.Theorems.ExplorationKnownN

universe u

variable {n : ℕ} {S : Type}

/-! ## Port-labelled graphs -/

/-- A port-labelled graph on `n` nodes (Section 1 of the report).

The nodes are `Fin n`. The node `v` has `deg v` ports, numbered `0, …, deg v - 1`; the map
`port` sends a node and a port number to the neighbour reached through that port, together
with the number of the port at that neighbour by which one comes back. The field `inv` is the
involutive property of the report: the port `p` at `v` leads to `(w, q)` and the port `q` at
`w` leads back to `(v, p)`. Port numbers are local to a node: there is no consistency
between the two ends of an edge beyond this pairing. -/
structure PortGraph (n : ℕ) where
  /-- the degree of each node -/
  deg : Fin n → ℕ
  /-- the neighbour reached through each port, and the port at that neighbour -/
  port : Fin n → ℕ → Option (Fin n × ℕ)
  /-- exactly the ports `0, …, deg v - 1` exist at `v` -/
  exists_port : ∀ v p, (port v p).isSome ↔ p < deg v
  /-- the involution property of the ports at the two ends of an edge -/
  inv : ∀ v p w q, port v p = some (w, q) → port w q = some (v, p)

/-- Two nodes are adjacent when some port of the first leads to the second. -/
def PortGraph.Adjacent (G : PortGraph n) (v w : Fin n) : Prop :=
  ∃ p q, G.port v p = some (w, q)

/-! ## The agent -/

/-- A deterministic Moore agent (Section 1 of the report): `A = (S, s0, lambda, delta, H)`.

* `init` is the initial state `s0`;
* `lambda` is the output: the exit port, as a function of the state (the Moore model);
* `delta` is the transition: it reads the entry port and the degree of the node entered;
* `halt` is the set `H` of halting states: the agent stops when it enters one of them.

The agent is deterministic and has no randomness, no pebbles and no labels: it only sees the
entry port and the degree of the node it has just entered. -/
structure MooreAgent (S : Type) where
  /-- the initial state -/
  init : S
  /-- the exit port, as a function of the state -/
  lambda : S → ℕ
  /-- the transition on the input (entry port, degree) -/
  delta : S → ℕ → ℕ → S
  /-- the halting states: the agent stops when it enters a state `s` with
  `halt s = true`; the set `H` of the report is `{s | halt s = true}` -/
  halt : S → Bool

/-- The agent is in a halting state at `s`: the set `H` of the report is `{s | halt s}`. -/
def MooreAgent.IsHalt (A : MooreAgent S) (s : S) : Prop := A.halt s = true

/-- A Boolean value that is not `true` is `false`. -/
lemma bool_ne_true_eq_false {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

/-- One step of the agent. If the state is a halting state the agent stops where it is.
Otherwise it leaves the current node by the port `lambda s` and reads the input (entry port,
degree) at the node it reaches. If the current node has no such port the agent is not well
formed there; it then cannot move and stays put. This keeps the definitions total: an agent
that gets stuck never explores anything, so it does not affect the statements below. -/
def MooreAgent.step (A : MooreAgent S) (G : PortGraph n) (c : Fin n × S) : Fin n × S :=
  if A.halt c.2 then c
  else
    match G.port c.1 (A.lambda c.2) with
    | none => c
    | some (w, q) => (w, A.delta c.2 q (G.deg w))

/-- The run of the agent on `G` from the start node `v₀`: the node and the state of the agent
at each time. -/
def MooreAgent.run (A : MooreAgent S) (G : PortGraph n) (v₀ : Fin n) : ℕ → Fin n × S
  | 0 => (v₀, A.init)
  | t + 1 => A.step G (A.run G v₀ t)

/-- The node the agent occupies at time `t`. -/
def MooreAgent.pos (A : MooreAgent S) (G : PortGraph n) (v₀ : Fin n) (t : ℕ) : Fin n :=
  (A.run G v₀ t).1

/-- The state of the agent at time `t`. -/
def MooreAgent.st (A : MooreAgent S) (G : PortGraph n) (v₀ : Fin n) (t : ℕ) : S :=
  (A.run G v₀ t).2

/-- Once the agent is in a halting state it never moves again. -/
lemma MooreAgent.run_stable (A : MooreAgent S) (G : PortGraph n) (v₀ : Fin n) {t : ℕ}
    (h : A.halt (A.run G v₀ t).2 = true) : ∀ k, A.run G v₀ (t + k) = A.run G v₀ t := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : A.step G (A.run G v₀ (t + k)) = A.run G v₀ t := by
      rw [ih]
      have h' : A.halt (A.run G v₀ t).2 = true := h
      simp [MooreAgent.step, h']
    have hrun : A.run G v₀ (t + (k + 1)) = A.step G (A.run G v₀ (t + k)) := by
      rw [show t + (k + 1) = (t + k) + 1 by omega]
      rfl
    rw [hrun, hstep]

/-- If the agent is not in a halting state and its exit port does not exist at the node it
occupies, it cannot move and stays there for ever. -/
lemma MooreAgent.run_stuck (A : MooreAgent S) (G : PortGraph n) (v₀ : Fin n) {t : ℕ}
    (hnh : ¬ A.IsHalt (A.run G v₀ t).2)
    (hport : G.port (A.run G v₀ t).1 (A.lambda (A.run G v₀ t).2) = none) :
    ∀ k, A.run G v₀ (t + k) = A.run G v₀ t := by
  intro k
  have hfalse : A.halt (A.run G v₀ t).2 = false := bool_ne_true_eq_false hnh
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : A.step G (A.run G v₀ (t + k)) = A.run G v₀ t := by
      rw [ih]
      simp [MooreAgent.step, hfalse, hport]
    have hrun : A.run G v₀ (t + (k + 1)) = A.step G (A.run G v₀ (t + k)) := by
      rw [show t + (k + 1) = (t + k) + 1 by omega]
      rfl
    rw [hrun, hstep]

/-- One step of the agent, when it is not in a halting state and its exit port exists. -/
lemma MooreAgent.step_of (A : MooreAgent S) (G : PortGraph n) (c : Fin n × S) (w : Fin n) (q : ℕ)
    (hnot : A.halt c.2 = false) (hport : G.port c.1 (A.lambda c.2) = some (w, q)) :
    A.step G c = (w, A.delta c.2 q (G.deg w)) := by
  simp [MooreAgent.step, hnot, hport]

/-- **Exploration with stop** (Section 1 of the report): from every start node the run reaches
a halting state, and every node of the graph is visited at or before the halting time. -/
def ExploresWithStop (A : MooreAgent S) (G : PortGraph n) : Prop :=
  ∀ v : Fin n, ∃ h : ℕ, A.halt (A.st G v h) = true ∧
    ∀ w : Fin n, ∃ t ≤ h, A.pos G v t = w

/-! ## The oriented `n`-cycle -/

/-- The successor of the node `i` in the cycle `0, 1, …, n - 1, 0, …`, as a number. -/
def finSuccVal (n : ℕ) (i : ℕ) : ℕ := if i + 1 < n then i + 1 else 0

/-- The predecessor of the node `i` in the cycle `0, 1, …, n - 1, 0, …`, as a number. -/
def finPredVal (n : ℕ) (i : ℕ) : ℕ := if i = 0 then n - 1 else i - 1

/-- The successor of `v` in the cycle `0, 1, …, n - 1, 0, …`. -/
def finSucc (n : ℕ) (v : Fin n) : Fin n :=
  ⟨finSuccVal n v.val, by
    have hv := v.isLt
    unfold finSuccVal
    split_ifs
    · omega
    · omega⟩

/-- The predecessor of `v` in the cycle `0, 1, …, n - 1, 0, …`. -/
def finPred (n : ℕ) (v : Fin n) : Fin n :=
  ⟨finPredVal n v.val, by
    have hv := v.isLt
    unfold finPredVal
    split_ifs
    · omega
    · omega⟩

lemma finSuccVal_predVal (n : ℕ) (i : ℕ) (hi : i < n) : finSuccVal n (finPredVal n i) = i := by
  unfold finSuccVal finPredVal
  by_cases h0 : i = 0
  · simp only [h0, ite_true]
    by_cases h1 : n - 1 + 1 < n
    · simp only [h1, ite_true]
      omega
    · simp only [h1, ite_false]
  · simp only [h0, ite_false]
    by_cases h1 : i - 1 + 1 < n
    · simp only [h1, ite_true]
      omega
    · simp only [h1, ite_false]
      omega

lemma finPredVal_succVal (n : ℕ) (i : ℕ) (hi : i < n) : finPredVal n (finSuccVal n i) = i := by
  unfold finSuccVal finPredVal
  by_cases h0 : i + 1 < n
  · simp only [h0, ite_true]
    by_cases h1 : i + 1 = 0
    · simp only [h1, ite_true]
      omega
    · simp only [h1, ite_false]
      omega
  · simp only [h0, ite_false]
    simp only [ite_true]
    omega

lemma finSucc_finPred (n : ℕ) (v : Fin n) : finSucc n (finPred n v) = v := by
  apply Fin.ext
  simp only [finSucc, finPred, Fin.val_mk]
  exact finSuccVal_predVal n v.val v.isLt

lemma finPred_finSucc (n : ℕ) (v : Fin n) : finPred n (finSucc n v) = v := by
  apply Fin.ext
  simp only [finSucc, finPred, Fin.val_mk]
  exact finPredVal_succVal n v.val v.isLt

lemma finSucc_ne_self (n : ℕ) (hn : 2 ≤ n) (v : Fin n) : finSucc n v ≠ v := by
  have hv : v.val < n := v.isLt
  intro hc
  have h1 := congrArg Fin.val hc
  simp only [finSucc, Fin.val_mk] at h1
  unfold finSuccVal at h1
  by_cases h0 : v.val + 1 < n
  · simp only [h0, ite_true] at h1
    omega
  · simp only [h0, ite_false] at h1
    omega

lemma finPred_ne_self (n : ℕ) (hn : 2 ≤ n) (v : Fin n) : finPred n v ≠ v := by
  have hv : v.val < n := v.isLt
  intro hc
  have h1 := congrArg Fin.val hc
  simp only [finPred, Fin.val_mk] at h1
  unfold finPredVal at h1
  by_cases h0 : v.val = 0
  · simp only [h0, ite_true] at h1
    omega
  · simp only [h0, ite_false] at h1
    omega

/-- The port map of the oriented `n`-cycle: at every node the port `0` leads clockwise and
the port `1` leads counter-clockwise. The port at the far end of the edge is `1 - p`, so a
node is entered by port `1` exactly when the agent left the previous node by port `0`, and
the other way round. -/
def orientedCyclePort (n : ℕ) (v : Fin n) (p : ℕ) : Option (Fin n × ℕ) :=
  if p = 0 then some (finSucc n v, 1) else if p = 1 then some (finPred n v, 0) else none

/-- The ports of the oriented cycle are `0` and `1`. -/
lemma orientedCyclePort_isSome (n : ℕ) {v : Fin n} {p : ℕ} :
    (orientedCyclePort n v p).isSome ↔ p < 2 := by
  by_cases h0 : p = 0
  · simp [orientedCyclePort, h0]
  · by_cases h1 : p = 1
    · simp [orientedCyclePort, h1]
    · simp [orientedCyclePort, h0, h1]
      omega

/-- The involution property of the port map of the oriented cycle. -/
lemma orientedCyclePort_inv (n : ℕ) (v : Fin n) (p : ℕ) (w : Fin n) (q : ℕ)
    (h : orientedCyclePort n v p = some (w, q)) :
    orientedCyclePort n w q = some (v, p) := by
  by_cases h0 : p = 0
  · have h' : orientedCyclePort n v p = some (finSucc n v, 1) := by
      simp [orientedCyclePort, h0]
    have h'' : (finSucc n v, 1) = (w, q) := Option.some.inj (h'.symm.trans h)
    injection h'' with h1 h2
    subst w
    subst q
    have h3 : orientedCyclePort n (finSucc n v) 1 = some (finPred n (finSucc n v), 0) := by
      simp [orientedCyclePort]
    rw [h3]
    rw [finPred_finSucc]
    simp [h0]
  · have hp2 : p < 2 := by
      have h2 : (orientedCyclePort n v p).isSome := by rw [h]; simp
      exact (orientedCyclePort_isSome n).mp h2
    have h1 : p = 1 := by omega
    have h' : orientedCyclePort n v p = some (finPred n v, 0) := by
      simp [orientedCyclePort, h1]
    have h'' : (finPred n v, 0) = (w, q) := Option.some.inj (h'.symm.trans h)
    injection h'' with h2 h3
    subst w
    subst q
    have h4 : orientedCyclePort n (finPred n v) 0 = some (finSucc n (finPred n v), 1) := by
      simp [orientedCyclePort]
    rw [h4]
    rw [finSucc_finPred]
    simp [h1]

/-- **The oriented `n`-cycle** (Section 4.1 of the report). -/
def orientedCycle (n : ℕ) : PortGraph n where
  deg := fun _ => 2
  port := orientedCyclePort n
  exists_port := by
    intro v p
    show (orientedCyclePort n v p).isSome ↔ p < 2
    exact orientedCyclePort_isSome n
  inv := by
    intro v p w q h
    show orientedCyclePort n w q = some (v, p)
    exact orientedCyclePort_inv n v p w q h

/-- In the oriented `n`-cycle, if the port `p` at `v` exists, it leads to a node of degree
`2` whose entry port is `1 - p`. -/
lemma orientedCycle_port_exists (n : ℕ) {v : Fin n} {p : ℕ}
    (hex : ∃ w q, (orientedCycle n).port v p = some (w, q)) :
    ∃ w q, (orientedCycle n).port v p = some (w, q) ∧ q = 1 - p ∧ (orientedCycle n).deg w = 2 := by
  rcases hex with ⟨w, q, h⟩
  have h' : orientedCyclePort n v p = some (w, q) := h
  have hp2 : p < 2 := by
    have h2 : (orientedCyclePort n v p).isSome := by rw [h']; simp
    exact (orientedCyclePort_isSome n).mp h2
  by_cases h0 : p = 0
  · have hport : orientedCyclePort n v p = some (finSucc n v, 1) := by
      simp [orientedCyclePort, h0]
    have h'' : (finSucc n v, 1) = (w, q) := Option.some.inj (hport.symm.trans h')
    injection h'' with h1 h2
    subst w
    subst q
    exact ⟨finSucc n v, 1, hport, by omega, rfl⟩
  · have h1 : p = 1 := by omega
    have hport : orientedCyclePort n v p = some (finPred n v, 0) := by
      simp [orientedCyclePort, h1]
    have h'' : (finPred n v, 0) = (w, q) := Option.some.inj (hport.symm.trans h')
    injection h'' with h2 h3
    subst w
    subst q
    exact ⟨finPred n v, 0, hport, by omega, rfl⟩

/-- The transition function of the agent on the oriented `n`-cycle: after leaving by the port
`lambda s` the agent enters the next node by the port `1 - lambda s`, in a node of degree
`2`, so its next state is `A.delta s (1 - A.lambda s) 2`. -/
def cycleNext (A : MooreAgent S) : S → S := fun s => A.delta s (1 - A.lambda s) 2

/-- The sequence of states of the agent on the oriented `n`-cycle, starting in the state `s₀`:
after `t` moves the agent is in the state `cycleNext A` applied `t` times to `s₀`. -/
def cycleStates (A : MooreAgent S) (s₀ : S) : ℕ → S
  | 0 => s₀
  | t + 1 => cycleNext A (cycleStates A s₀ t)

lemma cycleStates_zero (A : MooreAgent S) (s₀ : S) : cycleStates A s₀ 0 = s₀ := rfl

lemma cycleStates_succ (A : MooreAgent S) (s₀ : S) (t : ℕ) :
    cycleStates A s₀ (t + 1) = cycleNext A (cycleStates A s₀ t) := rfl

/-- After `a + m` moves the agent is in the state it reaches after `m` moves from the state
it had reached after `a` moves. -/
lemma cycleStates_add (A : MooreAgent S) (s₀ : S) (a m : ℕ) :
    cycleStates A s₀ (a + m) = cycleStates A (cycleStates A s₀ a) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1, cycleStates_succ, ih]
    rfl

/-- If the sequence of states repeats, it repeats with the same period later on. -/
lemma cycleStates_iterate (A : MooreAgent S) (s₀ : S) (a b m : ℕ)
    (h : cycleStates A s₀ a = cycleStates A s₀ b) :
    cycleStates A s₀ (a + m) = cycleStates A s₀ (b + m) := by
  rw [cycleStates_add, cycleStates_add]
  exact congrArg (fun x => cycleStates A x m) h

/-- **Theorem 1** (Section 4.1 of the report): if an agent with state type `S` explores with
stop the oriented `n`-cycle, then `n ≤ Fintype.card S`.

This is the counting argument of the report. On the oriented cycle the input the agent reads
after a move depends only on the port it just used, so the sequence of states is the same for
every start node; the states up to the halting time are distinct, and the agent visits at
most one node per state. Hence the agent needs at least `n` states, that is at least
`ceil (log2 n)` bits of memory, even though it may know `n` and the whole port labelling.

The hypothesis `3 ≤ n` is kept because the report states its Theorem 1 for `n ≥ 3`; the
proof does not use it, and the counting argument holds for every `n`. -/
theorem theorem1 {n : ℕ} (hn : 3 ≤ n) {S : Type} [Fintype S] (A : MooreAgent S)
    (hex : ExploresWithStop A (orientedCycle n)) : n ≤ Fintype.card S := by
  -- **Fact 1.** While the agent is not in a halting state it moves.
  have hmove : ∀ v t, ¬ A.IsHalt (A.run (orientedCycle n) v t).2 →
      ∃ w q, (orientedCycle n).port (A.run (orientedCycle n) v t).1
        (A.lambda (A.run (orientedCycle n) v t).2) = some (w, q) := by
    intro v t hnh
    by_contra hcon
    have hnone : (orientedCycle n).port (A.run (orientedCycle n) v t).1
        (A.lambda (A.run (orientedCycle n) v t).2) = none := by
      cases h : (orientedCycle n).port (A.run (orientedCycle n) v t).1
          (A.lambda (A.run (orientedCycle n) v t).2) with
      | none => rfl
      | some wq => exact (hcon ⟨wq.1, wq.2, h⟩).elim
    have hconst : ∀ m, t ≤ m → A.run (orientedCycle n) v m = A.run (orientedCycle n) v t := by
      intro m hm
      have hs := MooreAgent.run_stuck A (orientedCycle n) v hnh hnone (m - t)
      rwa [Nat.add_sub_of_le hm] at hs
    obtain ⟨h, hh⟩ := hex v
    have hhalt : A.IsHalt (A.run (orientedCycle n) v h).2 := hh.1
    by_cases hht : t ≤ h
    · have e := hconst h hht
      exact (hnh (by rw [← e]; exact hhalt)).elim
    · have hle : h ≤ t := by omega
      have hs := MooreAgent.run_stable A (orientedCycle n) v hhalt (t - h)
      have e : A.run (orientedCycle n) v t = A.run (orientedCycle n) v h := by
        rwa [Nat.add_sub_of_le hle] at hs
      exact (hnh (by rw [e]; exact hhalt)).elim
  -- The first time the agent is in a halting state, from the start node `v₀`.
  set v₀ : Fin n := ⟨0, by omega⟩ with hv₀
  have hexv0 : ∃ t, A.halt (A.run (orientedCycle n) v₀ t).2 = true := by
    obtain ⟨h, hh⟩ := hex v₀
    exact ⟨h, hh.1⟩
  haveI : DecidablePred fun t => A.halt (A.run (orientedCycle n) v₀ t).2 = true :=
    fun t => inferInstance
  set h := Nat.find hexv0 with hh
  have hspec : A.halt (A.run (orientedCycle n) v₀ h).2 = true := Nat.find_spec hexv0
  have hmin' : ∀ t < h, ¬ A.halt (A.run (orientedCycle n) v₀ t).2 = true := by
    intro t ht hcon
    exact (Nat.find_min hexv0 ht) hcon
  -- **Fact 2.** Up to the first halting time, the states of the run are the states of the
  -- cycle sequence `cycleStates`.
  have hstates : ∀ t ≤ h, (A.run (orientedCycle n) v₀ t).2 = cycleStates A A.init t := by
    intro t
    induction t with
    | zero =>
      intro ht
      simp [MooreAgent.run]
      exact cycleStates_zero A A.init
    | succ t ih =>
      intro ht
      have hnh : ¬ A.IsHalt (A.run (orientedCycle n) v₀ t).2 := by
        intro hcon
        exact (hmin' t (by omega)) hcon
      obtain ⟨w, q, hport⟩ := hmove v₀ t hnh
      obtain ⟨w', q', hport', hq, hdeg⟩ := orientedCycle_port_exists n ⟨w, q, hport⟩
      have hstep : A.step (orientedCycle n) (A.run (orientedCycle n) v₀ t) =
          (w', A.delta (A.run (orientedCycle n) v₀ t).2
            (1 - A.lambda (A.run (orientedCycle n) v₀ t).2) 2) := by
        have hfalse : A.halt (A.run (orientedCycle n) v₀ t).2 = false :=
          bool_ne_true_eq_false hnh
        simp [MooreAgent.step, hfalse, hport', hq, hdeg]
      have hrun : A.run (orientedCycle n) v₀ (t + 1)
          = A.step (orientedCycle n) (A.run (orientedCycle n) v₀ t) := rfl
      rw [hrun, hstep]
      have ih' : A.lambda (A.run (orientedCycle n) v₀ t).2
          = A.lambda (cycleStates A A.init t) := by rw [ih (by omega)]
      rw [ih', ih (by omega)]
      exact (cycleStates_succ A A.init t).symm
  -- **Fact 3.** The states `cycleStates A A.init 0, …, cycleStates A A.init h` are distinct.
  have hdistinct : ∀ i j, i < j → j ≤ h → cycleStates A A.init i ≠ cycleStates A A.init j := by
    intro i j hij hj hEq
    have hper : ∀ k, j ≤ k → cycleStates A A.init (k - (j - i)) = cycleStates A A.init k := by
      intro k hk
      have h1 := cycleStates_iterate A A.init i j (k - j) hEq
      rw [show j + (k - j) = k by omega] at h1
      rwa [show i + (k - j) = k - (j - i) by omega] at h1
    have hle : h - (j - i) ≤ h := by omega
    have hhalt' : A.halt (A.run (orientedCycle n) v₀ (h - (j - i))).2 = true := by
      have heq : (A.run (orientedCycle n) v₀ (h - (j - i))).2
          = (A.run (orientedCycle n) v₀ h).2 := by
        rw [hstates (h - (j - i)) hle]
        rw [hper h (by omega)]
        rw [hstates h le_rfl]
      rw [heq]
      exact hspec
    exact absurd hhalt' (hmin' (h - (j - i)) (by omega))
  have hinj : Function.Injective (fun t : Fin (h + 1) => cycleStates A A.init t) := by
    intro a b hab
    by_cases hlt : a.val < b.val
    · exact False.elim (absurd hab (hdistinct a.val b.val hlt (by omega)))
    · by_cases hgt : b.val < a.val
      · exact False.elim (absurd hab (hdistinct b.val a.val hgt (by omega)).symm)
      · exact Fin.ext (by omega)
  have hcard : h + 1 ≤ Fintype.card S := by
    have h := Fintype.card_le_of_injective (fun t : Fin (h + 1) => cycleStates A A.init t) hinj
    rw [Fintype.card_fin] at h
    exact h
  -- The agent visits at most `h + 1` nodes, and it must visit all `n` of them.
  obtain ⟨hvis, hvis_halt, hall⟩ := hex v₀
  have hstable : ∀ t, h ≤ t → A.run (orientedCycle n) v₀ t = A.run (orientedCycle n) v₀ h := by
    intro t ht
    have hs := MooreAgent.run_stable A (orientedCycle n) v₀ hspec (t - h)
    rwa [Nat.add_sub_of_le ht] at hs
  set P : Finset (Fin n) := (Finset.range (h + 1)).image (A.pos (orientedCycle n) v₀) with hP
  have hmem : ∀ w : Fin n, w ∈ P := by
    intro w
    obtain ⟨t, ht, hpos⟩ := hall w
    by_cases hle : t ≤ h
    · refine Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
      exact hpos
    · have e : A.run (orientedCycle n) v₀ t = A.run (orientedCycle n) v₀ h := hstable t (by omega)
      have e' : (A.run (orientedCycle n) v₀ t).1 = (A.run (orientedCycle n) v₀ h).1 :=
        congrArg Prod.fst e
      refine Finset.mem_image.mpr ⟨h, Finset.mem_range.mpr (by omega), ?_⟩
      show (A.run (orientedCycle n) v₀ h).1 = w
      rw [← e']
      exact hpos
  have hcardP : P.card ≤ h + 1 := by
    have h := Finset.card_image_le (s := Finset.range (h + 1)) (f := A.pos (orientedCycle n) v₀)
    rw [Finset.card_range] at h
    exact h
  have hcardV : (Finset.univ : Finset (Fin n)).card ≤ P.card :=
    Finset.card_le_card (fun w _ => hmem w)
  have huniv : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  omega

/-- **The lower bound in bits.** If the state set of the agent has at most `2 ^ b` elements,
then exploring the oriented `n`-cycle with stop needs at least `Nat.clog 2 n` bits of
memory: the agent needs at least `n` states (Theorem 1) and `n` states need
`Nat.clog 2 n` bits. -/
theorem bits_lower_bound {n b : ℕ} {S : Type} [Fintype S] (A : MooreAgent S) (hn : 3 ≤ n)
    (hb : Fintype.card S ≤ 2 ^ b) (hex : ExploresWithStop A (orientedCycle n)) :
    Nat.clog 2 n ≤ b := by
  have h1 : n ≤ Fintype.card S := theorem1 hn A hex
  have h2 : n ≤ 2 ^ b := le_trans h1 hb
  exact (Nat.clog_le_iff_le_pow (b := 2) (by omega) (x := n) (y := b)).mpr h2

/-! ## The matching upper bound on cycles (Section 4.1 of the report) -/

/-- The `t`-th successor of `v` in the cycle `0, 1, …, n - 1, 0, …`. -/
def finSuccN (n : ℕ) : ℕ → Fin n → Fin n
  | 0, v => v
  | t + 1, v => finSucc n (finSuccN n t v)

/-- The natural map from the nodes of the cycle to `ZMod n`. -/
def finZMod (n : ℕ) (v : Fin n) : ZMod n := (v.val : ZMod n)

/-- The image of a node of the cycle in `ZMod n` is its number. -/
lemma finZMod_val (n : ℕ) (v : Fin n) : (finZMod n v).val = v.val := by
  simp [finZMod, Nat.mod_eq_of_lt v.isLt]

/-- Two nodes of the cycle with the same image in `ZMod n` are the same node. -/
lemma finZMod_injective (n : ℕ) (_hn : 1 ≤ n) : Function.Injective (finZMod n) := by
  intro a b hab
  have hv : (finZMod n a).val = (finZMod n b).val := congrArg ZMod.val hab
  have hv' : a.val = b.val := by
    rw [finZMod_val, finZMod_val] at hv
    exact hv
  exact Fin.ext hv'

/-- Two numbers below `n` with the same image in `ZMod n` are equal. -/
lemma finZMod_nat_injective (n : ℕ) (_hn : 1 ≤ n) {t t' : ℕ} (ht : t < n) (ht' : t' < n)
    (h : (t : ZMod n) = (t' : ZMod n)) : t = t' := by
  have hv : ((t : ℕ) : ZMod n).val = ((t' : ℕ) : ZMod n).val := congrArg ZMod.val h
  simpa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] using hv

/-- The successor of `v` in the cycle is the successor of `v` in `ZMod n`. -/
lemma finZMod_succ (n : ℕ) (v : Fin n) :
    finZMod n (finSucc n v) = finZMod n v + 1 := by
  have hv := v.isLt
  by_cases h : v.val + 1 < n
  · have h1 : (finSucc n v).val = v.val + 1 := by simp [finSucc, finSuccVal, h]
    simp only [finZMod]
    rw [h1]
    simp [Nat.cast_add, Nat.cast_one]
  · have hn1 : v.val + 1 = n := by omega
    have h5 : (v.val : ZMod n) + 1 = ((v.val + 1 : ℕ) : ZMod n) := by
      simp [Nat.cast_add, Nat.cast_one]
    have h4 : ((v.val + 1 : ℕ) : ZMod n) = 0 := by
      rw [hn1]
      exact (ZMod.val_eq_zero (n : ℕ)).mp (by simp)
    simp only [finZMod]
    rw [h5, h4]
    have h1 : (finSucc n v).val = 0 := by simp [finSucc, finSuccVal, h]
    rw [h1]
    simp

/-- The `t`-th successor of `v` in the cycle is the `t`-th successor of `v` in `ZMod n`. -/
lemma finZMod_succN (n : ℕ) (t : ℕ) (v : Fin n) :
    finZMod n (finSuccN n t v) = finZMod n v + t := by
  induction t with
  | zero => simp [finSuccN]
  | succ t ih =>
    have h1 : finSuccN n (t + 1) v = finSucc n (finSuccN n t v) := rfl
    rw [h1, finZMod_succ, ih]
    simp [Nat.cast_succ, add_assoc]

/-- The `t`-th successors of `v`, for `t < n`, are distinct nodes. -/
lemma finSuccN_injective (n : ℕ) (hn : 1 ≤ n) (v : Fin n) (t t' : ℕ) (ht : t < n) (ht' : t' < n)
    (h : finSuccN n t v = finSuccN n t' v) : t = t' := by
  have hz : finZMod n (finSuccN n t v) = finZMod n (finSuccN n t' v) := by rw [h]
  rw [finZMod_succN, finZMod_succN] at hz
  have hz' : ((t : ℕ) : ZMod n) = ((t' : ℕ) : ZMod n) := add_left_cancel hz
  exact finZMod_nat_injective n hn ht ht' hz'

/-- The agent that walks clockwise around the oriented `n`-cycle, counting its moves: it
leaves every node by the port `0` (which leads clockwise) and halts after `n - 1` moves,
having visited all `n` nodes. It has exactly `n` states. -/
def clockwiseAgent (n : ℕ) (hn : 1 ≤ n) : MooreAgent (Fin n) where
  init := ⟨0, by omega⟩
  lambda := fun _ => 0
  delta := fun s p d =>
    if p = 1 ∧ d = 2 then
      ⟨(s.val + 1) % n, Nat.mod_lt _ (by
        have h1 : s.val < n := s.isLt
        have h2 : 0 ≤ s.val := Nat.zero_le _
        omega)⟩
    else s
  halt := fun s => s.val == n - 1

/-- The run of the clockwise agent on the oriented `n`-cycle: after `t` moves (for
`t ≤ n - 1`) the agent is at the `t`-th successor of the start node and its state is `t`. -/
lemma clockwiseAgent_run (n : ℕ) (hn : 1 ≤ n) (v₀ : Fin n) (t : ℕ) (ht : t ≤ n - 1) :
    (clockwiseAgent n hn).run (orientedCycle n) v₀ t = (finSuccN n t v₀, ⟨t, by omega⟩) := by
  induction t with
  | zero =>
    simp [MooreAgent.run, finSuccN, clockwiseAgent]
  | succ t ih =>
    have hle : t ≤ n - 2 := by omega
    have hnot : (clockwiseAgent n hn).halt ⟨t, by omega⟩ = false := by
      simp [clockwiseAgent]
      omega
    have hstep : (clockwiseAgent n hn).step (orientedCycle n)
        (finSuccN n t v₀, ⟨t, by omega⟩) = (finSucc n (finSuccN n t v₀), ⟨t + 1, by omega⟩) := by
      have hlam : (clockwiseAgent n hn).lambda ⟨t, by omega⟩ = 0 := rfl
      have hport : (orientedCycle n).port (finSuccN n t v₀) 0
          = some (finSucc n (finSuccN n t v₀), 1) := by
        show orientedCyclePort n (finSuccN n t v₀) 0 = some (finSucc n (finSuccN n t v₀), 1)
        simp [orientedCyclePort]
      have hlt : t + 1 < n := by omega
      have hdelta : (clockwiseAgent n hn).delta (finSuccN n t v₀, ⟨t, by omega⟩).2 1 2
          = ⟨t + 1, by omega⟩ := by
        show (clockwiseAgent n hn).delta ⟨t, by omega⟩ 1 2 = ⟨t + 1, by omega⟩
        simp only [clockwiseAgent]
        split_ifs with h
        · apply Fin.ext
          simp [Nat.mod_eq_of_lt hlt]
        · simp at h
      rw [MooreAgent.step_of _ _ _ _ _ hnot hport]
      show (finSucc n (finSuccN n t v₀), (clockwiseAgent n hn).delta ⟨t, by omega⟩ 1 2)
        = (finSucc n (finSuccN n t v₀), ⟨t + 1, by omega⟩)
      rw [hdelta]
    have hrun : (clockwiseAgent n hn).run (orientedCycle n) v₀ (t + 1)
        = (clockwiseAgent n hn).step (orientedCycle n)
            ((clockwiseAgent n hn).run (orientedCycle n) v₀ t) :=
      rfl
    rw [hrun]
    rw [ih (by omega)]
    rw [hstep]
    rfl

/-- **The matching upper bound.** The clockwise agent, which has exactly `n` states, explores
with stop the oriented `n`-cycle. Together with `theorem1` this is tight: the oriented
`n`-cycle is explored with stop by an agent with `n` states, and by no agent with fewer. -/
theorem orientedCycle_explored (n : ℕ) (hn : 3 ≤ n) :
    ExploresWithStop (clockwiseAgent n (by omega)) (orientedCycle n) := by
  intro v₀
  refine ⟨n - 1, ?_, ?_⟩
  · have hrun := clockwiseAgent_run n (by omega) v₀ (n - 1) (by omega)
    show (clockwiseAgent n (by omega)).halt
        ((clockwiseAgent n (by omega)).run (orientedCycle n) v₀ (n - 1)).2 = true
    rw [hrun]
    simp [clockwiseAgent]
  · -- the agent visits all `n` nodes
    have hinj : Function.Injective (fun t : Fin n => finSuccN n t v₀) := by
      intro t t' h
      apply Fin.ext
      exact finSuccN_injective n (by omega) v₀ t.val t'.val (by omega) (by omega) h
    have hsurj : Function.Surjective (fun t : Fin n => finSuccN n t v₀) :=
      (Finite.injective_iff_surjective_of_equiv (Equiv.refl (Fin n))).mp hinj
    intro w
    obtain ⟨t, ht⟩ := hsurj w
    refine ⟨t.val, ?_, ?_⟩
    · have hmem := t.isLt
      omega
    · have hrun := clockwiseAgent_run n (by omega) v₀ t.val (by omega)
      show ((clockwiseAgent n (by omega)).run (orientedCycle n) v₀ t.val).1 = w
      rw [hrun]
      show finSuccN n t.val v₀ = w
      exact ht

end MobilityMatters.Theorems.ExplorationKnownN
