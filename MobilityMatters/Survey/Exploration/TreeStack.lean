module

public import MobilityMatters.Survey.Exploration.ChooseNext
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# A register-based candidate for terminating tree traversal

The register encodes a stack of parent-entry ports.  The root is represented by an
empty stack.  At a non-root node, the next port is the successor of the arrival
port in cyclic order; taking the parent port pops the stack, and taking any other
port pushes the entry port at the destination.  At the root the ports are tried
in increasing order, and the program enters a permanent stop state after the last.

This file establishes the stack operations and the individual control cases.  It
DOES NOT prove that the program solves either generated tree model, a bound on its
register, or any survey obligation.  In particular, the pairing encoding below is
chosen for executable reversibility, not for the O(depth * log Δ) storage bound:
iterated pairing can consume more space.  Fair asynchronous execution, the tree
path invariant, complete coverage, and a suitable efficient encoding are still to
be proved.
-/

namespace MobilityMatters.Survey.Exploration.TreeStack

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- Zero represents the empty stack; a nonempty stack is a paired port and tail. -/
def push (port tail : ℕ) : ℕ := Nat.pair port tail + 1

/-- The most recent saved port of a stack register: decodes `stack - 1` with `Nat.unpair` and returns the first component. Only meaningful for nonzero `stack`; for `0` it returns `0` by truncated subtraction. -/
def top (stack : ℕ) : ℕ := (Nat.unpair (stack - 1)).1

/-- The stack register with its top port removed: the second component of `Nat.unpair (stack - 1)`. Only meaningful for nonzero `stack`. -/
def pop (stack : ℕ) : ℕ := (Nat.unpair (stack - 1)).2

/-- A pushed stack is never the zero register, so the empty (root) stack is distinguishable from any nonempty stack. -/
@[simp] theorem push_ne_zero (port tail : ℕ) : push port tail ≠ 0 := by
  simp [push]

/-- Reading the top of `push port tail` returns the pushed `port`, whatever the tail. -/
@[simp] theorem top_push (port tail : ℕ) : top (push port tail) = port := by
  simp [top, push, Nat.unpair_pair]

/-- Popping `push port tail` returns the original `tail`, so `pop` undoes `push`. -/
@[simp] theorem pop_push (port tail : ℕ) : pop (push port tail) = tail := by
  simp [pop, push, Nat.unpair_pair]

/-- Every nonzero register is a uniquely recoverable nonempty stack. -/
theorem push_top_pop {stack : ℕ} (h : stack ≠ 0) :
    push (top stack) (pop stack) = stack := by
  simp only [push, top, pop, Nat.pair_unpair]
  omega

/-- Pairing is reversible but expensive: even pushing a zero onto a positive
stack squares its code.  This is why no linear-in-depth space claim is made. -/
theorem push_zero_positive (stack : ℕ) (h : 0 < stack) :
    push 0 stack = stack * stack + 1 := by
  simp [push, Nat.pair, h]

/-- The next port at the root. `none` is the initial arrival; unlike the
non-root rule, this does not wrap after the last root port. -/
def rootPort {D : ℕ} (entry : Option (Fin D)) : ℕ :=
  match entry with
  | none => 0
  | some p => p.val + 1

/-- One decision.  The arrival map is supplied in the view and gives the port at
the other endpoint of the chosen edge.  `none` means enter the stop state. -/
def decideMove {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (arrival : Fin D → Fin D) (stack : ℕ) : Option (Fin D) × ℕ :=
  if stack = 0 then
    if h : rootPort entry < degree ∧ rootPort entry < D then
      let p : Fin D := ⟨rootPort entry, h.2⟩
      (some p, push (arrival p).val stack)
    else (none, stack)
  else
    let q := MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree
    if h : q < degree ∧ q < D then
      let p : Fin D := ⟨q, h.2⟩
      if q = top stack then (some p, pop stack)
      else (some p, push (arrival p).val stack)
    else (none, stack)

/-- At the root, a valid next port is taken and the child's entry port is saved. -/
theorem decide_root_move {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (arrival : Fin D → Fin D) (h : rootPort entry < degree ∧ rootPort entry < D) :
    decideMove entry degree arrival 0 =
      (some ⟨rootPort entry, h.2⟩, push (arrival ⟨rootPort entry, h.2⟩).val 0) := by
  simp [decideMove, h]

/-- After the root's last port (or at an isolated root), the program stops. -/
theorem decide_root_done {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (arrival : Fin D → Fin D) (h : ¬ (rootPort entry < degree ∧ rootPort entry < D)) :
    decideMove entry degree arrival 0 = (none, 0) := by
  simp [decideMove, h]

/-- The successor is the parent port: walk back and remove the parent entry. -/
theorem decide_parent {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (arrival : Fin D → Fin D) (port tail : ℕ)
    (h : MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree < degree ∧
      MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree < D)
    (hp : MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree = port) :
    decideMove entry degree arrival (push port tail) =
      (some ⟨MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree, h.2⟩, tail) := by
  have hport : port < degree ∧ port < D := hp ▸ h
  simp [decideMove, h, hp, hport]

/-- A non-parent successor enters a child and saves its entry port. -/
theorem decide_child {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (arrival : Fin D → Fin D) (port tail : ℕ)
    (h : MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree < degree ∧
      MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree < D)
    (hp : MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree ≠ port) :
    decideMove entry degree arrival (push port tail) =
      (some ⟨MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree, h.2⟩,
        push (arrival ⟨MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree, h.2⟩).val
          (push port tail)) := by
  simp [decideMove, h, hp]

/-- Every move chosen by the control rule uses a valid port at the node. -/
theorem decide_port_valid {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (arrival : Fin D → Fin D) (stack r : ℕ) (p : Fin D)
    (hm : decideMove entry degree arrival stack = (some p, r)) : p.val < degree := by
  unfold decideMove at hm
  split at hm
  · split at hm
    · rename_i h
      cases hm
      exact h.1
    · simp at hm
  · dsimp only at hm
    split at hm
    · rename_i h
      split at hm <;> cases hm <;> exact h.1
    · simp at hm

/-- Away from the root, each move uses the CHOOSE-NEXT port. -/
theorem decide_nonroot_next {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (arrival : Fin D → Fin D) (stack r : ℕ) (p : Fin D) (hs : stack ≠ 0)
    (hm : decideMove entry degree arrival stack = (some p, r)) :
    p.val = MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree := by
  unfold decideMove at hm
  simp only [hs, ↓reduceDIte, ↓reduceIte] at hm
  split at hm
  · split at hm <;> cases hm <;> rfl
  · simp at hm

/-- On a positive-degree node CHOOSE-NEXT always names a valid port. -/
theorem cnPort_valid {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (hdegree : 0 < degree) :
    MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree < degree := by
  cases entry with
  | none => exact hdegree
  | some p => exact Nat.mod_lt _ hdegree

/-- At a non-root node of positive degree the program does not stop. -/
theorem decide_nonroot_moves {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (arrival : Fin D → Fin D) (stack : ℕ) (hs : stack ≠ 0)
    (hdegree : 0 < degree) (hbound : degree ≤ D) :
    ∃ p r, decideMove entry degree arrival stack = (some p, r) := by
  have h : MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree < degree ∧
      MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree < D :=
    ⟨cnPort_valid entry degree hdegree, lt_of_lt_of_le (cnPort_valid entry degree hdegree) hbound⟩
  by_cases hp : MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree = top stack
  · have ht : top stack < degree ∧ top stack < D := hp ▸ h
    exact ⟨⟨_, h.2⟩, pop stack, by simp [decideMove, hs, hp, ht]⟩
  · exact ⟨⟨_, h.2⟩, push (arrival ⟨_, h.2⟩).val stack,
      by simp [decideMove, hs, h, hp]⟩

/-- Before the root's ports are exhausted, its increasing port order agrees with
CHOOSE-NEXT; the only difference is that the root stops instead of wrapping. -/
theorem rootPort_eq_cnPort {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (h : rootPort entry < degree) :
    rootPort entry = MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree := by
  cases entry with
  | none => rfl
  | some p =>
    simp only [rootPort, MobilityMatters.Survey.Exploration.ChooseNext.cnPort] at h ⊢
    exact (Nat.mod_eq_of_lt h).symm

/-- Before it stops, the candidate follows CHOOSE-NEXT at every node. -/
theorem decide_next {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (arrival : Fin D → Fin D) (stack r : ℕ) (p : Fin D)
    (hm : decideMove entry degree arrival stack = (some p, r)) :
    p.val = MobilityMatters.Survey.Exploration.ChooseNext.cnPort entry degree := by
  by_cases hs : stack = 0
  · subst stack
    by_cases h : rootPort entry < degree ∧ rootPort entry < D
    · rw [decide_root_move entry degree arrival h] at hm
      cases hm
      exact rootPort_eq_cnPort entry degree h.1
    · rw [decide_root_done entry degree arrival h] at hm
      simp at hm
  · exact decide_nonroot_next entry degree arrival stack r p hs hm

/-- One uniform agent with a measured natural-number register.  State zero is
running and state one is permanently stopped. -/
def stackProgram : GraphAgentProgram where
  agents := 1
  hagents := le_rfl
  states := 2
  hstates := by decide
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, 0⟩
  compute := fun _ state snap =>
    if state = 1 then (1, snap.own, .stay)
    else
      match decideMove snap.entry snap.degree snap.arrival snap.own.reg with
      | (none, _) => (1, snap.own, .stay)
      | (some p, r) =>
          (0, ⟨⟨some (snap.arrival p), 0⟩, snap.own.label, r⟩, .leave p)

/-- The graph-agent algorithm built from `stackProgram`: a single uniform agent whose output map is the constant, all-`none` trivial output. It packages the control program only; no correctness claim is attached to it. -/
def stackAlgorithm : GraphAgentAlgorithm where
  program := stackProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program uses only its own view, so it is admissible for silent agents.  (Task 90: the
legacy `stackProgram.Admissible axes`, unfolded.) -/
theorem stack_admissible (axes : GraphAgentAxes) :
    axes.communication = .none → stackProgram.Silent :=
  fun _ _ _ _ => rfl

/-- The stop control state never commands another move. -/
theorem stack_stopped (D : ℕ)
    (snap : AgentSnap (Fin stackProgram.agents) (stackProgram.Mem D) (Fin D) ℕ ℕ) :
    stackProgram.compute D (⟨1, by decide⟩ : Fin stackProgram.states) snap =
      (⟨1, by decide⟩, snap.own, .stay) := by
  simp [stackProgram]

end MobilityMatters.Survey.Exploration.TreeStack
