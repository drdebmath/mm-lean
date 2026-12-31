module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# The walks of a port list and their retraces, shared by the rendezvous walkers

`LabelledArbitrary.lean` (the enumerating walk `wStep` and the block walk `lStep`) and
`DelayRowsWalk.lean` (the delayed solo run `dStep`) read a list of natural numbers as a walk
in a port graph, push the arrival ports on a stack and retrace it. These declarations
depend on the port graph only, so they live here once.

| Source | Lean name | Status |
| --- | --- | --- |
| `Denumerable (List ℕ)` coding | `portList`, `portList_encode` | DEFINED, PROVED |
| the move of an action | `actMove` | DEFINED |
| the walk of a port list | `follow`, `follow_append`, `follow_single`, `exists_follow` | DEFINED, PROVED |
| the stack of a forward walk | `fwdStack`, `fwdStack_length` | DEFINED, PROVED |
| the walk back | `retrace`, `retrace_append`, `retrace_fwd`, `retrace_zeros` | DEFINED, PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.RetraceWalk
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound

/-- The list of ports of the block `j`: the `j`-th list of natural numbers. -/
def portList (j : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) j

/-- `portList` inverts `Encodable.encode`: for every list `ℓ : List ℕ`, the
list stored at index `Encodable.encode ℓ` is `ℓ` itself. -/
theorem portList_encode (ℓ : List ℕ) : portList (Encodable.encode ℓ) = ℓ :=
  Denumerable.ofNat_encode ℓ

section walker

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- Where an action takes the agent: leaving through a port the node does not have
(`p.val ≥ G.degree u`) is a stay, as in the engine (`AgentsRound.move_leave_invalid`). -/
def actMove (u : V) : AgentAct (Fin D) → V
  | .leave p => if p.val < G.degree u then G.nbr u p else u
  | .stay => u
  | .terminate => u

/-- The node a list of ports leads to. -/
def follow : V → List ℕ → V
  | u, [] => u
  | u, p :: ℓ =>
    if h : p % G.degree u < G.degree u ∧ p % G.degree u < D then
      follow (G.nbr u ⟨p % G.degree u, h.2⟩) ℓ
    else follow u ℓ

/-- The stack the forward part of a walking block leaves. -/
def fwdStack : V → List ℕ → List ℕ
  | _, [] => []
  | u, p :: ℓ =>
    if h : p % G.degree u < G.degree u ∧ p % G.degree u < D then
      fwdStack (G.nbr u ⟨p % G.degree u, h.2⟩) ℓ ++ [(G.rev u ⟨p % G.degree u, h.2⟩).val + 1]
    else fwdStack u ℓ ++ [0]

/-- The node a stack leads back to. -/
def retrace : V → List ℕ → V
  | x, [] => x
  | x, 0 :: st => retrace x st
  | x, (r + 1) :: st =>
    if h : r < D ∧ r < G.degree x then retrace (G.nbr x ⟨r, h.1⟩) st else retrace x st

/-- Retracing a concatenated stack is retracing its parts in order:
retracing `A ++ B` from `x` is retracing `B` from `retrace G x A`. -/
theorem retrace_append : ∀ (x : V) (A B : List ℕ),
    retrace G x (A ++ B) = retrace G (retrace G x A) B
  | x, [], B => rfl
  | x, 0 :: A, B => by rw [List.cons_append, retrace, retrace, retrace_append x A B]
  | x, (r + 1) :: A, B => by
    rw [List.cons_append, retrace, retrace]
    split_ifs <;> exact retrace_append _ A B

/-- Retracing the stack left by the forward part of a block returns to
its start: `retrace G (follow G u ℓ) (fwdStack G u ℓ) = u`. -/
theorem retrace_fwd : ∀ (ℓ : List ℕ) (u : V), retrace G (follow G u ℓ) (fwdStack G u ℓ) = u
  | [], u => rfl
  | p :: ℓ, u => by
    rw [follow, fwdStack]
    by_cases h : p % G.degree u < G.degree u ∧ p % G.degree u < D
    · rw [dite_eq_left h, dite_eq_left h, retrace_append, retrace_fwd ℓ, retrace,
        dite_eq_left ⟨Fin.isLt _, G.rev_valid u _ h.1⟩, retrace]
      exact G.rev_spec u _ h.1
    · rw [dite_eq_right h, dite_eq_right h, retrace_append, retrace_fwd ℓ, retrace, retrace]

/-- A stack of `n` zeros retraces nowhere: `0` entries are stays, so
`retrace G x (List.replicate n 0) = x`. -/
theorem retrace_zeros (x : V) : ∀ n, retrace G x (List.replicate n 0) = x
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, retrace, retrace_zeros x n]

/-- The forward stack has one entry per port: `(fwdStack G u ℓ).length
= ℓ.length`. -/
theorem fwdStack_length : ∀ (u : V) (ℓ : List ℕ), (fwdStack G u ℓ).length = ℓ.length
  | _, [] => rfl
  | u, p :: ℓ => by
    rw [fwdStack]
    split_ifs <;> simp [fwdStack_length _ ℓ]

/-- Following a concatenated port list is following its parts in order:
`follow G u (ℓ ++ m) = follow G (follow G u ℓ) m`. -/
theorem follow_append : ∀ (u : V) (ℓ m : List ℕ),
    follow G u (ℓ ++ m) = follow G (follow G u ℓ) m
  | u, [], m => rfl
  | u, p :: ℓ, m => by
    rw [List.cons_append, follow, follow]
    split_ifs <;> exact follow_append _ ℓ m

/-- A single valid port leads to its neighbour: with
`hp : p.val < G.degree u`, `follow G u [p.val] = G.nbr u p`. -/
theorem follow_single (u : V) (p : Fin D) (hp : p.val < G.degree u) :
    follow G u [p.val] = G.nbr u p := by
  have hm : p.val % G.degree u = p.val := Nat.mod_eq_of_lt hp
  have h : p.val % G.degree u < G.degree u ∧ p.val % G.degree u < D := by
    rw [hm]; exact ⟨hp, p.isLt⟩
  rw [follow, dite_eq_left h, follow]
  congr 1
  exact Fin.ext hm

/-- **In a connected graph every node is where some list of ports leads.** -/
theorem exists_follow (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (s v : V) : ∃ ℓ, follow G s ℓ = v := by
  have hstep : ∀ a b, H.Adj a b → (∃ ℓ, follow G s ℓ = a) → ∃ ℓ, follow G s ℓ = b := by
    rintro a b hab ⟨ℓ, hℓ⟩
    obtain ⟨p, hp, hpb⟩ := (compat a b).1 hab
    exact ⟨ℓ ++ [p.val], by rw [follow_append, hℓ, follow_single G a p hp, hpb]⟩
  have hwalk : ∀ a b (w : H.Walk a b), (∃ ℓ, follow G s ℓ = a) → ∃ ℓ, follow G s ℓ = b := by
    intro a b w
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun h => ih (hstep _ _ hadj h)
  obtain ⟨wk⟩ := hconn.preconnected s v
  exact hwalk _ _ wk ⟨[], rfl⟩

end walker

end MobilityMatters.Survey.Rendezvous.RetraceWalk

namespace MobilityMatters.Survey.Rendezvous.DelayRows

export MobilityMatters.Survey.Rendezvous.RetraceWalk
  (portList portList_encode actMove follow fwdStack retrace retrace_append retrace_fwd retrace_zeros fwdStack_length follow_append follow_single exists_follow)

end MobilityMatters.Survey.Rendezvous.DelayRows
