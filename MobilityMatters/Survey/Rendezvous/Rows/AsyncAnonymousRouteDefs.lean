module

public import MobilityMatters.Survey.Rendezvous.Goal

@[expose] public section

/-!
# Route strategies of anonymous silent agents (definitions)

STUB of a piece of hub task #2390 ([Guilbault2011Asynchronous] Thm 1 sufficiency at
`model_async_anonymous`). Statements fixed by the stub.

| Source | Lean name | Status |
|---|---|---|
| counter of atomic moves (0 or 1 per round) is monotone | `Steps.monotone` | PROVED |
| fair progress counter takes every value (discrete intermediate value) | `Progress.exists_eq` | PROVED |
| D1 meeting (same node or swap) is symmetric in the agents | `MeetAt.symm` | PROVED |

These are auxiliary facts of the route of [Guilbault2011Asynchronous] Thm 1 sufficiency (hub
task #2390); no survey row is stated here.
-/

namespace MobilityMatters.Survey.Rendezvous.AsyncAnonymousRoutes

open MobilityMatters.Graphs.AgentsRound (PortGraph)

variable {V : Type*} {D : ℕ}

/-- A **route strategy** of an anonymous, silent agent: the port to take next, as a function of
the history of what the agent has seen, the list of pairs `(degree, entry port)` of the nodes it
stood on, oldest first (entry port `0` at the start).  The port is read modulo the degree. -/
def Strategy : Type := List (ℕ × ℕ) → ℕ

/-- The port `p` read modulo the degree of `x`, when `x` has a port. -/
def portAt (G : PortGraph V D) (x : V) (p : ℕ) : Option (Fin D) :=
  if h : 0 < G.degree x then
    some ⟨p % G.degree x, lt_of_lt_of_le (Nat.mod_lt p h) (G.degree_le x)⟩
  else none

/-- One move from `x` by the port `p` (modulo the degree): the node reached and the port by which
it is entered; a node without ports is kept, with entry port `0`. -/
def stepNode (G : PortGraph V D) (x : V) (p : ℕ) : V × ℕ :=
  match portAt G x p with
  | some q => (G.nbr x q, (G.rev x q).val)
  | none => (x, 0)

/-- The **solo run** of the strategy from `u`: the node after `k` moves, and the history of the
`k + 1` observations `(degree, entry port)` made on the way. -/
def soloRun (G : PortGraph V D) (σ : Strategy) (u : V) : ℕ → V × List (ℕ × ℕ)
  | 0 => (u, [(G.degree u, 0)])
  | k + 1 =>
    let r := soloRun G σ u k
    let y := stepNode G r.1 (σ r.2)
    (y.1, r.2 ++ [(G.degree y.1, y.2)])

/-- The node of the solo run after `k` moves. -/
def soloPos (G : PortGraph V D) (σ : Strategy) (u : V) (k : ℕ) : V := (soloRun G σ u k).1

/-- A counter of atomic moves: it grows by `0` or `1` in every round. -/
def Steps (f : ℕ → ℕ) : Prop := ∀ t, f (t + 1) = f t ∨ f (t + 1) = f t + 1

/-- The **progress** of an agent under a fair asynchronous scheduler: the number of moves made
before round `t`; it starts at `0` (wake-up delays are rounds without moves), grows by at most one
move per round, and without bound (fairness). -/
def Progress (f : ℕ → ℕ) : Prop := f 0 = 0 ∧ Steps f ∧ ∀ K, ∃ t, K ≤ f t

/-- The two agents, at the nodes `α (f t)` and `β (g t)`, **meet in round `t`** (D1 of hub task
309): they are at the same node, or they swap their nodes in the round. -/
def MeetAt (α β : ℕ → V) (f g : ℕ → ℕ) (t : ℕ) : Prop :=
  α (f t) = β (g t) ∨ (α (f t) = β (g (t + 1)) ∧ β (g t) = α (f (t + 1)))

/-- The solo runs from `u` and `v` **meet under every fair scheduler**. -/
def RouteMeet (G : PortGraph V D) (σ : Strategy) (u v : V) : Prop :=
  ∀ f g : ℕ → ℕ, Progress f → Progress g → ∃ t, MeetAt (soloPos G σ u) (soloPos G σ v) f g t

/-- Every node is reached from every node by a port path. -/
def PortConnected (G : PortGraph V D) : Prop :=
  ∀ x y : V, ∃ ps tr, portPath G x ps = some (y, tr)

/-- No port of a node leads back to the node. -/
def NoLoops (G : PortGraph V D) : Prop :=
  ∀ (x : V) (p : Fin D), p.val < G.degree x → G.nbr x p ≠ x

/-- A **universal** strategy: on every finite connected port graph without loops, the solo runs
from two starts satisfying the condition of [Guilbault2011Asynchronous] Theorem 1 (views differ,
or a palindrome joins them) meet under every fair scheduler. -/
def Universal (σ : Strategy) : Prop :=
  ∀ (n D : ℕ) (G : PortGraph (Fin n) D) (u v : Fin n),
    PortConnected G → NoLoops G → AsyncAnonFeasible G u v → RouteMeet G σ u v

/-- The solo run from `u` stands at `u` before its first move. True by definition of `soloRun`. -/
theorem soloPos_zero (G : PortGraph V D) (σ : Strategy) (u : V) : soloPos G σ u 0 = u := rfl

/-- The node after `k + 1` moves is the one reached by `stepNode` from the node after `k` moves,
through the port that `σ` chooses from the history of the first `k + 1` observations. At a node
without ports the agent stays. True by definition of `soloRun`; the later files of this route
rewrite with it to follow a solo run move by move. -/
theorem soloPos_succ (G : PortGraph V D) (σ : Strategy) (u : V) (k : ℕ) :
    soloPos G σ u (k + 1) = (stepNode G (soloPos G σ u k) (σ (soloRun G σ u k).2)).1 := rfl

/-- A counter of atomic moves is monotone: by `Steps` it grows by `0` or `1` in every round. The
start value and fairness (the other two parts of `Progress`) are not needed. -/
theorem Steps.monotone {f : ℕ → ℕ} (h : Steps f) : Monotone f := by
  refine monotone_nat_of_le_succ fun t => ?_
  rcases h t with e | e <;> omega

/-- A progress counter takes every value `K`: there is a round `t` before which the agent has made
exactly `K` moves. All three parts of `Progress` are used. For `K = 0` take round `0`. For
`K > 0` take the first round with `K ≤ f t`, which exists by fairness and is not round `0` as
`f 0 = 0`; one round earlier the counter is below `K`, and it grows by at most one. -/
theorem Progress.exists_eq {f : ℕ → ℕ} (h : Progress f) (K : ℕ) : ∃ t, f t = K := by
  classical
  obtain ⟨h0, hs, hu⟩ := h
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨0, h0⟩
  have hex : ∃ t, K ≤ f t := hu K
  obtain ⟨s, hs'⟩ : ∃ s, Nat.find hex = s + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    intro hz
    have hsp := Nat.find_spec hex
    rw [hz, h0] at hsp
    omega
  have hspec := Nat.find_spec hex
  have hmin := Nat.find_min hex (show s < Nat.find hex by omega)
  rw [hs'] at hspec
  refine ⟨s + 1, ?_⟩
  rcases hs s with e | e <;> omega

/-- Meeting in round `t` is symmetric in the two agents, when their routes `α`, `β` and their
counters `f`, `g` are exchanged together. Both cases of `MeetAt` are kept: the same node stays
the same node, and a swap stays a swap. No hypothesis on the counters is needed. -/
theorem MeetAt.symm {α β : ℕ → V} {f g : ℕ → ℕ} {t : ℕ} (h : MeetAt α β f g t) :
    MeetAt β α g f t := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨h2, h1⟩

end MobilityMatters.Survey.Rendezvous.AsyncAnonymousRoutes
