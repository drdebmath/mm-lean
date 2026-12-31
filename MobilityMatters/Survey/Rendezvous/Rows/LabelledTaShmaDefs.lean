module

public import MobilityMatters.Survey.Rendezvous.DelayRowsWalk
public import MobilityMatters.Graphs.PortGraphMask

@[expose] public section

/-!
# Definitions for the Ta-Shma–Zwick labelled rendezvous of hub task #2137

Shared definitions for the pieces of hub task #2137 (row
`obligation_TaShma2014Deterministic_labelled_2` at `model_labelled`, the bound
`O(n^5 (log₂ λ + 1) (log₂ n + 1)^p)` from the later wake-up, `λ` the smaller label).

| Source | Lean name | Status |
|---|---|---|
| [TaShma2014Deterministic], Thm 2.3 p. 9, time bound at the later wake-up | `tzB`, `SoloMeetTZ` | DEFINED for `model_labelled`'s meeting convention |
| Monotonicity of the time bound in its multiplicative and additive constant | `tzB_mono_c` | PROVED |

* `IsUTS5 U C`: `U N` is a list of ports of length exactly `C (N + 1)^5 (log₂ N + 1)` that,
  followed from any start (port `p` read as `p mod deg`, `DelayRows.follow`), passes through every
  node of every connected port-labelled graph with at most `N` nodes (a universal traversal
  sequence; such sequences exist by the random-walk argument of [Aleliunas1979Random]: cover time
  `≤ 2m(n-1) < (N+1)^3`, and `O(N^2 log N)` independent trials beat a union bound over the
  `N^{O(N^2)}` port-labelled graphs and starts).
* `Rule St`: a deterministic decision of one agent from its label, the port bound `D`, the degree
  of its node, the arrival ports `G.rev v` and its state `St` (the form of `DelayRows.dDecide`).
* `step dec G lab`, `posAt dec G lab init s w r`: the solo run of an agent with label `lab`, woken
  at round `w` (dormant at its start before), at the global round `r`.
* `tzB c p n λ = c (n^5 (log₂ λ + 1) (log₂ n + 1)^p) + c`: the row's bound with constants.
* `SoloMeetTZ St init dec c p`: the solo runs of two agents with distinct positive labels, woken
  at any rounds `wA, wB`, are at a common node at a round `r` with `r - max wA wB ≤ tzB c p n λ`
  (`λ = min la lb`), and `r - min wA wB` bounded by a function of `n` and the labels alone (the
  register stays bounded over all delays).
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.TaShmaDefs

open MobilityMatters.Graphs.AgentsRound

/-- **A universal traversal sequence family** of length exactly `C (N + 1)^5 (log₂ N + 1)`. -/
def IsUTS5 (U : ℕ → List ℕ) (C : ℕ) : Prop :=
  1 ≤ C ∧ (∀ N, (U N).length = C * ((N + 1) ^ 5 * (Nat.log2 N + 1))) ∧
    ∀ (N : ℕ) {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V),
      (∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) → H.Connected →
      Fintype.card V ≤ N → ∀ s v : V, ∃ j ≤ (U N).length, DelayRows.follow G s ((U N).take j) = v

/-- A deterministic decision rule: label, port bound `D`, degree, arrival ports, state ↦ the next
state and the action. -/
abbrev Rule (St : Type) : Type :=
  ℕ → (D : ℕ) → ℕ → (Fin D → Fin D) → St → St × AgentAct (Fin D)

section walker

variable {St : Type} (dec : Rule St) {V : Type*} {D : ℕ} (G : PortGraph V D) (lab : ℕ)

/-- The arrival ports the engine shows at `v`: `G.rev v` at the ports of `v`, the port itself
above the degree (`AgentsRound.look_arrival`). -/
def arrivalAt (v : V) : Fin D → Fin D := fun q => if q.val < G.degree v then G.rev v q else q

/-- `arrivalAt` is the reverse-port map of `PortGraph.mask`. -/
theorem arrivalAt_eq_mask (v : V) : arrivalAt G v = (PortGraph.mask G).rev v := rfl

/-- **One step of the solo run** of the rule `dec`, on the graph. -/
def step (x : V × St) : V × St :=
  (DelayRows.actMove G x.1 (dec lab D (G.degree x.1) (arrivalAt G x.1) x.2).2,
    (dec lab D (G.degree x.1) (arrivalAt G x.1) x.2).1)

/-- The node of the solo run of an agent woken at round `w` (dormant at its start before), at the
global round `r`. -/
def posAt (init : St) (s : V) (w r : ℕ) : V := ((step dec G lab)^[r - w] (s, init)).1

end walker

/-- The time bound of the row, with constants `c` and `p`. -/
def tzB (c p n l : ℕ) : ℕ := c * ((n ^ 5 * (Nat.log2 l + 1)) * (Nat.log2 n + 1) ^ p) + c

/-- **The solo runs meet within `tzB c p n (min la lb)` rounds of the later wake-up**, for every
pair of wake-up rounds, and within a delay-independent number of rounds of the earlier one. -/
def SoloMeetTZ (St : Type) (init : St) (dec : Rule St) (c p : ℕ) : Prop :=
  ∃ G0 : ℕ → ℕ → ℕ → ℕ,
    ∀ {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V),
      (∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) → H.Connected →
      ∀ la lb : ℕ, 1 ≤ la → 1 ≤ lb → la ≠ lb → ∀ (sA sB : V) (wA wB : ℕ), ∃ r,
        r - max wA wB ≤ tzB c p (Fintype.card V) (min la lb) ∧
        r - min wA wB ≤ G0 (Fintype.card V) la lb ∧
        posAt dec G la init sA wA r = posAt dec G lb init sB wB r

theorem tzB_mono_c {c c' : ℕ} (h : c ≤ c') (p n l : ℕ) : tzB c p n l ≤ tzB c' p n l := by
  unfold tzB
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h) h

end MobilityMatters.Survey.Rendezvous.Rows.TaShmaDefs
