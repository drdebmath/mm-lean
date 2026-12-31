module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

/-!
# Collaborative dispersion by silent robots

Barun Gorain, Partha Sarathi Mandal, Kaushik Mondal, and Supantha Pandit,
*Collaborative Dispersion by Silent Robots*, arXiv:2202.05710v1, 2022.

This file formalises the pigeonhole and indistinguishability core of Theorem 2.3. If fewer
than `L` complete robot states are available for `L` possible identifiers, two identifiers
share an initial state. On a two-node graph, robots with equal states at the same node receive
the same local observation and make the same deterministic move, so they remain together.
The exact local observation fields are abstracted as a node-and-round table. The full bridge
from the paper's event semantics to this table, the full Theorem 2.3 memory statement, the
dispersion algorithm, and the separate `Ω(log Δ)` lower bound are not formalised.

## Model

The paper uses anonymous port-labelled graphs, `k ≤ n` robots starting at one source node,
unique identifiers in `[0,L]`, synchronous rounds, and no communication. A robot sees
whether it is alone at its node and whether the local robot count increased or decreased
since the previous round; on arrival it also reads the incoming port and degree. Its
deterministic decision is a function of its complete memory state and these local inputs.
The declarations below model that state-based decision on the two-node, one-edge graph. The
observation table may vary by node and round, but is shared by robots at the same node.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| silent deterministic robot model, §1.3, pp. 2–3 | `SilentProtocol`, `SilentProtocol.run` | DEFINED (two-node specialization) |
| Theorem 2.3 proof, p. 33: fewer than `L` states yields a pair with equal initial state that stays together | `initial_state_collision`, `same_initial_state_stays_together`, `theorem2_3_symmetry_core` | PROVED (two-node local-history abstraction) |
| Theorem 2.3 memory statement, `Ω(log L)` | `all_histories_state_count_bound`, `bits_bound_under_all_histories_success` | PROVED (CONDITIONAL: success is assumed for every abstract local-history table) |
| Theorem 2.3 in the exact §1.3 event model | — | STATED ONLY (the observation-table bridge is not formalised) |
| Theorem 1 algorithm and time bound; the `Ω(log Δ)` part | — | STATED ONLY |

The conditional success hypothesis makes explicit the local-history abstraction used by the
indistinguishability proof; a bridge from the full event semantics of §1.3 is not formalised.
No error in the paper is claimed.
-/

namespace MobilityMatters.Papers.Gorain2022Silent

/-- A deterministic silent-robot program. The identifier determines the initial complete
state; later decisions use only the current state and the local observation. -/
structure SilentProtocol (L : ℕ) (S Obs : Type*) where
  /-- Initial complete state for each identifier in `Fin L`. -/
  initial : Fin L → S
  /-- Compute the next state and whether to traverse the only edge. -/
  compute : S → Obs → S × Bool

namespace SilentProtocol

/-- The run of one robot on the two-node graph. `obs` gives the local observation at each
node and round, common to every robot at that node. -/
def run {L : ℕ} {S Obs : Type*} (A : SilentProtocol L S Obs)
    (obs : Bool → ℕ → Obs) (id : Fin L) : ℕ → Bool × S
  | 0 => (false, A.initial id)
  | t + 1 =>
      let c := A.run obs id t
      let (s', move) := A.compute c.2 (obs c.1 t)
      (Bool.xor c.1 move, s')

/-- Equal initial states and shared local observations give identical executions. -/
theorem runs_equal_of_initial_equal {L : ℕ} {S Obs : Type*}
    (A : SilentProtocol L S Obs) (obs : Bool → ℕ → Obs) {i j : Fin L}
    (h : A.initial i = A.initial j) :
    ∀ t, A.run obs i t = A.run obs j t := by
  intro t
  induction t with
  | zero => simp [run, h]
  | succ t ih => simp [run, ih]

/-- Robots with the same initial state stay at the same node forever. -/
theorem same_initial_state_stays_together {L : ℕ} {S Obs : Type*}
    (A : SilentProtocol L S Obs) (obs : Bool → ℕ → Obs) {i j : Fin L}
    (h : A.initial i = A.initial j) :
    ∀ t, (A.run obs i t).1 = (A.run obs j t).1 := by
  intro t
  exact congrArg Prod.fst (A.runs_equal_of_initial_equal obs h t)

end SilentProtocol

/-- With fewer states than identifiers, two identifiers have the same initial state. -/
theorem initial_state_collision {L : ℕ} {S : Type*} [Fintype S]
    (initial : Fin L → S) (hcard : Fintype.card S < L) :
    ∃ i j : Fin L, i ≠ j ∧ initial i = initial j := by
  have hnotinj : ¬ Function.Injective initial := by
    intro hinj
    have hle := Fintype.card_le_of_injective initial hinj
    simp only [Fintype.card_fin] at hle
    omega
  have hcollision : ∃ i j : Fin L, i ≠ j ∧ initial i = initial j := by
    by_contra h
    apply hnotinj
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  exact hcollision

/-- The pigeonhole and symmetry core of Theorem 2.3: if there are fewer states than possible
identifiers, some two distinct identifiers never separate on the two-node graph, for any
node-and-round observation table. -/
theorem theorem2_3_symmetry_core {L : ℕ} {S Obs : Type*} [Fintype S]
    (A : SilentProtocol L S Obs) (hcard : Fintype.card S < L) :
    ∃ i j : Fin L, i ≠ j ∧ ∀ obs : Bool → ℕ → Obs, ∀ t,
      (A.run obs i t).1 = (A.run obs j t).1 := by
  obtain ⟨i, j, hij, hstate⟩ := initial_state_collision A.initial hcard
  refine ⟨i, j, hij, ?_⟩
  intro obs t
  exact A.same_initial_state_stays_together obs hstate t

/-- If the protocol separates every pair of identifiers under every common local history,
then its state set has at least `L` elements. This is the state-count form of Theorem 2.3. -/
theorem all_histories_state_count_bound {L : ℕ} {S Obs : Type*} [Fintype S] [Nonempty Obs]
    (A : SilentProtocol L S Obs)
    (hsolve : ∀ i j : Fin L, i ≠ j → ∀ obs : Bool → ℕ → Obs, ∃ t,
      (A.run obs i t).1 ≠ (A.run obs j t).1) :
    L ≤ Fintype.card S := by
  by_contra h
  have hcard : Fintype.card S < L := Nat.lt_of_not_ge h
  obtain ⟨i, j, hij, hstay⟩ := theorem2_3_symmetry_core A hcard
  let obs : Bool → ℕ → Obs := fun _ _ => Classical.choice ‹Nonempty Obs›
  obtain ⟨t, hsep⟩ := hsolve i j hij obs
  exact hsep (hstay obs t)

/-- The corresponding bit bound when `b` bits encode at most `2^b` complete states. -/
theorem bits_bound_under_all_histories_success {L b : ℕ} {S Obs : Type*}
    [Fintype S] [Nonempty Obs]
    (A : SilentProtocol L S Obs) (hsolve : ∀ i j : Fin L, i ≠ j →
      ∀ obs : Bool → ℕ → Obs, ∃ t,
        (A.run obs i t).1 ≠ (A.run obs j t).1)
    (hcapacity : Fintype.card S ≤ 2 ^ b) : Nat.clog 2 L ≤ b := by
  have hstates := all_histories_state_count_bound A hsolve
  apply (Nat.clog_le_iff_le_pow (by omega) (x := L) (y := b)).2
  exact hstates.trans hcapacity

end MobilityMatters.Papers.Gorain2022Silent
