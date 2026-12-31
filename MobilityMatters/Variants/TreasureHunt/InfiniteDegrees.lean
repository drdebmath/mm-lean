module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Zify

@[expose] public section

/-!
# Treasure hunt in anonymous graphs with possibly infinite degrees

Survey: `problems/treasure-hunt.json`, variant `infinite-degrees`. Source: Pattanayak2024Treasure
(Section 1.3, Theorem 2.1, Proposition 2.1, pp. 3-7).

Model: one deterministic agent, static undirected anonymous graph, ports numbered `1, 2, ...`
(nodes may have countably infinite degree), the agent learns the entry port after each move, it
knows nothing about the graph (universal algorithm). The time is the number of rounds until the
agent is at the treasure node `t`. A path of type `(m, δ)` has largest port `m` and length `δ`;
`val(m, δ) = δ 2^δ m^δ`; the weight `w(b, t)` is the least value of a type of a path from `b` to `t`.

The lower bound is proved in the paper's own graph: the infinite tree `T` all of whose nodes
have infinite degree (here: `moveT`; at the root every port `p ≥ 1` leads to a child, at other
nodes port `1` leads to the parent and port `p ≥ 2` to a child). An algorithm (`Algo`) is a
state machine whose only input is the entry port.

| paper statement | Lean name | status |
|---|---|---|
| Section 1.3, type, value, weight | `val`, `IsWeight` | DEFINED |
| Prop. 2.1, `w(b,t_j) = 2j` for `t_j` adjacent to `b` by port `j ≥ 2` | `isWeight_child` | PROVED |
| Prop. 2.1 (lower bound: for every universal algorithm, instances of arbitrarily large weight with time `≥ w/4`) | `prop_2_1` | PROVED |
| Theorem 2.1 (algorithm UTH, time `O(w(b,t))`) | none | STATED ONLY (algorithm not pursued) |

Note: the lower bound is discharged in a model where an algorithm meeting the goal exists
(Theorem 2.1 of the paper), but that algorithm is not formalised here.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(c) result in its own model, no generated declaration**. Record
`treasure-hunt/infinite-degrees/lower_bound/Pattanayak2024Treasure` (`Ω(w(s,v*))` among universal
algorithms): catalogue linkage `UNSUPPORTED_OR_COMMENT_ONLY`, no generated declaration, so there is
no row to bridge to. `prop_2_1` (line 146) is its content in the paper's tree `moveT`, with
algorithms `Algo` whose only input is the entry port. A bridge needs a generated `Ω(w)` row over
`Survey.TreasureHunt.Models` (`model_infinite_degrees`) and an embedding of the tree `moveT` and of
`Algo` into the graph-agents engine. The record `result/Pattanayak2024Treasure`
(`obligation_Pattanayak2024Treasure_infinite_degrees_0`) is STATED ONLY above. Only the root
`MobilityMatters.lean` imports this module.
-/

namespace MobilityMatters.Variants.TreasureHunt.InfiniteDegrees

/-- Value of a path type `(m, δ)`: `δ 2^δ m^δ` (Pattanayak2024Treasure, Section 1.3). -/
def val (m δ : ℕ) : ℕ := δ * 2 ^ δ * m ^ δ

/-- Move along port `p` from node `v` of the tree `T` with all degrees infinite.
Nodes are lists, root `[]`, child `p` of `v` is `p :: v`. Returns the new node and the entry port.
Port `0` does not exist. -/
def moveT : List ℕ → ℕ → Option (List ℕ × ℕ)
  | _, 0 => none
  | [], p + 1 => some ([p + 1], 1)
  | a :: r, 1 => some (r, a)
  | a :: r, p + 2 => some ((p + 2) :: a :: r, 1)

/-- The deterministic universal algorithm: a state machine; `act s = 0` means stay; `upd s e`
reads the entry port `e` (`0` if the agent did not move). -/
structure Algo where
  S : Type
  init : S
  act : S → ℕ
  upd : S → ℕ → S

/-- State and node after `n` rounds, in the tree `T` from the root. -/
def Algo.cfg (A : Algo) : ℕ → A.S × List ℕ
  | 0 => (A.init, [])
  | n + 1 =>
    match moveT (A.cfg n).2 (A.act (A.cfg n).1) with
    | none => (A.upd (A.cfg n).1 0, (A.cfg n).2)
    | some (w, e) => (A.upd (A.cfg n).1 e, w)

/-- Node of the agent after `n` rounds. -/
def Algo.pos (A : Algo) (n : ℕ) : List ℕ := (A.cfg n).2

/-- Walk of ports from `v`, stopping if a port does not exist. -/
def reach : List ℕ → List ℕ → Option (List ℕ)
  | v, [] => some v
  | v, p :: ps =>
    match moveT v p with
    | none => none
    | some (w, _) => reach w ps

/-- `w` is the weight of the pair (root, `t`) in `T`: the least value of a type of a walk. -/
def IsWeight (t : List ℕ) (w : ℕ) : Prop :=
  (∃ ps, reach [] ps = some t ∧ val (ps.foldr max 0) ps.length = w) ∧
  ∀ ps, reach [] ps = some t → w ≤ val (ps.foldr max 0) ps.length

/-- label of the root-child above a node (`0` for the root). -/
def base : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | _ :: b :: r => base (b :: r)

lemma base_move {v : List ℕ} {p j : ℕ} {w : List ℕ} {e : ℕ} (hj0 : 0 < j) (hp : p ≠ j) (hj : base v ≠ j)
    (h : moveT v p = some (w, e)) : base w ≠ j := by
  match v, p, h with
  | _, 0, h => simp [moveT] at h
  | [], p + 1, h => simp [moveT] at h; obtain ⟨rfl, _⟩ := h; simpa [base] using hp
  | [a], 1, h => simp [moveT] at h; obtain ⟨rfl, _⟩ := h; simp [base]; omega
  | a :: b :: r, 1, h => simp [moveT] at h; obtain ⟨rfl, _⟩ := h; simpa [base] using hj
  | [a], p + 2, h => simp [moveT] at h; obtain ⟨rfl, _⟩ := h; simpa [base] using hj
  | a :: b :: r, p + 2, h => simp [moveT] at h; obtain ⟨rfl, _⟩ := h; simpa [base] using hj

lemma base_reach {j : ℕ} (hj0 : 0 < j) : ∀ (ps : List ℕ) (v w : List ℕ), (∀ p ∈ ps, p ≠ j) → base v ≠ j →
    reach v ps = some w → base w ≠ j
  | [], v, w, _, hj, h => by simp [reach] at h; subst h; exact hj
  | p :: ps, v, w, hp, hj, h => by
    simp only [reach] at h
    cases hm : moveT v p with
    | none => simp [hm] at h
    | some r =>
      obtain ⟨w', e⟩ := r
      rw [hm] at h
      exact base_reach hj0 ps w' w (fun q hq => hp q (by simp [hq])) 
        (base_move hj0 (hp p (by simp)) hj hm) h

lemma le_foldr_max : ∀ (ps : List ℕ) (p : ℕ), p ∈ ps → p ≤ ps.foldr max 0
  | [], p, h => by simp at h
  | q :: ps, p, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max ps p h) (le_max_right _ _)

lemma two_mul_le_val {m δ : ℕ} (hm : 1 ≤ m) (hδ : 1 ≤ δ) : 2 * m ≤ val m δ := by
  unfold val
  have h1 : m ≤ m ^ δ := Nat.le_self_pow (by omega) m
  have h2 : 2 ≤ δ * 2 ^ δ := by
    have : 2 ^ 1 ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) hδ
    nlinarith
  calc 2 * m ≤ (δ * 2 ^ δ) * m ^ δ := Nat.mul_le_mul h2 h1
    _ = δ * 2 ^ δ * m ^ δ := rfl

/-- In `T`, the node `[j]` (adjacent to the root by port `j ≥ 2`) has weight `2j`:
`w(b, t_j) = 2j` (Pattanayak2024Treasure, proof of Proposition 2.1, p. 7). -/
theorem isWeight_child {j : ℕ} (hj : 2 ≤ j) : IsWeight [j] (2 * j) := by
  refine ⟨⟨[j], ?_, ?_⟩, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp [reach, moveT]
  · simp [val]
  · intro ps h
    have hne : ps ≠ [] := by rintro rfl; simp [reach] at h
    have hlen : 1 ≤ ps.length := List.length_pos_iff.mpr hne
    have hmax : j ≤ ps.foldr max 0 := by
      by_contra hlt
      have hlt' : ps.foldr max 0 < j := by omega
      have := base_reach (j := j) (by omega) ps [] [j] (fun p hp => by
        have := le_foldr_max ps p hp; omega) (by simp [base]; omega) h
      simp [base] at this
    exact le_trans (by omega) (two_mul_le_val (by omega) hlen)
      |> fun h' => le_trans (Nat.mul_le_mul_left 2 hmax) h'

/-- **Proposition 2.1** (Pattanayak2024Treasure, p. 7). On the tree `T` with all degrees infinite,
for every universal algorithm `A` and every `i ≥ 1` there is a treasure `t_j = [j]`, adjacent
to the base by port `j`, of weight `2j` with `2(i+1) ≤ 2j ≤ 4i`, that `A` has not reached within
`i` rounds; so the time is at least `i ≥ w/4`, for arbitrarily large weights. -/
theorem prop_2_1 (A : Algo) (i : ℕ) (hi : 1 ≤ i) :
    ∃ j, i + 1 ≤ j ∧ j ≤ 2 * i ∧ IsWeight [j] (2 * j) ∧ 2 * (i + 1) ≤ 2 * j ∧
      2 * j ≤ 4 * i ∧ ∀ n < i, A.pos n ≠ [j] := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ j ∈ Finset.Icc (i + 1) (2 * i), j ∈ (Finset.range i).image (fun n => base (A.pos n)) := by
    intro j hjm
    rw [Finset.mem_Icc] at hjm
    obtain ⟨n, hn, hpos⟩ := hcon j hjm.1 hjm.2 (isWeight_child (by omega)) (by omega) (by omega)
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, by rw [hpos]; simp [base]⟩
  have hsub : insert 0 (Finset.Icc (i + 1) (2 * i)) ⊆
      (Finset.range i).image (fun n => base (A.pos n)) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [Algo.pos, Algo.cfg, base]⟩
    · exact hall x hx
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := Finset.range i) (f := fun n => base (A.pos n))
  rw [Finset.card_insert_of_notMem (by simp)] at h1
  simp at h1 h2
  omega

end MobilityMatters.Variants.TreasureHunt.InfiniteDegrees
