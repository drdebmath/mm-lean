module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesLower
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
# Online exploration, variant `estimates`: no replanning rule has a ratio below `min(ϑ, 2)`

Hub task #7402, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `3/2 < ϑ < 15/4` (`EstimatesMiddle.lean`).  This file
proves its bound for one natural class of algorithms, for every `ϑ > 1`, so no rule of this class can refute the row.

## The class

`Replans A`: as long as the exploration is not over, the robot takes the first step of a cheapest completion (a walk from
its node through all unvisited nodes to `t`), where a revealed weight counts as it is and an unrevealed weight counts as
`c` times its lower end.  The factor `c ∈ [1, min(ϑ, 2)]` may be another one at each step and may depend on everything the
robot knows; ties are broken in any way.  `c = 1` is the optimistic rule.  If `ϑ ≤ 2` and all intervals have the ratio
`ϑ`, then `c = ϑ` is the pessimistic rule.  Such a rule reacts to the revealed weights but does not count what it has
already paid.

## The instance

Nodes `0, …, 2M+1` on a line, with edges between nodes at distance `1` and `2`; `t = 2M+2` is joined to `1` and to `2M+1`;
the start is `0`.  With `κ = 1 / min(ϑ, 2)` the lower ends and the true weights are

| edge | lower end | weight |
|---|---|---|
| distance `2` | `2κ` | `2` |
| distance `1`, except the next one | `1 + 2ε` | `1 + 2ε` |
| `2M, 2M+1` | `κ (1 + ε)` | `1 + ε` |
| `1, t` | `κ (2M + b)` | `2M + b` |
| `2M+1, t` | `b + 4` | `b + 4` |

The offline walk goes once along the line and then to `t`.  A replanning robot goes out over the even nodes, back over the
odd ones, and then pays `2M + b` for the edge to `t`: at each node this is the only first step of a cheapest completion
(`strict`), for every `c`.  The instance is fixed before the rule is known, and it is the same for all rules of the class.
The robot pays `6M + b + 1 + ε`, the offline walk about `2M + b`; `b ≈ (6κ - 2) M / (1 - κ)` gives the ratio `min(ϑ, 2)`
as `M → ∞` and `ε → 0`.

*Why the step is forced* (`strict`).  Completions that end over the edge `1, t` are compared by length (`len_*`) and
by the number of edges that change between even and odd nodes (`one_of_even`, `len_odd`).  Completions over the edge
`2M+1, t` are compared by length on the way back, and before that by counting the unvisited nodes with a potential
(`count`, `strict_count`).

## Numerical test that led to the instance (not used in the proofs)

Linear programs for the worst weights against the rule with a fixed `c`, on complete graphs, over all offline orders, for
robots that visit a new node at each step.  Worst ratio found:

| `ϑ` | `n = 5` | `n = 6` |
|---|---|---|
| `8/5`, `c = 1`, `13/10`, `8/5` | 1.375, 1.431, 1.488 | 1.532, 1.560, 1.594 |
| `2`, `c = 1`, `3/2`, `2` | 1.500, 1.625, 1.750 | 1.792, 1.877, 1.972 |

## Status

| source | Lean | status |
|---|---|---|
| (none) one instance against all replanning rules, ratio at least `min(θ, 2) - δ` | `exists_instance` | PROVED (hypotheses: `1 < θ`, `0 < δ`; for the rule: `Replans A`) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9, for replanning rules only | `replans_bound` | PROVED (hypotheses: `Replans A`, `1 < θ`) |
| (none) the same for `c = 1` and for `c = min(ϑ, 2)` | `replan_lower_bound`, `replan_upper_bound` | PROVED (hypothesis: `1 < θ`) |
| (none) the class is not empty: each choice of factors gives such a rule | `replan_replans`, `exists_best` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all algorithms and all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `3/2 < ϑ < 15/4` |
| an algorithm with ratio below `min(ϑ, 2)` for some `ϑ` | none | NOT STATED: neither found nor excluded |

## What is not covered

* Rules that count what they have already paid, or that keep to an earlier plan until a better one gains enough.
* Factors above `2` when `ϑ > 2` (so not the pessimistic rule for `ϑ > 2`), factors below `1`, and factors that
  differ from edge to edge at the same step.
* Complete graphs: the graph of the instance is not complete.
* That replanning rules explore every instance: `exists_instance` proves it for its own instance only.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesRule

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower

/-! ## The graph: a line with steps of length one and two, and `t` joined to both ends -/

/-- The edges: nodes `0, …, 2M+1` at distance `1` or `2`, and `t = 2M+2` joined to `1` and to `2M+1`. -/
def Edge (M x y : ℕ) : Prop :=
  (x ≤ 2 * M + 1 ∧ y ≤ 2 * M + 1 ∧ (y = x + 1 ∨ x = y + 1 ∨ y = x + 2 ∨ x = y + 2)) ∨
  (x = 1 ∧ y = 2 * M + 2) ∨ (x = 2 * M + 2 ∧ y = 1) ∨
  (x = 2 * M + 1 ∧ y = 2 * M + 2) ∨ (x = 2 * M + 2 ∧ y = 2 * M + 1)

/-- The length of an edge. -/
def len (M b x y : ℕ) : ℕ :=
  if x = 2 * M + 2 ∨ y = 2 * M + 2 then (if x = 1 ∨ y = 1 then 2 * M + b else b + 4)
  else if y = x + 2 ∨ x = y + 2 then 2 else 1

/-- `1` on the edge between `2M+1` and `t`. -/
def isB (M x y : ℕ) : ℕ :=
  if (x = 2 * M + 1 ∧ y = 2 * M + 2) ∨ (x = 2 * M + 2 ∧ y = 2 * M + 1) then 1 else 0

/-- `1` on the edges of length one of the line. -/
def one (M x y : ℕ) : ℕ :=
  if (y = x + 1 ∨ x = y + 1) ∧ x ≤ 2 * M + 1 ∧ y ≤ 2 * M + 1 then 1 else 0

/-- `1` on the edges of length one of the line other than the turning edge `2M, 2M+1`. -/
def nf (M x y : ℕ) : ℕ := if (y = x + 1 ∨ x = y + 1) ∧ x + y < 4 * M + 1 then 1 else 0

/-- The four kinds of edges. -/
theorem edge_cases {M b x y : ℕ} (hM : 1 ≤ M) (h : Edge M x y) :
    (x ≤ 2 * M + 1 ∧ y ≤ 2 * M + 1 ∧ (y = x + 1 ∨ x = y + 1) ∧ len M b x y = 1 ∧ isB M x y = 0 ∧
      one M x y = 1 ∧ ((x + y < 4 * M + 1 ∧ nf M x y = 1) ∨ (x + y = 4 * M + 1 ∧ nf M x y = 0))) ∨
    (x ≤ 2 * M + 1 ∧ y ≤ 2 * M + 1 ∧ (y = x + 2 ∨ x = y + 2) ∧ len M b x y = 2 ∧ isB M x y = 0 ∧
      one M x y = 0 ∧ nf M x y = 0) ∨
    (((x = 1 ∧ y = 2 * M + 2) ∨ (x = 2 * M + 2 ∧ y = 1)) ∧ len M b x y = 2 * M + b ∧ isB M x y = 0 ∧
      one M x y = 0 ∧ nf M x y = 0) ∨
    (((x = 2 * M + 1 ∧ y = 2 * M + 2) ∨ (x = 2 * M + 2 ∧ y = 2 * M + 1)) ∧ len M b x y = b + 4 ∧
      isB M x y = 1 ∧ one M x y = 0 ∧ nf M x y = 0) := by
  have key : ∀ {P : Prop} [Decidable P] {a b : ℕ}, P → (if P then a else b) = a :=
    fun h => ite_eq_left h
  have key' : ∀ {P : Prop} [Decidable P] {a b : ℕ}, ¬ P → (if P then a else b) = b :=
    fun h => ite_eq_right h
  unfold len isB one nf
  rcases h with ⟨hx, hy, h3⟩ | h | h | h | h
  · by_cases d : y = x + 1 ∨ x = y + 1
    · refine Or.inl ⟨hx, hy, d, ?_, key' (by omega), key ⟨d, hx, hy⟩, ?_⟩
      · rw [key' (by omega), key' (by omega)]
      · by_cases e : x + y < 4 * M + 1
        · exact Or.inl ⟨e, key ⟨d, e⟩⟩
        · exact Or.inr ⟨by omega, key' (by omega)⟩
    · refine Or.inr (Or.inl ⟨hx, hy, by omega, ?_, key' (by omega), key' (by omega), key' (by omega)⟩)
      rw [key' (by omega), key (by omega)]
  · refine Or.inr (Or.inr (Or.inl ⟨by omega, ?_, key' (by omega), key' (by omega), key' (by omega)⟩))
    rw [key (by omega), key (by omega)]
  · refine Or.inr (Or.inr (Or.inl ⟨by omega, ?_, key' (by omega), key' (by omega), key' (by omega)⟩))
    rw [key (by omega), key (by omega)]
  · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_, key (by omega), key' (by omega), key' (by omega)⟩))
    rw [key (by omega), key' (by omega)]
  · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_, key (by omega), key' (by omega), key' (by omega)⟩))
    rw [key (by omega), key' (by omega)]

/-- A walk from `v` to `t`; `F` are the nodes after `v`. -/
def Walk (M v : ℕ) (F : List ℕ) : Prop :=
  (v :: F).IsChain (Edge M) ∧ (v :: F).getLast? = some (2 * M + 2)

theorem walk_nil {M v : ℕ} (h : Walk M v []) : v = 2 * M + 2 := by
  have := h.2
  simpa using this

theorem walk_cons {M v u : ℕ} {F : List ℕ} (h : Walk M v (u :: F)) : Edge M v u ∧ Walk M u F := by
  obtain ⟨h1, h2⟩ := h
  rw [List.isChain_cons_cons] at h1
  rw [List.getLast?_cons_cons] at h2
  exact ⟨h1.1, h1.2, h2⟩

section lengths
variable {M b : ℕ} (hM : 1 ≤ M)
include hM

/-- Without the edge `2M+1, t` a walk to `t` passes node `1`. -/
theorem len_home : ∀ (F : List ℕ) (v : ℕ), Walk M v F → stepSum (isB M) (v :: F) = 0 → v ≤ 2 * M + 1 →
    v + 2 * M + b ≤ stepSum (len M b) (v :: F) + 1
  | [], v, h, _, hv => by have := walk_nil h; omega
  | u :: F, v, h, hB, hv => by
    obtain ⟨e, h'⟩ := walk_cons h
    simp only [stepSum] at hB ⊢
    have ih := len_home F u h' (by omega)
    have := edge_cases (b := b) hM e
    omega

/-- The same for a walk that also visits `2M+1`. -/
theorem len_far : ∀ (F : List ℕ) (v : ℕ), Walk M v F → stepSum (isB M) (v :: F) = 0 →
    2 * M + 1 ∈ v :: F → (v ≤ 2 * M + 1 → 6 * M + 1 + b ≤ stepSum (len M b) (v :: F) + v) ∧
      (v = 2 * M + 2 → 8 * M + 2 * b ≤ stepSum (len M b) (v :: F))
  | [], v, h, _, hm => by have := walk_nil h; simp at hm; omega
  | u :: F, v, h, hB, hm => by
    by_cases hv : v = 2 * M + 1
    · have := len_home (b := b) hM (u :: F) v h hB (by omega)
      omega
    obtain ⟨e, h'⟩ := walk_cons h
    simp only [stepSum] at hB ⊢
    have ih := len_far F u h' (by omega) ((List.mem_cons.1 hm).resolve_left (Ne.symm hv))
    have := edge_cases (b := b) hM e
    omega

/-- Without the edge `2M+1, t` a walk from an even node of the line to `t` has an edge of length one. -/
theorem one_of_even : ∀ (F : List ℕ) (v : ℕ), Walk M v F → stepSum (isB M) (v :: F) = 0 → v ≤ 2 * M + 1 →
    v % 2 = 0 → 1 ≤ stepSum (one M) (v :: F)
  | [], v, h, _, hv, _ => by have := walk_nil h; omega
  | u :: F, v, h, hB, hv, h2 => by
    obtain ⟨e, h'⟩ := walk_cons h
    simp only [stepSum] at hB ⊢
    have ih := one_of_even F u h' (by omega)
    have := edge_cases (b := 0) hM e
    omega

/-- A walk that changes sides only at the turning edge, from an even node. -/
theorem len_even : ∀ (F : List ℕ) (v : ℕ), Walk M v F → stepSum (isB M) (v :: F) = 0 →
    stepSum (nf M) (v :: F) = 0 → v ≤ 2 * M + 1 → v % 2 = 0 →
    6 * M + 1 + b ≤ stepSum (len M b) (v :: F) + v
  | [], v, h, _, _, hv, _ => by have := walk_nil h; omega
  | u :: F, v, h, hB, hN, hv, h2 => by
    obtain ⟨e, h'⟩ := walk_cons h
    simp only [stepSum] at hB hN ⊢
    have ih := len_even F u h' (by omega) (by omega)
    have i2 := len_home (b := b) hM F u h' (by omega)
    have := edge_cases (b := b) hM e
    omega

/-- A walk that changes sides only at the turning edge, from an odd node, and visits an even one:
it passes the turning edge twice. -/
theorem len_odd {a : ℕ} (ha : a ≤ 2 * M) (ha2 : a % 2 = 0) : ∀ (F : List ℕ) (v : ℕ), Walk M v F →
    stepSum (isB M) (v :: F) = 0 → stepSum (nf M) (v :: F) = 0 → a ∈ v :: F →
    (v ≤ 2 * M + 1 → v % 2 = 1 → 6 * M + 3 + b ≤ stepSum (len M b) (v :: F) + v) ∧
      (v = 2 * M + 2 → 8 * M + 2 * b + 2 ≤ stepSum (len M b) (v :: F))
  | [], v, h, _, _, hm => by have := walk_nil h; simp at hm; omega
  | u :: F, v, h, hB, hN, hm => by
    obtain ⟨e, h'⟩ := walk_cons h
    simp only [stepSum] at hB hN ⊢
    have := edge_cases (b := b) hM e
    by_cases hv : v = a
    · omega
    have ih := len_odd ha ha2 F u h' (by omega) (by omega) ((List.mem_cons.1 hm).resolve_left (Ne.symm hv))
    have i2 := len_even (b := b) hM F u h' (by omega) (by omega)
    omega

/-- A walk with the edge `2M+1, t` goes to `2M+1` first, or comes to it from `t`. -/
theorem len_exit : ∀ (F : List ℕ) (v : ℕ), Walk M v F → 1 ≤ stepSum (isB M) (v :: F) →
    (v ≤ 2 * M + 1 → 2 * M + 5 + b ≤ stepSum (len M b) (v :: F) + v) ∧
      (v = 2 * M + 2 → b + 4 ≤ stepSum (len M b) (v :: F))
  | [], v, h, hB => by simp [stepSum] at hB
  | u :: F, v, h, hB => by
    obtain ⟨e, h'⟩ := walk_cons h
    simp only [stepSum] at hB ⊢
    have ih := len_exit F u h'
    have := edge_cases (b := b) hM e
    omega

/-- Any walk to `t` leaves the line at `1` or at `2M+1`. -/
theorem len_any : ∀ (F : List ℕ) (v : ℕ), Walk M v F → v ≤ 2 * M + 1 →
    v + 2 * M + b ≤ stepSum (len M b) (v :: F) + 1 ∨ 2 * M + 5 + b ≤ stepSum (len M b) (v :: F) + v
  | F, v, h, hv => by
    by_cases hB : stepSum (isB M) (v :: F) = 0
    · exact Or.inl (len_home hM F v h hB hv)
    · exact Or.inr ((len_exit hM F v h (by omega)).1 hv)

/-- A walk to `t` that visits `1`. -/
theorem len_one : ∀ (F : List ℕ) (v : ℕ), Walk M v F → 1 ∈ v :: F →
    (v ≤ 2 * M + 1 → v + 2 * M + b ≤ stepSum (len M b) (v :: F) + 1) ∧
      (v = 2 * M + 2 → 4 * M + 2 * b ≤ stepSum (len M b) (v :: F))
  | [], v, h, hm => by have := walk_nil h; simp at hm; omega
  | u :: F, v, h, hm => by
    by_cases hv : v = 1
    · have := len_any (b := b) hM (u :: F) v h (by omega)
      omega
    obtain ⟨e, h'⟩ := walk_cons h
    simp only [stepSum]
    have ih := len_one F u h' ((List.mem_cons.1 hm).resolve_left (Ne.symm hv))
    have := edge_cases (b := b) hM e
    omega

/-- A walk to `t` that visits `1` and uses the edge `2M+1, t`. -/
theorem len_round : ∀ (F : List ℕ) (v : ℕ), Walk M v F → 1 ∈ v :: F → 1 ≤ stepSum (isB M) (v :: F) →
    v ≤ 2 * M + 1 → v + 2 * M + b + 3 ≤ stepSum (len M b) (v :: F)
  | [], v, h, _, hB, _ => by simp [stepSum] at hB
  | u :: F, v, h, hm, hB, hv' => by
    by_cases hv : v = 1
    · have := len_exit (b := b) hM (u :: F) v h hB
      omega
    obtain ⟨e, h'⟩ := walk_cons h
    have hm' := (List.mem_cons.1 hm).resolve_left (Ne.symm hv)
    simp only [stepSum] at hB ⊢
    have ih := len_round F u h' hm'
    have i2 := len_one (b := b) hM F u h' hm'
    have := edge_cases (b := b) hM e
    omega

end lengths

/-! ## The robot's walk -/

/-- The node that the robot visits after `k` steps: the even nodes up, the odd nodes down, `t`. -/
def p (M k : ℕ) : ℕ := if k ≤ M then 2 * k else if k ≤ 2 * M + 1 then 4 * M + 3 - 2 * k else 2 * M + 2

/-- `x` is among the nodes visited within `k` steps. -/
def Vis (M k x : ℕ) : Prop :=
  (x % 2 = 0 ∧ x ≤ 2 * M ∧ x ≤ 2 * k) ∨ (x % 2 = 1 ∧ x ≤ 2 * M + 1 ∧ 4 * M + 3 ≤ x + 2 * k) ∨
    (x = 2 * M + 2 ∧ 2 * M + 2 ≤ k)

instance (M k x : ℕ) : Decidable (Vis M k x) := by unfold Vis; infer_instance

theorem vis_p {M j k : ℕ} (hj : j ≤ 2 * M + 2) (hk : k ≤ 2 * M + 2) : Vis M k (p M j) ↔ j ≤ k := by
  unfold Vis p
  split_ifs <;> omega

theorem p_inj {M i j : ℕ} (hi : i ≤ 2 * M + 2) (hj : j ≤ 2 * M + 2) (h : p M i = p M j) : i = j := by
  unfold p at h
  split_ifs at h <;> omega

theorem exists_p {M x : ℕ} (hx : x ≤ 2 * M + 2) : ∃ j ≤ 2 * M + 2, p M j = x := by
  rcases Nat.even_or_odd' x with ⟨i, rfl | rfl⟩
  · by_cases h : i ≤ M
    · exact ⟨i, by omega, by simp [p, h]⟩
    · exact ⟨2 * M + 2, le_rfl, by unfold p; split_ifs <;> omega⟩
  · exact ⟨2 * M + 1 - i, by omega, by unfold p; split_ifs <;> omega⟩

theorem p_edge {M k : ℕ} (hk : k ≤ 2 * M + 1) : Edge M (p M k) (p M (k + 1)) := by
  unfold p Edge
  split_ifs <;> omega

/-! ## The weights -/

section weights
variable (M b : ℕ) (κ ε : ℝ)

/-- The lower ends of the announced intervals. -/
noncomputable def lo (x y : ℕ) : ℝ :=
  if x = 2 * M + 2 ∨ y = 2 * M + 2 then (if x = 1 ∨ y = 1 then κ * (2 * M + b) else b + 4)
  else if y = x + 2 ∨ x = y + 2 then 2 * κ else if x + y = 4 * M + 1 then κ * (1 + ε) else 1 + 2 * ε

/-- The true weights. -/
noncomputable def wt (x y : ℕ) : ℝ :=
  if x = 2 * M + 2 ∨ y = 2 * M + 2 then (if x = 1 ∨ y = 1 then 2 * M + b else b + 4)
  else if y = x + 2 ∨ x = y + 2 then 2 else if x + y = 4 * M + 1 then 1 + ε else 1 + 2 * ε

/-- The value of an edge after `k` steps: its weight if it is revealed, else `c` times the lower end. -/
noncomputable def val (k : ℕ) (c : ℝ) (x y : ℕ) : ℝ :=
  if Vis M k x ∨ Vis M k y then wt M b ε x y else c * lo M b κ ε x y

variable {M b κ ε}

theorem lo_symm (x y : ℕ) : lo M b κ ε x y = lo M b κ ε y x := by
  unfold lo; simp only [or_comm, add_comm x y]

theorem wt_symm (x y : ℕ) : wt M b ε x y = wt M b ε y x := by
  unfold wt; simp only [or_comm, add_comm x y]

/-- The kinds of edges with their weights. -/
theorem weight_cases {x y : ℕ} (hM : 1 ≤ M) (h : Edge M x y) :
    ((x + y < 4 * M + 1 ∧ (y = x + 1 ∨ x = y + 1)) ∧ len M b x y = 1 ∧ isB M x y = 0 ∧ one M x y = 1 ∧ nf M x y = 1 ∧
      lo M b κ ε x y = 1 + 2 * ε ∧ wt M b ε x y = 1 + 2 * ε) ∨
    ((x + y = 4 * M + 1 ∧ (y = x + 1 ∨ x = y + 1)) ∧ len M b x y = 1 ∧ isB M x y = 0 ∧ one M x y = 1 ∧ nf M x y = 0 ∧
      lo M b κ ε x y = κ * (1 + ε) ∧ wt M b ε x y = 1 + ε) ∨
    (len M b x y = 2 ∧ (isB M x y = 0 ∧ x ≤ 2 * M + 1 ∧ y ≤ 2 * M + 1 ∧ (y = x + 2 ∨ x = y + 2)) ∧ one M x y = 0 ∧ nf M x y = 0 ∧
      lo M b κ ε x y = 2 * κ ∧ wt M b ε x y = 2) ∨
    (len M b x y = 2 * M + b ∧ (isB M x y = 0 ∧ ((x = 1 ∧ y = 2 * M + 2) ∨ (x = 2 * M + 2 ∧ y = 1))) ∧ one M x y = 0 ∧ nf M x y = 0 ∧
      lo M b κ ε x y = κ * (2 * M + b) ∧ wt M b ε x y = 2 * M + b) ∨
    (((x = 2 * M + 1 ∧ y = 2 * M + 2) ∨ (x = 2 * M + 2 ∧ y = 2 * M + 1)) ∧
      len M b x y = b + 4 ∧ isB M x y = 1 ∧ one M x y = 0 ∧ nf M x y = 0 ∧
      lo M b κ ε x y = b + 4 ∧ wt M b ε x y = b + 4) := by
  have h0 := edge_cases (b := b) hM h
  rcases h0 with ⟨h1, h2, h3, h4, h5, h6, h7 | h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h4, h5, h6, h7⟩ |
    ⟨h1, h4, h5, h6, h7⟩
  · refine Or.inl ⟨⟨h7.1, h3⟩, h4, h5, h6, h7.2, ?_, ?_⟩
    · unfold lo; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · unfold wt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · refine Or.inr (Or.inl ⟨⟨h7.1, h3⟩, h4, h5, h6, h7.2, ?_, ?_⟩)
    · unfold lo; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    · unfold wt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · refine Or.inr (Or.inr (Or.inl ⟨h4, ⟨h5, h1, h2, h3⟩, h6, h7, ?_, ?_⟩))
    · unfold lo; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · unfold wt; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, ⟨h5, h1⟩, h6, h7, ?_, ?_⟩)))
    · unfold lo; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · unfold wt; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h4, h5, h6, h7, ?_, ?_⟩)))
    · unfold lo; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    · unfold wt; rw [ite_eq_left (by omega), ite_eq_right (by omega)]

/-- A lower bound on every edge gives one on the walk. -/
theorem sum_ge {R : ℕ → ℕ → Prop} {f : ℕ → ℕ → ℝ} {g h : ℕ → ℕ → ℕ} {r s : ℝ}
    (H : ∀ x y, R x y → r * g x y + s * h x y ≤ f x y) :
    ∀ l : List ℕ, l.IsChain R → r * (stepSum g l : ℕ) + s * (stepSum h l : ℕ) ≤ stepSum f l
  | [], _ => by simp [stepSum]
  | [_], _ => by simp [stepSum]
  | a :: b :: l, hl => by
    rw [List.isChain_cons_cons] at hl
    have h1 := H a b hl.1
    have h2 := sum_ge H (b :: l) hl.2
    simp only [stepSum]
    push_cast
    linarith

/-- **Counting**: `π` is a potential of the nodes.  If every edge pays `c` for a target in `U` and the drop of the
potential, a walk to `t` pays `c` for every node of `U` that it reaches. -/
theorem count (U : Finset ℕ) (π : ℕ → ℝ) (d : ℕ → ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ x y, Edge M x y → (if y ∈ U then c else 0) + π x - π y ≤ d x y) :
    ∀ (F : List ℕ) (v : ℕ), Walk M v F →
      c * (((F.toFinset ∩ U).erase v).card : ℝ) + π v ≤ stepSum d (v :: F) + π (2 * M + 2)
  | [], v, h => by
    have := walk_nil h
    subst this
    simp [stepSum]
  | u :: F, v, h => by
    obtain ⟨e, h'⟩ := walk_cons h
    have ih := count U π d hc h1 F u h'
    have e1 := h1 v u e
    simp only [stepSum]
    have key : (((u :: F).toFinset ∩ U).erase v).card ≤
        ((F.toFinset ∩ U).erase u).card + (if u ∈ U then 1 else 0) := by
      by_cases hu : u ∈ U
      · rw [ite_eq_left hu]
        refine (Finset.card_le_card (t := insert u ((F.toFinset ∩ U).erase u)) ?_).trans
          (Finset.card_insert_le _ _)
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_inter, List.mem_toFinset, List.mem_cons,
          Finset.mem_insert] at hx ⊢
        tauto
      · rw [ite_eq_right hu, add_zero]
        refine Finset.card_le_card ?_
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_inter, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with ⟨-, h3 | h3, h4⟩
        · exact absurd (h3 ▸ h4) hu
        · exact ⟨fun h5 => hu (h5 ▸ h4), h3, h4⟩
    have key2 := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).2 key) hc
    by_cases hu : u ∈ U
    · rw [ite_eq_left hu] at key2 e1
      push_cast at key2
      linarith
    · rw [ite_eq_right hu] at key2 e1
      push_cast at key2
      linarith

/-! ## The cost of the robot's own completion -/

/-- The rest of the robot's walk after `k` steps. -/
def rest (M k : ℕ) : List ℕ := (List.range' k (2 * M + 3 - k)).map (p M)

theorem rest_succ {k : ℕ} (hk : k ≤ 2 * M + 2) : rest M k = p M k :: rest M (k + 1) := by
  unfold rest
  rw [show 2 * M + 3 - k = (2 * M + 3 - (k + 1)) + 1 by omega, List.range'_succ, List.map_cons]

theorem rest_end : rest M (2 * M + 3) = [] := by simp [rest]

/-- The true weight of the rest of the robot's walk. -/
noncomputable def left (M b : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  if k ≤ M then 2 * ((M : ℝ) - k) + (1 + ε) + 2 * M + (2 * M + b)
  else if k ≤ 2 * M + 1 then 2 * (2 * (M : ℝ) + 1 - k) + (2 * M + b) else 0

/-- One step of the robot's walk. -/
theorem step_p {k : ℕ} (hM : 1 ≤ M) (hk : k ≤ 2 * M + 1) :
    wt M b ε (p M k) (p M (k + 1)) = left M b ε k - left M b ε (k + 1) ∧
      lo M b κ ε (p M k) (p M (k + 1)) = κ * (left M b ε k - left M b ε (k + 1)) := by
  rcases lt_trichotomy k M with h | rfl | h
  · have e1 : p M k = 2 * k := by simp [p, h.le]
    have e2 : p M (k + 1) = 2 * k + 2 := by unfold p; rw [ite_eq_left (by omega)]; ring
    have e3 : left M b ε k - left M b ε (k + 1) = 2 := by
      unfold left; rw [ite_eq_left h.le, ite_eq_left (by omega)]; push_cast; ring
    rw [e1, e2, e3]
    unfold wt lo
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact ⟨rfl, by ring⟩
  · have e1 : p k k = 2 * k := by simp [p]
    have e2 : p k (k + 1) = 2 * k + 1 := by unfold p; split_ifs <;> omega
    have e3 : left k b ε k - left k b ε (k + 1) = 1 + ε := by
      unfold left; rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left (by omega)]
      push_cast; ring
    rw [e1, e2, e3]
    unfold wt lo
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact ⟨rfl, rfl⟩
  · rcases Nat.lt_or_ge k (2 * M + 1) with h2 | h2
    · have e1 : p M k = p M (k + 1) + 2 := by unfold p; split_ifs <;> omega
      have e2 : p M k ≤ 2 * M + 1 := by unfold p; split_ifs <;> omega
      have e3 : left M b ε k - left M b ε (k + 1) = 2 := by
        unfold left
        rw [ite_eq_right (by omega), ite_eq_left hk, ite_eq_right (by omega), ite_eq_left (by omega)]
        push_cast; ring
      rw [e3]
      unfold wt lo
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      exact ⟨rfl, by ring⟩
    · obtain rfl : k = 2 * M + 1 := by omega
      have e1 : p M (2 * M + 1) = 1 := by unfold p; split_ifs <;> omega
      have e2 : p M (2 * M + 1 + 1) = 2 * M + 2 := by unfold p; split_ifs <;> omega
      have e3 : left M b ε (2 * M + 1) - left M b ε (2 * M + 1 + 1) = 2 * M + b := by
        unfold left
        rw [ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        push_cast; ring
      rw [e1, e2, e3]
      unfold wt lo
      simp

/-- The cost of the rest of the robot's walk, if every step costs `r` times its weight. -/
theorem sum_rest {f : ℕ → ℕ → ℝ} {r : ℝ} {j₀ : ℕ}
    (H : ∀ j, j₀ ≤ j → j ≤ 2 * M + 1 → f (p M j) (p M (j + 1)) = r * (left M b ε j - left M b ε (j + 1))) :
    ∀ n j, j₀ ≤ j → j + n = 2 * M + 2 → stepSum f (rest M j) = r * left M b ε j
  | 0, j, _, hj => by
    obtain rfl : j = 2 * M + 2 := by omega
    rw [rest_succ le_rfl, rest_end]
    simp only [stepSum, left]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
  | n + 1, j, h0, hj => by
    have ih := sum_rest H n (j + 1) (by omega) (by omega)
    rw [rest_succ (by omega : j ≤ 2 * M + 2)]
    rw [rest_succ (by omega : j + 1 ≤ 2 * M + 2)] at ih ⊢
    simp only [stepSum]
    rw [ih, H j h0 (by omega)]
    ring

/-- The value of the robot's own completion after `k` steps. -/
theorem val_rest {k : ℕ} {c : ℝ} (hM : 1 ≤ M) (hk : k ≤ 2 * M + 1) :
    stepSum (val M b κ ε k c) (rest M k) =
      left M b ε k - left M b ε (k + 1) + c * κ * left M b ε (k + 1) := by
  have h1 : stepSum (val M b κ ε k c) (rest M (k + 1)) = c * κ * left M b ε (k + 1) := by
    refine sum_rest (j₀ := k + 1) (fun j hj hj2 => ?_) (2 * M + 1 - k) (k + 1) le_rfl (by omega)
    unfold val
    rw [ite_eq_right (by rw [vis_p (by omega) (by omega), vis_p (by omega) (by omega)]; omega),
      (step_p hM hj2).2]
    ring
  rw [rest_succ (by omega : k ≤ 2 * M + 2)]
  rw [rest_succ (by omega : k + 1 ≤ 2 * M + 2)] at h1 ⊢
  simp only [stepSum]
  rw [h1]
  congr 1
  unfold val
  rw [ite_eq_left (Or.inl ((vis_p (by omega) (by omega)).2 le_rfl)), (step_p (κ := κ) hM hk).1]

end weights

/-! ## The robot's next step is the only first step of a shortest completion -/

section strict
variable {M b : ℕ} {κ ε c : ℝ}

/-- The conditions on the parameters: `κ` is `1 / min(ϑ, 2)`, `c` the factor of the rule. -/
structure Good (M b : ℕ) (κ ε c : ℝ) : Prop where
  hM : 1 ≤ M
  hκ : 1 / 2 ≤ κ
  hε : 0 < ε
  hε1 : ε ≤ 1 / 2
  hb : κ * (6 * M + b + 4) ≤ 2 * M + b + 4
  hc : 1 ≤ c
  hcκ : c * κ ≤ 1

theorem Good.c_le (H : Good M b κ ε c) : c ≤ 2 := by
  nlinarith [H.hκ, H.hcκ, H.hc]

theorem Good.r_ge (H : Good M b κ ε c) : c / 2 ≤ c * κ := by
  nlinarith [H.hκ, H.hc]

theorem left_lt {k : ℕ} (hk : k < M) :
    left M b ε k - left M b ε (k + 1) = 2 ∧ left M b ε (k + 1) = 4 * M - 1 - 2 * k + ε + (2 * M + b) := by
  unfold left
  rw [ite_eq_left hk.le, ite_eq_left (by omega)]
  push_cast
  constructor <;> ring

theorem left_eq : left M b ε M - left M b ε (M + 1) = 1 + ε ∧ left M b ε (M + 1) = 2 * M + (2 * M + b) := by
  unfold left
  rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left (by omega)]
  push_cast
  constructor <;> ring

theorem left_gt {k : ℕ} (hk : M < k) (hk2 : k ≤ 2 * M) :
    left M b ε k - left M b ε (k + 1) = 2 ∧ left M b ε (k + 1) = 4 * M - 2 * k + (2 * M + b) := by
  unfold left
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  push_cast
  constructor <;> ring

theorem left_last : left M b ε (2 * M + 1) - left M b ε (2 * M + 1 + 1) = 2 * M + b ∧
    left M b ε (2 * M + 1 + 1) = 0 := by
  unfold left
  rw [ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
  push_cast
  constructor <;> ring

/-- Before `2M+1` is visited, no completion with the edge `2M+1, t` is as cheap: counting. -/
theorem strict_count (H : Good M b κ ε c) {k : ℕ} (hk : k ≤ M) {F : List ℕ} (hF : Walk M (p M k) F)
    (hcov : ∀ j, k < j → j ≤ 2 * M + 2 → p M j ∈ F) (hB : 1 ≤ stepSum (isB M) (p M k :: F)) :
    stepSum (val M b κ ε k c) (rest M k) < stepSum (val M b κ ε k c) (p M k :: F) := by
  obtain ⟨hM, hκ, hε, hε1, hb, hc, hcκ⟩ := id H
  have hc2 := H.c_le
  have hr := H.r_ge
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hrε : 0 ≤ c * κ * ε := mul_nonneg (by linarith) hε.le
  have hcε : 0 ≤ c * ε := mul_nonneg (by linarith) hε.le
  have hA : 2 * (c * κ) ≤ c * κ * (2 * M + b) := by nlinarith
  set U : Finset ℕ := ((Finset.Ioc k (2 * M + 2)).image (p M)).erase (2 * M + 1) with hU
  have pt : p M (2 * M + 2) = 2 * M + 2 := by unfold p; split_ifs <;> omega
  have pN : p M (M + 1) = 2 * M + 1 := by unfold p; split_ifs <;> omega
  have hUv : ∀ x, x ∈ U ↔ x ≤ 2 * M + 2 ∧ ¬ Vis M k x ∧ x ≠ 2 * M + 1 := by
    intro x
    simp only [hU, Finset.mem_erase, Finset.mem_image, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, j, hj, rfl⟩
      rw [vis_p (by omega) (by omega)]
      refine ⟨by unfold p; split_ifs <;> omega, by omega, h1⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨j, hj, rfl⟩ := exists_p h1
      rw [vis_p hj (by omega)] at h2
      exact ⟨h3, j, by omega, rfl⟩
  have hcard : U.card = 2 * M + 1 - k := by
    rw [hU, Finset.card_erase_of_mem, Finset.card_image_of_injOn, Nat.card_Ioc]
    · omega
    · intro i hi j hj h
      rw [Finset.mem_coe, Finset.mem_Ioc] at hi hj
      exact p_inj (by omega) (by omega) h
    · exact Finset.mem_image.2 ⟨M + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩, pN⟩
  have ht : 2 * M + 2 ∈ U := (hUv _).2 ⟨le_rfl, by unfold Vis; omega, by omega⟩
  have hvis : Vis M k (p M k) := (vis_p (by omega) (by omega)).2 le_rfl
  have hv : p M k ∉ U := fun h => ((hUv _).1 h).2.1 hvis
  have hvN : p M k ≠ 2 * M + 1 := by unfold p; split_ifs; omega
  have hsub : (F.toFinset ∩ U).erase (p M k) = U := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_inter, List.mem_toFinset]
    constructor
    · exact fun h => h.2.2
    · intro h
      obtain ⟨h1, h2, h3⟩ := (hUv x).1 h
      obtain ⟨j, hj, rfl⟩ := exists_p h1
      rw [vis_p hj (by omega)] at h2
      exact ⟨fun h2 => hv (h2 ▸ h), hcov j (by omega) hj, h⟩
  set π : ℕ → ℝ := fun x => if x = 2 * M + 1 then c - 1 - c * κ else if x ∈ U then c - 1 else 0 with hπ
  have πN : π (2 * M + 1) = c - 1 - c * κ := ite_eq_left rfl
  have πU : ∀ x, x ∈ U → π x = c - 1 := fun x h => by
    simp only [hπ]; rw [ite_eq_right ((hUv x).1 h).2.2, ite_eq_left h]
  have πO : ∀ x, x ≠ 2 * M + 1 → x ∉ U → π x = 0 := fun x h h' => by
    simp only [hπ]; rw [ite_eq_right h, ite_eq_right h']
  have NU : 2 * M + 1 ∉ U := fun h => ((hUv _).1 h).2.2 rfl
  have NV : ¬ Vis M k (2 * M + 1) := by unfold Vis; omega
  -- the values without the surplus of the edge at `2M+1`
  set d : ℕ → ℕ → ℝ := fun x y => val M b κ ε k c x y - c * (b + 3) * isB M x y with hd
  have h1 : ∀ x y, Edge M x y → (if y ∈ U then c else 0) + π x - π y ≤ d x y := by
    intro x y e
    have hx : x ≤ 2 * M + 2 := by unfold Edge at e; omega
    have hy : y ≤ 2 * M + 2 := by unfold Edge at e; omega
    rcases weight_cases (b := b) (κ := κ) (ε := ε) hM e with h | h | h | h | ⟨h0, h⟩
    · obtain ⟨e0, -, h3, -, -, h6, h7⟩ := h
      have nx : x ≠ 2 * M + 1 := by omega
      have ny : y ≠ 2 * M + 1 := by omega
      simp only [hd, val, h3, h6, h7]
      by_cases X : Vis M k x <;> by_cases Y : Vis M k y
      · rw [ite_eq_left (Or.inl X), ite_eq_right (fun h => ((hUv y).1 h).2.1 Y),
          πO x nx (fun h => ((hUv x).1 h).2.1 X), πO y ny (fun h => ((hUv y).1 h).2.1 Y)]
        push_cast; linarith
      · rw [ite_eq_left (Or.inl X), ite_eq_left ((hUv y).2 ⟨hy, Y, ny⟩),
          πO x nx (fun h => ((hUv x).1 h).2.1 X), πU y ((hUv y).2 ⟨hy, Y, ny⟩)]
        push_cast; linarith
      · rw [ite_eq_left (Or.inr Y), ite_eq_right (fun h => ((hUv y).1 h).2.1 Y),
          πU x ((hUv x).2 ⟨hx, X, nx⟩), πO y ny (fun h => ((hUv y).1 h).2.1 Y)]
        push_cast; linarith
      · rw [ite_eq_right (not_or.2 ⟨X, Y⟩), ite_eq_left ((hUv y).2 ⟨hy, Y, ny⟩),
          πU x ((hUv x).2 ⟨hx, X, nx⟩), πU y ((hUv y).2 ⟨hy, Y, ny⟩)]
        push_cast; linarith
    · obtain ⟨e0, -, h3, -, -, h6, h7⟩ := h
      simp only [hd, val, h3, h6, h7]
      have hxy : (x = 2 * M ∧ y = 2 * M + 1) ∨ (x = 2 * M + 1 ∧ y = 2 * M) := by omega
      have n0 : 2 * M ≠ 2 * M + 1 := by omega
      by_cases Z : Vis M k (2 * M)
      · have Z' : 2 * M ∉ U := fun h => ((hUv _).1 h).2.1 Z
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ite_eq_left (Or.inl Z), ite_eq_right NU, πO _ n0 Z', πN]
          push_cast; linarith
        · rw [ite_eq_left (Or.inr Z), ite_eq_right Z', πO _ n0 Z', πN]
          push_cast; linarith
      · have Z' : 2 * M ∈ U := (hUv _).2 ⟨by omega, Z, n0⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ite_eq_right (not_or.2 ⟨Z, NV⟩), ite_eq_right NU, πU _ Z', πN]
          push_cast; linarith
        · rw [ite_eq_right (not_or.2 ⟨NV, Z⟩), ite_eq_left Z', πU _ Z', πN]
          push_cast; linarith
    · obtain ⟨-, ⟨h3, -, -, e0⟩, -, -, h6, h7⟩ := h
      simp only [hd, val, h3, h6, h7]
      by_cases nx : x = 2 * M + 1
      · have yo : y = 2 * M - 1 := by
          omega
        have Y : ¬ Vis M k y := by unfold Vis; omega
        have Y' : y ∈ U := (hUv y).2 ⟨hy, Y, by omega⟩
        rw [ite_eq_right (not_or.2 ⟨nx ▸ NV, Y⟩), ite_eq_left Y', πU y Y', nx, πN]
        push_cast; linarith
      by_cases ny : y = 2 * M + 1
      · have xo : x = 2 * M - 1 := by
          omega
        have X : ¬ Vis M k x := by unfold Vis; omega
        have X' : x ∈ U := (hUv x).2 ⟨hx, X, by omega⟩
        rw [ite_eq_right (not_or.2 ⟨X, ny ▸ NV⟩), ny, ite_eq_right NU, πU x X', πN]
        push_cast; linarith
      by_cases X : Vis M k x <;> by_cases Y : Vis M k y
      · rw [ite_eq_left (Or.inl X), ite_eq_right (fun h => ((hUv y).1 h).2.1 Y),
          πO x nx (fun h => ((hUv x).1 h).2.1 X), πO y ny (fun h => ((hUv y).1 h).2.1 Y)]
        push_cast; linarith
      · rw [ite_eq_left (Or.inl X), ite_eq_left ((hUv y).2 ⟨hy, Y, ny⟩),
          πO x nx (fun h => ((hUv x).1 h).2.1 X), πU y ((hUv y).2 ⟨hy, Y, ny⟩)]
        push_cast; linarith
      · rw [ite_eq_left (Or.inr Y), ite_eq_right (fun h => ((hUv y).1 h).2.1 Y),
          πU x ((hUv x).2 ⟨hx, X, nx⟩), πO y ny (fun h => ((hUv y).1 h).2.1 Y)]
        push_cast; linarith
      · rw [ite_eq_right (not_or.2 ⟨X, Y⟩), ite_eq_left ((hUv y).2 ⟨hy, Y, ny⟩),
          πU x ((hUv x).2 ⟨hx, X, nx⟩), πU y ((hUv y).2 ⟨hy, Y, ny⟩)]
        push_cast; linarith
    · obtain ⟨-, ⟨h3, hxy⟩, -, -, h6, h7⟩ := h
      have X : x ∈ U := (hUv x).2 ⟨hx, by unfold Vis; omega, by omega⟩
      have Y : y ∈ U := (hUv y).2 ⟨hy, by unfold Vis; omega, by omega⟩
      simp only [hd, val, h3, h6, h7]
      rw [ite_eq_right (not_or.2 ⟨((hUv x).1 X).2.1, ((hUv y).1 Y).2.1⟩), ite_eq_left Y, πU x X, πU y Y]
      push_cast; linarith
    · obtain ⟨-, h3, -, -, h6, h7⟩ := h
      simp only [hd, val, h3, h6, h7]
      rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ite_eq_right (not_or.2 ⟨NV, ((hUv _).1 ht).2.1⟩), ite_eq_left ht, πU _ ht, πN]
        push_cast; linarith
      · rw [ite_eq_right (not_or.2 ⟨((hUv _).1 ht).2.1, NV⟩), ite_eq_right NU, πU _ ht, πN]
        push_cast; linarith
  have h2 := count U π d (by linarith) h1 F _ hF
  rw [hsub, hcard, πO _ hvN hv, πU _ ht, Nat.cast_sub (by omega)] at h2
  have h3 := sum_ge (R := Edge M) (f := fun x y => val M b κ ε k c x y - d x y) (g := isB M)
    (h := fun _ _ => 0) (r := c * (b + 3)) (s := 0) (fun x y _ => by simp only [hd]; linarith) _ hF.1
  have h4 : stepSum (val M b κ ε k c) (p M k :: F) =
      stepSum (fun x y => val M b κ ε k c x y - d x y) (p M k :: F) + stepSum d (p M k :: F) := by
    rw [← stepSum_add]; congr 1; funext x y; ring
  have h5 : (1 : ℝ) ≤ (stepSum (isB M) (p M k :: F) : ℕ) := by exact_mod_cast hB
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (by linarith : 0 ≤ c) (by linarith : (0:ℝ) ≤ b + 3))
  rw [val_rest hM (by omega), h4]
  have h7 := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ c)
  have h8 := mul_le_mul_of_nonneg_right hr hk0
  have h9 := mul_le_mul_of_nonneg_left hk' (by linarith : 0 ≤ c)
  have h10 := mul_le_mul_of_nonneg_left hε1 (by linarith : 0 ≤ c * κ)
  have h11 := mul_le_mul_of_nonneg_right hr (by linarith : (0 : ℝ) ≤ M)
  push_cast at h2
  rcases Nat.lt_or_ge k M with hkM | hkM
  · rw [(left_lt hkM).1, (left_lt hkM).2]
    nlinarith
  · obtain rfl : k = M := le_antisymm hk hkM
    rw [left_eq.1, left_eq.2]
    nlinarith

/-- Every edge costs `cκ` times its length, and more if it changes sides below the turning edge. -/
theorem Good.val_len (H : Good M b κ ε c) {k x y : ℕ} (e : Edge M x y) :
    c * κ * len M b x y + (1 + 2 * ε - c * κ) * nf M x y ≤ val M b κ ε k c x y := by
  obtain ⟨hM, hκ, hε, hε1, hb, hc, hcκ⟩ := id H
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hr := H.r_ge
  have hrε : 0 ≤ c * κ * ε := mul_nonneg (by linarith) hε.le
  have hrε1 : c * κ * ε ≤ ε := by nlinarith
  have hcε : ε ≤ c * ε := by nlinarith
  have hA : c * κ * (2 * M + b) ≤ 2 * M + b := by nlinarith
  have hB' : c * κ * (b + 4) ≤ b + 4 := by nlinarith
  have hB2 : (b : ℝ) + 4 ≤ c * (b + 4) := by nlinarith
  rcases weight_cases (b := b) (κ := κ) (ε := ε) hM e with h | h | h | h | ⟨-, h⟩
  · obtain ⟨-, h2, -, -, h5, h6, h7⟩ := h
    simp only [val, h2, h5, h6, h7]; split_ifs <;> push_cast <;> linarith
  · obtain ⟨-, h2, -, -, h5, h6, h7⟩ := h
    simp only [val, h2, h5, h6, h7]; split_ifs <;> push_cast <;> linarith
  · obtain ⟨h2, -, -, h5, h6, h7⟩ := h
    simp only [val, h2, h5, h6, h7]; split_ifs <;> push_cast <;> linarith
  · obtain ⟨h2, -, -, h5, h6, h7⟩ := h
    simp only [val, h2, h5, h6, h7]; split_ifs <;> push_cast <;> linarith
  · obtain ⟨h2, -, -, h5, h6, h7⟩ := h
    simp only [val, h2, h5, h6, h7]; split_ifs <;> push_cast <;> linarith

/-- On the way back every edge that changes sides is revealed. -/
theorem Good.val_one (H : Good M b κ ε c) {k x y : ℕ} (hkM : M ≤ k) (e : Edge M x y) :
    c * κ * len M b x y + (1 + ε - c * κ) * one M x y ≤ val M b κ ε k c x y := by
  obtain ⟨hM, hκ, hε, hε1, hb, hc, hcκ⟩ := id H
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hr := H.r_ge
  have hrε : 0 ≤ c * κ * ε := mul_nonneg (by linarith) hε.le
  have hrε1 : c * κ * ε ≤ ε := by nlinarith
  have hcε : ε ≤ c * ε := by nlinarith
  have hA : c * κ * (2 * M + b) ≤ 2 * M + b := by nlinarith
  have hB' : c * κ * (b + 4) ≤ b + 4 := by nlinarith
  have hB2 : (b : ℝ) + 4 ≤ c * (b + 4) := by nlinarith
  have hvis : one M x y = 1 → Vis M k x ∨ Vis M k y := by
    intro h
    have : (y = x + 1 ∨ x = y + 1) ∧ x ≤ 2 * M + 1 ∧ y ≤ 2 * M + 1 := by
      by_contra h'
      unfold one at h
      rw [ite_eq_right h'] at h
      omega
    unfold Vis; omega
  rcases weight_cases (b := b) (κ := κ) (ε := ε) hM e with h | h | h | h | ⟨-, h⟩
  · obtain ⟨-, h2, -, h4, -, h6, h7⟩ := h
    simp only [val]; rw [ite_eq_left (hvis h4), h2, h4, h7]; push_cast; linarith
  · obtain ⟨-, h2, -, h4, -, h6, h7⟩ := h
    simp only [val]; rw [ite_eq_left (hvis h4), h2, h4, h7]; push_cast; linarith
  · obtain ⟨h2, -, h5, -, h6, h7⟩ := h
    simp only [val, h2, h5, h6, h7]; split_ifs <;> push_cast <;> linarith
  · obtain ⟨h2, -, h5, -, h6, h7⟩ := h
    simp only [val, h2, h5, h6, h7]; split_ifs <;> push_cast <;> linarith
  · obtain ⟨h2, -, h5, -, h6, h7⟩ := h
    simp only [val, h2, h5, h6, h7]; split_ifs <;> push_cast <;> linarith

/-- When only `t` is missing, every edge is revealed and costs its length. -/
theorem Good.val_all (H : Good M b κ ε c) {x y : ℕ} (e : Edge M x y) :
    (1 : ℝ) * len M b x y + 0 * nf M x y ≤ val M b κ ε (2 * M + 1) c x y := by
  obtain ⟨hM, hκ, hε, hε1, hb, hc, hcκ⟩ := id H
  have hvis : Vis M (2 * M + 1) x ∨ Vis M (2 * M + 1) y := by
    unfold Edge at e; unfold Vis; omega
  simp only [val]
  rw [ite_eq_left hvis]
  rcases weight_cases (b := b) (κ := κ) (ε := ε) hM e with h | h | h | h | ⟨-, h⟩
  · rw [h.2.1, h.2.2.2.2.2.2]; push_cast; linarith
  · rw [h.2.1, h.2.2.2.2.2.2]; push_cast; linarith
  · rw [h.1, h.2.2.2.2.2]; push_cast; linarith
  · rw [h.1, h.2.2.2.2.2]; push_cast; linarith
  · rw [h.1, h.2.2.2.2.2]; push_cast; linarith

/-- The case of completions without the edge `2M+1, t`. -/
theorem strict_home (H : Good M b κ ε c) {k u : ℕ} (hk : k ≤ 2 * M + 1) {F : List ℕ}
    (hF : Walk M (p M k) (u :: F)) (hcov : ∀ j, k < j → j ≤ 2 * M + 2 → p M j ∈ u :: F)
    (hu : u ≠ p M (k + 1))
    (hB : stepSum (isB M) (p M k :: u :: F) = 0) :
    stepSum (val M b κ ε k c) (rest M k) < stepSum (val M b κ ε k c) (p M k :: u :: F) := by
  obtain ⟨hM, hκ, hε, hε1, hb, hc, hcκ⟩ := id H
  have hc2 := H.c_le
  have hr := H.r_ge
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hrε : 0 ≤ c * κ * ε := mul_nonneg (by linarith) hε.le
  have hrε1 : c * κ * ε ≤ ε := by nlinarith
  have hcε : ε ≤ c * ε := by nlinarith
  have hA : c * κ * (2 * M + b) ≤ 2 * M + b := by nlinarith
  have hB' : c * κ * (b + 4) ≤ b + 4 := by nlinarith
  have hB2 : (b : ℝ) + 4 ≤ c * (b + 4) := by nlinarith
  obtain ⟨e, hF'⟩ := walk_cons hF
  have hfirst : val M b κ ε k c (p M k) u = wt M b ε (p M k) u :=
    ite_eq_left (Or.inl ((vis_p (by omega) (by omega)).2 le_rfl))
  have hlen := fun x y => H.val_len (k := k) (x := x) (y := y)
  have hnf0 : (0 : ℝ) ≤ 1 + 2 * ε - c * κ := by linarith
  have hsum := sum_ge hlen _ hF'.1
  have hB0 : stepSum (isB M) (u :: F) = 0 := by simp only [stepSum] at hB; omega
  have hBu : isB M (p M k) u = 0 := by simp only [stepSum] at hB; omega
  rw [val_rest hM hk]
  simp only [stepSum]
  rw [hfirst]
  rcases lt_trichotomy k M with hkM | rfl | hkM
  · -- on the way out
    rw [(left_lt hkM).1, (left_lt hkM).2]
    have pk : p M k = 2 * k := by simp [p, hkM.le]
    have pk1 : p M (k + 1) = 2 * k + 2 := by unfold p; rw [ite_eq_left (by omega)]; ring
    have pN : p M (M + 1) = 2 * M + 1 := by unfold p; split_ifs <;> omega
    rw [pk] at e hBu ⊢
    rw [pk1] at hu
    have hfar := len_far (b := b) hM F u hF' hB0 (pN ▸ hcov (M + 1) (by omega) (by omega))
    have hcase : (u = 2 * k + 1 ∨ 2 * k = u + 1) ∨ 2 * k = u + 2 := by
      unfold Edge at e; omega
    rcases hcase with h | h
    · have hw : wt M b ε (2 * k) u = 1 + 2 * ε := by
        unfold wt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hw]
      have hu' : (u : ℝ) ≤ 2 * k + 1 := by exact_mod_cast (by omega : u ≤ 2 * k + 1)
      by_cases hn : stepSum (nf M) (u :: F) = 0
      · have hodd := (len_odd (b := b) hM (a := 2 * k + 2) (by omega) (by omega) F u hF' hB0 hn
          (pk1 ▸ hcov (k + 1) (by omega) (by omega))).1 (by omega) (by omega)
        have h1 : (6 * M + 3 + b : ℝ) ≤ (stepSum (len M b) (u :: F) : ℕ) + u := by exact_mod_cast hodd
        have h2 := mul_le_mul_of_nonneg_left (by linarith :
          (6 * M + 2 + b - 2 * k : ℝ) ≤ (stepSum (len M b) (u :: F) : ℕ)) (by linarith : 0 ≤ c * κ)
        rw [hn] at hsum
        push_cast at hsum
        linarith
      · have h1 : (6 * M + 1 + b : ℝ) ≤ (stepSum (len M b) (u :: F) : ℕ) + u := by
          exact_mod_cast hfar.1 (by omega)
        have h2 := mul_le_mul_of_nonneg_left (by linarith :
          (6 * M + b - 2 * k : ℝ) ≤ (stepSum (len M b) (u :: F) : ℕ)) (by linarith : 0 ≤ c * κ)
        have h3 := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn :
          (1 : ℝ) ≤ (stepSum (nf M) (u :: F) : ℕ)) hnf0
        linarith
    · have hw : wt M b ε (2 * k) u = 2 := by
        unfold wt; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hw]
      have hu' : (u : ℝ) + 2 = 2 * k := by exact_mod_cast h.symm
      have h1 : (6 * M + 1 + b : ℝ) ≤ (stepSum (len M b) (u :: F) : ℕ) + u := by
        exact_mod_cast hfar.1 (by omega)
      have h2 := mul_le_mul_of_nonneg_left (by linarith :
        (6 * M + 3 + b - 2 * k : ℝ) ≤ (stepSum (len M b) (u :: F) : ℕ)) (by linarith : 0 ≤ c * κ)
      have h3 := mul_nonneg hnf0 (Nat.cast_nonneg (α := ℝ) (stepSum (nf M) (u :: F)))
      linarith
  · -- at the turning edge
    rw [left_eq.1, left_eq.2]
    have pk : p k k = 2 * k := by simp [p]
    have pk1 : p k (k + 1) = 2 * k + 1 := by unfold p; split_ifs <;> omega
    rw [pk] at e hBu ⊢
    rw [pk1] at hu
    have hfar := len_far (b := b) hM F u hF' hB0 (pk1 ▸ hcov (k + 1) (by omega) (by omega))
    have hcase : 2 * k = u + 1 ∨ 2 * k = u + 2 := by unfold Edge at e; omega
    have hw : 1 + 2 * ε ≤ wt k b ε (2 * k) u := by
      unfold wt
      rcases hcase with h | h
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; linarith
    have hu' : (u : ℝ) + 1 ≤ 2 * k := by exact_mod_cast (by omega : u + 1 ≤ 2 * k)
    have h1 : (6 * k + 1 + b : ℝ) ≤ (stepSum (len k b) (u :: F) : ℕ) + u := by
      exact_mod_cast hfar.1 (by omega)
    have h2 := mul_le_mul_of_nonneg_left (by linarith :
      (4 * k + 2 + b : ℝ) ≤ (stepSum (len k b) (u :: F) : ℕ)) (by linarith : 0 ≤ c * κ)
    have h3 := mul_nonneg hnf0 (Nat.cast_nonneg (α := ℝ) (stepSum (nf k) (u :: F)))
    linarith
  · have pk : p M k = 4 * M + 3 - 2 * k := by unfold p; split_ifs <;> omega
    have hut : u = 2 * M + 2 → k = 2 * M + 1 := by
      intro h
      by_contra h'
      rcases edge_cases (b := b) hM e with h | h | h | h <;> omega
    rcases Nat.lt_or_ge k (2 * M + 1) with hk2 | hk2
    · -- on the way back
      rw [(left_gt hkM (by omega)).1, (left_gt hkM (by omega)).2]
      have pk1 : p M (k + 1) + 2 = p M k := by unfold p; split_ifs <;> omega
      have huM : u ≤ 2 * M + 1 := by unfold Edge at e; omega
      have hhome := len_home (b := b) hM F u hF' hB0 huM
      have hcase : (u = p M k + 1 ∨ p M k = u + 1) ∨ u = p M k + 2 := by
        unfold Edge at e; omega
      have hpk : p M k + 2 * k = 4 * M + 3 := by omega
      have hpk' : (p M k : ℝ) + 2 * k = 4 * M + 3 := by exact_mod_cast hpk
      have h1 : (u + 2 * M + b : ℝ) ≤ (stepSum (len M b) (u :: F) : ℕ) + 1 := by exact_mod_cast hhome
      rcases hcase with h | h
      · have hw : 1 + ε ≤ wt M b ε (p M k) u := by
          unfold wt
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          split_ifs <;> linarith
        have hlen1 := fun x y => H.val_one hkM.le (x := x) (y := y)
        have hsum1 := sum_ge hlen1 _ hF'.1
        have hone := one_of_even hM F u hF' hB0 huM (by omega)
        have hu' : (p M k : ℝ) ≤ u + 1 := by exact_mod_cast (by omega : p M k ≤ u + 1)
        have h2 := mul_le_mul_of_nonneg_left (by linarith :
          (6 * M + 1 - 2 * k + b : ℝ) ≤ (stepSum (len M b) (u :: F) : ℕ)) (by linarith : 0 ≤ c * κ)
        have h3 := mul_le_mul_of_nonneg_left (by exact_mod_cast hone :
          (1 : ℝ) ≤ (stepSum (one M) (u :: F) : ℕ)) (by linarith : 0 ≤ 1 + ε - c * κ)
        linarith
      · have hw : wt M b ε (p M k) u = 2 := by
          unfold wt; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hw]
        have hu' : (u : ℝ) = p M k + 2 := by exact_mod_cast h
        have h2 := mul_le_mul_of_nonneg_left (by linarith :
          (6 * M + 4 - 2 * k + b : ℝ) ≤ (stepSum (len M b) (u :: F) : ℕ)) (by linarith : 0 ≤ c * κ)
        have h3 := mul_nonneg hnf0 (Nat.cast_nonneg (α := ℝ) (stepSum (nf M) (u :: F)))
        linarith
    · -- at the last node before `t`
      obtain rfl : k = 2 * M + 1 := by omega
      rw [left_last.1, left_last.2]
      have pk' : p M (2 * M + 1) = 1 := by omega
      have pk1 : p M (2 * M + 1 + 1) = 2 * M + 2 := by unfold p; split_ifs <;> omega
      rw [pk'] at e ⊢
      rw [pk1] at hu
      have hall := fun x y => H.val_all (x := x) (y := y)
      have hsum1 := sum_ge hall _ hF'.1
      have huM : u ≤ 2 * M + 1 := by unfold Edge at e; omega
      have hhome := len_home (b := b) hM F u hF' hB0 huM
      have h1 : (u + 2 * M + b : ℝ) ≤ (stepSum (len M b) (u :: F) : ℕ) + 1 := by exact_mod_cast hhome
      have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      have hw : 1 < wt M b ε 1 u := by
        rcases weight_cases (b := b) (κ := κ) (ε := ε) hM e with h | h | h | h | ⟨h0, h⟩
        · rw [h.2.2.2.2.2.2]; linarith
        · rw [h.2.2.2.2.2.2]; linarith
        · rw [h.2.2.2.2.2]; norm_num
        · rw [h.2.2.2.2.2]; linarith
        · omega
      linarith

/-- **The next step is forced**: after `k` steps of the robot's walk every completion with another first step has a
larger value than the robot's own completion. -/
theorem strict (H : Good M b κ ε c) {k u : ℕ} (hk : k ≤ 2 * M + 1) {F : List ℕ}
    (hF : Walk M (p M k) (u :: F)) (hcov : ∀ j, k < j → j ≤ 2 * M + 2 → p M j ∈ u :: F)
    (hu : u ≠ p M (k + 1)) :
    stepSum (val M b κ ε k c) (rest M k) < stepSum (val M b κ ε k c) (p M k :: u :: F) := by
  obtain ⟨hM, hκ, hε, hε1, hb, hc, hcκ⟩ := id H
  have hc2 := H.c_le
  have hr := H.r_ge
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hrε : 0 ≤ c * κ * ε := mul_nonneg (by linarith) hε.le
  have hrε1 : c * κ * ε ≤ ε := by nlinarith
  have hcε : ε ≤ c * ε := by nlinarith
  have hA : c * κ * (2 * M + b) ≤ 2 * M + b := by nlinarith
  have hB' : c * κ * (b + 4) ≤ b + 4 := by nlinarith
  have hB2 : (b : ℝ) + 4 ≤ c * (b + 4) := by nlinarith
  obtain ⟨e, hF'⟩ := walk_cons hF
  have hfirst : val M b κ ε k c (p M k) u = wt M b ε (p M k) u :=
    ite_eq_left (Or.inl ((vis_p (by omega) (by omega)).2 le_rfl))
  have hlen := fun x y => H.val_len (k := k) (x := x) (y := y)
  have hnf0 : (0 : ℝ) ≤ 1 + 2 * ε - c * κ := by linarith
  have hsum := sum_ge hlen _ hF'.1
  by_cases hB : stepSum (isB M) (p M k :: u :: F) = 0
  · exact strict_home H hk hF hcov hu hB
  · -- completions with the edge `2M+1, t`
    rcases Nat.lt_or_ge M k with hkM | hkM
    · have pk : p M k = 4 * M + 3 - 2 * k := by unfold p; split_ifs <;> omega
      have p1 : p M (2 * M + 1) = 1 := by unfold p; split_ifs <;> omega
      have hsum2 := sum_ge hlen _ hF.1
      have h3 := mul_nonneg hnf0 (Nat.cast_nonneg (α := ℝ) (stepSum (nf M) (p M k :: u :: F)))
      rw [val_rest hM hk]
      rcases Nat.lt_or_ge k (2 * M + 1) with hk2 | hk2
      · rw [(left_gt hkM (by omega)).1, (left_gt hkM (by omega)).2]
        have hround := len_round (b := b) hM (u :: F) (p M k) hF
          (List.mem_cons_of_mem _ (p1 ▸ hcov (2 * M + 1) (by omega) (by omega))) (by omega) (by omega)
        have h1 : (6 * M + 6 + b : ℝ) ≤ (stepSum (len M b) (p M k :: u :: F) : ℕ) + 2 * k := by
          exact_mod_cast (by omega : 6 * M + 6 + b ≤ stepSum (len M b) (p M k :: u :: F) + 2 * k)
        have h2 := mul_le_mul_of_nonneg_left (by linarith :
          (6 * M + 6 + b - 2 * k : ℝ) ≤ (stepSum (len M b) (p M k :: u :: F) : ℕ))
          (by linarith : 0 ≤ c * κ)
        linarith
      · obtain rfl : k = 2 * M + 1 := by omega
        rw [left_last.1, left_last.2]
        have hexit := (len_exit (b := b) hM (u :: F) _ hF (by omega)).1 (by omega)
        rw [p1] at hexit
        have h1 : (2 * M + 4 + b : ℝ) ≤ (stepSum (len M b) (p M (2 * M + 1) :: u :: F) : ℕ) := by
          rw [p1]; exact_mod_cast (by omega : 2 * M + 4 + b ≤ stepSum (len M b) (1 :: u :: F))
        have hall := fun x y => H.val_all (x := x) (y := y)
        have hsum3 := sum_ge hall _ hF.1
        linarith
    · exact strict_count H hkM hF hcov (by omega)

end strict

/-! ## Replanning rules -/

section rules

/-- **A completion** after the walk `h`: a walk along edges from its last node to `t` that visits every node not
visited by `h`. -/
structure Completes (K : Known) (h F : List (Fin K.n)) : Prop where
  head : F.head? = h.getLast?
  last : F.getLast? = some K.t
  chain : F.IsChain K.G.Adj
  cover : ∀ v, v ∈ h ∨ v ∈ F

/-- The value of an edge for the robot: the revealed weight, or `c` times the lower end of the interval. -/
noncomputable def value {K : Known} (V : View K) (c : ℝ) (e : Sym2 (Fin K.n)) : ℝ :=
  (V.revealed e).getD (c * K.lo e)

/-- `F` is a completion of least value, with the factor `c` for the unrevealed edges. -/
def IsBest (K : Known) (V : View K) (c : ℝ) (F : List (Fin K.n)) : Prop :=
  Completes K V.walk F ∧ ∀ F', Completes K V.walk F' →
    walkWeight (value V c) F ≤ walkWeight (value V c) F'

/-- **A replanning rule**: as long as the exploration is not over, the robot takes the first step of a completion of
least value, where every unrevealed weight counts as `c` times its lower end, for some factor
`c ∈ [1, min(ϑ, 2)]`.  The factor may be another one at each step, chosen from all that the robot knows; ties are
broken in any way. -/
def Replans (A : Algorithm) : Prop :=
  ∀ (I : Instance) (k : ℕ), ¬ Done I.known (run A I k) →
    ∃ c, 1 ≤ c ∧ c ≤ min I.known.vartheta 2 ∧ ∃ F, IsBest I.known (view I (run A I k)) c F ∧
      F[1]? = some (A.next I.known (view I (run A I k)))

/-- `ϑ ≥ 1`. -/
theorem one_le_vartheta (K : Known) : 1 ≤ K.vartheta := by
  have : Nontrivial (Fin K.n) := ⟨K.s, K.t, K.s_ne_t⟩
  obtain ⟨y, hy⟩ := K.connected.preconnected.exists_adj_of_nontrivial K.s
  have h1 := K.lo_pos s(K.s, y) hy
  refine le_trans ?_ (le_ciSup (f := fun e : K.G.edgeSet => K.hi e / K.lo e) (Set.toFinite _).bddAbove
    ⟨s(K.s, y), hy⟩)
  rw [le_div_iff₀ h1, one_mul]
  exact K.lo_le_hi s(K.s, y) hy

/-- A walk whose edges weigh at least `δ`. -/
theorem weight_ge_length {α : Type} {R : α → α → Prop} {w : Sym2 α → ℝ} {δ : ℝ}
    (H : ∀ x y, R x y → δ ≤ w s(x, y)) : ∀ l : List α, l.IsChain R → l ≠ [] →
      δ * ((l.length : ℝ) - 1) ≤ walkWeight w l
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp [walkWeight]
  | a :: b :: l, h, _ => by
    rw [List.isChain_cons_cons] at h
    have h1 := H a b h.1
    have h2 := weight_ge_length H (b :: l) h.2 (by simp)
    simp only [walkWeight, List.length_cons] at h2 ⊢
    push_cast at h2 ⊢
    linarith

/-- **A completion of least value exists** at every moment of every walk. -/
theorem exists_best (I : Instance) {c : ℝ} (hc : 1 ≤ c) (h : List (Fin I.known.n)) (hne : h ≠ []) :
    ∃ F, IsBest I.known (view I h) c F := by
  classical
  have hval : ∀ e ∈ I.known.G.edgeSet, 0 < value (view I h) c e := by
    intro e he
    have h1 := I.known.lo_pos e he
    have h2 := (I.w_mem e he).1
    unfold value view revealed
    dsimp only
    split_ifs
    · exact h1.trans_le h2
    · exact mul_pos (by linarith) h1
  obtain ⟨δ, hδ, hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ I.known.G.edgeSet, δ ≤ value (view I h) c e := by
    have : Nontrivial (Fin I.known.n) := ⟨I.known.s, I.known.t, I.known.s_ne_t⟩
    obtain ⟨y, hy⟩ := I.known.connected.preconnected.exists_adj_of_nontrivial I.known.s
    obtain ⟨e, he, hm⟩ := Set.exists_min_image I.known.G.edgeSet (value (view I h) c) (Set.toFinite _)
      ⟨s(I.known.s, y), hy⟩
    exact ⟨_, hval e he, hm⟩
  obtain ⟨q, hq⟩ := exists_covering_walk I.known.connected (h.getLast hne) I.known.t
  have h0 : Completes I.known h q.support := by
    refine ⟨?_, ?_, q.isChain_adj_support, fun v => Or.inr (hq v)⟩
    · rw [← q.cons_tail_support, List.head?_cons, List.getLast?_eq_some_getLast hne]
    · rw [List.getLast?_eq_some_getLast (by simp), SimpleGraph.Walk.getLast_support]
  set C := walkWeight (value (view I h) c) q.support with hC
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ + 1)
  obtain ⟨F, hF, hmin⟩ := Set.exists_min_image {F | Completes I.known h F ∧ F.length ≤ N}
    (walkWeight (value (view I h) c)) ((List.finite_length_le _ N).subset fun F hF => hF.2)
    ⟨q.support, h0, by
      have h1 := weight_ge_length (fun x y hxy => hδe s(x, y) hxy) _ h0.chain (by simp)
      have h2 : ((q.support.length : ℝ) - 1) ≤ C / δ := by rw [le_div_iff₀ hδ]; linarith
      exact_mod_cast (by linarith : (q.support.length : ℝ) ≤ N)⟩
  refine ⟨F, hF.1, fun F' hF' => ?_⟩
  by_cases hl : F'.length ≤ N
  · exact hmin F' ⟨hF', hl⟩
  · have hne' : F' ≠ [] := by rintro rfl; simp at hl
    have h1 := weight_ge_length (fun x y hxy => hδe s(x, y) hxy) _ hF'.chain hne'
    have h2 : (N : ℝ) < F'.length := by exact_mod_cast not_le.1 hl
    have h3 : C / δ * δ = C := div_mul_cancel₀ _ hδ.ne'
    have h4 := hmin q.support ⟨h0, by
      have h1 := weight_ge_length (fun x y hxy => hδe s(x, y) hxy) _ h0.chain (by simp)
      have h2 : ((q.support.length : ℝ) - 1) ≤ C / δ := by rw [le_div_iff₀ hδ]; linarith
      exact_mod_cast (by linarith : (q.support.length : ℝ) ≤ N)⟩
    have h5 := mul_lt_mul_of_pos_right (by linarith : C / δ < F'.length - 1) hδ
    linarith

open Classical in
/-- **The replanning rule with the factor `fc`**, a function of the view. -/
noncomputable def replan (fc : (K : Known) → View K → ℝ) : Algorithm where
  next K V := if h : ∃ F, IsBest K V (fc K V) F then (h.choose[1]?).getD K.s else K.s

/-- The walk of an algorithm is never empty. -/
theorem run_ne_nil (A : Algorithm) (I : Instance) : ∀ k, run A I k ≠ []
  | 0 => by simp [run]
  | k + 1 => by
    simp only [run]
    split_ifs
    · simp
    · exact run_ne_nil A I k

/-- **The class is not empty**: every choice of factors in `[1, min(ϑ, 2)]` gives a replanning rule. -/
theorem replan_replans (fc : (K : Known) → View K → ℝ)
    (hfc : ∀ K V, 1 ≤ fc K V ∧ fc K V ≤ min K.vartheta 2) : Replans (replan fc) := by
  intro I k hk
  have hex := exists_best I (hfc I.known (view I (run (replan fc) I k))).1 _ (run_ne_nil (replan fc) I k)
  refine ⟨_, (hfc _ _).1, (hfc _ _).2, hex.choose, hex.choose_spec, ?_⟩
  have hnext : (replan fc).next I.known (view I (run (replan fc) I k)) =
      (hex.choose[1]?).getD I.known.s := by
    simp only [replan]
    exact dite_eq_left hex
  rw [hnext]
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hex.choose_spec
  generalize hex.choose = F at h1 h2 h3 h4
  match F, h1, h2, h4 with
  | [], _, h2, _ => simp at h2
  | [x], h1, h2, h4 =>
    exfalso
    apply hk
    have h5 : (run (replan fc) I k).getLast? = some x := h1.symm
    have h6 : x = I.known.t := by simpa using h2
    refine ⟨by rw [List.getLastD_eq_getLast?, h5, h6]; rfl, fun v => ?_⟩
    rcases h4 v with h | h
    · exact h
    · rw [List.mem_singleton] at h
      rw [h]
      exact List.mem_of_getLast? h5
  | x :: y :: l, _, _, _ => simp

/-- Replanning with the lower ends (`c = 1`) is a replanning rule. -/
theorem replan_lower : Replans (replan fun _ _ => 1) :=
  replan_replans _ fun K _ => ⟨le_rfl, le_min (one_le_vartheta K) one_le_two⟩

/-- Replanning with the factor `min(ϑ, 2)`, for `ϑ ≤ 2` with the upper ends of uniform intervals, is a replanning
rule. -/
theorem replan_upper : Replans (replan fun K _ => min K.vartheta 2) :=
  replan_replans _ fun K _ => ⟨le_min (one_le_vartheta K) one_le_two, le_rfl⟩

end rules

/-! ## The instance -/

section inst
variable {M b : ℕ} {κ ε θ : ℝ}

/-- The graph of the family on the nodes `0, …, 2M+2`. -/
def graph (M : ℕ) : SimpleGraph (Fin (2 * M + 3)) where
  Adj x y := Edge M x y
  symm := ⟨fun x y h => by unfold Edge at h ⊢; omega⟩
  loopless := ⟨fun x h => by unfold Edge at h; omega⟩

theorem graph_connected (M : ℕ) : (graph M).Connected := by
  have h : ∀ n (hn : n < 2 * M + 3), (graph M).Reachable ⟨0, by omega⟩ ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => exact fun _ => SimpleGraph.Reachable.refl _
    | succ n ih =>
      intro hn
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show Edge M n (n + 1)
      unfold Edge; omega
  have : Nonempty (Fin (2 * M + 3)) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun x y => (h x.1 x.2).symm.trans (h y.1 y.2)⟩

/-- The lower ends on unordered pairs. -/
noncomputable def loE (M b : ℕ) (κ ε : ℝ) : Sym2 (Fin (2 * M + 3)) → ℝ :=
  Sym2.lift ⟨fun x y => lo M b κ ε x y, fun x y => lo_symm x.1 y.1⟩

/-- The true weights on unordered pairs. -/
noncomputable def wtE (M b : ℕ) (ε : ℝ) : Sym2 (Fin (2 * M + 3)) → ℝ :=
  Sym2.lift ⟨fun x y => wt M b ε x y, fun x y => wt_symm x.1 y.1⟩

/-- The conditions on the parameters of the instance. -/
structure Fits (M b : ℕ) (κ ε θ : ℝ) : Prop where
  hM : 1 ≤ M
  hκ : 1 / 2 ≤ κ
  hκ1 : κ ≤ 1
  hε : 0 < ε
  hθ : 1 ≤ θ
  hκθ : 1 ≤ θ * κ

theorem Fits.bounds (H : Fits M b κ ε θ) {x y : ℕ} (e : Edge M x y) :
    0 < lo M b κ ε x y ∧ lo M b κ ε x y ≤ wt M b ε x y ∧ wt M b ε x y ≤ θ * lo M b κ ε x y ∧
      1 ≤ wt M b ε x y := by
  obtain ⟨hM, hκ, hκ1, hε, hθ, hκθ⟩ := H
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have key : ∀ x : ℝ, 0 < x → 0 < κ * x ∧ κ * x ≤ x ∧ x ≤ θ * (κ * x) := fun x hx =>
    ⟨by positivity, by nlinarith, by nlinarith⟩
  have key' : ∀ x : ℝ, 0 < x → x ≤ θ * x := fun x hx => by nlinarith
  rcases weight_cases (b := b) (κ := κ) (ε := ε) hM e with h | h | h | h | ⟨-, h⟩
  · rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2]
    exact ⟨by linarith, le_rfl, key' _ (by linarith), by linarith⟩
  · rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2]
    obtain ⟨h1, h2, h3⟩ := key (1 + ε) (by linarith)
    exact ⟨h1, h2, h3, by linarith⟩
  · rw [h.2.2.2.2.1, h.2.2.2.2.2, mul_comm 2 κ]
    obtain ⟨h1, h2, h3⟩ := key 2 (by linarith)
    exact ⟨h1, h2, h3, by linarith⟩
  · rw [h.2.2.2.2.1, h.2.2.2.2.2]
    obtain ⟨h1, h2, h3⟩ := key (2 * M + b) (by linarith)
    exact ⟨h1, h2, h3, by linarith⟩
  · rw [h.2.2.2.2.1, h.2.2.2.2.2]
    exact ⟨by linarith, le_rfl, key' _ (by linarith), by linarith⟩

/-- The known data: every interval is `[lo, θ lo]`; start `0`, end `t = 2M+2`. -/
noncomputable abbrev famKnown (H : Fits M b κ ε θ) : Known where
  n := 2 * M + 3
  G := graph M
  connected := graph_connected M
  lo := loE M b κ ε
  hi e := θ * loE M b κ ε e
  lo_pos e he := by
    induction e with
    | h x y => exact (H.bounds (show Edge M x y from he)).1
  lo_le_hi e he := by
    induction e with
    | h x y =>
      have h := H.bounds (show Edge M x y from he)
      exact h.2.1.trans h.2.2.1
  s := ⟨0, by omega⟩
  t := ⟨2 * M + 2, by omega⟩
  s_ne_t := by simp [Fin.ext_iff]

/-- The instance. -/
noncomputable abbrev fam (H : Fits M b κ ε θ) : Instance where
  known := famKnown H
  w := wtE M b ε
  w_mem e he := by
    induction e with
    | h x y =>
      have h := H.bounds (show Edge M x y from he)
      exact ⟨h.2.1, h.2.2.1⟩

theorem fam_vartheta (H : Fits M b κ ε θ) : (fam H).known.vartheta = θ := by
  have : Nonempty (famKnown H).G.edgeSet :=
    ⟨⟨s((⟨0, by omega⟩ : Fin (2 * M + 3)), (⟨1, by omega⟩ : Fin (2 * M + 3))),
      show Edge M 0 1 by unfold Edge; omega⟩⟩
  have hc : ∀ e : (famKnown H).G.edgeSet, (famKnown H).hi e / (famKnown H).lo e = θ :=
    fun e => mul_div_cancel_right₀ θ ((famKnown H).lo_pos e e.2).ne'
  show (famKnown H).vartheta = θ
  simp only [Known.vartheta, hc, ciSup_const]

theorem p_lt (M k : ℕ) : p M k < 2 * M + 3 := by unfold p; split_ifs <;> omega

/-- The robot's node after `k` steps, as a node of the graph. -/
def pF (M k : ℕ) : Fin (2 * M + 3) := ⟨p M k, p_lt M k⟩

/-- The weight of a walk in the graph, computed on the numbers of the nodes. -/
theorem weight_map {n : ℕ} {g : Sym2 (Fin n) → ℝ} {f : ℕ → ℕ → ℝ} (h : ∀ x y : Fin n, g s(x, y) = f x y) :
    ∀ l : List (Fin n), walkWeight g l = stepSum f (l.map Fin.val)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [walkWeight, List.map_cons, stepSum]
    rw [weight_map h (b :: l), h, List.map_cons]

/-- A walk in the graph is a walk on the numbers. -/
theorem walk_map {v : Fin (2 * M + 3)} {F : List (Fin (2 * M + 3))} (h1 : (v :: F).IsChain (graph M).Adj)
    (h2 : (v :: F).getLast? = some ⟨2 * M + 2, by omega⟩) : Walk M v (F.map Fin.val) := by
  constructor
  · rw [← List.map_cons, List.isChain_map]
    exact h1
  · rw [← List.map_cons, List.getLast?_map, h2]
    rfl

theorem mem_walk {k : ℕ} {x : Fin (2 * M + 3)} (hk : k ≤ 2 * M + 2) :
    x ∈ (List.range (k + 1)).map (pF M) ↔ Vis M k x := by
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact (vis_p (by omega) hk).2 (by omega)
  · intro h
    obtain ⟨j, hj, e⟩ := exists_p (M := M) (x := x) (Nat.lt_succ_iff.1 x.2)
    rw [← e, vis_p hj hk] at h
    exact ⟨j, List.mem_range.2 (by omega), Fin.ext e⟩

theorem last_walk (k : ℕ) : ((List.range (k + 1)).map (pF M)).getLast? = some (pF M k) := by
  rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]

/-- The robot's own completion. -/
theorem completes_rest (H : Fits M b κ ε θ) {k : ℕ} (hk : k ≤ 2 * M + 2) :
    Completes (famKnown H) ((List.range (k + 1)).map (pF M))
      ((List.range' k (2 * M + 3 - k)).map (pF M)) := by
  have pt : pF M (2 * M + 2) = ⟨2 * M + 2, by omega⟩ := by
    apply Fin.ext; show p M (2 * M + 2) = 2 * M + 2; unfold p; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, fun v => ?_⟩
  · rw [last_walk, show 2 * M + 3 - k = (2 * M + 2 - k) + 1 by omega, List.range'_succ]
    rfl
  · rw [show 2 * M + 3 - k = (2 * M + 2 - k) + 1 by omega, List.range'_concat, List.map_append,
      List.map_singleton, List.getLast?_concat, one_mul, show k + (2 * M + 2 - k) = 2 * M + 2 by omega, pt]
  · rw [List.isChain_map]
    have h : ∀ n j, j + n = 2 * M + 3 →
        (List.range' j n).IsChain fun x y => (graph M).Adj (pF M x) (pF M y) := by
      intro n
      induction n with
      | zero => intro j _; simp
      | succ n ih =>
        intro j hj
        rcases n with _ | n
        · simp
        · have h1 := ih (j + 1) (by omega)
          rw [List.range'_succ] at h1 ⊢
          rw [List.range'_succ, List.isChain_cons_cons]
          exact ⟨p_edge (by omega), h1⟩
    exact h _ _ (by omega)
  · obtain ⟨j, hj, e⟩ := exists_p (M := M) (x := v) (by have := v.2; show v.1 ≤ _; exact Nat.lt_succ_iff.1 this)
    rcases Nat.lt_or_ge k j with h | h
    · exact Or.inr (List.mem_map.2 ⟨j, List.mem_range'_1.2 ⟨by omega, by omega⟩, Fin.ext e⟩)
    · exact Or.inl (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), Fin.ext e⟩)

/-- **Every replanning rule follows the walk** over the even nodes, back over the odd ones, and to `t`. -/
theorem run_fam (H : Fits M b κ ε θ) (hε1 : ε ≤ 1 / 2) (hb : κ * (6 * M + b + 4) ≤ 2 * M + b + 4)
    (hκ2 : min θ 2 * κ ≤ 1) {A : Algorithm} (hA : Replans A) :
    ∀ k, k ≤ 2 * M + 2 → run A (fam H) k = (List.range (k + 1)).map (pF M)
  | 0, _ => by
    simp only [run]
    rfl
  | k + 1, hk => by
    have ih := run_fam H hε1 hb hκ2 hA k (by omega)
    have hnd : ¬ Done (fam H).known (run A (fam H) k) := by
      rw [ih]
      rintro ⟨-, h⟩
      have := (mem_walk (by omega)).1 (h ⟨2 * M + 2, by show _ < 2 * M + 3; omega⟩)
      unfold Vis at this
      dsimp only at this
      omega
    obtain ⟨c, hc1, hc2, F, ⟨hF, hmin⟩, hnext⟩ := hA (fam H) k hnd
    rw [fam_vartheta H] at hc2
    have G : Good M b κ ε c := ⟨H.hM, H.hκ, H.hε, hε1, hb, hc1,
      (mul_le_mul_of_nonneg_right hc2 (by linarith [H.hκ])).trans hκ2⟩
    have hval : ∀ x y : Fin (2 * M + 3),
        value (view (fam H) (run A (fam H) k)) c s(x, y) = val M b κ ε k c x y := by
      intro x y
      have hiff : (∃ z ∈ run A (fam H) k, z ∈ s(x, y)) ↔ Vis M k x ∨ Vis M k y := by
        rw [ih, ← mem_walk (by omega), ← mem_walk (by omega)]
        constructor
        · rintro ⟨z, hz, h⟩
          rcases Sym2.mem_iff.1 h with rfl | rfl
          · exact Or.inl hz
          · exact Or.inr hz
        · rintro (h | h)
          · exact ⟨x, h, Sym2.mem_mk_left x y⟩
          · exact ⟨y, h, Sym2.mem_mk_right x y⟩
      unfold value view revealed val
      dsimp only
      by_cases h : Vis M k x ∨ Vis M k y
      · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; rfl
      · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]; rfl
    have hstep : A.next (fam H).known (view (fam H) (run A (fam H) k)) = pF M (k + 1) := by
      obtain ⟨h1, h2, h3, h4⟩ := hF
      have h1' : F.head? = some (pF M k) := by
        rw [h1]; show (run A (fam H) k).getLast? = _; rw [ih, last_walk]
      match F, h1', h2, h3, h4, hnext, hmin with
      | [], h, _, _, _, _, _ => simp at h
      | [x], _, _, _, _, h, _ => simp at h
      | x :: u :: F, h, h2, h3, h4, hnext, hmin =>
        have hx : x = pF M k := by simpa using h
        subst hx
        have hu : A.next (fam H).known (view (fam H) (run A (fam H) k)) = u := by simpa using hnext.symm
        rw [hu]
        by_contra hne
        have hw : Walk M (p M k) ((u :: F).map Fin.val) := walk_map h3 h2
        have hs := strict G (by omega : k ≤ 2 * M + 1) hw (fun j hj hj2 => by
          rcases h4 (pF M j) with h | h
          · exfalso
            have h' : pF M j ∈ run A (fam H) k := h
            rw [ih, mem_walk (by omega)] at h'
            have := (vis_p hj2 (by omega)).1 h'
            omega
          · rcases List.mem_cons.1 h with h | h
            · have := p_inj hj2 (by omega) (congrArg Fin.val h)
              omega
            · exact List.mem_map_of_mem (f := Fin.val) h)
          (fun h => hne (Fin.ext h))
        have hr : Completes (fam H).known (view (fam H) (run A (fam H) k)).walk
            ((List.range' k (2 * M + 3 - k)).map (pF M)) := by
          show Completes _ (run A (fam H) k) _
          rw [ih]; exact completes_rest H (by omega)
        have h5 := hmin _ hr
        rw [weight_map hval, weight_map hval, List.map_map] at h5
        exact absurd hs (not_lt.2 h5)
    have hlast : (run A (fam H) k).getLastD (fam H).known.s = pF M k := by
      rw [ih, List.getLastD_eq_getLast?, last_walk]; rfl
    simp only [run]
    rw [hstep, hlast, ite_eq_left (show (graph M).Adj (pF M k) (pF M (k + 1)) from p_edge (by omega)), ih,
      List.range_succ (n := k + 1), List.map_append, List.map_singleton]

/-- What a replanning rule travels on the instance. -/
theorem travelled_fam (H : Fits M b κ ε θ) (hε1 : ε ≤ 1 / 2)
    (hb : κ * (6 * M + b + 4) ≤ 2 * M + b + 4) (hκ2 : min θ 2 * κ ≤ 1) {A : Algorithm} (hA : Replans A) :
    Solves A (fam H) ∧ travelled A (fam H) = 6 * M + b + 1 + ε := by
  classical
  have hrun := run_fam H hε1 hb hκ2 hA
  have hdone : Done (fam H).known (run A (fam H) (2 * M + 2)) := by
    rw [hrun _ le_rfl]
    constructor
    · rw [List.getLastD_eq_getLast?, last_walk]
      apply Fin.ext
      show p M (2 * M + 2) = 2 * M + 2
      unfold p; split_ifs <;> omega
    · intro v
      have hv : v.1 < 2 * M + 3 := v.2
      exact (mem_walk le_rfl).2 (by unfold Vis; omega)
  have hs : ∃ k, Done (fam H).known (run A (fam H) k) := ⟨_, hdone⟩
  have hfind : Nat.find hs = 2 * M + 2 := by
    refine (Nat.find_eq_iff hs).2 ⟨hdone, fun k hk h => ?_⟩
    rw [hrun k (by omega)] at h
    have := (mem_walk (by omega)).1 (h.2 ⟨2 * M + 2, by show _ < 2 * M + 3; omega⟩)
    unfold Vis at this
    dsimp only at this
    omega
  refine ⟨hs, ?_⟩
  have hsum := sum_rest (M := M) (b := b) (ε := ε) (f := wt M b ε) (r := 1) (j₀ := 0)
    (fun j _ hj => by rw [(step_p (κ := κ) H.hM hj).1, one_mul]) (2 * M + 2) 0 le_rfl (by omega)
  unfold travelled
  rw [dite_eq_left hs, hfind, hrun _ le_rfl,
    weight_map (f := wt M b ε) (fun x y => rfl), List.map_map, List.range_eq_range']
  refine (hsum.trans ?_)
  unfold left
  rw [ite_eq_left (Nat.zero_le _)]
  push_cast; ring

/-- The walk along the line. -/
theorem line_sum (hM : 1 ≤ M) : ∀ n j, j + n = 2 * M →
    stepSum (wt M b ε) (List.range' j (n + 3)) = n * (1 + 2 * ε) + (1 + ε) + (b + 4)
  | 0, j, hj => by
    obtain rfl : j = 2 * M := by omega
    have e1 : wt M b ε (2 * M) (2 * M + 1) = 1 + ε := by
      unfold wt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have e2 : wt M b ε (2 * M + 1) (2 * M + 1 + 1) = b + 4 := by
      unfold wt; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    simp only [List.range'_succ, List.range'_zero, stepSum]
    rw [e1, e2]
    push_cast; ring
  | n + 1, j, hj => by
    have ih := line_sum hM n (j + 1) (by omega)
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, List.range'_succ]
    rw [show n + 3 = (n + 2) + 1 by ring, List.range'_succ] at ih ⊢
    simp only [stepSum]
    rw [ih]
    have : wt M b ε j (j + 1) = 1 + 2 * ε := by
      unfold wt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]
    push_cast; ring

/-- The offline optimum of the instance. -/
theorem opt_fam (H : Fits M b κ ε θ) :
    0 < opt (fam H) ∧ opt (fam H) ≤ 2 * M * (1 + 2 * ε) + (1 + ε) + (b + 4) := by
  have hlow : ∀ P, IsTour (fam H).known P → 1 ≤ walkWeight (fam H).w P := by
    rintro P ⟨h1, h2, h3, -⟩
    have h4 : 2 ≤ P.length := by
      match P, h1, h2 with
      | [], h1, _ => simp at h1
      | [x], h1, h2 =>
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
        exact absurd (h1.symm.trans h2) (fam H).known.s_ne_t
      | _ :: _ :: _, _, _ => simp
    have h5 := weight_ge_length (w := (fam H).w) (δ := 1)
      (fun x y hxy => (H.bounds (show Edge M x.1 y.1 from hxy)).2.2.2) P h3 (by rintro rfl; simp at h4)
    have h6 : (2 : ℝ) ≤ P.length := by exact_mod_cast h4
    linarith
  have hT : IsTour (fam H).known (List.finRange (2 * M + 3)) := by
    refine ⟨?_, ?_, ?_, fun v => List.mem_finRange v⟩
    · rw [List.finRange_succ]; rfl
    · rw [List.finRange_succ_last, List.getLast?_concat]; rfl
    · rw [List.isChain_iff_getElem]
      intro i hi
      rw [List.length_finRange] at hi
      show Edge M _ _
      simp only [List.getElem_finRange, Fin.val_cast]
      unfold Edge; omega
  have hW : walkWeight (fam H).w (List.finRange (2 * M + 3)) = 2 * M * (1 + 2 * ε) + (1 + ε) + (b + 4) := by
    have h := weight_map (g := wtE M b ε) (f := wt M b ε) (fun x y => rfl) (List.finRange (2 * M + 3))
    refine h.trans ?_
    have h1 : (List.finRange (2 * M + 3)).map Fin.val = List.range' 0 (2 * M + 3) := by
      rw [← List.range_eq_range']; simp
    rw [h1, line_sum H.hM (2 * M) 0 (by omega)]
    push_cast; ring
  constructor
  · refine zero_lt_one.trans_le (le_csInf ⟨_, _, hT, rfl⟩ ?_)
    rintro _ ⟨P, hP, rfl⟩
    exact hlow P hP
  · rw [← hW]
    exact csInf_le ⟨0, by rintro _ ⟨P, hP, rfl⟩; exact zero_le_one.trans (hlow P hP)⟩ ⟨_, hT, rfl⟩

end inst

/-! ## The result -/

/-- **One instance against all replanning rules.**  For every `θ > 1` and `δ > 0` there is an instance with `ϑ = θ` on
which every replanning rule explores the graph with ratio at least `min(θ, 2) - δ`. -/
theorem exists_instance {θ δ : ℝ} (hθ : 1 < θ) (hδ : 0 < δ) :
    ∃ I : Instance, I.known.vartheta = θ ∧
      ∀ A, Replans A → Solves A I ∧ min θ 2 - δ ≤ ratio A I := by
  set q := min θ 2 with hq
  have hq1 : 1 < q := lt_min hθ one_lt_two
  have hq2 : q ≤ 2 := min_le_right _ _
  have hqθ : q ≤ θ := min_le_left _ _
  set κ := 1 / q with hκ
  have hqκ : q * κ = 1 := by rw [hκ]; field_simp
  have hκ1 : κ < 1 := by nlinarith
  have hκ2 : 1 / 2 ≤ κ := by nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (13 / δ)
  set M := m + 1 with hMdef
  have hM : 1 ≤ M := by omega
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMδ : 13 ≤ δ * M := by
    have h1 : 13 / δ ≤ (M : ℝ) := by rw [hMdef]; push_cast; linarith
    rw [div_le_iff₀ hδ] at h1
    linarith
  set ε := min (δ / 8) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hεδ : ε ≤ δ / 8 := min_le_left _ _
  set β := (6 * κ - 2) * M / (1 - κ) with hβ
  have hβκ : β * (1 - κ) = (6 * κ - 2) * M := div_mul_cancel₀ _ (by linarith)
  have hβ0 : 0 ≤ β := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  set b := ⌈β⌉₊ with hb
  have hb1 : β ≤ b := Nat.le_ceil β
  have hb2 : (b : ℝ) ≤ β + 1 := (Nat.ceil_lt_add_one hβ0).le
  have H : Fits M b κ ε θ := ⟨hM, hκ2, hκ1.le, hε0, hθ.le, by nlinarith⟩
  have hgood : κ * (6 * M + b + 4) ≤ 2 * M + b + 4 := by nlinarith
  refine ⟨fam H, fam_vartheta H, fun A hA => ?_⟩
  obtain ⟨h1, h2⟩ := travelled_fam H hε1 hgood hqκ.le hA
  obtain ⟨h3, h4⟩ := opt_fam H
  refine ⟨h1, ?_⟩
  unfold ratio
  rw [le_div_iff₀ h3, h2]
  rcases le_or_gt (q - δ) 0 with h5 | h5
  · have := mul_nonpos_of_nonpos_of_nonneg h5 h3.le
    linarith [Nat.cast_nonneg (α := ℝ) b]
  refine (mul_le_mul_of_nonneg_left h4 h5.le).trans ?_
  -- `q (2M + β) = 6M + β`
  have e1 : q * (2 * M + β) = 6 * M + β := by
    have : κ * (6 * M + β) = 2 * M + β := by linarith
    rw [← this, ← mul_assoc, hqκ, one_mul]
  have e2 : q * (b - β) ≤ (b - β) + 1 := by nlinarith
  have e3 : ε * M ≤ δ / 8 * M := mul_le_mul_of_nonneg_right hεδ (by linarith)
  have e4 : q * (4 * (ε * M) + (1 + ε) + 4) ≤ 2 * (4 * (ε * M) + (1 + ε) + 4) :=
    mul_le_mul_of_nonneg_right hq2 (by positivity)
  have e5 : 0 ≤ δ * (4 * (ε * M) + (1 + ε) + (b + 4)) := by positivity
  nlinarith

/-- **No replanning rule has a ratio below `min(ϑ, 2)`**: if its ratio is at most `ρ` on all instances with `ϑ = θ`, then
`ρ ≥ min(θ, 2)`. -/
theorem replans_bound {A : Algorithm} (hA : Replans A) {θ ρ : ℝ} (hθ : 1 < θ)
    (h : ∀ I : Instance, I.known.vartheta = θ → ratio A I ≤ ρ) : min θ 2 ≤ ρ := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨I, h1, h2⟩ := exists_instance hθ hδ
  linarith [(h2 A hA).2, h I h1]

/-- Replanning with the lower ends of the unrevealed intervals has no ratio below `min(ϑ, 2)`. -/
theorem replan_lower_bound {θ ρ : ℝ} (hθ : 1 < θ)
    (h : ∀ I : Instance, I.known.vartheta = θ → ratio (replan fun _ _ => 1) I ≤ ρ) : min θ 2 ≤ ρ :=
  replans_bound replan_lower hθ h

/-- Replanning with the factor `min(ϑ, 2)` has no ratio below `min(ϑ, 2)`. -/
theorem replan_upper_bound {θ ρ : ℝ} (hθ : 1 < θ)
    (h : ∀ I : Instance, I.known.vartheta = θ → ratio (replan fun K _ => min K.vartheta 2) I ≤ ρ) :
    min θ 2 ≤ ρ :=
  replans_bound replan_upper hθ h

end MobilityMatters.Survey.OnlineExploration.EstimatesRule
