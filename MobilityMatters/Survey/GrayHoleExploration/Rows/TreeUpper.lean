module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.TreeAny
public import MobilityMatters.Formalization.Bound.GrayHoleExploration.TreeHome
public import MobilityMatters.Survey.GrayHoleExploration.Shared.PathPorts
public import MobilityMatters.Survey.GrayHoleExploration.TreeWalk
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Four and six agents explore every tree with a gray hole (hub task #6271)

One protocol explores every tree with a Byzantine black hole perpetually, without knowing its size, and
with `O(n log Δ)` bits per agent: four agents explore some component of the tree minus the hole, six
agents the component of the home.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Bhattacharya2025Perpetual] Cor. 37 p. 40 (Thm 4 p. 5, Cor. 35 p. 39 on paths): 4 agents, some component, `O(n log Δ)` bits | `tree_any_upper` | PROVED (the row) |
| [Bhattacharya2025Perpetual] Thm 36 p. 40 (Thm 5 p. 5, Thm 34 p. 39 on paths): 6 agents, the component of the home, `O(n log Δ)` bits | `tree_home_upper` | PROVED (the row) |
| the protocol, its correctness, its memory | `proto`, `explores`, `stateBound` | DEFINED, PROVED, PROVED |
| the study of the interventions of the hole (App. D) | `first_fail` | PROVED |
| the survivor behind the hole meets the scout (Sect. 3.2, Case II) | `far_good` | PROVED |
| necessity of four and six agents (Thms 6 and 7 p. 6) | — | not in this file (hub tasks #6269, #6270) |

The binary code `put`, the places `Y` and `off` of the pattern and the instance `pathInst` are in
`Shared/PathPorts`.

## The protocol

All agents know their identifier and the clock of the current excursion, not the size.

1. **Excursion.**  The team holds a path from the home, as pairs of ports, given by a depth-first walk of
   the tree.  Agents 0 to 3 go along the path and back in the pattern of the source (`Translate_Pattern`):
   in five rounds agents 0, 1 (`F`, `I2`) and 2, 3 (`I1`, `L`) move from two neighbouring nodes to the
   next two.  With a path of length `M` all agents are at the home at the clock `10 * M`; there they learn
   the ports and the degree at the end of the path, and the walk makes one step.
2. **A partner is missing.**  Then the hole is at a known place: agent 2 finds it at the last node of the
   pattern, agent 0 or agent 3 at the front node.  If the hole is ahead of the pattern, only agent 3
   dies, or agents 2 and 3, and agent 0 finds the hole when it is the front node.
3. **Four agents.**  The survivor explores its component by a depth-first walk that avoids the hole.
4. **Six agents.**  A survivor on the side of the home does the same.  One behind the hole waits.  Agents
   4 and 5 miss it at the home and follow the same path, agent 4 one node ahead and back.  The survivor
   knows when agent 4 enters the hole, and enters it in the same round.  If the hole destroys them, or
   they meet there, agent 4 does not come back to agent 5 as expected, and agent 5 knows the hole.

## Declared deviations

* The protocol follows the source, but each excursion follows one path of the depth-first walk and ends
  at the home; the source has phases of `2 ^ i` nodes.  So agents 4 and 5 only follow the last path,
  which has no repeated node.
* The team turns at the end of the path without a change of roles.
* Only one survivor per case is used; an agent that notices a missing partner in another case stops.
* The memory `bits` counts the state of an agent, at most `300 * (n * log2 Δ) + 300`; `Δ` is the largest
  degree.  A message is the state of the agent that tells it.

[Bhattacharya2025Perpetual]: Bhattacharya et al., Perpetual exploration in anonymous synchronous networks
with a Byzantine black hole.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.TreeUpper

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.Shared.PathPorts
open MobilityMatters.Survey.GrayHoleExploration.TreeWalk
open MobilityMatters.Papers.BlackHoleModel (NoLoops)

set_option linter.unusedSectionVars false

/-! ## The states and their numbers -/

/-- The states: on an excursion (path, port of arrival, degree of the end, clock); exploring the
component of a root whose port `p` leads to the hole; waiting to enter the hole; idle. -/
inductive Q where
  | N (c : List (ℕ × ℕ)) (e : Option ℕ) (d θ : ℕ)
  | X (p : ℕ) (e : Option ℕ) (c : List (ℕ × ℕ))
  | S (p r : ℕ)
  | J

/-- `put` is injective in both arguments: `put x r = put y s` implies `x = y` and `r = s`. -/
theorem put_inj : ∀ x y r s, put x r = put y s → x = y ∧ r = s := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y r s h
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · subst hx hy; rw [put_zero, put_zero] at h; omega
    · subst hx; rw [put_zero, put_pos hy] at h; omega
    · subst hy; rw [put_zero, put_pos hx] at h; omega
    · rw [put_pos hx, put_pos hy] at h
      obtain ⟨h1, h2⟩ := ih (x / 2) (by omega) (y / 2) r s (by omega)
      omega

/-- If `x < 2 ^ k`, then `put x r` is strictly below `4 ^ (k + 1) * (r + 1)`: writing `x` in
binary costs at most a factor `4` per bit, on top of the trailing `r`. -/
theorem put_lt (r : ℕ) : ∀ k x, x < 2 ^ k → put x r < 4 ^ (k + 1) * (r + 1) := by
  intro k
  induction k with
  | zero => intro x hx; have : x = 0 := by simpa using hx
            subst this; rw [put_zero]; omega
  | succ k ih =>
    intro x hx
    by_cases h : x = 0
    · subst h
      rw [put_zero]
      have : 4 ^ 1 ≤ 4 ^ (k + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    · rw [put_pos h]
      have h1 := ih (x / 2) (by rw [pow_succ] at hx; omega)
      have h2 : 4 ^ (k + 1 + 1) * (r + 1) = 4 * (4 ^ (k + 1) * (r + 1)) := by ring
      omega

/-- A list of numbers as a number. -/
def encL : List ℕ → ℕ
  | [] => 1
  | x :: l => put x (encL l)

/-- `encL` is injective: `encL l = encL m` implies `l = m`. -/
theorem encL_inj : ∀ l m, encL l = encL m → l = m
  | [], [], _ => rfl
  | [], y :: m, h => by have := two_le_put y (encL m); simp only [encL] at h; omega
  | x :: l, [], h => by have := two_le_put x (encL l); simp only [encL] at h; omega
  | x :: l, y :: m, h => by
    obtain ⟨h1, h2⟩ := put_inj _ _ _ _ h
    rw [h1, encL_inj l m h2]

/-- Every list of numbers encodes to at least `1` (`[]` encodes to `1`, and a cons encodes
through `put`, which is at least `2`). -/
theorem encL_pos (l : List ℕ) : 1 ≤ encL l := by
  cases l with
  | nil => exact le_refl _
  | cons x l => have := two_le_put x (encL l); simp only [encL]; omega

/-- Prepending `x` with `x < 2 ^ k` to `l` with `encL l + 1 ≤ 2 ^ b` gives
`encL (x :: l) + 1 ≤ 2 ^ (b + 2 * (k + 1))`: the bound on `encL l` is shifted by `2 * (k + 1)`
bits for the `k` bits of `x` and the end mark. -/
theorem encL_cons_lt {x k b : ℕ} {l : List ℕ} (hx : x < 2 ^ k) (hl : encL l + 1 ≤ 2 ^ b) :
    encL (x :: l) + 1 ≤ 2 ^ (b + 2 * (k + 1)) := by
  have h1 := put_lt (encL l) k x hx
  have h2 : 4 ^ (k + 1) * (encL l + 1) ≤ 4 ^ (k + 1) * 2 ^ b := Nat.mul_le_mul_left _ hl
  have h3 : 2 ^ (b + 2 * (k + 1)) = 4 ^ (k + 1) * 2 ^ b := by
    rw [pow_add, pow_mul]; ring
  simp only [encL]
  omega

/-- The pairs of a path as a list. -/
def flat : List (ℕ × ℕ) → List ℕ
  | [] => []
  | x :: c => x.1 :: x.2 :: flat c

/-- `flat` is injective: `flat c = flat d` implies `c = d` as lists of pairs. -/
theorem flat_inj : ∀ c d, flat c = flat d → c = d
  | [], [], _ => rfl
  | [], y :: m, h => by simp [flat] at h
  | x :: l, [], h => by simp [flat] at h
  | x :: l, y :: m, h => by
    simp only [flat, List.cons.injEq] at h
    rw [flat_inj l m h.2.2, Prod.ext h.1 h.2.1]

/-- An optional port as a number. -/
def oe : Option ℕ → ℕ
  | none => 0
  | some x => x + 1

/-- `oe` is injective: `oe a = oe b` implies `a = b` (`none` encodes to `0`, `some x` to `x + 1`). -/
theorem oe_inj {a b : Option ℕ} (h : oe a = oe b) : a = b := by
  cases a <;> cases b <;> simp_all [oe]

/-- The state of agent `i` as a list of numbers. -/
def toL : ℕ × Q → List ℕ
  | (i, .N c e d θ) => 0 :: i :: θ :: d :: oe e :: flat c
  | (i, .X p e c) => 1 :: i :: 0 :: p :: oe e :: flat c
  | (i, .S p r) => 2 :: i :: r :: [p]
  | (i, .J) => 3 :: i :: 0 :: []

/-- `toL` is injective: `toL a = toL b` implies `a = b`, recovering the agent and its state
`Q` from the tag and the encoded fields. -/
theorem toL_inj {a b : ℕ × Q} (h : toL a = toL b) : a = b := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  cases a <;> cases b <;> simp only [toL, List.cons.injEq] at h
  · obtain ⟨-, rfl, rfl, rfl, h1, h2⟩ := h
    rw [oe_inj h1, flat_inj _ _ h2]
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨-, rfl, -, rfl, h1, h2⟩ := h
    rw [oe_inj h1, flat_inj _ _ h2]
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨-, rfl, rfl, rfl, -⟩ := h; rfl
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨-, rfl, -⟩ := h; rfl

/-- The state as a number. -/
def enc (a : ℕ × Q) : ℕ := encL (toL a)

/-- `enc` is injective: `enc a = enc b` implies `a = b`, since `enc` is `encL` after `toL`
and both are injective. -/
theorem enc_inj : Function.Injective enc := fun _ _ h => toL_inj (encL_inj _ _ h)

noncomputable instance : Inhabited (ℕ × Q) := ⟨(0, .J)⟩

/-- The state of a number. -/
noncomputable def dec : ℕ → ℕ × Q := Function.invFun enc

/-- `dec` inverts `enc`: decoding the number `enc a` of a state `a : ℕ × Q` recovers `a`, since `dec` is `Function.invFun enc` and `enc` is injective. -/
theorem dec_enc (a : ℕ × Q) : dec (enc a) = a := Function.leftInverse_invFun enc_inj a

/-! ## The schedule of an excursion along a path of length `M` -/

/-- The place of agent `i` on the path at the clock `θ`.  Agents 0 to 3 are on the excursion until
`10 * M`; then agents 4 (scout) and 5 walk along the path. -/
def idx (i M θ : ℕ) : ℕ :=
  if θ = 0 then 0
  else if i < 4 then Y M ((θ - 1) / 5 + off i ((θ - 1) % 5))
  else if θ ≤ 10 * M then 0
  else if i = 4 ∧ (θ - 10 * M - 1) % 3 = 1 then (θ - 10 * M - 1) / 3 + 1
  else (θ - 10 * M - 1) / 3

/-- The partners that agent `i` expects at the clock `θ`, and what a missing one means: the hole is at
this place of the path (`some`), or no conclusion (`none`). -/
def chk (i M θ : ℕ) : List (ℕ × Option ℕ) :=
  if θ = 0 then []
  else if 10 * M < θ then
    (if i = 5 ∧ (θ - 10 * M - 1) % 3 = 2 then [(4, some ((θ - 10 * M - 1) / 3 + 1))] else [])
  else if i = 0 then (if (θ - 1) % 5 = 3 then [(1, some (Y M ((θ - 1) / 5 + 1)))] else [])
  else if i = 1 then (if (θ - 1) % 5 = 2 then [(2, none)] else [])
  else if i = 2 then
    (if (θ - 1) % 5 = 0 then [(3, none)]
      else if (θ - 1) % 5 = 2 then [(1, some (Y M ((θ - 1) / 5))), (3, none)]
      else if (θ - 1) % 5 = 4 then [(1, some (Y M ((θ - 1) / 5)))] else [])
  else if i = 3 then
    (if (θ - 1) % 5 = 0 ∧ 0 < (θ - 1) / 5 then [(2, some (Y M ((θ - 1) / 5)))] else [])
  else []

/-- The window formula for the excursion agents: for `i < 4` and a round `t < 5` within the `j`-th block of five rounds, the place of agent `i` at clock `5 * j + t + 1` is the folded place `Y M (j + off i t)`, where `off i t` is the agent's offset in the five-round pattern. -/
theorem idx_win {i M j t : ℕ} (hi : i < 4) (ht : t < 5) :
    idx i M (5 * j + t + 1) = Y M (j + off i t) := by
  have h1 : (5 * j + t + 1 - 1) / 5 = j := by omega
  have h2 : (5 * j + t + 1 - 1) % 5 = t := by omega
  unfold idx
  rw [ite_eq_right (by omega), ite_eq_left hi, h1, h2]

/-- At clock `0` every agent `i` is at place `0` of the path, for every path length `M`. -/
theorem idx_zero (i M : ℕ) : idx i M 0 = 0 := by simp [idx]

/-- Agents `i` with `4 ≤ i` wait at place `0` until the excursion ends: for `θ ≤ 10 * M`, `idx i M θ = 0`. -/
theorem idx_wait {i M θ : ℕ} (hi : 4 ≤ i) (h : θ ≤ 10 * M) : idx i M θ = 0 := by
  unfold idx
  split_ifs <;> omega

/-- After the excursion, in the three-round cycle indexed by `j` and `s < 3`, agent `i` with `4 ≤ i` is at place `j + 1` exactly when `i = 4` and `s = 1`, and at place `j` otherwise, at clock `10 * M + (3 * j + s) + 1`. -/
theorem idx_pair {i M j s : ℕ} (hi : 4 ≤ i) (hs : s < 3) :
    idx i M (10 * M + (3 * j + s) + 1) = if i = 4 ∧ s = 1 then j + 1 else j := by
  have h1 : (10 * M + (3 * j + s) + 1 - 10 * M - 1) / 3 = j := by omega
  have h2 : (10 * M + (3 * j + s) + 1 - 10 * M - 1) % 3 = s := by omega
  unfold idx
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), h1, h2]

/-- At clock `10 * M`, the end of the excursion, every agent `i` is back at place `0` of the path, for every path length `M`. -/
theorem idx_home {i M : ℕ} : idx i M (10 * M) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact idx_zero _ _
  by_cases hi : i < 4
  · have h : 10 * M = 5 * (2 * M - 1) + 4 + 1 := by omega
    rw [h, idx_win hi (by omega)]
    have : 1 ≤ off i 4 := by unfold off; split_ifs <;> omega
    unfold Y
    split_ifs <;> omega
  · exact idx_wait (by omega) (le_refl _)

/-- Throughout the schedule covered by `θ ≤ 13 * M + 1`, every agent `i` stays within the path: `idx i M θ ≤ M`. -/
theorem idx_le {i M θ : ℕ} (h : θ ≤ 13 * M + 1) : idx i M θ ≤ M := by
  unfold idx Y
  split_ifs <;> omega

/-- Within the five-round pattern, consecutive rounds differ by at most one offset: for `t < 4`, both `off i (t + 1) ≤ off i t + 1` and `off i t ≤ off i (t + 1) + 1` hold. -/
theorem off_step (i t : ℕ) (ht : t < 4) :
    off i (t + 1) ≤ off i t + 1 ∧ off i t ≤ off i (t + 1) + 1 := by
  unfold off
  split_ifs <;> omega

/-- The wrap from round `4` to round `0` of the next block of five: `off i 4 ≤ off i 0 + 1`, `off i 0 ≤ off i 4`, and the starting offset satisfies `off i 0 ≤ 1`. -/
theorem off_wrap (i : ℕ) : off i 4 ≤ off i 0 + 1 ∧ off i 0 ≤ off i 4 ∧ off i 0 ≤ 1 := by
  by_cases h0 : i = 0
  · subst h0; decide
  by_cases h1 : i = 1
  · subst h1; decide
  by_cases h2 : i = 2
  · subst h2; decide
  simp [off, h0, h1, h2]

/-- One clock step moves an agent by at most one place: for `θ < 13 * M + 1`, both `idx i M (θ + 1) ≤ idx i M θ + 1` and `idx i M θ ≤ idx i M (θ + 1) + 1` hold, under `h'`, which excludes the step from `θ = 10 * M` for agents `i < 4`. -/
theorem idx_step {i M θ : ℕ} (h : θ < 13 * M + 1) (h' : θ ≠ 10 * M ∨ 4 ≤ i) :
    idx i M (θ + 1) ≤ idx i M θ + 1 ∧ idx i M θ ≤ idx i M (θ + 1) + 1 := by
  by_cases hi : i < 4
  · rcases Nat.eq_zero_or_pos θ with rfl | hθ
    · have h1 := idx_win (M := M) (j := 0) (t := 0) hi (by omega)
      have h2 := off_wrap i
      have h3 := h2.2.2
      simp only [Nat.mul_zero, Nat.zero_add] at h1 ⊢
      rw [h1, idx_zero]
      refine ⟨?_, by omega⟩
      unfold Y; split_ifs <;> omega
    · obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 5 ∧ θ = 5 * j + t + 1 :=
        ⟨(θ - 1) / 5, (θ - 1) % 5, by omega, by omega⟩
      rw [idx_win hi ht]
      by_cases h4 : t = 4
      · subst h4
        have : 5 * j + 4 + 1 + 1 = 5 * (j + 1) + 0 + 1 := by omega
        rw [this, idx_win (t := 0) hi (by omega)]
        have := off_wrap i
        exact ⟨Y_near (by omega) (by omega), Y_near (by omega) (by omega)⟩
      · have : 5 * j + t + 1 + 1 = 5 * j + (t + 1) + 1 := by omega
        rw [this, idx_win hi (by omega)]
        have := off_step i t (by omega)
        exact ⟨Y_near (by omega) (by omega), Y_near (by omega) (by omega)⟩
  · by_cases hθ : θ < 10 * M + 1
    · rw [idx_wait (by omega) (by omega : θ ≤ 10 * M)]
      by_cases h2 : θ + 1 ≤ 10 * M
      · rw [idx_wait (by omega) h2]; omega
      · have : θ = 10 * M := by omega
        subst this
        simp [idx, hi]
    · obtain ⟨j, s, hs, rfl⟩ : ∃ j s, s < 3 ∧ θ = 10 * M + (3 * j + s) + 1 :=
        ⟨(θ - 10 * M - 1) / 3, (θ - 10 * M - 1) % 3, by omega, by omega⟩
      rw [idx_pair (i := i) (by omega) hs]
      by_cases h2 : s = 2
      · subst h2
        have : 10 * M + (3 * j + 2) + 1 + 1 = 10 * M + (3 * (j + 1) + 0) + 1 := by omega
        rw [this, idx_pair (s := 0) (by omega) (by omega)]
        simp
        omega
      · have : 10 * M + (3 * j + s) + 1 + 1 = 10 * M + (3 * j + (s + 1)) + 1 := by omega
        rw [this, idx_pair (j := j) (s := s + 1) (by omega) (by omega)]
        split_ifs <;> omega

/-- Every partner `(a, v)` listed by `chk i M θ` for agent `i` at clock `θ` on a path of
length `M` is a different agent (`a ≠ i`), among the first five (`a < 5`), and, when
`i < 4`, among the excursion agents (`a < 4`). It is at the same place of the path as
`i` (`idx a M θ = idx i M θ`). If `v = some m`, the alleged hole place `m` lies on the
path (`m ≤ M`) and is next to `i`'s place: `m + 1 = idx i M θ` or `idx i M θ + 1 = m`.
The bound `hθ : θ ≤ 13 * M + 1` covers the excursion and the following three-round
cycle. -/
theorem chk_spec {i M θ a : ℕ} {v : Option ℕ} (hθ : θ ≤ 13 * M + 1) (h : (a, v) ∈ chk i M θ) :
    a ≠ i ∧ a < 5 ∧ (i < 4 → a < 4) ∧ idx a M θ = idx i M θ ∧
      ∀ m, v = some m → m ≤ M ∧ (m + 1 = idx i M θ ∨ idx i M θ + 1 = m) := by
  rcases Nat.eq_zero_or_pos θ with rfl | h0
  · simp [chk] at h
  by_cases hθ' : 10 * M < θ
  · unfold chk at h
    rw [ite_eq_right (by omega), ite_eq_left hθ'] at h
    split_ifs at h with h1
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, h1⟩ := h1
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · unfold idx; split_ifs <;> omega
      · intro m hm
        obtain rfl := Option.some.inj hm
        unfold idx
        split_ifs <;> omega
    · simp at h
  · obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 5 ∧ θ = 5 * j + t + 1 :=
      ⟨(θ - 1) / 5, (θ - 1) % 5, by omega, by omega⟩
    have h1 : (5 * j + t + 1 - 1) / 5 = j := by omega
    have h2 : (5 * j + t + 1 - 1) % 5 = t := by omega
    unfold chk at h
    rw [ite_eq_right (by omega), ite_eq_right hθ', h1, h2] at h
    have hY : ∀ a b : ℕ, a + 1 = b → b ≤ 2 * M → Y M a ≤ M ∧ Y M b ≤ M ∧
        (Y M a + 1 = Y M b ∨ Y M b + 1 = Y M a) := by
      intro a b h h'; unfold Y; split_ifs <;> omega
    split_ifs at h with a1 a2 a3 a4 a5 a6 a7 a8 a9 <;>
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
    · obtain ⟨rfl, rfl⟩ := h
      subst a1 a2
      rw [idx_win (by omega) (by omega), idx_win (by omega) (by omega)]
      refine ⟨by omega, by omega, by omega, rfl, ?_⟩
      intro m hm
      obtain rfl := Option.some.inj hm
      have := hY j (j + 1) rfl (by omega)
      simp only [off]; simp; omega
    · obtain ⟨rfl, rfl⟩ := h
      subst a3 a4
      rw [idx_win (by omega) (by omega), idx_win (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega, rfl, by simp⟩
    · obtain ⟨rfl, rfl⟩ := h
      subst a5 a6
      rw [idx_win (t := 0) (by omega) (by omega), idx_win (t := 0) (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega, rfl, by simp⟩
    · subst a5 a7
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [idx_win (by omega) (by omega), idx_win (by omega) (by omega)]
        refine ⟨by omega, by omega, by omega, rfl, ?_⟩
        intro m hm
        obtain rfl := Option.some.inj hm
        have := hY j (j + 1) rfl (by omega)
        simp only [off]; simp; omega
      · rw [idx_win (by omega) (by omega), idx_win (by omega) (by omega)]
        exact ⟨by omega, by omega, by omega, rfl, by simp⟩
    · obtain ⟨rfl, rfl⟩ := h
      subst a5 a8
      rw [idx_win (by omega) (by omega), idx_win (by omega) (by omega)]
      refine ⟨by omega, by omega, by omega, rfl, ?_⟩
      intro m hm
      obtain rfl := Option.some.inj hm
      have := hY j (j + 1) rfl (by omega)
      simp only [off]; simp; omega
    · obtain ⟨rfl, rfl⟩ := h
      obtain ⟨a10, a11⟩ := by assumption
      subst a9 a10
      rw [idx_win (t := 0) (by omega) (by omega), idx_win (t := 0) (by omega) (by omega)]
      refine ⟨by omega, by omega, by omega, rfl, ?_⟩
      intro m hm
      obtain rfl := Option.some.inj hm
      have := hY j (j + 1) rfl (by omega)
      simp only [off]; simp; omega

/-! ## The rule -/

/-- The agent is on an excursion. -/
def isN : Option Q → Bool
  | some (.N _ _ _ _) => true
  | _ => false

/-- The agent has just entered the hole and tells it. -/
def isS0 : Option Q → Bool
  | some (.S _ 0) => true
  | _ => false

/-- The port of departure at the place `a` of the path. -/
def out (c : List (ℕ × ℕ)) (a : ℕ) : ℕ := (c.getD (c.length - a - 1) (0, 0)).1

/-- The port back at the place `a` of the path. -/
def inn (c : List (ℕ × ℕ)) (a : ℕ) : ℕ := (c.getD (c.length - a) (0, 0)).2

/-- The port from the place `a` to the place `b`, a neighbour or `a` itself. -/
def port (c : List (ℕ × ℕ)) (a b : ℕ) : Option ℕ :=
  if a = b then none else if a < b then some (out c a) else some (inn c a)

/-- The agent at the end of the path learns the port of arrival. -/
def learn (c : List (ℕ × ℕ)) (e : Option ℕ) (ent : ℕ) : List (ℕ × ℕ) × ℕ :=
  match e with
  | some e => (c, e)
  | none => (match c with
    | [] => []
    | x :: c => (x.1, ent) :: c, ent)

/-- One step of the depth-first walk, before the port of arrival is known. -/
def vs (fb : Option ℕ) (c : List (ℕ × ℕ)) (e d : ℕ) : Option ℕ × Option ℕ × List (ℕ × ℕ) :=
  if back fb c = some ((e + 1) % d) then
    match c with
    | [] => (none, some ((e + 1) % d), [])
    | x :: c => (some ((e + 1) % d), some x.1, c)
  else (some ((e + 1) % d), none, ((e + 1) % d, 0) :: c)

/-- The verdict of the first missing partner. -/
def absent (pr : ℕ → Option Q) (l : List (ℕ × Option ℕ)) : Option (Option ℕ) :=
  (l.find? fun x => !isN (pr x.1)).map Prod.snd

/-- The state of an agent that knows the hole at the place `m` of the path: at a place after `m` it waits
to enter the hole together with the scout (if the home must be kept), otherwise it explores. -/
def know (hm : Bool) (c : List (ℕ × ℕ)) (M θ a m : ℕ) : Q :=
  if hm = true ∧ m < a then .S ((port c a m).getD 0) (10 * M + 3 * m - 2 - θ)
  else .X ((port c a m).getD 0) (some ((port c a m).getD 0)) []

/-- What agent 0 tells at the home. -/
def told : Q → Option Q → List (ℕ × ℕ) × Option ℕ × ℕ
  | _, some (.N c e d _) => (c, e, d)
  | .N c e d _, _ => (c, e, d)
  | _, _ => ([], none, 0)

/-- **The rule.** -/
def rule (hm : Bool) (i : ℕ) (q : Q) (dg ent : ℕ) (pr : ℕ → Option Q) : Q × Option ℕ :=
  match q with
  | .J => (.J, none)
  | .S p r => if r = 0 then (.J, none) else (.S p (r - 1), if r = 1 then some p else none)
  | .X p e c =>
    let l := learn c e ent
    let v := vs (some p) l.1 l.2 dg
    (.X p v.2.1 v.2.2, v.1)
  | .N c e d θ =>
    let M := c.length
    let a := idx i M θ
    let l := if a = M then learn c e ent else (c, e.getD 0)
    let e' := if a = M then some l.2 else e
    let d' := if a = M then dg else d
    if θ = 10 * M ∧ ∀ j < 4, j ≠ i → isN (pr j) = true then
      let s := if i = 0 then (c, e, d) else told q (pr 0)
      let v := vs none s.1 (s.2.1.getD 0) (if s.1 = [] then dg else s.2.2)
      (.N v.2.2 v.2.1 0 0, none)
    else match absent pr (chk i M θ) with
      | some (some m) => (know hm l.1 M θ a m, none)
      | some none => (.J, none)
      | none =>
        if (i < 4 ∧ θ = 10 * M) ∨ 13 * M + 1 ≤ θ ∨ (i = 4 ∧ 10 * M < θ ∧ ∃ j < 4, isS0 (pr j) = true) then
          (.J, none)
        else (.N l.1 e' d' (θ + 1), port l.1 a (idx i M (θ + 1)))

/-- The state of the mate `j`. -/
noncomputable def prt (l : List (ℕ × ℕ)) (j : ℕ) : Option Q :=
  (l.find? fun x => x.1 == j).map fun x => (dec x.2).2

/-- **The protocol**; `hm`: the home component must be explored. -/
noncomputable def proto (hm : Bool) : Proto where
  init i := enc (i, .N [] (some 0) 0 0)
  say s := s
  act s v :=
    let z := rule hm (dec s).1 (dec s).2 v.deg (v.entry.getD 0) (prt v.mates)
    (enc ((dec s).1, z.1), ⟨z.2, none, .keep⟩)

/-! ## Places on the path -/

variable {n D k : ℕ} {G : PortGraph (Fin n) D}

/-- The node at the place `m` of the path `c`. -/
def xn (G : PortGraph (Fin n) D) (h : Fin n) (c : List (ℕ × ℕ)) (m : ℕ) : Fin n :=
  node G h (c.drop (c.length - m))

/-- Place `0` of the path `c` from `h` is the start `h` itself: `xn G h c 0` drops
`c.length` pairs, leaving `[]`, whose end `node G h []` is `h`. -/
theorem xn_zero (h : Fin n) (c : List (ℕ × ℕ)) : xn G h c 0 = h := by simp [xn, node]

/-- Place `c.length` of the path `c` from `h` is its end: `xn G h c c.length` drops
`0` pairs, leaving `c` itself, so it is `node G h c`. -/
theorem xn_top (h : Fin n) (c : List (ℕ × ℕ)) : xn G h c c.length = node G h c := by simp [xn]

/-- Dropping the first `j` pairs of a valid path preserves validity: if `c` is a
`Valid G fb h c` path from `h`, so is `c.drop j`, the suffix after those pairs. -/
theorem valid_drop {fb : Option ℕ} {h : Fin n} : ∀ (j : ℕ) (c : List (ℕ × ℕ)), Valid G fb h c →
    Valid G fb h (c.drop j)
  | 0, _, hc => by simpa using hc
  | j + 1, [], _ => by simp [Valid]
  | j + 1, x :: c, hc => by simpa using valid_drop j c hc.1

/-- Splitting off the pair at place `a` from the suffix of `c` starting at place `a`:
when `a < c.length`, `c.drop (c.length - (a + 1))` is the pair recorded at index
`c.length - a - 1` (the pair for the step from place `a` to place `a + 1`, since `c`
holds the pairs last first) consed onto `c.drop (c.length - a)`. -/
theorem drop_step {c : List (ℕ × ℕ)} {a : ℕ} (ha : a < c.length) :
    c.drop (c.length - (a + 1)) = c.getD (c.length - a - 1) (0, 0) :: c.drop (c.length - a) := by
  have h1 : c.length - (a + 1) < c.length := by omega
  rw [List.drop_eq_getElem_cons h1]
  have h2 : c.length - (a + 1) + 1 = c.length - a := by omega
  have h3 : c.length - a - 1 = c.length - (a + 1) := by omega
  rw [h2, h3]
  simp [List.getD, List.getElem?_eq_getElem h1]

/-- The end of a suffix occurs among the nodes of the whole path: if `c' <:+ c`,
then `node G h c' ∈ nodes G h c`, since `c'` is a suffix of the port list and its
endpoint is one of the path's nodes. -/
theorem suffix_mem {h : Fin n} {c' c : List (ℕ × ℕ)} (hs : c' <:+ c) : node G h c' ∈ nodes G h c := by
  induction c with
  | nil => rw [List.suffix_nil.1 hs]; simp [nodes, node]
  | cons x c ih =>
    rcases List.suffix_cons_iff.1 hs with rfl | hs
    · exact node_mem _ _
    · exact List.mem_cons_of_mem _ (ih hs)

/-- Distinct places of a valid path in a tree hold distinct nodes: if `G` has no
loops (`hl`), the simple graph `sg G hl` is acyclic (`hac`), `c` is a
`Valid G fb h c` path from `h`, and `a < b ≤ c.length`, then `xn G h c a ≠ xn G h c b`.
A valid path never turns back, and acyclicity makes its node list nodup. -/
theorem xn_ne (hl : NoLoops G) (hac : (sg G hl).IsAcyclic) {fb : Option ℕ} {h : Fin n}
    {c : List (ℕ × ℕ)} (hc : Valid G fb h c) {a b : ℕ} (hab : a < b) (hb : b ≤ c.length) :
    xn G h c a ≠ xn G h c b := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hv := valid_drop (c.length - (b + 1)) c hc
  have hnd := nodes_nodup hl hac hv
  unfold xn
  rw [drop_step (by omega)] at hnd ⊢
  simp only [nodes, List.nodup_cons] at hnd
  intro he
  apply hnd.1
  rw [← he]
  apply suffix_mem
  have : c.length - a = (c.length - b) + (b - a) := by omega
  rw [this, ← List.drop_drop]
  exact List.drop_suffix _ _

/-- The place of a node on a valid path in a tree is determined by the node: under
the same hypotheses as `xn_ne` (`hl`, `hac`, `hc : Valid G fb h c`), if
`a ≤ c.length`, `b ≤ c.length` and `xn G h c a = xn G h c b`, then `a = b`. -/
theorem xn_inj (hl : NoLoops G) (hac : (sg G hl).IsAcyclic) {fb : Option ℕ} {h : Fin n}
    {c : List (ℕ × ℕ)} (hc : Valid G fb h c) {a b : ℕ} (ha : a ≤ c.length) (hb : b ≤ c.length)
    (he : xn G h c a = xn G h c b) : a = b := by
  rcases Nat.lt_trichotomy a b with h1 | h1 | h1
  · exact absurd he (xn_ne hl hac hc h1 hb)
  · exact h1
  · exact absurd he.symm (xn_ne hl hac hc h1 ha)

/-- The stored path and port of arrival, against the true ones: the last port of arrival may be missing. -/
def RepW (s : ℕ × List (ℕ × ℕ)) (c : List (ℕ × ℕ)) (e : Option ℕ) : Prop :=
  (c = s.2 ∧ e = some s.1) ∨ (e = none ∧ ∃ x c', s.2 = x :: c' ∧ c = (x.1, 0) :: c' ∧ s.1 = x.2)

/-- The entry port is the last port of arrival of the path. -/
def EntOk (s : ℕ × List (ℕ × ℕ)) (en : Option ℕ) : Prop := ∀ x c', s.2 = x :: c' → en = some x.2

/-- A path `c` that represents the true state `s` has the same length as the true
path `s.2`: whether `RepW s c e` holds exactly (`c = s.2`) or with the last arrival
port missing (`e = none` and only the first pair of `s.2` differs, its second
component replaced by `0`), the number of pairs is unchanged. -/
theorem RepW.len {s : ℕ × List (ℕ × ℕ)} {c : List (ℕ × ℕ)} {e : Option ℕ} (h : RepW s c e) :
    c.length = s.2.length := by
  rcases h with ⟨rfl, -⟩ | ⟨-, x, c', h1, rfl, -⟩
  · rfl
  · simp [h1]

/-- Learning restores the true state from a representation: if `RepW s c e` holds
and, when the stored arrival port is missing (`e = none`), the entry port `en`
satisfies `EntOk s en` (so `en = some x.2` for the first pair `x` of `s.2`), then
`learn c e (en.getD 0) = (s.2, s.1)`, the true path together with its entry port. -/
theorem learn_spec {s : ℕ × List (ℕ × ℕ)} {c : List (ℕ × ℕ)} {e en : Option ℕ} (h : RepW s c e)
    (he : e = none → EntOk s en) : learn c e (en.getD 0) = (s.2, s.1) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, x, c', h1, rfl, h2⟩
  · rfl
  · have := he rfl x c' h1
    subst this
    simp [learn, h1, h2]

/-- The stored path is good enough to move from the place `a`. -/
def Agree (s : ℕ × List (ℕ × ℕ)) (a : ℕ) (c : List (ℕ × ℕ)) : Prop :=
  c = s.2 ∨ (a < s.2.length ∧ ∃ x c', s.2 = x :: c' ∧ c = (x.1, 0) :: c')

/-- Ports computed from a path that agrees with the true path `s.2` at place `a`
are the true ports: if `Agree s a c` holds (either `c = s.2`, or `a < s.2.length`
and `c` differs from `s.2` only in the second component of its first pair, replaced
by `0`), then `port c a b = port s.2 a b` for every `b`, since the departure and
arrival ports `out` and `inn` read the same entries. -/
theorem port_agree {s : ℕ × List (ℕ × ℕ)} {a b : ℕ} {c : List (ℕ × ℕ)} (h : Agree s a c) :
    port c a b = port s.2 a b := by
  rcases h with rfl | ⟨ha, x, c', h1, rfl⟩
  · rfl
  · rw [h1] at ha ⊢
    simp only [List.length_cons] at ha
    have h2 : out ((x.1, 0) :: c') a = out (x :: c') a := by
      unfold out
      simp only [List.length_cons]
      cases c'.length + 1 - a - 1 <;> simp
    have h3 : inn ((x.1, 0) :: c') a = inn (x :: c') a := by
      unfold inn
      simp only [List.length_cons]
      obtain ⟨z, hz⟩ : ∃ z, c'.length + 1 - a = z + 1 := ⟨c'.length - a, by omega⟩
      rw [hz]; simp
    unfold port
    rw [h2, h3]

/-- Moving between neighbouring places along a valid, agreeing path uses a genuine
port: if `s.2` is a `Valid G none h s.2` path from `h`, `Agree s a c` holds, and
`a`, `b ≤ s.2.length` with `a + 1 = b` or `b + 1 = a`, then there is a port `p`
with `port c a b = some p`, `p < G.degree (xn G h s.2 a)`, and
`nb G (xn G h s.2 a) p = xn G h s.2 b`. When `b = s.2.length`, the return port
`rv G (xn G h s.2 a) p` is the recorded entry port, i.e. `EntOk s (some (rv G (xn G h s.2 a) p))`. -/
theorem port_spec {s : ℕ × List (ℕ × ℕ)} {a b : ℕ} {c : List (ℕ × ℕ)} {h : Fin n}
    (hv : Valid G none h s.2) (hA : Agree s a c) (ha : a ≤ s.2.length) (hb : b ≤ s.2.length)
    (hab : a + 1 = b ∨ b + 1 = a) : ∃ p, port c a b = some p ∧ p < G.degree (xn G h s.2 a) ∧
      nb G (xn G h s.2 a) p = xn G h s.2 b ∧
      (b = s.2.length → EntOk s (some (rv G (xn G h s.2 a) p))) := by
  rw [port_agree hA]
  rcases hab with rfl | rfl
  · have h1 := valid_drop (s.2.length - (a + 1)) _ hv
    have h2 := drop_step (c := s.2) (a := a) (by omega)
    rw [h2] at h1
    refine ⟨out s.2 a, by simp [port], h1.2.1, ?_, ?_⟩
    · unfold xn; rw [h2]; rfl
    · intro hM x c' hx
      have h3 := h1.2.2.1
      have h5 : s.2 = s.2.getD (s.2.length - a - 1) (0, 0) :: s.2.drop (s.2.length - a) := by
        rw [← h2, hM, Nat.sub_self, List.drop_zero]
      have h6 := (List.cons.inj (hx.symm.trans h5)).1
      rw [h6, h3]
      rfl
  · have h1 := valid_drop (s.2.length - (b + 1)) _ hv
    have h2 := drop_step (c := s.2) (a := b) (by omega)
    rw [h2] at h1
    have h4 : s.2.length - (b + 1) = s.2.length - b - 1 := by omega
    refine ⟨inn s.2 (b + 1), by simp [port], ?_, ?_, by omega⟩
    · have := valid_snd_lt h1
      unfold xn inn
      rw [h2, h4]; exact this
    · have := nb_snd h1
      unfold xn inn
      rw [h2, h4]; exact this

/-- One step of the walk as computed by `vs` represents the true next state.
Under `hs : Ok G fb w s` — `s.2` is a `Valid G fb w` path and `s.1` is below the
degree of `node G w s.2` — the stored path `(vs fb s.2 s.1 (G.degree (node G w s.2))).2.2`
and stored arrival port `(vs fb s.2 s.1 (G.degree (node G w s.2))).2.1` satisfy
`RepW (W G fb w s)` of the true next walk state `W G fb w s`. Moreover, for every entry
port `en`, moving through the port `(vs fb s.2 s.1 (G.degree (node G w s.2))).1` from
`node G w s.2` ends at `node G w (W G fb w s).2`; and when the stored arrival port is
`none`, the entry port produced by that move satisfies `EntOk (W G fb w s)`. -/
theorem vs_spec {fb : Option ℕ} {w : Fin n} {s : ℕ × List (ℕ × ℕ)} (hs : Ok G fb w s) :
    RepW (W G fb w s) (vs fb s.2 s.1 (G.degree (node G w s.2))).2.2
      (vs fb s.2 s.1 (G.degree (node G w s.2))).2.1 ∧
    ∀ en, (moveTo G (node G w s.2) en (vs fb s.2 s.1 (G.degree (node G w s.2))).1).1 =
        node G w (W G fb w s).2 ∧
      ((vs fb s.2 s.1 (G.degree (node G w s.2))).2.1 = none →
        EntOk (W G fb w s) (moveTo G (node G w s.2) en
          (vs fb s.2 s.1 (G.degree (node G w s.2))).1).2) := by
  obtain ⟨e, c⟩ := s
  obtain ⟨h1, h2⟩ := hs
  simp only at h1 h2 ⊢
  have hq : (e + 1) % G.degree (node G w c) < G.degree (node G w c) := Nat.mod_lt _ (by omega)
  by_cases hb : back fb c = some ((e + 1) % G.degree (node G w c))
  · cases c with
    | nil =>
      have hvs : vs fb [] e (G.degree (node G w [])) =
          (none, some ((e + 1) % G.degree (node G w [])), []) := ite_eq_left hb
      have hw : W G fb w (e, []) = ((e + 1) % G.degree (node G w []), []) := W_root hb
      rw [hvs, hw]
      exact ⟨.inl ⟨rfl, rfl⟩, fun en => ⟨rfl, by simp⟩⟩
    | cons x c =>
      have hvs : vs fb (x :: c) e (G.degree (node G w (x :: c))) =
          (some ((e + 1) % G.degree (node G w (x :: c))), some x.1, c) := ite_eq_left hb
      have hx : (e + 1) % G.degree (node G w (x :: c)) = x.2 := by
        simpa [back] using hb.symm
      rw [hvs, W_pop hx, hx]
      refine ⟨.inl ⟨rfl, rfl⟩, fun en => ⟨?_, by simp⟩⟩
      rw [moveTo_eq en (valid_snd_lt h1)]
      exact nb_snd h1
  · have hvs : vs fb c e (G.degree (node G w c)) = (some ((e + 1) % G.degree (node G w c)), none,
        ((e + 1) % G.degree (node G w c), 0) :: c) := ite_eq_right hb
    rw [hvs, W_push hb]
    refine ⟨.inr ⟨rfl, _, _, rfl, rfl, rfl⟩, fun en => ?_⟩
    rw [moveTo_eq en hq]
    refine ⟨rfl, fun _ x c' hx => ?_⟩
    simp only [List.cons.injEq] at hx
    rw [← hx.1]

/-! ## The engine -/

/-- The run of the protocol: no Byzantine agent, everybody starts at the home. -/
structure Ctx (E : Env n D k) (c0 : Config n k) (h : Fin n) (hm : Bool) : Prop where
  P : E.P = proto hm
  B : E.B = ∅
  hl : NoLoops E.G
  ac : (sg E.G hl).IsAcyclic
  hg : h ≠ E.g
  k4 : 4 ≤ k
  k6 : k ≤ 6
  dh : 0 < E.G.degree h
  pos0 : ∀ i, c0.pos i = h
  al0 : ∀ i, c0.alive i = true
  st0 : ∀ i, c0.state i = enc (i.val, .N [] (some 0) 0 0)

section Engine

variable (E : Env n D k) (c0 : Config n k) (hm : Bool)

/-- The state of agent `i` in round `t`. -/
noncomputable def qq (t : ℕ) (i : Fin k) : Q := (dec ((E.run c0 t).state i)).2

/-- Alive. -/
def Al (t : ℕ) (i : Fin k) : Prop := (E.run c0 t).alive i = true

/-- The node of an agent. -/
def Ps (t : ℕ) (i : Fin k) : Fin n := (E.run c0 t).pos i

/-- The entry port of an agent. -/
def En (t : ℕ) (i : Fin k) : Option ℕ := (E.run c0 t).entry i

/-- The agent acts in round `t`. -/
def Up (t : ℕ) (i : Fin k) : Prop := E.up t (E.run c0 t) i = true

/-- The mates of an agent. -/
noncomputable def PR (t : ℕ) (i : Fin k) : ℕ → Option Q := prt (E.view t (E.run c0 t) i).mates

/-- What the rule gives. -/
noncomputable def Rl (t : ℕ) (i : Fin k) : Q × Option ℕ :=
  rule hm i.val (qq E c0 t i) (E.G.degree (Ps E c0 t i)) ((En E c0 t i).getD 0) (PR E c0 t i)

end Engine

variable {E : Env n D k} {c0 : Config n k} {h : Fin n} {hm : Bool}

/-- Under the context `C`, agent `i` acts in round `t` exactly when it is alive
(`Al E c0 t i`) and it is not the case that the hole is active (`E.active t = true`)
and the agent is at the hole (`Ps E c0 t i = E.g`). -/
theorem up_iff (C : Ctx E c0 h hm) {t : ℕ} {i : Fin k} :
    Up E c0 t i ↔ Al E c0 t i ∧ ¬ (E.active t = true ∧ Ps E c0 t i = E.g) := by
  unfold Up Al Ps Env.up
  rw [C.B]
  cases E.active t <;> simp

/-- Under the context `C`, when the stored state of agent `i` in round `t` is
`enc (i.val, qq E c0 t i)`, the environment's result `E.res t (E.run c0 t) i` is the
encoded next state `enc (i.val, (Rl E c0 hm t i).1)` together with the action
`⟨(Rl E c0 hm t i).2, none, .keep⟩`, where `Rl` is the rule's output for `i`. -/
theorem res_eq (C : Ctx E c0 h hm) {t : ℕ} {i : Fin k}
    (hs : (E.run c0 t).state i = enc (i.val, qq E c0 t i)) :
    E.res t (E.run c0 t) i = (enc (i.val, (Rl E c0 hm t i).1), ⟨(Rl E c0 hm t i).2, none, .keep⟩) := by
  have h1 : (dec ((E.run c0 t).state i)).1 = i.val := by rw [hs, dec_enc]
  unfold Env.res
  rw [C.P]
  simp only [proto]
  rw [h1]
  rfl

/-- Under the context `C`, at every round `t` and for every agent `i`, the stored state
`(E.run c0 t).state i` is `enc (i.val, qq E c0 t i)`: the stored state is the encoding
of the agent's index and its decoded state `qq`. -/
theorem state_eq (C : Ctx E c0 h hm) : ∀ t i, (E.run c0 t).state i = enc (i.val, qq E c0 t i) := by
  intro t
  induction t with
  | zero => intro i; unfold qq; rw [show (E.run c0 0).state i = _ from C.st0 i, dec_enc]
  | succ t ih =>
    intro i
    have h1 : (E.run c0 (t + 1)).state i = if E.honestUp t (E.run c0 t) i = true then
      (E.res t (E.run c0 t) i).1 else (E.run c0 t).state i := rfl
    unfold qq
    rw [h1]
    split_ifs
    · rw [res_eq C (ih i), dec_enc]
    · rw [ih i, dec_enc]

/-- Under the context `C`, if agent `i` acts in round `t` (`u : Up E c0 t i`), then in
round `t + 1` its state is `(Rl E c0 hm t i).1`, its node and entry port are those of
`moveTo E.G (Ps E c0 t i) (En E c0 t i) (Rl E c0 hm t i).2`, and it is alive exactly
when the hole is not active at `t` or its new node `Ps E c0 (t + 1) i` is not `E.g`. -/
theorem step_up (C : Ctx E c0 h hm) {t : ℕ} {i : Fin k} (u : Up E c0 t i) :
    qq E c0 (t + 1) i = (Rl E c0 hm t i).1 ∧
    Ps E c0 (t + 1) i = (moveTo E.G (Ps E c0 t i) (En E c0 t i) (Rl E c0 hm t i).2).1 ∧
    En E c0 (t + 1) i = (moveTo E.G (Ps E c0 t i) (En E c0 t i) (Rl E c0 hm t i).2).2 ∧
    (Al E c0 (t + 1) i ↔ ¬ (E.active t = true ∧ Ps E c0 (t + 1) i = E.g)) := by
  have hr := res_eq C (state_eq C t i)
  have u' : E.up t (E.run c0 t) i = true := u
  have hB : i ∉ E.B := by rw [C.B]; simp
  have hd : E.dest t (E.run c0 t) i =
      moveTo E.G (Ps E c0 t i) (En E c0 t i) (Rl E c0 hm t i).2 := by
    unfold Env.dest
    rw [ite_eq_right hB, hr]
    rfl
  have h1 : (E.run c0 (t + 1)).state i = enc (i.val, (Rl E c0 hm t i).1) := by
    show (if E.honestUp t (E.run c0 t) i = true then
      (E.res t (E.run c0 t) i).1 else (E.run c0 t).state i) = _
    rw [ite_eq_left (by simp [Env.honestUp, u', hB]), hr]
  have h2 : Ps E c0 (t + 1) i = (E.dest t (E.run c0 t) i).1 := by
    show (if E.up t (E.run c0 t) i = true then _ else _) = _
    rw [ite_eq_left u']
  have h3 : En E c0 (t + 1) i = (E.dest t (E.run c0 t) i).2 := by
    show (if E.up t (E.run c0 t) i = true then _ else _) = _
    rw [ite_eq_left u']
  refine ⟨by unfold qq; rw [h1, dec_enc], by rw [h2, hd], by rw [h3, hd], ?_⟩
  rw [h2]
  show (E.up t (E.run c0 t) i &&
    (decide (i ∈ E.B) || !E.active t || decide ((E.dest t (E.run c0 t) i).1 ≠ E.g))) = true ↔ _
  rw [u']
  cases E.active t <;> simp [hB]

/-- If agent `i` does not act in round `t` (`u : ¬ Up E c0 t i`), then its state
`qq E c0 (t + 1) i` is unchanged from `qq E c0 t i`, and it is not alive in round
`t + 1`. -/
theorem step_dn {t : ℕ} {i : Fin k} (u : ¬ Up E c0 t i) :
    qq E c0 (t + 1) i = qq E c0 t i ∧ ¬ Al E c0 (t + 1) i := by
  have u' : E.up t (E.run c0 t) i = false := by simpa [Up] using u
  constructor
  · unfold qq
    have : (E.run c0 (t + 1)).state i = (E.run c0 t).state i := by
      show (if E.honestUp t (E.run c0 t) i = true then _ else _) = _
      rw [ite_eq_right (by simp [Env.honestUp, u'])]
    rw [this]
  · show ¬ (E.up t (E.run c0 t) i && _) = true
    simp [u']

/-- Under the context `C`, a pair `x` is in the mates list of agent `i`'s view in round
`t` exactly when `x = (j.val, (E.run c0 t).state j)` for some agent `j ≠ i` that acts
in round `t` (`Up E c0 t j`) and is at the same node (`Ps E c0 t j = Ps E c0 t i`). -/
theorem mem_mates (C : Ctx E c0 h hm) {t : ℕ} {i : Fin k} {x : ℕ × ℕ} :
    x ∈ (E.view t (E.run c0 t) i).mates ↔ ∃ j : Fin k, j ≠ i ∧ Up E c0 t j ∧
      Ps E c0 t j = Ps E c0 t i ∧ x = (j.val, (E.run c0 t).state j) := by
  have hsay : ∀ j, E.sayOf t (E.run c0 t) j i = some ((E.run c0 t).state j) := by
    intro j
    unfold Env.sayOf
    rw [C.B, C.P]
    simp [proto]
  show x ∈ (List.finRange k).filterMap _ ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, -, hj⟩
    split_ifs at hj with hc
    rw [hsay] at hj
    exact ⟨j, hc.1, hc.2.1, hc.2.2, by simpa using hj.symm⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [ite_eq_left ⟨h1, h2, h3⟩, hsay]
    rfl

/-- Under the context `C`, the mate table `PR E c0 t i` gives `some q` at index `j`
exactly when there is an agent `j'` with `j'.val = j`, `j' ≠ i`, acting in round `t`
(`Up E c0 t j'`) at the same node as `i` (`Ps E c0 t j' = Ps E c0 t i`), whose state
is `q = qq E c0 t j'`. -/
theorem PR_iff (C : Ctx E c0 h hm) {t : ℕ} {i : Fin k} {j : ℕ} {q : Q} :
    PR E c0 t i j = some q ↔ ∃ j' : Fin k, j'.val = j ∧ j' ≠ i ∧ Up E c0 t j' ∧
      Ps E c0 t j' = Ps E c0 t i ∧ q = qq E c0 t j' := by
  unfold PR prt
  cases hf : (E.view t (E.run c0 t) i).mates.find? (fun x => x.1 == j) with
  | none =>
    rw [List.find?_eq_none] at hf
    constructor
    · intro h; simp at h
    · rintro ⟨j', rfl, h1, h2, h3, -⟩
      exact absurd (by simp) (hf _ ((mem_mates C).2 ⟨j', h1, h2, h3, rfl⟩))
  | some x =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    obtain ⟨j', a1, a2, a3, rfl⟩ := (mem_mates C).1 h1
    have h2 : j'.val = j := by simpa using h2
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨j', h2, a1, a2, a3, rfl⟩
    · rintro ⟨j'', b1, -, -, -, rfl⟩
      obtain rfl : j' = j'' := Fin.ext (h2.trans b1.symm)
      rfl

/-- On an excursion and alive. -/
def L (E : Env n D k) (c0 : Config n k) (t : ℕ) (i : Fin k) : Prop :=
  Al E c0 t i ∧ isN (some (qq E c0 t i)) = true

/-- Under the context `C`, if `j ≠ i` and agent `i` acts in round `t`, then
`isN (PR E c0 t i j.val) = true` exactly when `j` is on an excursion and alive
(`L E c0 t j`, i.e. `Al E c0 t j` and `isN (some (qq E c0 t j)) = true`) and `j` is
at the same node as `i` (`Ps E c0 t j = Ps E c0 t i`). -/
theorem isN_PR (C : Ctx E c0 h hm) {t : ℕ} {i j : Fin k} (hij : j ≠ i) (u : Up E c0 t i) :
    isN (PR E c0 t i j.val) = true ↔ L E c0 t j ∧ Ps E c0 t j = Ps E c0 t i := by
  constructor
  · intro h1
    cases hq : PR E c0 t i j.val with
    | none => rw [hq] at h1; simp [isN] at h1
    | some q =>
      obtain ⟨j', a1, -, a3, a4, rfl⟩ := (PR_iff C).1 hq
      obtain rfl : j' = j := Fin.ext a1
      rw [hq] at h1
      exact ⟨⟨((up_iff C).1 a3).1, h1⟩, a4⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hu := (up_iff C).1 u
    have uj : Up E c0 t j := (up_iff C).2 ⟨h1, by rw [h3]; exact hu.2⟩
    rw [(PR_iff C).2 ⟨j, rfl, hij, uj, h3, rfl⟩]
    exact h2

/-! ## The invariant of every run -/

/-- Agent `i` is on the excursion of `s` at the clock `θ`. -/
def PhysN (G : PortGraph (Fin n) D) (h : Fin n) (s : ℕ × List (ℕ × ℕ)) (θ i : ℕ) (q : Q)
    (v : Fin n) (en : Option ℕ) : Prop :=
  ∃ c e d, q = .N c e d θ ∧ RepW s c e ∧
    (∀ θ' < θ, idx i s.2.length θ' = s.2.length →
      c = s.2 ∧ e = some s.1 ∧ d = G.degree (node G h s.2)) ∧
    v = xn G h s.2 (idx i s.2.length θ) ∧ (idx i s.2.length θ = s.2.length → EntOk s en) ∧
    ∃ v', d ≤ G.degree v'

/-- The agent explores the component of `w`, away from the port `p`. -/
def PhysX (G : PortGraph (Fin n) D) (w : Fin n) (p : ℕ) (s : ℕ × List (ℕ × ℕ)) (q : Q)
    (v : Fin n) (en : Option ℕ) : Prop :=
  ∃ e c, q = .X p e c ∧ Ok G (some p) w s ∧ p < G.degree w ∧ RepW s c e ∧ v = node G w s.2 ∧
    (e = none → EntOk s en)

/-- The agent is not on an excursion. -/
def PhysO (G : PortGraph (Fin n) D) (q : Q) (v : Fin n) (en : Option ℕ) : Prop :=
  (∃ w p s, PhysX G w p s q v en) ∨ (∃ p r v', q = .S p r ∧ p < G.degree v' ∧ r ≤ 13 * n) ∨ q = .J

/-- The common invariant: all agents on an excursion share the path and the clock. -/
structure GI (E : Env n D k) (c0 : Config n k) (h : Fin n) (s : ℕ × List (ℕ × ℕ)) (θ t : ℕ) :
    Prop where
  ok : Ok E.G none h s
  le : θ ≤ 13 * s.2.length + 1
  ph : ∀ i, Al E c0 t i → PhysN E.G h s θ i.val (qq E c0 t i) (Ps E c0 t i) (En E c0 t i) ∨
    PhysO E.G (qq E c0 t i) (Ps E c0 t i) (En E c0 t i)

/-- A state `q` satisfying `PhysO G q v en` — exploring (`PhysX`), waiting to enter
the hole (`.S`), or idle (`.J`) — is not an excursion state: `isN (some q) = false`. -/
theorem physO_not {G : PortGraph (Fin n) D} {q : Q} {v : Fin n} {en : Option ℕ}
    (h : PhysO G q v en) : isN (some q) = false := by
  rcases h with ⟨w, p, s, e, c, rfl, -⟩ | ⟨p, r, v', rfl, -⟩ | rfl <;> rfl

/-- Under the invariant `g : GI E c0 h s θ t`, an agent `i` that is alive and on an
excursion (`hL : L E c0 t i`) satisfies `PhysN E.G h s θ i.val` at its current state,
node and entry port: it is on the excursion of `s` at clock `θ`, rather than in an
off-excursion state. -/
theorem GI.phN {s : ℕ × List (ℕ × ℕ)} {θ t : ℕ} (g : GI E c0 h s θ t) {i : Fin k}
    (hL : L E c0 t i) : PhysN E.G h s θ i.val (qq E c0 t i) (Ps E c0 t i) (En E c0 t i) := by
  rcases g.ph i hL.1 with h1 | h1
  · exact h1
  · have := physO_not h1; rw [hL.2] at this; simp at this

/-- Under the invariant `g : GI E c0 h s θ t`, an agent `i` that is alive and on an
excursion (`hL : L E c0 t i`) is at the node `xn E.G h s.2 (idx i.val s.2.length θ)` of
the path `s.2` from `h`, at the excursion place `idx i.val s.2.length θ` for clock `θ`. -/
theorem GI.pos {s : ℕ × List (ℕ × ℕ)} {θ t : ℕ} (g : GI E c0 h s θ t) {i : Fin k}
    (hL : L E c0 t i) : Ps E c0 t i = xn E.G h s.2 (idx i.val s.2.length θ) := by
  obtain ⟨c, e, d, -, -, -, h1, -⟩ := g.phN hL
  exact h1

/-- The four agents of the group are on the excursion. -/
def Full4 (E : Env n D k) (c0 : Config n k) (t : ℕ) : Prop := ∀ j : Fin k, j.val < 4 → L E c0 t j

/-- The verdict of agent `i`. -/
noncomputable def miss (E : Env n D k) (c0 : Config n k) (M θ t : ℕ) (i : Fin k) : Option (Option ℕ) :=
  absent (PR E c0 t i) (chk i.val M θ)

/-- The conditions under which an agent stops an excursion for good. -/
def stops (E : Env n D k) (c0 : Config n k) (M θ t : ℕ) (i : Fin k) : Prop :=
  (i.val < 4 ∧ θ = 10 * M) ∨ 13 * M + 1 ≤ θ ∨ (i.val = 4 ∧ 10 * M < θ ∧ ∃ j < 4, isS0 (PR E c0 t i j) = true)

theorem full_iff (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t : ℕ} (g : GI E c0 h s θ t)
    {i : Fin k} (u : Up E c0 t i) (hL : L E c0 t i) (hθ : θ = 10 * s.2.length) :
    (∀ j < 4, j ≠ i.val → isN (PR E c0 t i j) = true) ↔ Full4 E c0 t := by
  constructor
  · intro H j hj
    by_cases hij : j = i
    · rw [hij]; exact hL
    · exact ((isN_PR C hij u).1 (H j.val hj fun h => hij (Fin.ext h))).1
  · intro H j hj hij
    have hjk : j < k := lt_of_lt_of_le hj C.k4
    have hLj := H ⟨j, hjk⟩ hj
    refine (isN_PR (j := ⟨j, hjk⟩) C (fun h => hij (congrArg Fin.val h)) u).2 ⟨hLj, ?_⟩
    rw [g.pos hLj, g.pos hL, hθ, idx_home, idx_home]

/-- What an agent on an excursion does in one round. -/
theorem stepN (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t : ℕ} (g : GI E c0 h s θ t)
    {i : Fin k} (u : Up E c0 t i) (hL : L E c0 t i) :
    (θ = 10 * s.2.length ∧ Full4 E c0 t →
      PhysN E.G h (W E.G none h s) 0 i.val (qq E c0 (t + 1) i) (Ps E c0 (t + 1) i)
        (En E c0 (t + 1) i)) ∧
    (¬ (θ = 10 * s.2.length ∧ Full4 E c0 t) →
      (∀ m, miss E c0 s.2.length θ t i = some (some m) → ∃ p, p < E.G.degree (Ps E c0 t i) ∧
        nb E.G (Ps E c0 t i) p = xn E.G h s.2 m ∧ Ps E c0 (t + 1) i = Ps E c0 t i ∧
        qq E c0 (t + 1) i = if hm = true ∧ m < idx i.val s.2.length θ then
          .S p (10 * s.2.length + 3 * m - 2 - θ) else .X p (some p) []) ∧
      (miss E c0 s.2.length θ t i = some none → qq E c0 (t + 1) i = .J) ∧
      (miss E c0 s.2.length θ t i = none → stops E c0 s.2.length θ t i →
        qq E c0 (t + 1) i = .J) ∧
      (miss E c0 s.2.length θ t i = none → ¬ stops E c0 s.2.length θ t i →
        PhysN E.G h s (θ + 1) i.val (qq E c0 (t + 1) i) (Ps E c0 (t + 1) i)
          (En E c0 (t + 1) i))) := by
  obtain ⟨c, e, d, hq, hrep, hfull, hpos, hent, hd⟩ := g.phN hL
  obtain ⟨h1, h2, h3, -⟩ := step_up C u
  have hR : Rl E c0 hm t i = rule hm i.val (.N c e d θ) (E.G.degree (Ps E c0 t i))
    ((En E c0 t i).getD 0) (PR E c0 t i) := by unfold Rl; rw [hq]
  have hlen := hrep.len
  set M := s.2.length with hM
  set a := idx i.val M θ with ha
  have haM : a ≤ M := idx_le g.le
  have hlearn : a = M → learn c e ((En E c0 t i).getD 0) = (s.2, s.1) :=
    fun h => learn_spec hrep fun _ => hent h
  have hcond := full_iff C g u hL
  constructor
  · rintro ⟨hθ, hF⟩
    have key : ∃ e0 d0, (if i.val = 0 then (c, e, d) else told (.N c e d θ) (PR E c0 t i 0)) =
        (s.2, e0, d0) ∧ e0 = some s.1 ∧
        (if s.2 = [] then E.G.degree (Ps E c0 t i) else d0) = E.G.degree (node E.G h s.2) := by
      have hP : Ps E c0 t i = h := by rw [hpos, ha, hθ, idx_home, xn_zero]
      have gen : ∀ c e d q v en, q = Q.N c e d θ → PhysN E.G h s θ 0 q v en → c = s.2 ∧
          e = some s.1 ∧ (if s.2 = [] then E.G.degree (Ps E c0 t i) else d) =
            E.G.degree (node E.G h s.2) := by
        rintro c e d q v en rfl ⟨c1, e1, d1, h1, h2, h3, -⟩
        injection h1 with a1 a2 a3 a4
        subst a1 a2 a3
        by_cases h0 : s.2 = []
        · rw [ite_eq_left h0, hP, h0]
          rcases h2 with ⟨h4, h5⟩ | ⟨-, x, c', h4, -⟩
          · exact ⟨h0 ▸ h4, h5, rfl⟩
          · rw [h0] at h4; simp at h4
        · rw [ite_eq_right h0]
          have hpos : 0 < M := by rw [hM]; exact List.length_pos_iff.2 h0
          refine h3 (5 * M + 0 + 1) (by omega) ?_
          rw [← hM, idx_win (t := 0) (by omega) (by omega)]
          simp [Y, off]
      by_cases hi : i.val = 0
      · rw [ite_eq_left hi]
        have := gen c e d _ (Ps E c0 t i) (En E c0 t i) hq (hi ▸ g.phN hL)
        exact ⟨e, d, by rw [this.1], this.2⟩
      · rw [ite_eq_right hi]
        have hk : 0 < k := lt_of_lt_of_le (by omega) C.k4
        have h4 := (hcond hθ).2 hF 0 (by omega) (fun h => hi h.symm)
        have h5 := (isN_PR (j := ⟨0, hk⟩) C (fun h => hi (congrArg Fin.val h).symm) u).1 h4
        obtain ⟨c1, e1, d1, b1, b2⟩ := g.phN h5.1
        have := gen c1 e1 d1 _ _ _ b1 (g.phN h5.1)
        have h6 : PR E c0 t i 0 = some (.N c1 e1 d1 θ) := by
          refine (PR_iff C).2 ⟨⟨0, hk⟩, rfl, fun h => hi (congrArg Fin.val h).symm, ?_, h5.2, b1.symm⟩
          exact (up_iff C).2 ⟨h5.1.1, by rw [h5.2]; exact ((up_iff C).1 u).2⟩
        rw [h6]
        exact ⟨e1, d1, by simp only [told]; rw [this.1], this.2⟩
    obtain ⟨e0, d0, k1, k2, k3⟩ := key
    have hR2 : Rl E c0 hm t i = (.N (vs none s.2 s.1 (E.G.degree (node E.G h s.2))).2.2
        (vs none s.2 s.1 (E.G.degree (node E.G h s.2))).2.1 0 0, none) := by
      rw [hR]
      simp only [rule, hlen]
      rw [ite_eq_left ⟨hθ, (hcond hθ).2 hF⟩, k1]
      simp only
      rw [k2, k3]
      rfl
    rw [hR2] at h1 h2 h3
    rw [h1, h2, h3]
    refine ⟨_, _, _, rfl, (vs_spec g.ok).1, by simp, ?_, ?_, ⟨h, Nat.zero_le _⟩⟩
    · show Ps E c0 t i = _
      rw [idx_zero, xn_zero, hpos, ha, hθ, idx_home, xn_zero]
    · rw [idx_zero]
      intro h0 x c' hx
      rw [hx] at h0
      simp at h0
  · intro hnF
    have hnF' : ¬ (θ = 10 * M ∧ ∀ j < 4, j ≠ i.val → isN (PR E c0 t i j) = true) :=
      fun h => hnF ⟨h.1, (hcond h.1).1 h.2⟩
    set l := if a = M then learn c e ((En E c0 t i).getD 0) else (c, e.getD 0) with hl
    have hAg : Agree s a l.1 := by
      by_cases h0 : a = M
      · left; rw [hl, ite_eq_left h0, hlearn h0]
      · rw [hl, ite_eq_right h0]
        rcases hrep with ⟨rfl, -⟩ | ⟨-, x, c', b1, b2, -⟩
        · exact .inl rfl
        · exact .inr ⟨lt_of_le_of_ne haM h0, x, c', b1, b2⟩
    have hR2 : Rl E c0 hm t i = match miss E c0 M θ t i with
      | some (some m) => (know hm l.1 M θ a m, none)
      | some none => (.J, none)
      | none => if (i.val < 4 ∧ θ = 10 * M) ∨ 13 * M + 1 ≤ θ ∨
            (i.val = 4 ∧ 10 * M < θ ∧ ∃ j < 4, isS0 (PR E c0 t i j) = true) then (.J, none)
          else (.N l.1 (if a = M then some l.2 else e)
            (if a = M then E.G.degree (Ps E c0 t i) else d) (θ + 1),
            port l.1 a (idx i.val M (θ + 1))) := by
      rw [hR]
      simp only [rule, hlen]
      rw [ite_eq_right hnF']
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm'
      rw [hm'] at hR2
      have hmem : ∃ b, (b, some m) ∈ chk i.val M θ := by
        unfold miss absent at hm'
        rw [Option.map_eq_some_iff] at hm'
        obtain ⟨x, b1, b2⟩ := hm'
        exact ⟨x.1, by rw [← b2]; exact List.mem_of_find?_eq_some b1⟩
      obtain ⟨b, hb⟩ := hmem
      obtain ⟨-, -, -, -, b5⟩ := chk_spec g.le hb
      obtain ⟨b6, b7⟩ := b5 m rfl
      have b7 : m + 1 = a ∨ a + 1 = m := b7
      obtain ⟨p, d1, d2, d3, -⟩ := port_spec (h := h) g.ok.1 hAg haM b6 (by omega)
      rw [← hpos] at d2 d3
      refine ⟨p, d2, d3, ?_, ?_⟩
      · rw [h2, hR2]; rfl
      · rw [h1, hR2]
        simp only [know, d1, Option.getD_some]
    · intro hm'
      rw [hm'] at hR2
      rw [h1, hR2]
    · intro hm' hst
      rw [hm'] at hR2
      simp only at hR2
      have hst' := hst
      unfold stops at hst'
      rw [ite_eq_left hst'] at hR2
      rw [h1, hR2]
    · intro hm' hst
      rw [hm'] at hR2
      simp only at hR2
      have hst' := hst
      unfold stops at hst'
      rw [ite_eq_right hst'] at hR2
      have hlt : θ < 13 * M + 1 := by
        by_contra h'; exact hst (.inr (.inl (by omega)))
      have hor : θ ≠ 10 * M ∨ 4 ≤ i.val := by
        by_contra h'
        push Not at h'
        exact hst (.inl ⟨h'.2, h'.1⟩)
      have hst' := idx_step (i := i.val) hlt hor
      rw [hR2] at h1 h2 h3
      simp only at h1 h2 h3
      rw [h1]
      refine ⟨_, _, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases h0 : a = M
        · left; rw [hl, ite_eq_left h0, hlearn h0, ite_eq_left h0]; exact ⟨rfl, rfl⟩
        · rw [hl, ite_eq_right h0, ite_eq_right h0]; exact hrep
      · intro θ' hθ' hvis
        by_cases h0 : a = M
        · rw [hl, ite_eq_left h0, hlearn h0, ite_eq_left h0, ite_eq_left h0]
          refine ⟨rfl, rfl, ?_⟩
          rw [hpos, h0, hM, xn_top]
        · rw [hl, ite_eq_right h0, ite_eq_right h0, ite_eq_right h0]
          refine hfull θ' (lt_of_le_of_ne (by omega) ?_) hvis
          rintro rfl
          exact h0 hvis
      · rw [h2]
        by_cases hab : a = idx i.val M (θ + 1)
        · rw [← hab]
          simp only [port]
          exact hpos
        · obtain ⟨p, d1, d2, d3, -⟩ := port_spec (b := idx i.val M (θ + 1)) (h := h) g.ok.1 hAg haM
            (idx_le (by omega)) (by omega)
          rw [← hpos] at d2 d3
          rw [d1, moveTo_eq _ d2]
          exact d3
      · rw [h3]
        intro hb
        by_cases hab : a = idx i.val M (θ + 1)
        · rw [← hab]
          simp only [port]
          exact hent (hab.trans hb)
        · obtain ⟨p, d1, d2, d3, d4⟩ := port_spec (b := idx i.val M (θ + 1)) (h := h) g.ok.1 hAg haM
            (idx_le (by omega)) (by omega)
          rw [← hpos] at d2 d4
          rw [d1, moveTo_eq _ d2]
          exact d4 hb
      · by_cases h0 : a = M
        · rw [ite_eq_left h0]; exact ⟨_, le_refl _⟩
        · rw [ite_eq_right h0]; exact hd

/-- An exploring agent makes one step of the walk. -/
theorem stepX (C : Ctx E c0 h hm) {t : ℕ} {i : Fin k} (u : Up E c0 t i) {w : Fin n} {p : ℕ}
    {s : ℕ × List (ℕ × ℕ)}
    (hx : PhysX E.G w p s (qq E c0 t i) (Ps E c0 t i) (En E c0 t i)) :
    PhysX E.G w p (W E.G (some p) w s) (qq E c0 (t + 1) i) (Ps E c0 (t + 1) i)
      (En E c0 (t + 1) i) := by
  obtain ⟨e, c, hq, hok, hp, hrep, hpos, hent⟩ := hx
  obtain ⟨h1, h2, h3, -⟩ := step_up C u
  have hR : Rl E c0 hm t i = (.X p (vs (some p) s.2 s.1 (E.G.degree (node E.G w s.2))).2.1
      (vs (some p) s.2 s.1 (E.G.degree (node E.G w s.2))).2.2,
      (vs (some p) s.2 s.1 (E.G.degree (node E.G w s.2))).1) := by
    unfold Rl
    rw [hq]
    simp only [rule]
    rw [learn_spec hrep hent, hpos]
  rw [hR] at h1 h2 h3
  obtain ⟨a1, a2⟩ := vs_spec hok
  obtain ⟨a3, a4⟩ := a2 (En E c0 t i)
  refine ⟨_, _, h1, ok_W hok, hp, a1, ?_, ?_⟩
  · rw [h2, hpos]; exact a3
  · rw [h3, hpos]; exact a4

theorem stepS (C : Ctx E c0 h hm) {t : ℕ} {i : Fin k} (u : Up E c0 t i) {p r : ℕ}
    (hq : qq E c0 t i = .S p r) :
    (r = 0 → qq E c0 (t + 1) i = .J) ∧ (r ≠ 0 → qq E c0 (t + 1) i = .S p (r - 1)) ∧
    (1 < r → Ps E c0 (t + 1) i = Ps E c0 t i) ∧
    (r = 1 → p < E.G.degree (Ps E c0 t i) → Ps E c0 (t + 1) i = nb E.G (Ps E c0 t i) p) := by
  obtain ⟨h1, h2, -, -⟩ := step_up C u
  have hR : Rl E c0 hm t i = if r = 0 then (.J, none)
      else (.S p (r - 1), if r = 1 then some p else none) := by unfold Rl; rw [hq]; rfl
  rw [hR] at h1 h2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h hp => ?_⟩
  · rw [h1, ite_eq_left h]
  · rw [h1, ite_eq_right h]
  · rw [h2, ite_eq_right (by omega)]
    simp only
    rw [ite_eq_right (by omega)]
    rfl
  · subst h
    rw [h2]
    simp only [Nat.one_ne_zero, ite_false, ite_true]
    rw [moveTo_eq _ hp]

theorem stepJ (C : Ctx E c0 h hm) {t : ℕ} {i : Fin k} (hq : qq E c0 t i = .J) :
    qq E c0 (t + 1) i = .J := by
  by_cases u : Up E c0 t i
  · obtain ⟨h1, -⟩ := step_up C u
    rw [h1]; unfold Rl; rw [hq]; rfl
  · rw [(step_dn u).1, hq]

/-- An agent that is not on an excursion never starts one. -/
theorem stepO (C : Ctx E c0 h hm) {t : ℕ} {i : Fin k} (u : Up E c0 t i)
    (ho : PhysO E.G (qq E c0 t i) (Ps E c0 t i) (En E c0 t i)) :
    PhysO E.G (qq E c0 (t + 1) i) (Ps E c0 (t + 1) i) (En E c0 (t + 1) i) := by
  rcases ho with ⟨w, p, s, hx⟩ | ⟨p, r, v', hq, h1, h2⟩ | hq
  · exact .inl ⟨w, p, _, stepX C u hx⟩
  · have := stepS C u hq
    by_cases hr : r = 0
    · exact .inr (.inr (this.1 hr))
    · exact .inr (.inl ⟨p, r - 1, v', this.2.1 hr, h1, by omega⟩)
  · exact .inr (.inr (stepJ C hq))

theorem len_lt (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} (hs : Ok E.G none h s) :
    s.2.length < n := length_lt C.hl C.ac hs.1

/-- What the next state of an acting agent is, whatever happens to it. -/
theorem step_any (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t : ℕ} (g : GI E c0 h s θ t)
    {i : Fin k} (u : Up E c0 t i) :
    (θ = 10 * s.2.length ∧ Full4 E c0 t ∧
      PhysN E.G h (W E.G none h s) 0 i.val (qq E c0 (t + 1) i) (Ps E c0 (t + 1) i)
        (En E c0 (t + 1) i)) ∨
    (¬ (θ = 10 * s.2.length ∧ Full4 E c0 t) ∧ θ < 13 * s.2.length + 1 ∧
      PhysN E.G h s (θ + 1) i.val (qq E c0 (t + 1) i) (Ps E c0 (t + 1) i) (En E c0 (t + 1) i)) ∨
    PhysO E.G (qq E c0 (t + 1) i) (Ps E c0 (t + 1) i) (En E c0 (t + 1) i) := by
  rcases g.ph i ((up_iff C).1 u).1 with hN | hO
  swap
  · exact .inr (.inr (stepO C u hO))
  have hL : L E c0 t i := by
    refine ⟨((up_iff C).1 u).1, ?_⟩
    obtain ⟨c, e, d, hq, -⟩ := hN
    rw [hq]; rfl
  obtain ⟨h1, h2⟩ := stepN C g u hL
  by_cases hF : θ = 10 * s.2.length ∧ Full4 E c0 t
  · exact .inl ⟨hF.1, hF.2, h1 hF⟩
  obtain ⟨a1, a2, a3, a4⟩ := h2 hF
  have hn := len_lt C g.ok
  cases hmi : miss E c0 s.2.length θ t i with
  | none =>
    by_cases hst : stops E c0 s.2.length θ t i
    · exact .inr (.inr (.inr (.inr (a3 hmi hst))))
    · refine .inr (.inl ⟨hF, ?_, a4 hmi hst⟩)
      by_contra h'; exact hst (.inr (.inl (by omega)))
  | some o =>
    cases o with
    | none => exact .inr (.inr (.inr (.inr (a2 hmi))))
    | some m =>
      obtain ⟨p, b1, b2, b3, b4⟩ := a1 m hmi
      refine .inr (.inr ?_)
      have hmM : m ≤ s.2.length := by
        unfold miss absent at hmi
        rw [Option.map_eq_some_iff] at hmi
        obtain ⟨x, c1, c2⟩ := hmi
        exact ((chk_spec g.le (List.mem_of_find?_eq_some c1)).2.2.2.2 m c2).1
      split_ifs at b4 with h3
      · exact .inr (.inl ⟨p, _, _, b4, b1, by omega⟩)
      · refine .inl ⟨Ps E c0 t i, p, (p, []), some p, [], b4, ⟨trivial, b1⟩, b1, .inl ⟨rfl, rfl⟩, b3, ?_⟩
        simp

theorem gi_zero (C : Ctx E c0 h hm) : GI E c0 h (0, []) 0 0 := by
  refine ⟨⟨trivial, C.dh⟩, Nat.zero_le _, fun i _ => .inl ⟨[], some 0, 0, ?_, .inl ⟨rfl, rfl⟩, by simp, ?_, ?_, ⟨h, Nat.zero_le _⟩⟩⟩
  · unfold qq; rw [show (E.run c0 0).state i = _ from C.st0 i, dec_enc]
  · show c0.pos i = _
    rw [C.pos0, idx_zero, xn_zero]
  · intro _ x c' hx; simp at hx

theorem up_of_al {t : ℕ} {i : Fin k} (ha : Al E c0 (t + 1) i) :
    Up E c0 t i := by
  by_contra u; exact (step_dn u).2 ha

theorem gi_restart (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t : ℕ} (g : GI E c0 h s θ t)
    (hF : θ = 10 * s.2.length ∧ Full4 E c0 t) : GI E c0 h (W E.G none h s) 0 (t + 1) := by
  refine ⟨ok_W g.ok, Nat.zero_le _, fun i ha => ?_⟩
  rcases step_any C g (up_of_al ha) with h1 | h1 | h1
  · exact .inl h1.2.2
  · exact absurd hF h1.1
  · exact .inr h1

theorem gi_next (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t : ℕ} (g : GI E c0 h s θ t)
    (hF : ¬ (θ = 10 * s.2.length ∧ Full4 E c0 t)) (hθ : θ < 13 * s.2.length + 1) :
    GI E c0 h s (θ + 1) (t + 1) := by
  refine ⟨g.ok, by omega, fun i ha => ?_⟩
  rcases step_any C g (up_of_al ha) with h1 | h1 | h1
  · exact absurd ⟨h1.1, h1.2.1⟩ hF
  · exact .inl h1.2.2
  · exact .inr h1

theorem gi_all (C : Ctx E c0 h hm) : ∀ t, ∃ s θ, GI E c0 h s θ t := by
  intro t
  induction t with
  | zero => exact ⟨_, _, gi_zero C⟩
  | succ t ih =>
    obtain ⟨s, θ, g⟩ := ih
    by_cases hF : θ = 10 * s.2.length ∧ Full4 E c0 t
    · exact ⟨_, _, gi_restart C g hF⟩
    · by_cases hθ : θ < 13 * s.2.length + 1
      · exact ⟨_, _, gi_next C g hF hθ⟩
      · refine ⟨s, θ, g.ok, g.le, fun i ha => ?_⟩
        rcases step_any C g (up_of_al ha) with h1 | h1 | h1
        · exact absurd ⟨h1.1, h1.2.1⟩ hF
        · exact absurd h1.2.1 hθ
        · exact .inr h1

/-! ## A survivor that knows the hole -/

/-- An agent outside the hole starts to explore its component, and knows the port to the hole. -/
def Good (E : Env n D k) (c0 : Config n k) (h : Fin n) (hm : Bool) : Prop :=
  ∃ t i w p, Al E c0 t i ∧ PhysX E.G w p (p, []) (qq E c0 t i) (Ps E c0 t i) (En E c0 t i) ∧
    nb E.G w p = E.g ∧ (hm = true → Reach E.G E.g h w)

theorem good_visits (C : Ctx E c0 h hm) (H : Good E c0 h hm) :
    ∃ u, u ≠ E.g ∧ (hm = true → Reach E.G E.g h u) ∧
      ∀ v, Reach E.G E.g u v → VisitedIO (E.run c0) ∅ v := by
  obtain ⟨t, i, w, p, hal, hx, hp, hr⟩ := H
  obtain ⟨-, -, -, hok, hpd, -⟩ := id hx
  have safe : ∀ s, Ok E.G (some p) w s → node E.G w s.2 ≠ E.g := by
    intro s hs he
    have := hole_not_mem C.hl C.ac hpd hs.1
    rw [hp, ← he] at this
    exact this (node_mem _ _)
  have key : ∀ j, Al E c0 (t + j) i ∧ PhysX E.G w p ((W E.G (some p) w)^[j] (p, []))
      (qq E c0 (t + j) i) (Ps E c0 (t + j) i) (En E c0 (t + j) i) := by
    intro j
    induction j with
    | zero => exact ⟨hal, hx⟩
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨-, -, -, h3, -, -, h4, -⟩ := id h2
      have u : Up E c0 (t + j) i := (up_iff C).2 ⟨h1, fun h => safe _ h3 (h4 ▸ h.2)⟩
      have h5 := stepX C u h2
      obtain ⟨-, -, -, h6, -, -, h7, -⟩ := id h5
      rw [Function.iterate_succ_apply']
      exact ⟨(step_up C u).2.2.2.2 fun h => safe _ h6 (h7 ▸ h.2), h5⟩
  refine ⟨w, safe _ hok, hr, fun v hv T => ?_⟩
  obtain ⟨j, hj, h1⟩ := cover C.hl C.ac (fb := some p) (r := w) (e0 := p) hok.2
    (R := fun a b => a ≠ E.g ∧ b ≠ E.g ∧ Papers.BlackHoleModel.Adj E.G a b)
    (fun a b hab => ⟨hab.2.2, fun q hq => by
      obtain rfl := Option.some.inj hq
      rw [hp]; exact hab.2.1⟩) hv T
  obtain ⟨h2, -, -, -, -, -, -, h3, -⟩ := key j
  exact ⟨t + j, by omega, i, by simp, h2, by
    show Ps E c0 (t + j) i = v
    rw [h3, h1]⟩

/-! ## One excursion with the hole at the place `m` of the path -/

/-- The excursion from round `T` along the path of `s`; the hole is at the place `m`. -/
structure Exc (E : Env n D k) (c0 : Config n k) (h : Fin n) (s : ℕ × List (ℕ × ℕ)) (T m : ℕ) :
    Prop where
  gs : ∀ θ ≤ 10 * s.2.length, GI E c0 h s θ (T + θ)
  m1 : 1 ≤ m
  mM : m ≤ s.2.length
  hole : xn E.G h s.2 m = E.g

/-- The agent is off the excursion, and if it waits it enters the hole not before the scout is at the
place `m`. -/
def Quiet (E : Env n D k) (c0 : Config n k) (M m θ t : ℕ) (i : Fin k) : Prop :=
  ¬ L E c0 t i ∧ ∀ p r, Al E c0 t i → qq E c0 t i = .S p r → 10 * M + 3 * m - 1 ≤ θ + r

/-- The agent waits at the neighbour of the hole behind it. -/
def Wait (E : Env n D k) (c0 : Config n k) (M m θ t : ℕ) (i : Fin k) : Prop :=
  Al E c0 t i ∧ Ps E c0 t i ≠ E.g ∧ ∃ p, qq E c0 t i = .S p (10 * M + 3 * m - 1 - θ) ∧
    p < E.G.degree (Ps E c0 t i) ∧ nb E.G (Ps E c0 t i) p = E.g

theorem quiet_dead {M m θ t : ℕ} {i : Fin k} (hd : ¬ Al E c0 t i) : Quiet E c0 M m θ t i :=
  ⟨fun h => hd h.1, fun _ _ h => absurd h hd⟩

theorem quiet_J {M m θ t : ℕ} {i : Fin k} (hd : qq E c0 t i = .J) : Quiet E c0 M m θ t i :=
  ⟨fun h => by have := h.2; rw [hd] at this; simp [isN] at this,
    fun _ _ _ h => by rw [hd] at h; simp at h⟩

theorem wait_quiet {M m θ t : ℕ} {i : Fin k} (hw : Wait E c0 M m θ t i) :
    Quiet E c0 M m θ t i := by
  obtain ⟨h1, -, p, h2, -⟩ := hw
  refine ⟨fun h => by have := h.2; rw [h2] at this; simp [isN] at this, fun p' r _ h3 => ?_⟩
  rw [h2] at h3
  injection h3 with a b
  omega

theorem quiet_next (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {M m θ t : ℕ} {i : Fin k}
    (g : GI E c0 h s θ t) (h1 : Quiet E c0 M m θ t i) :
    Quiet E c0 M m (θ + 1) (t + 1) i := by
  by_cases ha : Al E c0 (t + 1) i
  swap
  · exact quiet_dead ha
  have u := up_of_al ha
  have ha' := ((up_iff C).1 u).1
  rcases g.ph i ha' with hN | hO
  · refine absurd ⟨ha', ?_⟩ h1.1
    obtain ⟨c, e, d, hq, -⟩ := hN
    rw [hq]; rfl
  refine ⟨fun h => by have := physO_not (stepO C u hO); rw [h.2] at this; simp at this, ?_⟩
  intro p r _ hq
  rcases hO with ⟨w, p', s', hx⟩ | ⟨p', r', v', hq', -⟩ | hq'
  · obtain ⟨e, c, hx, -⟩ := stepX C u hx
    rw [hx] at hq; simp at hq
  · have h2 := stepS C u hq'
    have h3 := h1.2 p' r' ha' hq'
    by_cases h0 : r' = 0
    · rw [h2.1 h0] at hq; simp at hq
    · rw [h2.2.1 h0] at hq
      injection hq with a b
      omega
  · rw [stepJ C hq'] at hq; simp at hq

theorem wait_next (C : Ctx E c0 h hm) {M m θ t : ℕ} {i : Fin k}
    (hθ : θ < 10 * M + 3 * m - 2) (h1 : Wait E c0 M m θ t i) :
    Wait E c0 M m (θ + 1) (t + 1) i := by
  obtain ⟨a1, a2, p, a3, a4, a5⟩ := h1
  have u : Up E c0 t i := (up_iff C).2 ⟨a1, fun h => a2 h.2⟩
  obtain ⟨-, b2, b3, -⟩ := stepS C u a3
  have b2 := b2 (by omega)
  have b3 := b3 (by omega)
  refine ⟨(step_up C u).2.2.2.2 fun h => a2 (b3 ▸ h.2), by rw [b3]; exact a2, p, ?_, by rw [b3]; exact a4,
    by rw [b3]; exact a5⟩
  rw [b2]
  congr 1

/-- The verdict when the first expected partner is missing. -/
theorem miss_cons (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t : ℕ} (g : GI E c0 h s θ t)
    {i : Fin k} (u : Up E c0 t i) (hL : L E c0 t i) {b : Fin k} {v : Option ℕ}
    {l : List (ℕ × Option ℕ)} (hc : chk i.val s.2.length θ = (b.val, v) :: l) :
    (¬ L E c0 t b → miss E c0 s.2.length θ t i = some v) ∧
      (L E c0 t b → miss E c0 s.2.length θ t i = absent (PR E c0 t i) l) := by
  obtain ⟨h1, -, -, h2, -⟩ := chk_spec g.le (by rw [hc]; exact List.mem_cons_self : (b.val, v) ∈ _)
  have key := isN_PR (j := b) C (fun h => h1 (congrArg Fin.val h)) u
  constructor
  · intro hb
    have : isN (PR E c0 t i b.val) = false := by
      by_contra h; exact hb (key.1 (by simpa using h)).1
    unfold miss absent
    rw [hc]
    simp [this]
  · intro hb
    have : isN (PR E c0 t i b.val) = true := key.2 ⟨hb, by rw [g.pos hb, g.pos hL, h2]⟩
    unfold miss absent
    rw [hc]
    simp [this]

theorem miss_nil {M θ t : ℕ} {i : Fin k} (hc : chk i.val M θ = []) :
    miss E c0 M θ t i = none := by simp [miss, absent, hc]

theorem absent_nil (pr : ℕ → Option Q) : absent pr [] = none := rfl

/-- An agent stays on the excursion if nobody is missing and its places are not the hole. -/
theorem keepN (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t : ℕ} (g : GI E c0 h s θ t)
    (hF : ¬ (θ = 10 * s.2.length ∧ Full4 E c0 t)) {i : Fin k} (hL : L E c0 t i)
    (hmi : Up E c0 t i → miss E c0 s.2.length θ t i = none) (hst : ¬ stops E c0 s.2.length θ t i)
    (h1 : xn E.G h s.2 (idx i.val s.2.length θ) ≠ E.g)
    (h2 : xn E.G h s.2 (idx i.val s.2.length (θ + 1)) ≠ E.g) : L E c0 (t + 1) i := by
  have u : Up E c0 t i := (up_iff C).2 ⟨hL.1, fun h => h1 (g.pos hL ▸ h.2)⟩
  obtain ⟨c, e, d, hq, -, -, hp, -⟩ := ((stepN C g u hL).2 hF).2.2.2 (hmi u) hst
  refine ⟨(step_up C u).2.2.2.2 fun h => h2 (hp ▸ h.2), ?_⟩
  rw [hq]; rfl

theorem xn_ne_hole (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {m a : ℕ} (hs : Ok E.G none h s)
    (hmM : m ≤ s.2.length) (hole : xn E.G h s.2 m = E.g) (ha : a ≤ s.2.length) (hne : a ≠ m) :
    xn E.G h s.2 a ≠ E.g := fun he =>
  hne (xn_inj C.hl C.ac hs.1 ha hmM (he.trans hole.symm))

theorem keep (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t m : ℕ} (g : GI E c0 h s θ t)
    (hF : ¬ (θ = 10 * s.2.length ∧ Full4 E c0 t)) {i : Fin k} (hL : L E c0 t i)
    (hmi : Up E c0 t i → miss E c0 s.2.length θ t i = none) (hst : ¬ stops E c0 s.2.length θ t i)
    (hmM : m ≤ s.2.length) (hole : xn E.G h s.2 m = E.g) (h1 : idx i.val s.2.length θ ≠ m)
    (h2 : idx i.val s.2.length (θ + 1) ≠ m) : L E c0 (t + 1) i := by
  have hθ : θ < 13 * s.2.length + 1 := by by_contra h'; exact hst (.inr (.inl (by omega)))
  exact keepN C g hF hL hmi hst (xn_ne_hole C g.ok hmM hole (idx_le g.le) h1)
    (xn_ne_hole C g.ok hmM hole (idx_le (by omega)) h2)

/-- An agent at the hole, or entering it, in an active round is destroyed. -/
theorem kill (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t m : ℕ} (g : GI E c0 h s θ t)
    (hF : ¬ (θ = 10 * s.2.length ∧ Full4 E c0 t)) {i : Fin k} (hL : L E c0 t i)
    (hmi : Up E c0 t i → miss E c0 s.2.length θ t i = none) (hst : ¬ stops E c0 s.2.length θ t i)
    (hole : xn E.G h s.2 m = E.g) (hact : E.active t = true)
    (h1 : idx i.val s.2.length θ = m ∨ idx i.val s.2.length (θ + 1) = m) : ¬ Al E c0 (t + 1) i := by
  by_cases u : Up E c0 t i
  swap
  · exact (step_dn u).2
  rcases h1 with h1 | h1
  · exact absurd ⟨hact, by rw [g.pos hL, h1, hole]⟩ ((up_iff C).1 u).2
  · obtain ⟨c, e, d, hq, -, -, hp, -⟩ := ((stepN C g u hL).2 hF).2.2.2 (hmi u) hst
    intro ha
    exact (step_up C u).2.2.2.1 ha ⟨hact, by rw [hp, h1, hole]⟩

theorem notL_next (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t : ℕ} (g : GI E c0 h s θ t)
    {i : Fin k} (hL : ¬ L E c0 t i) : ¬ L E c0 (t + 1) i := by
  intro hL'
  have u := up_of_al hL'.1
  rcases g.ph i ((up_iff C).1 u).1 with hN | hO
  · refine hL ⟨((up_iff C).1 u).1, ?_⟩
    obtain ⟨c, e, d, hq, -⟩ := hN
    rw [hq]; rfl
  · have := physO_not (stepO C u hO); rw [hL'.2] at this; simp at this

/-- Off the excursion or still on it: the general step. -/
theorem lq (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t m : ℕ} (g : GI E c0 h s θ t)
    (hF : ¬ (θ = 10 * s.2.length ∧ Full4 E c0 t)) (hm1 : 1 ≤ m)
    {i : Fin k} (hL : L E c0 t i ∨ Quiet E c0 s.2.length m θ t i)
    (hc : Up E c0 t i → L E c0 t i → ∀ m', miss E c0 s.2.length θ t i = some (some m') →
      hm = true → m' < idx i.val s.2.length θ → m ≤ m') :
    (L E c0 (t + 1) i ∨ Quiet E c0 s.2.length m (θ + 1) (t + 1) i) ∧
      ((Up E c0 t i → L E c0 t i → miss E c0 s.2.length θ t i ≠ none) →
        Quiet E c0 s.2.length m (θ + 1) (t + 1) i) := by
  rcases hL with hL | hQ
  swap
  · have := quiet_next C g hQ
    exact ⟨.inr this, fun _ => this⟩
  by_cases u : Up E c0 t i
  swap
  · have := quiet_dead (M := s.2.length) (m := m) (θ := θ + 1) (step_dn u).2
    exact ⟨.inr this, fun _ => this⟩
  obtain ⟨a1, a2, a3, a4⟩ := (stepN C g u hL).2 hF
  cases hmi : miss E c0 s.2.length θ t i with
  | none =>
    refine ⟨?_, fun h => absurd rfl (h u hL)⟩
    by_cases hst : stops E c0 s.2.length θ t i
    · exact .inr (quiet_J (a3 hmi hst))
    · by_cases ha : Al E c0 (t + 1) i
      · obtain ⟨c, e, d, hq, -⟩ := a4 hmi hst
        exact .inl ⟨ha, by rw [hq]; rfl⟩
      · exact .inr (quiet_dead ha)
  | some o =>
    have : Quiet E c0 s.2.length m (θ + 1) (t + 1) i := by
      cases o with
      | none => exact quiet_J (a2 hmi)
      | some m' =>
        obtain ⟨p, -, -, -, b4⟩ := a1 m' hmi
        split_ifs at b4 with h3
        · have := hc u hL m' hmi h3.1 h3.2
          refine ⟨fun h => by have := h.2; rw [b4] at this; simp [isN] at this, fun p' r _ hq => ?_⟩
          rw [b4] at hq
          injection hq with x y
          omega
        · refine ⟨fun h => by have := h.2; rw [b4] at this; simp [isN] at this, fun p' r _ hq => ?_⟩
          rw [b4] at hq; simp at hq
    exact ⟨.inr this, fun _ => this⟩

theorem reach_xn (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {m : ℕ} (hs : Ok E.G none h s)
    (hmM : m ≤ s.2.length) (hole : xn E.G h s.2 m = E.g) :
    ∀ a, a < m → Reach E.G E.g h (xn E.G h s.2 a) := by
  have ne : ∀ a, a < m → xn E.G h s.2 a ≠ E.g := fun a ha he =>
    absurd (xn_inj C.hl C.ac hs.1 (by omega) hmM (he.trans hole.symm)) (by omega)
  intro a
  induction a with
  | zero => intro _; rw [xn_zero]; exact .refl
  | succ a ih =>
    intro ha
    refine (ih (by omega)).tail ⟨ne a (by omega), ne _ ha, ?_⟩
    obtain ⟨p, -, h1, h2, -⟩ := port_spec (a := a) (b := a + 1) (c := s.2) (h := h) hs.1 (.inl rfl)
      (by omega) (by omega) (.inl rfl)
    exact adj_iff.2 ⟨p, h1, h2⟩

/-- An agent with the right verdict explores its component, or waits behind the hole. -/
theorem witness (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t m : ℕ} (g : GI E c0 h s θ t)
    (hF : ¬ (θ = 10 * s.2.length ∧ Full4 E c0 t)) (hmM : m ≤ s.2.length)
    (hole : xn E.G h s.2 m = E.g) {i : Fin k} (hL : L E c0 t i)
    (hne : idx i.val s.2.length θ ≠ m)
    (hmi : Up E c0 t i → miss E c0 s.2.length θ t i = some (some m)) :
    Good E c0 h hm ∨ (hm = true ∧ m < idx i.val s.2.length θ ∧
      Wait E c0 s.2.length m (θ + 1) (t + 1) i) := by
  have hpos : Ps E c0 t i ≠ E.g := fun he =>
    hne (xn_inj C.hl C.ac g.ok.1 (idx_le g.le) hmM ((g.pos hL).symm.trans (he.trans hole.symm)))
  have u : Up E c0 t i := (up_iff C).2 ⟨hL.1, fun h => hpos h.2⟩
  obtain ⟨p, b1, b2, b3, b4⟩ := ((stepN C g u hL).2 hF).1 m (hmi u)
  have ha : Al E c0 (t + 1) i := (step_up C u).2.2.2.2 fun h => hpos (b3 ▸ h.2)
  rw [hole] at b2
  split_ifs at b4 with h3
  · refine .inr ⟨h3.1, h3.2, ha, by rw [b3]; exact hpos, p, ?_, by rw [b3]; exact b1, by rw [b3]; exact b2⟩
    rw [b4]
    congr 1
    omega
  · refine .inl ⟨t + 1, i, Ps E c0 t i, p, ha, ⟨some p, [], b4, ⟨trivial, b1⟩, b1, .inl ⟨rfl, rfl⟩, b3,
      by simp⟩, b2, fun hh => ?_⟩
    rw [g.pos hL]
    exact reach_xn C g.ok hmM hole _ (by
      have : ¬ m < idx i.val s.2.length θ := fun h => h3 ⟨hh, h⟩
      omega)

/-! ## The first destruction, case by case -/

/-- The partners expected in round `t` of the `j`-th step of the pattern. -/
def chkw (i M j t : ℕ) : List (ℕ × Option ℕ) :=
  if i = 0 then (if t = 3 then [(1, some (Y M (j + 1)))] else [])
  else if i = 1 then (if t = 2 then [(2, none)] else [])
  else if i = 2 then
    (if t = 0 then [(3, none)]
      else if t = 2 then [(1, some (Y M j)), (3, none)]
      else if t = 4 then [(1, some (Y M j))] else [])
  else if i = 3 then (if t = 0 ∧ 0 < j then [(2, some (Y M j))] else [])
  else []

theorem chk_win {i M j t : ℕ} (ht : t < 5) (h : 5 * j + t + 1 ≤ 10 * M) :
    chk i M (5 * j + t + 1) = chkw i M j t := by
  have h1 : (5 * j + t + 1 - 1) / 5 = j := by omega
  have h2 : (5 * j + t + 1 - 1) % 5 = t := by omega
  unfold chk
  rw [ite_eq_right (by omega), ite_eq_right (by omega), h1, h2]
  rfl

/-- The step of the walk along the path at which agent `i` is one round later. -/
def nx (i j t : ℕ) : ℕ := if t = 4 then j + 1 + off i 0 else j + off i (t + 1)

theorem idx_nx {i M j t : ℕ} (hi : i < 4) (ht : t < 5) :
    idx i M (5 * j + t + 1 + 1) = Y M (nx i j t) := by
  unfold nx
  split_ifs with h
  · subst h
    have : 5 * j + 4 + 1 + 1 = 5 * (j + 1) + 0 + 1 := by omega
    rw [this, idx_win (t := 0) hi (by omega)]
  · have : 5 * j + t + 1 + 1 = 5 * j + (t + 1) + 1 := by omega
    rw [this, idx_win hi (by omega)]

theorem miss_all (C : Ctx E c0 h hm) {s : ℕ × List (ℕ × ℕ)} {θ t : ℕ} (g : GI E c0 h s θ t)
    {i : Fin k} (hi : i.val < 4) (hL : L E c0 t i) (hF : Full4 E c0 t) (u : Up E c0 t i) :
    miss E c0 s.2.length θ t i = none := by
  unfold miss absent
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  rintro ⟨a, v⟩ hx
  obtain ⟨h1, -, h2, h3, -⟩ := chk_spec g.le hx
  have ha := h2 hi
  have hak : a < k := lt_of_lt_of_le ha C.k4
  have hLa := hF ⟨a, hak⟩ ha
  have := (isN_PR (j := ⟨a, hak⟩) C (fun h => h1 (congrArg Fin.val h)) u).2
    ⟨hLa, by rw [g.pos hLa, g.pos hL]; exact congrArg _ h3⟩
  simp only at this ⊢
  rw [this]; simp

section Cases

variable {s : ℕ × List (ℕ × ℕ)} {T m : ℕ}

/-- The outcome of a failed excursion: a survivor explores its component, or it waits behind the hole. -/
def Out (E : Env n D k) (c0 : Config n k) (h : Fin n) (hm : Bool) (s : ℕ × List (ℕ × ℕ))
    (T m : ℕ) : Prop :=
  Good E c0 h hm ∨ (hm = true ∧ ∃ θ ≤ 10 * s.2.length,
    (∀ j : Fin k, j.val < 4 → Quiet E c0 s.2.length m θ (T + θ) j) ∧
      ∃ j : Fin k, j.val < 4 ∧ Wait E c0 s.2.length m θ (T + θ) j)

theorem all4 {P : Fin k → Prop} {a0 a1 a2 a3 : Fin k} (h0 : a0.val = 0) (h1 : a1.val = 1)
    (h2 : a2.val = 2) (h3 : a3.val = 3) (p0 : P a0) (p1 : P a1) (p2 : P a2) (p3 : P a3) :
    ∀ j : Fin k, j.val < 4 → P j := by
  intro j hj
  have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  rcases this with h | h | h | h
  · rwa [show j = a0 from Fin.ext (by omega)]
  · rwa [show j = a1 from Fin.ext (by omega)]
  · rwa [show j = a2 from Fin.ext (by omega)]
  · rwa [show j = a3 from Fin.ext (by omega)]

theorem Y_pos {M j : ℕ} (h : 1 ≤ Y M j) : j < 2 * M := by
  unfold Y at h; split_ifs at h <;> omega

/-- `keep` in the pattern. -/
theorem wkeep (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) {i : Fin k} (hi : i.val < 4) {j t : ℕ}
    (ht : t < 5) (hθ : 5 * j + t + 1 < 10 * s.2.length) (hL : L E c0 (T + (5 * j + t + 1)) i)
    (hmi : Up E c0 (T + (5 * j + t + 1)) i →
      miss E c0 s.2.length (5 * j + t + 1) (T + (5 * j + t + 1)) i = none)
    (h1 : Y s.2.length (j + off i.val t) ≠ m) (h2 : Y s.2.length (nx i.val j t) ≠ m) :
    L E c0 (T + (5 * j + t + 1 + 1)) i := by
  refine keep C (X.gs _ (by omega)) (by omega) hL hmi ?_ X.mM X.hole ?_ ?_
  · rintro (h | h | h) <;> omega
  · rwa [idx_win hi ht]
  · rwa [idx_nx hi ht]

/-- `lq` in the pattern. -/
theorem wlq (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) {i : Fin k} {θ : ℕ}
    (hθ : θ < 10 * s.2.length)
    (hL : L E c0 (T + θ) i ∨ Quiet E c0 s.2.length m θ (T + θ) i)
    (hc : Up E c0 (T + θ) i → L E c0 (T + θ) i → ∀ m',
      miss E c0 s.2.length θ (T + θ) i = some (some m') → hm = true →
        m' < idx i.val s.2.length θ → m ≤ m') :
    (L E c0 (T + (θ + 1)) i ∨ Quiet E c0 s.2.length m (θ + 1) (T + (θ + 1)) i) ∧
      ((Up E c0 (T + θ) i → L E c0 (T + θ) i → miss E c0 s.2.length θ (T + θ) i ≠ none) →
        Quiet E c0 s.2.length m (θ + 1) (T + (θ + 1)) i) :=
  lq C (X.gs _ (by omega)) (by omega) X.m1 hL hc

theorem wquiet (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) {i : Fin k} {θ : ℕ}
    (hθ : θ ≤ 10 * s.2.length) (hL : Quiet E c0 s.2.length m θ (T + θ) i) :
    Quiet E c0 s.2.length m (θ + 1) (T + (θ + 1)) i :=
  quiet_next C (X.gs _ hθ) hL

variable {a0 a1 a2 a3 : Fin k}

/-- Agent 0 misses agent 1: the hole is the front node of the pattern. -/
theorem caseA3 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length (j + 1) = m)
    (l0 : L E c0 (T + (5 * j + 3 + 1)) a0)
    (q1 : Quiet E c0 s.2.length m (5 * j + 3 + 1) (T + (5 * j + 3 + 1)) a1)
    (q2 : Quiet E c0 s.2.length m (5 * j + 3 + 1) (T + (5 * j + 3 + 1)) a2)
    (q3 : Quiet E c0 s.2.length m (5 * j + 3 + 1) (T + (5 * j + 3 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hj := Y_pos (by rw [hY]; exact X.m1)
  have hne := Y_ne (M := s.2.length) (j := j) (by omega)
  rcases witness C (X.gs (5 * j + 3 + 1) (by omega)) (by omega) X.mM X.hole l0
    (by rw [idx_win (by omega) (by omega), e0, ← hY]; exact hne)
    (fun u => by
      rw [← hY]
      exact (miss_cons C (X.gs (5 * j + 3 + 1) (by omega)) u l0 (b := a1) (l := [])
        (by rw [chk_win (by omega) (by omega), e0, e1]; rfl)).1 q1.1) with H | ⟨h1, -, h3⟩
  · exact .inl H
  · exact .inr ⟨h1, 5 * j + 3 + 1 + 1, by omega, all4 e0 e1 e2 e3 (wait_quiet h3)
      (wquiet C X (by omega) q1) (wquiet C X (by omega) q2) (wquiet C X (by omega) q3), a0, by omega, h3⟩

theorem caseA2 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length (j + 1) = m)
    (l0 : L E c0 (T + (5 * j + 2 + 1)) a0)
    (q1 : L E c0 (T + (5 * j + 2 + 1)) a1 ∨
      Quiet E c0 s.2.length m (5 * j + 2 + 1) (T + (5 * j + 2 + 1)) a1)
    (q2 : Quiet E c0 s.2.length m (5 * j + 2 + 1) (T + (5 * j + 2 + 1)) a2)
    (q3 : Quiet E c0 s.2.length m (5 * j + 2 + 1) (T + (5 * j + 2 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hj := Y_pos (by rw [hY]; exact X.m1)
  have hne := Y_ne (M := s.2.length) (j := j) (by omega)
  rw [hY] at hne
  have hc0 : chk a0.val s.2.length (5 * j + 2 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e0]; rfl
  have hc1 : chk a1.val s.2.length (5 * j + 2 + 1) = [(a2.val, none)] := by
    rw [chk_win (by omega) (by omega), e1, e2]; rfl
  have hmi := fun u l1 => (miss_cons C (X.gs (5 * j + 2 + 1) (by omega)) u l1 (b := a2) (l := [])
    hc1).1 q2.1
  refine caseA3 C X e0 e1 e2 e3 hY ?_ ?_ (wquiet C X (by omega) q2) (wquiet C X (by omega) q3)
  · exact wkeep C X (by omega) (by omega) (by omega) l0 (fun _ => miss_nil hc0) (by rw [e0]; exact hne)
      (by rw [e0]; exact hne)
  · exact (wlq C X (by omega) q1 fun u l m' h' => by rw [hmi u l] at h'; simp at h').2
      fun u l => by rw [hmi u l]; simp

theorem caseA1 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length (j + 1) = m)
    (l0 : L E c0 (T + (5 * j + 1 + 1)) a0)
    (q1 : L E c0 (T + (5 * j + 1 + 1)) a1 ∨
      Quiet E c0 s.2.length m (5 * j + 1 + 1) (T + (5 * j + 1 + 1)) a1)
    (q2 : Quiet E c0 s.2.length m (5 * j + 1 + 1) (T + (5 * j + 1 + 1)) a2)
    (q3 : Quiet E c0 s.2.length m (5 * j + 1 + 1) (T + (5 * j + 1 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hj := Y_pos (by rw [hY]; exact X.m1)
  have hne := Y_ne (M := s.2.length) (j := j) (by omega)
  rw [hY] at hne
  have hc0 : chk a0.val s.2.length (5 * j + 1 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e0]; rfl
  have hc1 : chk a1.val s.2.length (5 * j + 1 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e1]; rfl
  refine caseA2 C X e0 e1 e2 e3 hY ?_ ?_ (wquiet C X (by omega) q2) (wquiet C X (by omega) q3)
  · exact wkeep C X (by omega) (by omega) (by omega) l0 (fun _ => miss_nil hc0) (by rw [e0]; exact hne)
      (by rw [e0]; exact hne)
  · exact (wlq C X (by omega) q1 fun u l m' h' => by rw [miss_nil hc1] at h'; simp at h').1

/-- Agent 3 is missing, and the hole is the front node of the pattern. -/
theorem caseA0 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length (j + 1) = m)
    (l0 : L E c0 (T + (5 * j + 0 + 1)) a0) (l1 : L E c0 (T + (5 * j + 0 + 1)) a1)
    (q2 : L E c0 (T + (5 * j + 0 + 1)) a2 ∨
      Quiet E c0 s.2.length m (5 * j + 0 + 1) (T + (5 * j + 0 + 1)) a2)
    (q3 : Quiet E c0 s.2.length m (5 * j + 0 + 1) (T + (5 * j + 0 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hj := Y_pos (by rw [hY]; exact X.m1)
  have hne := Y_ne (M := s.2.length) (j := j) (by omega)
  rw [hY] at hne
  have hc0 : chk a0.val s.2.length (5 * j + 0 + 1) = [] := by
    rw [chk_win (t := 0) (by omega) (by omega), e0]; rfl
  have hc1 : chk a1.val s.2.length (5 * j + 0 + 1) = [] := by
    rw [chk_win (t := 0) (by omega) (by omega), e1]; rfl
  have hc2 : chk a2.val s.2.length (5 * j + 0 + 1) = [(a3.val, none)] := by
    rw [chk_win (t := 0) (by omega) (by omega), e2, e3]; rfl
  have hmi := fun u l1 => (miss_cons C (X.gs (5 * j + 0 + 1) (by omega)) u l1 (b := a3) (l := [])
    hc2).1 q3.1
  refine caseA1 C X e0 e1 e2 e3 hY ?_ (.inl ?_) ?_ (wquiet C X (by omega) q3)
  · exact wkeep (t := 0) C X (by omega) (by omega) (by omega) l0 (fun _ => miss_nil hc0)
      (by rw [e0]; exact hne) (by rw [e0]; exact hne)
  · exact wkeep (t := 0) C X (by omega) (by omega) (by omega) l1 (fun _ => miss_nil hc1)
      (by rw [e1]; exact hne) (by rw [e1]; exact hne)
  · exact (wlq C X (by omega) q2 fun u l m' h' => by rw [hmi u l] at h'; simp at h').2
      fun u l => by rw [hmi u l]; simp

/-- Agent 3 is alone in front of the hole. -/
theorem caseB (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length (j + 1) = m)
    (l3 : L E c0 (T + (5 * (j + 1) + 0 + 1)) a3)
    (q0 : Quiet E c0 s.2.length m (5 * (j + 1) + 0 + 1) (T + (5 * (j + 1) + 0 + 1)) a0)
    (q1 : Quiet E c0 s.2.length m (5 * (j + 1) + 0 + 1) (T + (5 * (j + 1) + 0 + 1)) a1)
    (q2 : Quiet E c0 s.2.length m (5 * (j + 1) + 0 + 1) (T + (5 * (j + 1) + 0 + 1)) a2) :
    Out E c0 h hm s T m := by
  have hj := Y_pos (by rw [hY]; exact X.m1)
  have hne := Y_ne (M := s.2.length) (j := j + 1) (by omega)
  have hc3 : chk a3.val s.2.length (5 * (j + 1) + 0 + 1) = [(a2.val, some (Y s.2.length (j + 1)))] := by
    rw [chk_win (t := 0) (by omega) (by omega), e2, e3]; simp [chkw]
  rcases witness C (X.gs (5 * (j + 1) + 0 + 1) (by omega)) (by omega) X.mM X.hole l3
    (by rw [idx_win (t := 0) (by omega) (by omega), e3, ← hY]; exact hne.symm)
    (fun u => by
      rw [← hY]
      exact (miss_cons C (X.gs (5 * (j + 1) + 0 + 1) (by omega)) u l3 (b := a2) (l := []) hc3).1
        q2.1) with H | ⟨h1, -, h3⟩
  · exact .inl H
  · exact .inr ⟨h1, 5 * (j + 1) + 0 + 1 + 1, by omega, all4 e0 e1 e2 e3 (wquiet C X (by omega) q0)
      (wquiet C X (by omega) q1) (wquiet C X (by omega) q2) (wait_quiet h3), a3, by omega, h3⟩

/-- Agent 2 waits behind the hole; agent 3 still has to notice. -/
theorem caseCw (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (hh : hm = true) (e0 : a0.val = 0)
    (e1 : a1.val = 1) (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : m ≤ Y s.2.length (j + 1))
    (w2 : Wait E c0 s.2.length m (5 * (j + 1) + 0 + 1) (T + (5 * (j + 1) + 0 + 1)) a2)
    (q0 : Quiet E c0 s.2.length m (5 * (j + 1) + 0 + 1) (T + (5 * (j + 1) + 0 + 1)) a0)
    (q1 : Quiet E c0 s.2.length m (5 * (j + 1) + 0 + 1) (T + (5 * (j + 1) + 0 + 1)) a1)
    (q3 : L E c0 (T + (5 * (j + 1) + 0 + 1)) a3 ∨
      Quiet E c0 s.2.length m (5 * (j + 1) + 0 + 1) (T + (5 * (j + 1) + 0 + 1)) a3)
    (hlt : 5 * (j + 1) + 0 + 1 < 10 * s.2.length) : Out E c0 h hm s T m := by
  have hm1 := X.m1
  have hc3 : chk a3.val s.2.length (5 * (j + 1) + 0 + 1) = [(a2.val, some (Y s.2.length (j + 1)))] := by
    rw [chk_win (t := 0) (by omega) (by omega), e2, e3]; simp [chkw]
  have hmi := fun u l1 => (miss_cons C (X.gs (5 * (j + 1) + 0 + 1) (by omega)) u l1 (b := a2)
    (l := []) hc3).1 (wait_quiet w2).1
  have w2' := wait_next C (by omega) w2
  refine .inr ⟨hh, 5 * (j + 1) + 0 + 1 + 1, by omega, all4 e0 e1 e2 e3 (wquiet C X (by omega) q0)
      (wquiet C X (by omega) q1) (wait_quiet w2') ?_, a2, by omega, w2'⟩
  exact (wlq C X (by omega) q3 fun u l m' h' _ _ => by
    rw [hmi u l] at h'
    have := Option.some.inj (Option.some.inj h')
    omega).2 fun u l => by rw [hmi u l]; simp

theorem Y_lt {M j : ℕ} (h : Y M j < Y M (j + 1)) : j + 1 ≤ M := by
  unfold Y at h; split_ifs at h <;> omega

/-- Agent 2 misses agent 1 in the last round of the pattern: the hole is the last node. -/
theorem caseC4 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length j = m)
    (hle : 5 * j + 4 + 1 ≤ 10 * s.2.length)
    (l2 : L E c0 (T + (5 * j + 4 + 1)) a2)
    (q0 : Quiet E c0 s.2.length m (5 * j + 4 + 1) (T + (5 * j + 4 + 1)) a0)
    (q1 : Quiet E c0 s.2.length m (5 * j + 4 + 1) (T + (5 * j + 4 + 1)) a1)
    (q3 : L E c0 (T + (5 * j + 4 + 1)) a3 ∨
      Quiet E c0 s.2.length m (5 * j + 4 + 1) (T + (5 * j + 4 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hne := Y_ne (M := s.2.length) (j := j) (by omega)
  have hc2 : chk a2.val s.2.length (5 * j + 4 + 1) = [(a1.val, some (Y s.2.length j))] := by
    rw [chk_win (by omega) (by omega), e1, e2]; rfl
  have hc3 : chk a3.val s.2.length (5 * j + 4 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e3]; rfl
  have hid : idx a2.val s.2.length (5 * j + 4 + 1) = Y s.2.length (j + 1) := by
    rw [idx_win (by omega) (by omega), e2]; rfl
  rcases witness C (X.gs (5 * j + 4 + 1) (by omega)) (fun h => q0.1 (h.2 a0 (by omega))) X.mM X.hole l2
    (by rw [hid, ← hY]; exact hne.symm)
    (fun u => by
      rw [← hY]
      exact (miss_cons C (X.gs (5 * j + 4 + 1) (by omega)) u l2 (b := a1) (l := []) hc2).1
        q1.1) with H | ⟨h1, h2, h3⟩
  · exact .inl H
  · rw [hid] at h2
    have hjM := Y_lt (by rw [hY]; exact h2)
    have hr : 5 * j + 4 + 1 + 1 = 5 * (j + 1) + 0 + 1 := by omega
    have a := wquiet C X (by omega) q0
    have b := wquiet C X (by omega) q1
    have c := (wlq C X (by omega) q3 fun u l m' h' => by rw [miss_nil hc3] at h'; simp at h').1
    have d : Wait E c0 s.2.length m (5 * j + 4 + 1 + 1) (T + (5 * j + 4 + 1 + 1)) a2 := h3
    rw [hr] at a b c d
    exact caseCw C X h1 e0 e1 e2 e3 (by omega) d a b c (by omega)

/-- Agent 2 misses agent 1 in the middle of the pattern: the hole is the last node. -/
theorem caseC2 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length j = m)
    (hle : 5 * j + 4 + 1 ≤ 10 * s.2.length)
    (l2 : L E c0 (T + (5 * j + 2 + 1)) a2)
    (q0 : Quiet E c0 s.2.length m (5 * j + 2 + 1) (T + (5 * j + 2 + 1)) a0)
    (q1 : Quiet E c0 s.2.length m (5 * j + 2 + 1) (T + (5 * j + 2 + 1)) a1)
    (q3 : L E c0 (T + (5 * j + 2 + 1)) a3 ∨
      Quiet E c0 s.2.length m (5 * j + 2 + 1) (T + (5 * j + 2 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hm1 := X.m1
  have hne := Y_ne (M := s.2.length) (j := j) (by omega)
  have hc2 : chk a2.val s.2.length (5 * j + 2 + 1) =
      [(a1.val, some (Y s.2.length j)), (3, none)] := by
    rw [chk_win (by omega) (by omega), e1, e2]; rfl
  have hc3 : ∀ t, t = 2 ∨ t = 3 ∨ t = 4 → chk a3.val s.2.length (5 * j + t + 1) = [] := by
    rintro t (rfl | rfl | rfl) <;> rw [chk_win (by omega) (by omega), e3] <;> rfl
  have hid : idx a2.val s.2.length (5 * j + 2 + 1) = Y s.2.length (j + 1) := by
    rw [idx_win (by omega) (by omega), e2]; rfl
  rcases witness C (X.gs (5 * j + 2 + 1) (by omega)) (by omega) X.mM X.hole l2
    (by rw [hid, ← hY]; exact hne.symm)
    (fun u => by
      rw [← hY]
      exact (miss_cons C (X.gs (5 * j + 2 + 1) (by omega)) u l2 (b := a1) hc2).1
        q1.1) with H | ⟨h1, h2, h3⟩
  · exact .inl H
  · rw [hid] at h2
    have hjM := Y_lt (by rw [hY]; exact h2)
    have hr : 5 * j + 4 + 1 + 1 = 5 * (j + 1) + 0 + 1 := by omega
    have st : ∀ t, t = 2 ∨ t = 3 ∨ t = 4 → ∀ q3 : L E c0 (T + (5 * j + t + 1)) a3 ∨
        Quiet E c0 s.2.length m (5 * j + t + 1) (T + (5 * j + t + 1)) a3,
        L E c0 (T + (5 * j + t + 1 + 1)) a3 ∨
          Quiet E c0 s.2.length m (5 * j + t + 1 + 1) (T + (5 * j + t + 1 + 1)) a3 := by
      intro t ht q3
      exact (wlq C X (by omega) q3 fun u l m' h' => by rw [miss_nil (hc3 t ht)] at h'; simp at h').1
    have a := wquiet C X (by omega) (wquiet C X (by omega) (wquiet C X (by omega) q0))
    have b := wquiet C X (by omega) (wquiet C X (by omega) (wquiet C X (by omega) q1))
    have c := st 4 (by omega) (st 3 (by omega) (st 2 (by omega) q3))
    have d : Wait E c0 s.2.length m (5 * j + 4 + 1 + 1) (T + (5 * j + 4 + 1 + 1)) a2 :=
      wait_next C (by omega) (wait_next C (by omega) h3)
    have a' : Quiet E c0 s.2.length m (5 * j + 4 + 1 + 1) (T + (5 * j + 4 + 1 + 1)) a0 := a
    have b' : Quiet E c0 s.2.length m (5 * j + 4 + 1 + 1) (T + (5 * j + 4 + 1 + 1)) a1 := b
    rw [hr] at a' b' c d
    exact caseCw C X h1 e0 e1 e2 e3 (by omega) d a' b' c (by omega)

/-- Agent 3 died ahead of the pattern; the others go on until agent 0 finds the hole. -/
theorem caseP4 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length (j + 2) = m)
    (h1 : Y s.2.length (j + 1) ≠ m)
    (l0 : L E c0 (T + (5 * j + 4 + 1)) a0) (l1 : L E c0 (T + (5 * j + 4 + 1)) a1)
    (q2 : L E c0 (T + (5 * j + 4 + 1)) a2 ∨
      Quiet E c0 s.2.length m (5 * j + 4 + 1) (T + (5 * j + 4 + 1)) a2)
    (q3 : Quiet E c0 s.2.length m (5 * j + 4 + 1) (T + (5 * j + 4 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hj := Y_pos (by rw [hY]; exact X.m1)
  have hc0 : chk a0.val s.2.length (5 * j + 4 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e0]; rfl
  have hc1 : chk a1.val s.2.length (5 * j + 4 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e1]; rfl
  have hc2 : chk a2.val s.2.length (5 * j + 4 + 1) = [(a1.val, some (Y s.2.length j))] := by
    rw [chk_win (by omega) (by omega), e1, e2]; rfl
  have hr : 5 * j + 4 + 1 + 1 = 5 * (j + 1) + 0 + 1 := by omega
  have a := wkeep C X (by omega) (by omega) (by omega) l0 (fun _ => miss_nil hc0) (by rw [e0]; exact h1)
    (by rw [e0]; exact h1)
  have b := wkeep C X (by omega) (by omega) (by omega) l1 (fun _ => miss_nil hc1) (by rw [e1]; exact h1)
    (by rw [e1]; exact h1)
  have c := (wlq C X (by omega) q2 fun u l m' h' => by
    rw [(miss_cons C (X.gs (5 * j + 4 + 1) (by omega)) u l (b := a1) (l := []) hc2).2 l1] at h'
    simp [absent] at h').1
  have d := wquiet C X (by omega) q3
  rw [hr] at a b c d
  exact caseA0 C X e0 e1 e2 e3 hY a b c d

theorem caseP3 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length (j + 2) = m)
    (h1 : Y s.2.length (j + 1) ≠ m) (h0 : Y s.2.length j ≠ m)
    (l0 : L E c0 (T + (5 * j + 3 + 1)) a0) (l1 : L E c0 (T + (5 * j + 3 + 1)) a1)
    (q2 : L E c0 (T + (5 * j + 3 + 1)) a2 ∨
      Quiet E c0 s.2.length m (5 * j + 3 + 1) (T + (5 * j + 3 + 1)) a2)
    (q3 : Quiet E c0 s.2.length m (5 * j + 3 + 1) (T + (5 * j + 3 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hj := Y_pos (by rw [hY]; exact X.m1)
  have g := X.gs (5 * j + 3 + 1) (by omega)
  have hc0 : chk a0.val s.2.length (5 * j + 3 + 1) = [(a1.val, some (Y s.2.length (j + 1)))] := by
    rw [chk_win (by omega) (by omega), e0, e1]; rfl
  have hc1 : chk a1.val s.2.length (5 * j + 3 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e1]; rfl
  have hc2 : chk a2.val s.2.length (5 * j + 3 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e2]; rfl
  have p0 : Y s.2.length (j + off a0.val 3) ≠ m := by rw [e0]; exact h0
  have u0 : Up E c0 (T + (5 * j + 3 + 1)) a0 := (up_iff C).2 ⟨l0.1, fun hh => p0 (by
    rw [← idx_win (by omega) (by omega)]
    exact xn_inj C.hl C.ac g.ok.1 (idx_le g.le) X.mM ((g.pos l0).symm.trans (hh.2.trans X.hole.symm)))⟩
  refine caseP4 C X e0 e1 e2 e3 hY h1 ?_ ?_ ?_ (wquiet C X (by omega) q3)
  · exact wkeep C X (by omega) (by omega) (by omega) l0
      (fun _ => by rw [(miss_cons C g u0 l0 (b := a1) (l := []) hc0).2 l1]; rfl) p0 (by rw [e0]; exact h1)
  · exact wkeep C X (by omega) (by omega) (by omega) l1 (fun _ => miss_nil hc1) (by rw [e1]; exact h0)
      (by rw [e1]; exact h1)
  · exact (wlq C X (by omega) q2 fun u l m' h' => by rw [miss_nil hc2] at h'; simp at h').1

theorem caseP2 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length (j + 2) = m)
    (h1 : Y s.2.length (j + 1) ≠ m) (h0 : Y s.2.length j ≠ m)
    (l0 : L E c0 (T + (5 * j + 2 + 1)) a0) (l1 : L E c0 (T + (5 * j + 2 + 1)) a1)
    (l2 : L E c0 (T + (5 * j + 2 + 1)) a2)
    (q3 : Quiet E c0 s.2.length m (5 * j + 2 + 1) (T + (5 * j + 2 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hj := Y_pos (by rw [hY]; exact X.m1)
  have g := X.gs (5 * j + 2 + 1) (by omega)
  have hc0 : chk a0.val s.2.length (5 * j + 2 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e0]; rfl
  have hc1 : chk a1.val s.2.length (5 * j + 2 + 1) = [(a2.val, none)] := by
    rw [chk_win (by omega) (by omega), e1, e2]; rfl
  have hc2 : chk a2.val s.2.length (5 * j + 2 + 1) =
      [(a1.val, some (Y s.2.length j)), (3, none)] := by
    rw [chk_win (by omega) (by omega), e1, e2]; rfl
  have p1 : Y s.2.length (j + off a1.val 2) ≠ m := by rw [e1]; exact h1
  have u1 : Up E c0 (T + (5 * j + 2 + 1)) a1 := (up_iff C).2 ⟨l1.1, fun hh => p1 (by
    rw [← idx_win (by omega) (by omega)]
    exact xn_inj C.hl C.ac g.ok.1 (idx_le g.le) X.mM ((g.pos l1).symm.trans (hh.2.trans X.hole.symm)))⟩
  refine caseP3 C X e0 e1 e2 e3 hY h1 h0 ?_ ?_ ?_ (wquiet C X (by omega) q3)
  · exact wkeep C X (by omega) (by omega) (by omega) l0 (fun _ => miss_nil hc0) (by rw [e0]; exact h0)
      (by rw [e0]; exact h0)
  · exact wkeep C X (by omega) (by omega) (by omega) l1
      (fun _ => by rw [(miss_cons C g u1 l1 (b := a2) (l := []) hc1).2 l2]; rfl) p1 (by rw [e1]; exact h0)
  · refine (wlq C X (by omega) (.inl l2) fun u l m' h' => ?_).1
    rw [(miss_cons C g u l (b := a1) hc2).2 l1] at h'
    unfold absent at h'
    rw [Option.map_eq_some_iff] at h'
    obtain ⟨x, b1, b2⟩ := h'
    have := List.mem_of_find?_eq_some b1
    simp only [List.mem_singleton] at this
    subst this
    simp at b2

theorem caseP1 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length (j + 2) = m)
    (h1 : Y s.2.length (j + 1) ≠ m) (h0 : Y s.2.length j ≠ m)
    (l0 : L E c0 (T + (5 * j + 1 + 1)) a0) (l1 : L E c0 (T + (5 * j + 1 + 1)) a1)
    (l2 : L E c0 (T + (5 * j + 1 + 1)) a2)
    (q3 : Quiet E c0 s.2.length m (5 * j + 1 + 1) (T + (5 * j + 1 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hj := Y_pos (by rw [hY]; exact X.m1)
  have hc : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 → chk i s.2.length (5 * j + 1 + 1) = [] := by
    rintro t (rfl | rfl | rfl) <;> rw [chk_win (by omega) (by omega)] <;> rfl
  refine caseP2 C X e0 e1 e2 e3 hY h1 h0 ?_ ?_ ?_ (wquiet C X (by omega) q3)
  · exact wkeep C X (by omega) (by omega) (by omega) l0 (fun _ => miss_nil (hc _ (by omega)))
      (by rw [e0]; exact h0) (by rw [e0]; exact h0)
  · exact wkeep C X (by omega) (by omega) (by omega) l1 (fun _ => miss_nil (hc _ (by omega)))
      (by rw [e1]; exact h0) (by rw [e1]; exact h1)
  · exact wkeep C X (by omega) (by omega) (by omega) l2 (fun _ => miss_nil (hc _ (by omega)))
      (by rw [e2]; exact h1) (by rw [e2]; exact h1)

end Cases

section Fail

variable {s : ℕ × List (ℕ × ℕ)} {T m : ℕ} {a0 a1 a2 a3 : Fin k}

theorem caseC1 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length j = m)
    (hj : j < 2 * s.2.length)
    (l2 : L E c0 (T + (5 * j + 1 + 1)) a2)
    (q0 : Quiet E c0 s.2.length m (5 * j + 1 + 1) (T + (5 * j + 1 + 1)) a0)
    (q1 : Quiet E c0 s.2.length m (5 * j + 1 + 1) (T + (5 * j + 1 + 1)) a1)
    (q3 : L E c0 (T + (5 * j + 1 + 1)) a3 ∨
      Quiet E c0 s.2.length m (5 * j + 1 + 1) (T + (5 * j + 1 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hne := (Y_ne (M := s.2.length) (j := j) (by omega)).symm
  rw [hY] at hne
  have hc2 : chk a2.val s.2.length (5 * j + 1 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e2]; rfl
  have hc3 : chk a3.val s.2.length (5 * j + 1 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e3]; rfl
  exact caseC2 C X e0 e1 e2 e3 hY (by omega)
    (wkeep C X (by omega) (by omega) (by omega) l2 (fun _ => miss_nil hc2) (by rw [e2]; exact hne)
      (by rw [e2]; exact hne)) (wquiet C X (by omega) q0) (wquiet C X (by omega) q1)
    (wlq C X (by omega) q3 fun u l m' h' => by rw [miss_nil hc3] at h'; simp at h').1

theorem caseC3 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length j = m)
    (hj : j < 2 * s.2.length)
    (l2 : L E c0 (T + (5 * j + 3 + 1)) a2)
    (q0 : Quiet E c0 s.2.length m (5 * j + 3 + 1) (T + (5 * j + 3 + 1)) a0)
    (q1 : Quiet E c0 s.2.length m (5 * j + 3 + 1) (T + (5 * j + 3 + 1)) a1)
    (q3 : L E c0 (T + (5 * j + 3 + 1)) a3 ∨
      Quiet E c0 s.2.length m (5 * j + 3 + 1) (T + (5 * j + 3 + 1)) a3) :
    Out E c0 h hm s T m := by
  have hne := (Y_ne (M := s.2.length) (j := j) (by omega)).symm
  rw [hY] at hne
  have hc2 : chk a2.val s.2.length (5 * j + 3 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e2]; rfl
  have hc3 : chk a3.val s.2.length (5 * j + 3 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e3]; rfl
  exact caseC4 C X e0 e1 e2 e3 hY (by omega)
    (wkeep C X (by omega) (by omega) (by omega) l2 (fun _ => miss_nil hc2) (by rw [e2]; exact hne)
      (by rw [e2]; exact hne)) (wquiet C X (by omega) q0) (wquiet C X (by omega) q1)
    (wlq C X (by omega) q3 fun u l m' h' => by rw [miss_nil hc3] at h'; simp at h').1

theorem caseB4 (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (e0 : a0.val = 0) (e1 : a1.val = 1)
    (e2 : a2.val = 2) (e3 : a3.val = 3) {j : ℕ} (hY : Y s.2.length (j + 1) = m)
    (l3 : L E c0 (T + (5 * j + 4 + 1)) a3)
    (q0 : Quiet E c0 s.2.length m (5 * j + 4 + 1) (T + (5 * j + 4 + 1)) a0)
    (q1 : Quiet E c0 s.2.length m (5 * j + 4 + 1) (T + (5 * j + 4 + 1)) a1)
    (q2 : Quiet E c0 s.2.length m (5 * j + 4 + 1) (T + (5 * j + 4 + 1)) a2) :
    Out E c0 h hm s T m := by
  have hj := Y_pos (by rw [hY]; exact X.m1)
  have hne := (Y_ne (M := s.2.length) (j := j + 1) (by omega)).symm
  rw [hY] at hne
  have hc3 : chk a3.val s.2.length (5 * j + 4 + 1) = [] := by
    rw [chk_win (by omega) (by omega), e3]; rfl
  have hr : 5 * j + 4 + 1 + 1 = 5 * (j + 1) + 0 + 1 := by omega
  have a := wquiet C X (by omega) q0
  have b := wquiet C X (by omega) q1
  have c := wquiet C X (by omega) q2
  have d := wkeep C X (by omega) (by omega) (by omega) l3 (fun _ => miss_nil hc3)
    (by rw [e3]; exact hne) (by rw [e3]; exact hne)
  rw [hr] at a b c d
  exact caseB C X e0 e1 e2 e3 hY d a b c

/-- After the first destruction in an excursion a survivor knows the hole. -/
theorem first_fail (C : Ctx E c0 h hm) (gs : ∀ θ ≤ 10 * s.2.length, GI E c0 h s θ (T + θ))
    {θ0 : ℕ} (hθ : θ0 < 10 * s.2.length) (hU : Full4 E c0 (T + θ0))
    (hnU : ¬ Full4 E c0 (T + (θ0 + 1))) :
    ∃ m, Exc E c0 h s T m ∧ Out E c0 h hm s T m := by
  have g := gs θ0 (by omega)
  have hmi : ∀ i : Fin k, i.val < 4 → Up E c0 (T + θ0) i →
      miss E c0 s.2.length θ0 (T + θ0) i = none := fun i hi u => miss_all C g hi (hU i hi) hU u
  have hst : ∀ i : Fin k, i.val < 4 → ¬ stops E c0 s.2.length θ0 (T + θ0) i := by
    rintro i hi (h | h | h) <;> omega
  have hF : ¬ (θ0 = 10 * s.2.length ∧ Full4 E c0 (T + θ0)) := by omega
  obtain ⟨a, ha, hnL⟩ : ∃ a : Fin k, a.val < 4 ∧ ¬ L E c0 (T + (θ0 + 1)) a := by
    by_contra hcon
    exact hnU fun j hj => by_contra fun h' => hcon ⟨j, hj, h'⟩
  obtain ⟨m, hhit, hact, hole⟩ : ∃ m, (idx a.val s.2.length θ0 = m ∨
      idx a.val s.2.length (θ0 + 1) = m) ∧ E.active (T + θ0) = true ∧ xn E.G h s.2 m = E.g := by
    have hL := hU a ha
    by_cases u : Up E c0 (T + θ0) a
    · obtain ⟨c, e, d, hq, -, -, hp, -⟩ := ((stepN C g u hL).2 hF).2.2.2 (hmi a ha u) (hst a ha)
      have hd : ¬ Al E c0 (T + θ0 + 1) a := fun h' => hnL ⟨h', by
        show isN (some (qq E c0 (T + θ0 + 1) a)) = true
        rw [hq]; rfl⟩
      have := not_not.1 (fun h' => hd ((step_up C u).2.2.2.2 h'))
      exact ⟨_, .inr rfl, this.1, by rw [← hp]; exact this.2⟩
    · have : E.active (T + θ0) = true ∧ Ps E c0 (T + θ0) a = E.g := by
        by_contra h'; exact u ((up_iff C).2 ⟨hL.1, h'⟩)
      exact ⟨_, .inl rfl, this.1, by rw [← g.pos hL]; exact this.2⟩
  have hmM : m ≤ s.2.length := by
    rcases hhit with rfl | rfl
    · exact idx_le (by omega)
    · exact idx_le (by omega)
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h'
    · rw [xn_zero] at hole; exact absurd hole C.hg
    · exact h'
  have X : Exc E c0 h s T m := ⟨gs, hm1, hmM, hole⟩
  refine ⟨m, X, ?_⟩
  have K : ∀ i : Fin k, i.val < 4 →
      ((idx i.val s.2.length θ0 = m ∨ idx i.val s.2.length (θ0 + 1) = m) →
        Quiet E c0 s.2.length m (θ0 + 1) (T + (θ0 + 1)) i) ∧
      (idx i.val s.2.length θ0 ≠ m → idx i.val s.2.length (θ0 + 1) ≠ m →
        L E c0 (T + (θ0 + 1)) i) := fun i hi =>
    ⟨fun h' => quiet_dead (kill C g hF (hU i hi) (hmi i hi) (hst i hi) hole hact h'),
      fun h1 h2 => keep C g hF (hU i hi) (hmi i hi) (hst i hi) hmM hole h1 h2⟩
  have hk4 := C.k4
  obtain ⟨a0, e0⟩ : ∃ a0 : Fin k, a0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨a1, e1⟩ : ∃ a1 : Fin k, a1.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨a2, e2⟩ : ∃ a2 : Fin k, a2.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  obtain ⟨a3, e3⟩ : ∃ a3 : Fin k, a3.val = 3 := ⟨⟨3, by omega⟩, rfl⟩
  have K0 := K a0 (by omega)
  have K1 := K a1 (by omega)
  have K2 := K a2 (by omega)
  have K3 := K a3 (by omega)
  have LQ : ∀ i : Fin k, i.val < 4 → L E c0 (T + (θ0 + 1)) i ∨
      Quiet E c0 s.2.length m (θ0 + 1) (T + (θ0 + 1)) i := by
    intro i hi
    by_cases h1 : idx i.val s.2.length θ0 = m
    · exact .inr ((K i hi).1 (.inl h1))
    by_cases h2 : idx i.val s.2.length (θ0 + 1) = m
    · exact .inr ((K i hi).1 (.inr h2))
    exact .inl ((K i hi).2 h1 h2)
  have Q1 := LQ a1 (by omega)
  have Q2 := LQ a2 (by omega)
  have Q3 := LQ a3 (by omega)
  clear LQ K
  rcases Nat.eq_zero_or_pos θ0 with rfl | hpos
  · -- the first round
    have hid : ∀ i, i < 4 → idx i s.2.length (0 + 1) = Y s.2.length (off i 0) := by
      intro i hi
      have := idx_win (i := i) (M := s.2.length) (j := 0) (t := 0) hi (by omega)
      simpa using this
    have hY1 : Y s.2.length (0 + 1) = 1 := by unfold Y; rw [ite_eq_left (by omega)]
    have hm' : m = 1 := by
      rw [idx_zero, hid _ ha] at hhit
      have := (off_wrap a.val).2.2
      unfold Y at hhit
      split_ifs at hhit <;> omega
    subst hm'
    rw [idx_zero, hid _ (by omega), e0] at K0
    rw [idx_zero, hid _ (by omega), e1] at K1
    rw [idx_zero, hid _ (by omega), e3] at K3
    have hY0 : Y s.2.length 0 ≠ 1 := by simp [Y]
    exact caseA0 (j := 0) C X e0 e1 e2 e3 hY1 (K0.2 (by omega) hY0) (K1.2 (by omega) hY0) Q2
      (K3.1 (.inr hY1))
  obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 5 ∧ θ0 = 5 * j + t + 1 :=
    ⟨(θ0 - 1) / 5, (θ0 - 1) % 5, by omega, by omega⟩
  have hj : j < 2 * s.2.length := by omega
  rw [idx_win (by omega) ht, idx_nx (by omega) ht] at K0 K1 K2 K3
  rw [idx_win ha ht, idx_nx ha ht] at hhit
  rw [e0] at K0
  rw [e1] at K1
  rw [e2] at K2
  rw [e3] at K3
  have hne := Y_ne (M := s.2.length) (j := j) (by omega)
  have hr : 5 * j + 4 + 1 + 1 = 5 * (j + 1) + 0 + 1 := by omega
  by_cases hv1 : Y s.2.length (j + 1) = m
  · -- the hole is the front node of the pattern
    have hj' := Y_pos (by rw [hv1]; exact hm1)
    have h0 : Y s.2.length j ≠ m := by rw [← hv1]; exact hne
    have h2 : Y s.2.length (j + 2) ≠ m := by
      rw [← hv1]; exact (Y_ne (M := s.2.length) (j := j + 1) (by omega)).symm
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht' with rfl | rfl | rfl | rfl | rfl
    · exact caseA1 C X e0 e1 e2 e3 hv1 (K0.2 h0 h0) Q1 (K2.1 (.inl hv1)) (K3.1 (.inl hv1))
    · exact caseA2 C X e0 e1 e2 e3 hv1 (K0.2 h0 h0) Q1 (K2.1 (.inl hv1)) (K3.1 (.inr hv1))
    · exact caseA3 C X e0 e1 e2 e3 hv1 (K0.2 h0 h0) (K1.1 (.inl hv1)) (K2.1 (.inl hv1))
        (K3.1 (.inl hv1))
    · exact caseB4 C X e0 e1 e2 e3 hv1 (K3.2 h2 h2) (K0.1 (.inr hv1)) (K1.1 (.inr hv1))
        (K2.1 (.inl hv1))
    · have a := K3.2 h2 h2
      have b := K0.1 (.inl hv1)
      have c := K1.1 (.inl hv1)
      have d := K2.1 (.inl hv1)
      rw [hr] at a b c d
      exact caseB C X e0 e1 e2 e3 hv1 a b c d
  by_cases hv0 : Y s.2.length j = m ∧ t ≤ 3
  · -- the hole is the last node of the pattern
    obtain ⟨hv0, ht3⟩ := hv0
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht' with rfl | rfl | rfl | rfl
    · exact caseC1 C X e0 e1 e2 e3 hv0 hj (K2.2 hv1 hv1) (K0.1 (.inl hv0)) (K1.1 (.inl hv0)) Q3
    · exact caseC2 C X e0 e1 e2 e3 hv0 (by omega) (K2.2 hv1 hv1) (K0.1 (.inl hv0))
        (K1.1 (.inl hv0)) Q3
    · exact caseC3 C X e0 e1 e2 e3 hv0 hj (K2.2 hv1 hv1) (K0.1 (.inl hv0)) (K1.1 (.inr hv0)) Q3
    · exact caseC4 C X e0 e1 e2 e3 hv0 (by omega) (K2.2 hv1 hv1) (K0.1 (.inl hv0))
        (K1.1 (.inl hv0)) Q3
  -- the hole is ahead of the pattern
  have hv2 : Y s.2.length (j + 2) = m := by
    have h5 : ∃ δ, δ ≤ 2 ∧ (t = 4 → 1 ≤ δ) ∧ Y s.2.length (j + δ) = m := by
      rcases hhit with h' | h'
      · refine ⟨off a.val t, off_le _ _, ?_, h'⟩
        rintro rfl
        unfold off; split_ifs <;> omega
      · unfold nx at h'
        split_ifs at h' with h4
        · have := (off_wrap a.val).2.2
          exact ⟨1 + off a.val 0, by omega, by omega, by rw [← Nat.add_assoc]; exact h'⟩
        · exact ⟨off a.val (t + 1), off_le _ _, by omega, h'⟩
    obtain ⟨δ, h6, h7, h8⟩ := h5
    have : δ = 0 ∨ δ = 1 ∨ δ = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact absurd ⟨h8, by omega⟩ hv0
    · exact absurd h8 hv1
    · exact h8
  by_cases h4 : t = 4
  · subst h4
    have a := K0.2 hv1 hv1
    have b := K1.2 hv1 hv1
    have c := K3.1 (.inl hv2)
    rw [hr] at a b c Q2
    exact caseA0 C X e0 e1 e2 e3 hv2 a b Q2 c
  have h0 : Y s.2.length j ≠ m := fun h' => hv0 ⟨h', by omega⟩
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht' with rfl | rfl | rfl | rfl
  · exact caseP1 C X e0 e1 e2 e3 hv2 hv1 h0 (K0.2 h0 h0) (K1.2 h0 h0) (K2.2 hv1 hv1) (K3.1 (.inr hv2))
  · exact caseP2 C X e0 e1 e2 e3 hv2 hv1 h0 (K0.2 h0 h0) (K1.2 h0 hv1) (K2.2 hv1 hv1)
      (K3.1 (.inl hv2))
  · exact caseP3 C X e0 e1 e2 e3 hv2 hv1 h0 (K0.2 h0 h0) (K1.2 hv1 h0) Q2 (K3.1 (.inr hv2))
  · exact caseP4 C X e0 e1 e2 e3 hv2 hv1 (K0.2 h0 hv1) (K1.2 h0 hv1) Q2 (K3.1 (.inl hv2))

/-! ## The two waiting agents -/

/-- The agents that wait at the home stay on the excursion until its end. -/
theorem waiters (C : Ctx E c0 h hm) (gs : ∀ θ ≤ 10 * s.2.length, GI E c0 h s θ (T + θ))
    {i : Fin k} (hi : 4 ≤ i.val) (h0 : L E c0 T i) :
    ∀ θ ≤ 10 * s.2.length, L E c0 (T + θ) i := by
  intro θ
  induction θ with
  | zero => exact fun _ => h0
  | succ θ ih =>
    intro hθ
    have hc : chk i.val s.2.length θ = [] := by
      unfold chk
      split_ifs <;> first | rfl | omega
    refine keepN C (gs θ (by omega)) (by omega) (ih (by omega)) (fun _ => miss_nil hc) ?_ ?_ ?_
    · rintro (h | h | h) <;> omega
    · rw [idx_wait hi (by omega), xn_zero]; exact C.hg
    · rw [idx_wait hi (by omega), xn_zero]; exact C.hg

theorem idx_scout {i M θ m : ℕ} (hi : 4 ≤ i) (hm : 1 ≤ m) (h : θ ≤ 10 * M + 3 * m - 2) :
    idx i M θ < m := by
  by_cases h1 : θ ≤ 10 * M
  · rw [idx_wait hi h1]; omega
  · obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 3 ∧ θ = 10 * M + (3 * j + t) + 1 :=
      ⟨(θ - 10 * M - 1) / 3, (θ - 10 * M - 1) % 3, by omega, by omega⟩
    rw [idx_pair hi ht]
    split_ifs <;> omega

/-- Until the scout stands before the hole, nothing happens to agents 4 and 5. -/
theorem far_run (C : Ctx E c0 h hm) (X : Exc E c0 h s T m) (h0 : ∀ i, L E c0 T i)
    {θq : ℕ} (hq : θq ≤ 10 * s.2.length)
    (hQ : ∀ j : Fin k, j.val < 4 → Quiet E c0 s.2.length m θq (T + θq) j)
    {w : Fin k} (hw4 : w.val < 4) (hW : Wait E c0 s.2.length m θq (T + θq) w)
    {a4 a5 : Fin k} (e4 : a4.val = 4) (e5 : a5.val = 5) :
    GI E c0 h s (10 * s.2.length + 3 * m - 2) (T + (10 * s.2.length + 3 * m - 2)) ∧
      Wait E c0 s.2.length m (10 * s.2.length + 3 * m - 2) (T + (10 * s.2.length + 3 * m - 2)) w ∧
      L E c0 (T + (10 * s.2.length + 3 * m - 2)) a4 ∧
      L E c0 (T + (10 * s.2.length + 3 * m - 2)) a5 := by
  have hm1 := X.m1
  have hmM := X.mM
  have key : ∀ d, θq + d ≤ 10 * s.2.length + 3 * m - 2 → GI E c0 h s (θq + d) (T + (θq + d)) ∧
      (∀ j : Fin k, j.val < 4 → Quiet E c0 s.2.length m (θq + d) (T + (θq + d)) j) ∧
      Wait E c0 s.2.length m (θq + d) (T + (θq + d)) w := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨X.gs _ hq, hQ, hW⟩
    | succ d ih =>
      intro hd
      obtain ⟨g, q, hw⟩ := ih (by omega)
      have hb : θq + d < 10 * s.2.length + 3 * m - 2 := by omega
      have h13 : θq + d < 13 * s.2.length + 1 := by omega
      exact ⟨gi_next C g (fun h => (q w hw4).1 (h.2 w hw4)) h13, fun j hj =>
        quiet_next C g (q j hj), wait_next C hb hw⟩
  have key' : ∀ θ, θq ≤ θ → θ ≤ 10 * s.2.length + 3 * m - 2 → GI E c0 h s θ (T + θ) ∧
      (∀ j : Fin k, j.val < 4 → Quiet E c0 s.2.length m θ (T + θ) j) ∧
      Wait E c0 s.2.length m θ (T + θ) w := by
    intro θ h1 h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact key d h2
  have hc4 : ∀ θ, chk a4.val s.2.length θ = [] := by
    intro θ; rw [e4]; unfold chk; simp
  have W := fun (i : Fin k) (hi : 4 ≤ i.val) => waiters C X.gs hi (h0 i)
  have pair : ∀ d, 10 * s.2.length + d ≤ 10 * s.2.length + 3 * m - 2 →
      L E c0 (T + (10 * s.2.length + d)) a4 ∧ L E c0 (T + (10 * s.2.length + d)) a5 := by
    intro d
    induction d with
    | zero =>
      exact fun _ => ⟨W a4 (by omega) _ (by omega), W a5 (by omega) _ (by omega)⟩
    | succ d ih =>
      intro hd
      obtain ⟨l4, l5⟩ := ih (by omega)
      obtain ⟨g, q, hw⟩ := key' (10 * s.2.length + d) (by omega) (by omega)
      have hF : ¬ (10 * s.2.length + d = 10 * s.2.length ∧
          Full4 E c0 (T + (10 * s.2.length + d))) := fun h => (q w hw4).1 (h.2 w hw4)
      constructor
      · refine keep C g hF l4 (fun _ => miss_nil (hc4 _)) ?_ hmM X.hole
          (Nat.ne_of_lt (idx_scout (by omega) hm1 (by omega)))
          (Nat.ne_of_lt (idx_scout (by omega) hm1 (by omega)))
        rintro (h | h | ⟨-, -, j, hj, h⟩)
        · omega
        · omega
        · cases hp : PR E c0 (T + (10 * s.2.length + d)) a4 j with
          | none => rw [hp] at h; simp [isS0] at h
          | some z =>
            obtain ⟨j', b1, -, b2, -, b3⟩ := (PR_iff C).1 hp
            rw [hp] at h
            cases z with
            | S p r =>
              cases r with
              | zero =>
                have := (q j' (by omega)).2 p 0 ((up_iff C).1 b2).1 b3.symm
                omega
              | succ r => simp [isS0] at h
            | N c e d θ => simp [isS0] at h
            | X p e c => simp [isS0] at h
            | J => simp [isS0] at h
      · refine keep C g hF l5 (fun u => ?_) ?_ hmM X.hole
          (Nat.ne_of_lt (idx_scout (by omega) hm1 (by omega)))
          (Nat.ne_of_lt (idx_scout (by omega) hm1 (by omega)))
        · by_cases hc : chk a5.val s.2.length (10 * s.2.length + d) = []
          · exact miss_nil hc
          · obtain ⟨v, hv⟩ : ∃ v, chk a5.val s.2.length (10 * s.2.length + d) = [(a4.val, v)] := by
              rw [e4]
              rw [e5] at hc ⊢
              unfold chk at hc ⊢
              split_ifs at hc ⊢ <;> first | exact ⟨_, rfl⟩ | exact absurd rfl hc | omega
            rw [(miss_cons C g u l5 hv).2 l4]; rfl
        · rintro (h | h | h) <;> omega
  obtain ⟨g0, -, w0⟩ := key' (10 * s.2.length + 3 * m - 2) (by omega) (le_refl _)
  have lp := pair (3 * m - 2) (by omega)
  rw [show 10 * s.2.length + (3 * m - 2) = 10 * s.2.length + 3 * m - 2 by omega] at lp
  exact ⟨g0, w0, lp⟩

/-- **The scout and the agent behind the hole enter the hole in the same round, and agent 5 learns its
place.** -/
theorem far_good (C : Ctx E c0 h hm) (hk : k = 6) (X : Exc E c0 h s T m) (h0 : ∀ i, L E c0 T i)
    {θq : ℕ} (hq : θq ≤ 10 * s.2.length)
    (hQ : ∀ j : Fin k, j.val < 4 → Quiet E c0 s.2.length m θq (T + θq) j)
    {w : Fin k} (hw4 : w.val < 4) (hW : Wait E c0 s.2.length m θq (T + θq) w) :
    Good E c0 h hm := by
  have hm1 := X.m1
  have hmM := X.mM
  obtain ⟨a4, e4⟩ : ∃ a : Fin k, a.val = 4 := ⟨⟨4, by omega⟩, rfl⟩
  obtain ⟨a5, e5⟩ : ∃ a : Fin k, a.val = 5 := ⟨⟨5, by omega⟩, rfl⟩
  have hc4 : ∀ θ, chk a4.val s.2.length θ = [] := by
    intro θ; rw [e4]; unfold chk; simp
  obtain ⟨g0, w0, l4, l5⟩ := far_run C X h0 hq hQ hw4 hW e4 e5
  obtain ⟨θm, hθm⟩ : ∃ θm, θm = 10 * s.2.length + 3 * m - 2 := ⟨_, rfl⟩
  rw [← hθm] at g0 w0 l4 l5
  have g1 : GI E c0 h s (θm + 1) (T + (θm + 1)) := gi_next C g0 (by omega) (by omega)
  have g2 : GI E c0 h s (θm + 1 + 1) (T + (θm + 1 + 1)) := gi_next C g1 (by omega) (by omega)
  have hs0 : θm = 10 * s.2.length + (3 * (m - 1) + 0) + 1 := by omega
  have i0 : ∀ i, 4 ≤ i → idx i s.2.length θm = m - 1 := by
    intro i hi; rw [hs0, idx_pair hi (by omega)]; simp
  have i1 : idx 5 s.2.length (θm + 1) = m - 1 := by
    rw [show θm + 1 = 10 * s.2.length + (3 * (m - 1) + 1) + 1 by omega,
      idx_pair (by omega) (by omega)]; simp
  have i1' : idx 4 s.2.length (θm + 1) = m := by
    rw [show θm + 1 = 10 * s.2.length + (3 * (m - 1) + 1) + 1 by omega,
      idx_pair (by omega) (by omega)]; simp; omega
  have i2 : idx 5 s.2.length (θm + 1 + 1) = m - 1 := by
    rw [show θm + 1 + 1 = 10 * s.2.length + (3 * (m - 1) + 2) + 1 by omega,
      idx_pair (by omega) (by omega)]; simp
  have c5 : ∀ θ, 10 * s.2.length < θ → (θ - 10 * s.2.length - 1) % 3 ≠ 2 →
      chk a5.val s.2.length θ = [] := by
    intro θ h1 h2
    rw [e5]; unfold chk
    rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_right (fun h => h2 h.2)]
  have l51 : L E c0 (T + (θm + 1)) a5 := by
    refine keep C g0 (by omega) l5 (fun _ => miss_nil (c5 _ (by omega) (by omega))) ?_ hmM X.hole ?_ ?_
    · rintro (h | h | h) <;> omega
    · rw [i0 _ (by omega)]; omega
    · rw [e5, i1]; omega
  have l52 : L E c0 (T + (θm + 1 + 1)) a5 := by
    refine keep C g1 (by omega) l51 (fun _ => miss_nil (c5 _ (by omega) (by omega))) ?_ hmM X.hole ?_ ?_
    · rintro (h | h | h) <;> omega
    · rw [e5, i1]; omega
    · rw [e5, i2]; omega
  have n4 : ¬ L E c0 (T + (θm + 1 + 1)) a4 := by
    intro hL2
    have hL1 : L E c0 (T + (θm + 1)) a4 := by
      by_contra h'; exact notL_next C g1 h' hL2
    have u0 := up_of_al (t := T + θm) hL1.1
    have u1 := up_of_al (t := T + (θm + 1)) hL2.1
    have p1 : Ps E c0 (T + (θm + 1)) a4 = E.g := by rw [g1.pos hL1, e4, i1', X.hole]
    have na0 : ¬ E.active (T + θm) = true := fun h' =>
      (step_up C u0).2.2.2.1 hL1.1 ⟨h', p1⟩
    have na1 : ¬ E.active (T + (θm + 1)) = true := fun h' => ((up_iff C).1 u1).2 ⟨h', p1⟩
    obtain ⟨b1, -, p, b3, b4, b5⟩ := w0
    rw [show 10 * s.2.length + 3 * m - 1 - θm = 1 by omega] at b3
    have uw : Up E c0 (T + θm) w := (up_iff C).2 ⟨b1, fun h' => na0 h'.1⟩
    have sw := stepS C uw b3
    have q1 : qq E c0 (T + (θm + 1)) w = .S p 0 := sw.2.1 (by omega)
    have pw : Ps E c0 (T + (θm + 1)) w = E.g := (sw.2.2.2 rfl b4).trans b5
    have aw : Al E c0 (T + (θm + 1)) w := (step_up C uw).2.2.2.2 fun h' => na0 h'.1
    have uw1 : Up E c0 (T + (θm + 1)) w := (up_iff C).2 ⟨aw, fun h' => na1 h'.1⟩
    have hPR : PR E c0 (T + (θm + 1)) a4 w.val = some (.S p 0) :=
      (PR_iff C).2 ⟨w, rfl, fun h' => by rw [h'] at hw4; omega, uw1, by rw [pw, p1], q1.symm⟩
    have hJ := ((stepN C g1 u1 hL1).2 (by omega)).2.2.1 (miss_nil (hc4 _))
      (.inr (.inr ⟨e4, by omega, w.val, hw4, by rw [hPR]; rfl⟩))
    have := hL2.2
    rw [show qq E c0 (T + (θm + 1 + 1)) a4 = .J from hJ] at this
    simp [isN] at this
  have hc : chk a5.val s.2.length (θm + 1 + 1) = [(a4.val, some m)] := by
    rw [e4, e5]; unfold chk
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left ⟨rfl, by omega⟩,
      show (θm + 1 + 1 - 10 * s.2.length - 1) / 3 + 1 = m by omega]
  rcases witness C g2 (by omega) hmM X.hole l52 (by rw [e5, i2]; omega)
    (fun u => (miss_cons C g2 u l52 hc).1 n4) with H | ⟨-, H, -⟩
  · exact H
  · rw [e5, i2] at H; omega

/-! ## All excursions -/

/-- An excursion along the path of `s` starts in round `T`. -/
def Start (E : Env n D k) (c0 : Config n k) (h : Fin n) (s : ℕ × List (ℕ × ℕ)) (T : ℕ) : Prop :=
  GI E c0 h s 0 T ∧ ∀ i, L E c0 T i

/-- An excursion succeeds, or a survivor explores its component. -/
theorem excursion (C : Ctx E c0 h hm) (hk : hm = true → k = 6) (S : Start E c0 h s T) :
    Good E c0 h hm ∨ (Start E c0 h (W E.G none h s) (T + 10 * s.2.length + 1) ∧
      ∃ t, T ≤ t ∧ ∃ i, Al E c0 t i ∧ Ps E c0 t i = node E.G h s.2) := by
  obtain ⟨g0, hL⟩ := S
  have gs : ∀ θ ≤ 10 * s.2.length, GI E c0 h s θ (T + θ) := by
    intro θ
    induction θ with
    | zero => exact fun _ => g0
    | succ θ ih => exact fun h' => gi_next C (ih (by omega)) (by omega) (by omega)
  by_cases hall : ∀ θ ≤ 10 * s.2.length, Full4 E c0 (T + θ)
  · refine .inr ⟨?_, ?_⟩
    · have hF := hall _ (le_refl _)
      have g := gs _ (le_refl _)
      refine ⟨gi_restart C g ⟨rfl, hF⟩, fun i => ?_⟩
      have hLi : L E c0 (T + 10 * s.2.length) i := by
        by_cases hi : i.val < 4
        · exact hF i hi
        · exact waiters C gs (by omega) (hL i) _ (le_refl _)
      have hp : Ps E c0 (T + 10 * s.2.length) i = h := by rw [g.pos hLi, idx_home, xn_zero]
      have u : Up E c0 (T + 10 * s.2.length) i :=
        (up_iff C).2 ⟨hLi.1, fun h' => C.hg (hp ▸ h'.2)⟩
      obtain ⟨c, e, d, hq, -, -, hp', -⟩ := (stepN C g u hLi).1 ⟨rfl, hF⟩
      rw [idx_zero, xn_zero] at hp'
      refine ⟨(step_up C u).2.2.2.2 fun h' => C.hg (hp' ▸ h'.2), ?_⟩
      show isN (some (qq E c0 (T + 10 * s.2.length + 1) i)) = true
      rw [hq]; rfl
    · have hk0 : 0 < k := by have := C.k4; omega
      rcases Nat.eq_zero_or_pos s.2.length with h0 | h0
      · have hl := hL ⟨0, hk0⟩
        refine ⟨T, le_refl _, ⟨0, hk0⟩, hl.1, ?_⟩
        rw [g0.pos hl, idx_zero, xn_zero, List.length_eq_zero_iff.1 h0]; rfl
      · have hle : 5 * s.2.length + 0 + 1 ≤ 10 * s.2.length := by omega
        have hl := hall _ hle ⟨0, hk0⟩ (by simp)
        refine ⟨_, Nat.le_add_right _ _, ⟨0, hk0⟩, hl.1, ?_⟩
        rw [(gs _ hle).pos hl, idx_win (t := 0) (by simp) (by omega)]
        have : Y s.2.length (s.2.length + off 0 0) = s.2.length := by simp [Y, off]
        rw [this, xn_top]
  · obtain ⟨θ0, h1, h2, h3⟩ : ∃ θ0, θ0 < 10 * s.2.length ∧ Full4 E c0 (T + θ0) ∧
        ¬ Full4 E c0 (T + (θ0 + 1)) := by
      by_contra hcon
      apply hall
      intro θ
      induction θ with
      | zero => exact fun _ j _ => hL j
      | succ θ ih =>
        intro hθ
        by_contra h'
        exact hcon ⟨θ, by omega, ih (by omega), h'⟩
    obtain ⟨m, X, H | ⟨hh, θq, a1, a2, w, a3, a4⟩⟩ := first_fail C gs h1 h2 h3
    · exact .inl H
    · exact .inl (far_good C (hk hh) X hL a1 a2 a3 a4)

end Fail

/-- **The protocol explores perpetually.** -/
theorem explores (C : Ctx E c0 h hm) (hk : hm = true → k = 6) (hconn : PConnected E.G) :
    ∃ u, u ≠ E.g ∧ (hm = true → Reach E.G E.g h u) ∧
      ∀ v, Reach E.G E.g u v → VisitedIO (E.run c0) ∅ v := by
  by_cases H : Good E c0 h hm
  · exact good_visits C H
  have all : ∀ N, ∃ T, N ≤ T ∧ Start E c0 h ((W E.G none h)^[N] (0, [])) T := by
    intro N
    induction N with
    | zero =>
      refine ⟨0, le_refl _, gi_zero C, fun i => ⟨C.al0 i, ?_⟩⟩
      have : qq E c0 0 i = .N [] (some 0) 0 0 := by
        unfold qq; rw [show (E.run c0 0).state i = _ from C.st0 i, dec_enc]
      rw [this]; rfl
    | succ N ih =>
      obtain ⟨T, hT, S⟩ := ih
      rcases excursion C hk S with h' | ⟨h', -⟩
      · exact absurd h' H
      · rw [Function.iterate_succ_apply']
        exact ⟨_, by omega, h'⟩
  refine ⟨h, C.hg, fun _ => .refl, fun v _ N => ?_⟩
  obtain ⟨N', hN, hv⟩ := cover C.hl C.ac (fb := none) (r := h) (e0 := 0) C.dh
    (R := Papers.BlackHoleModel.Adj E.G) (fun a b hab => ⟨hab, by simp⟩) (hconn h v) N
  obtain ⟨T, hT, S⟩ := all N'
  rcases excursion C hk S with h' | ⟨-, t, ht, i, h1, h2⟩
  · exact absurd h' H
  · exact ⟨t, by omega, i, by simp, h1, h2.trans hv⟩

/-! ## The memory -/

/-- The numbers of a state: ports below `2 ^ K`, a path shorter than `n`, clocks at most `13 * n`. -/
def Num (n K : ℕ) : Q → Prop
  | .N c e d θ => c.length < n ∧ (∀ x ∈ c, x.1 < 2 ^ K ∧ x.2 < 2 ^ K) ∧ oe e < 2 ^ K ∧ d < 2 ^ K ∧
      θ ≤ 13 * n
  | .X p e c => c.length < n ∧ (∀ x ∈ c, x.1 < 2 ^ K ∧ x.2 < 2 ^ K) ∧ oe e < 2 ^ K ∧ p < 2 ^ K
  | .S p r => p < 2 ^ K ∧ r ≤ 13 * n
  | .J => True

theorem encL_flat {K : ℕ} : ∀ c : List (ℕ × ℕ), (∀ x ∈ c, x.1 < 2 ^ K ∧ x.2 < 2 ^ K) →
    encL (flat c) + 1 ≤ 2 ^ (1 + 4 * (K + 1) * c.length)
  | [], _ => by simp [flat, encL]
  | x :: c, h => by
    have h1 := h x List.mem_cons_self
    have h2 := encL_flat c fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h3 := encL_cons_lt h1.1 (encL_cons_lt h1.2 h2)
    have h4 : 1 + 4 * (K + 1) * (x :: c).length =
        1 + 4 * (K + 1) * c.length + 2 * (K + 1) + 2 * (K + 1) := by
      rw [List.length_cons]; ring
    rw [h4]; exact h3

/-- The number of bits. -/
def bb (n K : ℕ) : ℕ := 1 + 4 * (K + 1) * n + 4 * (K + 1) + 6 * (13 * n + 2)

theorem enc_lt {n K i : ℕ} (hn : 1 ≤ n) (hi : i < 6) {q : Q} (h : Num n K q) :
    enc (i, q) < 2 ^ bb n K := by
  have hpow : ∀ x, x ≤ 13 * n → x < 2 ^ (13 * n + 1) := fun x hx =>
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
  have fin : ∀ l b, encL l + 1 ≤ 2 ^ b → b + 6 * (13 * n + 2) ≤ bb n K → ∀ a c, a ≤ 13 * n →
      c ≤ 13 * n → encL (c :: i :: a :: l) < 2 ^ bb n K := by
    intro l b h1 h2 a c ha hc
    have h3 := encL_cons_lt (hpow c hc) (encL_cons_lt (hpow i (by omega)) (encL_cons_lt (hpow a ha) h1))
    have h4 : 2 ^ (b + 2 * (13 * n + 1 + 1) + 2 * (13 * n + 1 + 1) + 2 * (13 * n + 1 + 1)) ≤
        2 ^ bb n K := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpath : ∀ (c : List (ℕ × ℕ)) (x y : ℕ), c.length < n → (∀ x ∈ c, x.1 < 2 ^ K ∧ x.2 < 2 ^ K) →
      x < 2 ^ K → y < 2 ^ K → encL (x :: y :: flat c) + 1 ≤
        2 ^ (1 + 4 * (K + 1) * c.length + 2 * (K + 1) + 2 * (K + 1)) :=
    fun c x y _ h2 h3 h4 => encL_cons_lt h3 (encL_cons_lt h4 (encL_flat c h2))
  have hlen : ∀ m, m < n → 4 * (K + 1) * m ≤ 4 * (K + 1) * n := fun m hm =>
    Nat.mul_le_mul_left _ (by omega)
  cases q with
  | N c e d θ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact fin _ _ (hpath c d (oe e) h1 h2 h4 h3) (by have := hlen _ h1; unfold bb; omega) θ 0 h5
      (by omega)
  | X p e c =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact fin _ _ (hpath c p (oe e) h1 h2 h4 h3) (by have := hlen _ h1; unfold bb; omega) 0 1
      (by omega) (by omega)
  | S p r =>
    obtain ⟨h1, h2⟩ := h
    exact fin _ _ (encL_cons_lt h1 (b := 1) (l := []) (by simp [encL])) (by unfold bb; omega) r 2 h2
      (by omega)
  | J =>
    exact fin [] 1 (by simp [encL]) (by unfold bb; omega) 0 3 (by omega) (by omega)

theorem valid_num {fb : Option ℕ} {w : Fin n} {K : ℕ} (hK : ∀ v, G.degree v < 2 ^ K) :
    ∀ c, Valid G fb w c → ∀ x ∈ c, x.1 < 2 ^ K ∧ x.2 < 2 ^ K
  | [], _ => by simp
  | y :: c, h => by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨lt_trans h.2.1 (hK _), lt_trans (valid_snd_lt h) (hK _)⟩
    · exact valid_num hK c h.1 x hx

theorem rep_num {fb : Option ℕ} {w : Fin n} {K : ℕ} (hK : ∀ v, G.degree v < 2 ^ K)
    {s : ℕ × List (ℕ × ℕ)} (hs : Ok G fb w s) {c : List (ℕ × ℕ)} {e : Option ℕ} (hr : RepW s c e) :
    (∀ x ∈ c, x.1 < 2 ^ K ∧ x.2 < 2 ^ K) ∧ oe e < 2 ^ K := by
  have h1 := valid_num hK _ hs.1
  have h0 : 0 < 2 ^ K := Nat.two_pow_pos K
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, x, c', h2, rfl, -⟩
  · exact ⟨h1, lt_of_le_of_lt hs.2 (hK _)⟩
  · refine ⟨fun y hy => ?_, h0⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨(h1 x (by rw [h2]; exact List.mem_cons_self)).1, h0⟩
    · exact h1 y (by rw [h2]; exact List.mem_cons_of_mem _ hy)

theorem physN_num (C : Ctx E c0 h hm) {K : ℕ} (hK : ∀ v, E.G.degree v < 2 ^ K)
    {s : ℕ × List (ℕ × ℕ)} (hs : Ok E.G none h s) {θ i : ℕ} (hθ : θ ≤ 13 * s.2.length + 1) {q : Q}
    {v : Fin n} {en : Option ℕ} (hp : PhysN E.G h s θ i q v en) : Num n K q := by
  obtain ⟨c, e, d, rfl, hr, -, -, -, v', hd⟩ := hp
  have h1 := rep_num hK hs hr
  have h2 := len_lt C hs
  exact ⟨by rw [hr.len]; exact h2, h1.1, h1.2, lt_of_le_of_lt hd (hK _), by omega⟩

theorem physO_num (C : Ctx E c0 h hm) {K : ℕ} (hK : ∀ v, E.G.degree v < 2 ^ K) {q : Q} {v : Fin n}
    {en : Option ℕ} (hp : PhysO E.G q v en) : Num n K q := by
  rcases hp with ⟨w, p, s, e, c, rfl, hs, hp, hr, -⟩ | ⟨p, r, v', rfl, hp, hr⟩ | rfl
  · have h1 := rep_num hK hs hr
    exact ⟨by rw [hr.len]; exact length_lt C.hl C.ac hs.1, h1.1, h1.2, lt_trans hp (hK _)⟩
  · exact ⟨lt_trans hp (hK _), hr⟩
  · trivial

theorem num_all (C : Ctx E c0 h hm) {K : ℕ} (hK : ∀ v, E.G.degree v < 2 ^ K) :
    ∀ t i, Num n K (qq E c0 t i) := by
  intro t
  induction t with
  | zero =>
    intro i
    have g := gi_zero C
    rcases g.ph i (C.al0 i) with h1 | h1
    · exact physN_num C hK g.ok g.le h1
    · exact physO_num C hK h1
  | succ t ih =>
    intro i
    by_cases u : Up E c0 t i
    · obtain ⟨s, θ, g⟩ := gi_all C t
      rcases step_any C g u with h1 | h1 | h1
      · exact physN_num C hK (ok_W g.ok) (Nat.zero_le _) h1.2.2
      · exact physN_num C hK g.ok (by omega) h1.2.2
      · exact physO_num C hK h1
    · rw [(step_dn u).1]; exact ih i

/-! ## The instances and the rows -/

/-- The run on a tree with a common home and honest agents. -/
theorem ctx (axes : GHAxes) (hT : axes.topology = .tree) (hf : axes.faults = .none)
    (hi : axes.initial = .rooted) (hm : Bool) (w : GHInst) (hw : Fits axes w) (h4 : 4 ≤ w.k)
    (h6 : w.k ≤ 6) (B : Finset (Fin w.k)) (adv : ByzAdv w.n w.k) (ha : HoleAdv) (hB : B.card ≤ w.f) :
    B = ∅ ∧ Ctx (envOf axes w (proto hm) B adv ha)
      (initConfig axes.marking axes.pebbles (proto hm) w.h w.start) w.h hm := by
  obtain ⟨hfit, hf0, hroot⟩ := hw
  rw [hT] at hfit
  have hB0 : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hf0 hf ▸ hB))
  refine ⟨hB0, ?_⟩
  have hn : 0 < w.n := lt_of_le_of_lt (Nat.zero_le _) w.h.isLt
  refine
    { P := rfl
      B := hB0
      hl := w.noLoops
      ac := sg_acyclic w.noLoops w.connected hfit hn
      hg := Ne.symm w.hole_ne_home
      k4 := h4
      k6 := h6
      dh := ?_
      pos0 := hroot hi
      al0 := fun _ => rfl
      st0 := fun _ => rfl }
  rcases Relation.ReflTransGen.cases_head (w.connected w.h w.g) with h1 | ⟨z, ⟨p, hp, -⟩, -⟩
  · exact absurd h1.symm w.hole_ne_home
  · exact lt_of_le_of_lt (Nat.zero_le _) hp

theorem solves (axes : GHAxes) (hT : axes.topology = .tree) (hf : axes.faults = .none)
    (hi : axes.initial = .rooted) (hm : Bool)
    (htg : axes.target = some (if hm = true then .home else .any)) (w : GHInst) (hw : Fits axes w)
    (h4 : 4 ≤ w.k) (h6 : w.k ≤ 6) (hk : hm = true → w.k = 6) : SolvesW axes (proto hm) w := by
  intro ha B adv hB
  obtain ⟨rfl, C⟩ := ctx axes hT hf hi hm w hw h4 h6 B adv ha hB
  obtain ⟨u, h1, h2, h3⟩ := explores C hk w.connected
  rw [htg]
  cases hm with
  | false => exact ⟨u, h1, h3⟩
  | true => exact fun v hv => h3 v ((reach_symm (h2 rfl)).trans hv)

/-- The largest degree. -/
def Δ (w : GHInst) : ℕ := Finset.univ.sup w.G.degree

theorem stateBound (axes : GHAxes) (hT : axes.topology = .tree) (hf : axes.faults = .none)
    (hi : axes.initial = .rooted) (hm : Bool) (w : GHInst) (hw : Fits axes w)
    (h4 : 4 ≤ w.k) (h6 : w.k ≤ 6) :
    StateBound axes (proto hm) w (bb w.n (Nat.log2 (Δ w) + 1)) := by
  intro ha B adv hB t i _
  obtain ⟨-, C⟩ := ctx axes hT hf hi hm w hw h4 h6 B adv ha hB
  have hK : ∀ v, (envOf axes w (proto hm) B adv ha).G.degree v < 2 ^ (Nat.log2 (Δ w) + 1) := fun v =>
    lt_of_le_of_lt (Finset.le_sup (f := w.G.degree) (Finset.mem_univ v)) Nat.lt_log2_self
  show ((envOf axes w (proto hm) B adv ha).run _ t).state i < _
  rw [state_eq C]
  exact enc_lt (lt_of_le_of_lt (Nat.zero_le _) w.h.isLt) (by omega) (num_all C hK t i)

theorem one_le_bits (axes : GHAxes) (hT : axes.topology = .tree) (hf : axes.faults = .none)
    (hi : axes.initial = .rooted) (hm : Bool) (w : GHInst) (hw : Fits axes w)
    (h4 : 4 ≤ w.k) (h6 : w.k ≤ 6) : 1 ≤ bitsOf axes (proto hm) w := by
  classical
  have hex : ∃ b, StateBound axes (proto hm) w b := ⟨_, stateBound axes hT hf hi hm w hw h4 h6⟩
  unfold bitsOf
  rw [dite_eq_left hex]
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · have h1 := Nat.find_spec hex
    rw [h0] at h1
    have h2 := h1 holeIdle ∅ advIdle (by simp) 0 ⟨0, by omega⟩ (by simp)
    have h3 : 1 ≤ (runOf axes w (proto hm) ∅ advIdle holeIdle 0).state ⟨0, by omega⟩ :=
      encL_pos _
    simp only [Nat.pow_zero] at h2
    omega
  · exact h0

/-- A tree whose degrees are at most one has at most two nodes. -/
theorem small_tree {w : GHInst} (hw : TreeShaped w.G) (h1 : Δ w ≤ 1) : w.n ≤ 2 := by
  have h2 : ∑ x, w.G.degree x ≤ ∑ _x : Fin w.n, 1 :=
    Finset.sum_le_sum fun v _ => le_trans (Finset.le_sup (f := w.G.degree) (Finset.mem_univ v)) h1
  rw [hw] at h2
  simp at h2
  omega

theorem bb_le {n L : ℕ} (hn : 1 ≤ n) (h : L = 0 → n ≤ 2) :
    bb n (L + 1) ≤ 300 * (n * L) + 300 := by
  unfold bb
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have := h rfl
    omega
  · have h1 : n ≤ n * L := Nat.le_mul_of_pos_right n hL
    have h2 : L ≤ n * L := Nat.le_mul_of_pos_left L hn
    have h3 : 4 * (L + 1 + 1) * n = 4 * (n * L) + 8 * n := by ring
    omega

/-- The common part of the two rows. -/
theorem row (axes : GHAxes) (hT : axes.topology = .tree) (hf : axes.faults = .none)
    (hi : axes.initial = .rooted) (hm : Bool)
    (htg : axes.target = some (if hm = true then .home else .any)) (w : GHInst) (hw : Fits axes w)
    (h4 : 4 ≤ w.k) (h6 : w.k ≤ 6) (hk : hm = true → w.k = 6) :
    SolvesW axes (proto hm) w ∧ 1 ≤ bitsOf axes (proto hm) w ∧
      bitsOf axes (proto hm) w ≤ 300 * (w.n * Nat.log2 (Δ w)) + 300 := by
  refine ⟨solves axes hT hf hi hm htg w hw h4 h6 hk, one_le_bits axes hT hf hi hm w hw h4 h6,
    le_trans (bitsOf_le _ _ _ _ (stateBound axes hT hf hi hm w hw h4 h6)) (bb_le
      (lt_of_le_of_lt (Nat.zero_le _) w.h.isLt) fun h0 => ?_)⟩
  have h1 := hw.1
  rw [hT] at h1
  refine small_tree h1 ?_
  by_contra h2
  have h3 : Δ w < 2 ^ (Nat.log2 (Δ w) + 1) := Nat.lt_log2_self
  rw [h0] at h3
  omega

/-- **[Bhattacharya2025Perpetual] Corollary 37 (p. 40)**: four agents explore some component of every
tree minus its gray hole perpetually, without knowing the size, with `O(n log Δ)` bits. -/
theorem tree_any_upper :
    Claims.gray_hole_exploration.obligation_Bhattacharya2025Perpetual_tree_any_0_at_model := by
  refine ⟨300, (⟨0, 4, 0, proto false⟩ : GHAlgo), le_rfl,
    ⟨⟨pathInst 4, path3_tree, fun _ => rfl, fun _ _ => rfl⟩, rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  rintro ⟨w, hw⟩ hadm
  have hk : w.k = 4 := hadm.1
  exact row axes_tree_any rfl rfl rfl false rfl w hw (by omega) (by omega) (by simp)

/-- **[Bhattacharya2025Perpetual] Theorem 36 (p. 40)**: six agents explore the component of the home
of every tree minus its gray hole perpetually, without knowing the size, with `O(n log Δ)` bits. -/
theorem tree_home_upper :
    Claims.gray_hole_exploration.obligation_Bhattacharya2025Perpetual_tree_home_0_at_model := by
  refine ⟨300, (⟨0, 6, 0, proto true⟩ : GHAlgo), le_rfl,
    ⟨⟨pathInst 6, path3_tree, fun _ => rfl, fun _ _ => rfl⟩, rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  rintro ⟨w, hw⟩ hadm
  have hk : w.k = 6 := hadm.1
  exact row axes_tree_home rfl rfl rfl true rfl w hw (by omega) (by omega) fun _ => hk

end MobilityMatters.Survey.GrayHoleExploration.Rows.TreeUpper
