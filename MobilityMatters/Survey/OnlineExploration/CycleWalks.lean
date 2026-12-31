module

public import MobilityMatters.Assemble.OnlineExploration.WeightedCycles
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Walks on weighted cycles: lemmas shared by the rows of `cycles` and `cycles_randomized`

Moved from `Rows/Cycles.lean` (hub task 6282) by hub task 6283, so that no row file imports another.
The lemmas on `way` were named `mk` there.  New are the lemmas under "The next states".

* `ww_app`, `lip1`, `lip2`, `lip_closed`: weights of walks.
* `other`, `chain`, `behind`, `toStart`, `toNew`: what the agent computes from its view.
* `S`, `f`: the prefix sums and the weights of the edges in one direction.
* `tour_lower`: a tour crosses every edge, or crosses all edges but one at least twice.
* `St`: the state of the exploration at a newly visited node; `St.init`, `St.step_ahead`,
  `St.step_back`: the first state, and the next one after going ahead or turning back.
* `way`, `way_view`, `way_not_done`: the way through visited nodes.
* `lighter_first`: the lighter edge at the start.

## Table

| Source | Lean name | Status |
|---|---|---|
| [Miyazaki2009Restricted] Fact 1, p. 1621 (`OPT` from below) | `tour_lower` | PROVED |
| [Baligacs2026Randomization] Section 2, p. 5: the values `a`, `d`, `b` at a new node | `St.behind_start`, `St.behind_new`, `wt_view` | PROVED |

No survey row is proved here.
-/

namespace MobilityMatters.Survey.OnlineExploration.CycleWalks

open MobilityMatters.Formalization
open MobilityMatters.Assemble.OnlineExploration.WeightedCycles
open SimpleGraph
open Classical

/-! ## Weights of walks -/

section Walks

variable {α : Type} {w : Sym2 α → ℝ}

/-- Appending `v` to the walk `a :: l` adds exactly the weight of the final edge:
the weight of `w` on `s(l.getLastD a, v)`, from the last node of `a :: l`
(defaulting to `a` when `l` is empty) to `v`. -/
theorem ww_snoc (a : α) (l : List α) (v : α) :
    walkWeight w (a :: l ++ [v]) = walkWeight w (a :: l) + w s(l.getLastD a, v) := by
  induction l generalizing a with
  | nil => simp [walkWeight]
  | cons b l ih =>
    have := ih b
    simp only [List.cons_append, walkWeight, List.getLastD_cons] at *
    rw [this]; ring

/-- Splitting the walk `a :: (l ++ e)` at the boundary between `l` and `e`:
its weight is the weight of `a :: l` plus the weight of the walk that starts
at `l.getLastD a` (the last node of `a :: l`) and continues with `e`. -/
theorem ww_app (a : α) (l e : List α) :
    walkWeight w (a :: (l ++ e)) = walkWeight w (a :: l) + walkWeight w (l.getLastD a :: e) := by
  induction l generalizing a with
  | nil => simp [walkWeight]
  | cons b l ih =>
    have := ih b
    simp only [List.cons_append, walkWeight, List.getLastD_cons] at *
    rw [this]; ring

/-- A concatenated walk `a :: (l ++ e)` is a chain for `R` exactly when both
pieces are: `a :: l` is a chain, and the walk starting at `l.getLastD a`
(the last node of `a :: l`) followed by `e` is a chain. -/
theorem chain_app {R : α → α → Prop} (a : α) (l e : List α) :
    (a :: (l ++ e)).IsChain R ↔ (a :: l).IsChain R ∧ (l.getLastD a :: e).IsChain R := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.cons_append, List.isChain_cons_cons, List.getLastD_cons, ih b, and_assoc]

/-- A walk is at least as long as the variation of a function that every step respects. -/
theorem lip1 (φ : α → ℝ) (a : α) (l : List α)
    (h : (a :: l).IsChain fun a b => |φ a - φ b| ≤ w s(a, b)) (x : α) (hx : x ∈ a :: l) :
    |φ a - φ x| + |φ x - φ (l.getLastD a)| ≤ walkWeight w (a :: l) := by
  induction l generalizing a x with
  | nil =>
    simp only [List.mem_singleton] at hx; subst hx; simp [walkWeight]
  | cons b l ih =>
    rw [List.isChain_cons_cons] at h
    simp only [walkWeight, List.getLastD_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · have h1 := ih b h.2 b List.mem_cons_self
      have h2 := abs_sub_le (φ x) (φ b) (φ (l.getLastD b))
      simp only [sub_self, abs_zero, zero_add] at h1 ⊢
      linarith [h.1]
    · have h1 := ih b h.2 x hx
      have h2 := abs_sub_le (φ a) (φ b) (φ x)
      linarith [h.1]

/-- If every consecutive step of the walk `a :: l` respects `φ`, that is `h`
says `|φ a - φ b| ≤ w s(a, b)` for each consecutive pair, then for any
`x y` occurring in `a :: l` (the hypotheses `hx` and `hy`), at least one of
the two orders `a`, then `x`, then `y`, then the last node `l.getLastD a`, or
`a`, then `y`, then `x`, then `l.getLastD a`, has its total variation bounded
by the walk's weight `walkWeight w (a :: l)`. -/
theorem lip2 (φ : α → ℝ) (a : α) (l : List α)
    (h : (a :: l).IsChain fun a b => |φ a - φ b| ≤ w s(a, b)) (x y : α) (hx : x ∈ a :: l)
    (hy : y ∈ a :: l) :
    |φ a - φ x| + |φ x - φ y| + |φ y - φ (l.getLastD a)| ≤ walkWeight w (a :: l) ∨
      |φ a - φ y| + |φ y - φ x| + |φ x - φ (l.getLastD a)| ≤ walkWeight w (a :: l) := by
  induction l generalizing a x y with
  | nil =>
    simp only [List.mem_singleton] at hx hy; subst hx; subst hy; simp [walkWeight]
  | cons b l ih =>
    rcases List.mem_cons.1 hx with rfl | hx'
    · left
      have := lip1 φ x (b :: l) h y hy
      simp only [sub_self, abs_zero, zero_add]; exact this
    rcases List.mem_cons.1 hy with rfl | hy'
    · right
      have := lip1 φ y (b :: l) h x hx
      simp only [sub_self, abs_zero, zero_add]; exact this
    rw [List.isChain_cons_cons] at h
    simp only [walkWeight, List.getLastD_cons]
    have h2 := abs_sub_le (φ a) (φ b) (φ x)
    have h3 := abs_sub_le (φ a) (φ b) (φ y)
    rcases ih b h.2 x y hx' hy' with h1 | h1
    · left; linarith [h.1]
    · right; linarith [h.1]

/-- The closed-walk form of `lip2`: if `hl` says the walk `a :: l` ends at
its start `a`, and `h` says every consecutive step respects `φ` as
`|φ a - φ b| ≤ w s(a, b)`, then for any `x y` occurring in `a :: l`
(the hypotheses `hx` and `hy`), twice their `φ`-difference is bounded by the
walk's weight: `2 * |φ x - φ y| ≤ walkWeight w (a :: l)`. -/
theorem lip_closed (φ : α → ℝ) (a : α) (l : List α) (hl : l.getLastD a = a)
    (h : (a :: l).IsChain fun a b => |φ a - φ b| ≤ w s(a, b)) (x y : α) (hx : x ∈ a :: l)
    (hy : y ∈ a :: l) : 2 * |φ x - φ y| ≤ walkWeight w (a :: l) := by
  have h2 := lip2 φ a l h x y hx hy
  rw [hl] at h2
  have e1 := abs_sub_le (φ x) (φ a) (φ y)
  have e2 := abs_sub_comm (φ x) (φ a)
  have e3 := abs_sub_comm (φ y) (φ a)
  have e4 := abs_sub_comm (φ y) (φ x)
  rcases h2 with h2 | h2 <;> linarith

/-- The edges of a walk. -/
def eds : List α → List (Sym2 α)
  | a :: b :: l => s(a, b) :: eds (b :: l)
  | _ => []

/-- The weight of any walk `l` is the sum of `w` over the list of its edges
`eds l`: `walkWeight w l = ((eds l).map w).sum`. -/
theorem ww_eds : ∀ l : List α, walkWeight w l = ((eds l).map w).sum
  | a :: b :: l => by simp only [walkWeight, eds, List.map_cons, List.sum_cons, ww_eds (b :: l)]
  | [_] => rfl
  | [] => rfl

/-- If `hw` says every edge weight is non-negative and `hF` says every edge
of the finset `F` occurs in the list `l`, then the sum of `w` over `F` is at
most the sum of `w` over `l`: edges of `l` outside `F` and repeated edges in
`l` only add non-negative terms. -/
theorem sum_le_list (hw : ∀ e, 0 ≤ w e) (l : List (Sym2 α)) (F : Finset (Sym2 α))
    (hF : ∀ e ∈ F, e ∈ l) : ∑ e ∈ F, w e ≤ (l.map w).sum := by
  induction l generalizing F with
  | nil =>
    have : F = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by simpa using hF e he
    simp [this]
  | cons e l ih =>
    have h1 := ih (F.erase e) fun x hx => by
      rcases List.mem_cons.1 (hF x (Finset.mem_of_mem_erase hx)) with h | h
      · exact absurd h (Finset.ne_of_mem_erase hx)
      · exact h
    simp only [List.map_cons, List.sum_cons]
    by_cases he : e ∈ F
    · rw [← Finset.add_sum_erase F w he]; linarith
    · rw [Finset.erase_eq_of_notMem he] at h1; linarith [hw e]

/-- A chain for `R` is a chain for `S` when the hypothesis `H` transfers
each step: for every `a b` with `R a b` whose edge `s(a, b)` occurs in
`eds l`, one has `S a b`. The `eds` condition restricts the transfer to
the edges actually traversed by `l`. -/
theorem chain_of_eds {R S : α → α → Prop} : ∀ l : List α, l.IsChain R →
    (∀ a b, R a b → s(a, b) ∈ eds l → S a b) → l.IsChain S
  | a :: b :: l, h, H => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨H a b h.1 (by simp [eds]),
      chain_of_eds (b :: l) h.2 fun x y hxy hm => H x y hxy (by simp [eds, hm])⟩
  | [_], _, _ => List.isChain_singleton _
  | [], _, _ => List.isChain_nil

/-- A chain for `R` is a chain for `S` when the hypothesis `H` transfers
every pair occurring in the walk: for every `a ∈ l` and `b ∈ l` with
`R a b`, one has `S a b`. Membership in `l` (rather than the edge being in
`eds l`) is the condition on the pair. -/
theorem chain_of_mem {R S : α → α → Prop} : ∀ l : List α, l.IsChain R →
    (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → l.IsChain S
  | a :: b :: l, h, H => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨H a (by simp) b (by simp) h.1,
      chain_of_mem (b :: l) h.2 fun x hx y hy hxy =>
        H x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy⟩
  | [_], _, _ => List.isChain_singleton _
  | [], _, _ => List.isChain_nil

end Walks
/-! ## What the agent computes -/

/-- The neighbour of `x` other than `p`, as the agent sees it. -/
noncomputable def other (v : View) (x p : ℕ) : ℕ :=
  if h : ∃ b, v.Nbr x b ∧ b ≠ p then Nat.find h else 0

/-- The nodes met when walking from `p` over `q` and onwards. -/
noncomputable def chain (v : View) (p q : ℕ) : ℕ → ℕ
  | 0 => p
  | 1 => q
  | j + 2 => other v (chain v p q (j + 1)) (chain v p q j)

/-- The weight of the first `x` edges behind the agent. -/
noncomputable def behind (v : View) (x : ℕ) : ℝ :=
  ∑ i ∈ Finset.range x, v.wt (chain v v.cur v.prev i) (chain v v.cur v.prev (i + 1))

/-- The number of edges from the current node back to the start. -/
noncomputable def toStart (v : View) : ℕ := sInf {x | chain v v.cur v.prev x = v.start}

/-- The number of edges from the current node back to the first unvisited node (once round the
cycle if there is none). -/
noncomputable def toNew (v : View) : ℕ :=
  sInf {x | 0 < x ∧ (chain v v.cur v.prev x ∉ v.walk ∨ chain v v.cur v.prev x = v.cur)}
section Ring

open Fin.NatCast Fin.CommRing

variable {m : ℕ}

/-! ## Positions and prefix sums -/

/-- Negating a direction `c` in `Fin (m + 3)` stays a direction: if `hc`
says `c = 1` or `c = -1`, then `-c` is the other one, `1` or `-1`. -/
theorem neg_dir {c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) : -c = 1 ∨ -c = -1 := by
  rcases hc with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)

/-- Casting the full number of positions `m + 3` to `Fin (m + 3)` gives `0`:
going once round the cycle returns to the starting position. -/
theorem cast_n : ((m + 3 : ℕ) : Fin (m + 3)) = 0 := by
  apply Fin.ext; rw [Fin.val_natCast, Nat.mod_self]; rfl

/-- Walking in the opposite direction `-c` from `s` for `j` steps reaches the
same position as walking in direction `c` for `m + 3 - j` steps, where
`hj : j ≤ m + 3` makes the natural-number subtraction `m + 3 - j` the
complementary number of steps round the cycle. -/
theorem pos_neg (s c : Fin (m + 3)) {j : ℕ} (hj : j ≤ m + 3) :
    pos s (-c) j = pos s c (m + 3 - j) := by
  have h : ((m + 3 - j : ℕ) : Fin (m + 3)) = -(j : Fin (m + 3)) := by
    have h1 : ((m + 3 - j : ℕ) : Fin (m + 3)) + (j : Fin (m + 3)) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hj, cast_n]
    exact eq_neg_of_add_eq_zero_left h1
  simp only [pos, h]; ring

/-- Going `m + 3` further steps in direction `c` from `s` returns to the same position: `pos s c (j + (m + 3)) = pos s c j`. The cast of `m + 3` to `Fin (m + 3)` is `0`, so the extra steps add nothing. -/
theorem pos_per (s c : Fin (m + 3)) (j : ℕ) : pos s c (j + (m + 3)) = pos s c j := by
  simp only [pos]; rw [Nat.cast_add, cast_n, add_zero]

/-- Distinct step counts below `m + 3` give distinct positions when `hc` says `c` is a genuine direction, `c = 1` or `c = -1`: if `hi` and `hj` bound `i` and `j` by `m + 3` and `h` says `pos s c i = pos s c j`, then `i = j`. Cancelling the start `s` and multiplying by `c` (with `c * c = 1`) recovers `(i : Fin (m + 3)) = (j : Fin (m + 3))`, and the bounds turn that into `i = j`. -/
theorem pos_inj {s c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) {i j : ℕ} (hi : i < m + 3)
    (hj : j < m + 3) (h : pos s c i = pos s c j) : i = j := by
  have h1 : (i : Fin (m + 3)) * c = (j : Fin (m + 3)) * c := add_left_cancel h
  have h2 : (i : Fin (m + 3)) = (j : Fin (m + 3)) := by
    have := congrArg (· * c) h1
    simpa [mul_assoc, c_mul_c hc] using this
  have := congrArg Fin.val h2
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-- The variant of `pos_inj` allowing `j = m + 3`: if `hc` says `c = 1` or `c = -1`, `h0` and `hi` place `i` strictly between `0` and `m + 3`, `hj` allows `j ≤ m + 3`, and `h` says `pos s c j = pos s c i`, then `j = i`. For `j < m + 3` this is `pos_inj`; for `j = m + 3` the position is the start `s` by `tour_done_last`, which `pos_ne_start` excludes for `0 < i < m + 3`. -/
theorem pos_inj' {s c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) {i j : ℕ} (h0 : 0 < i) (hi : i < m + 3)
    (hj : j ≤ m + 3) (h : pos s c j = pos s c i) : j = i := by
  rcases Nat.lt_or_ge j (m + 3) with h1 | h1
  · exact pos_inj hc h1 hi h
  · have : j = m + 3 := le_antisymm hj h1
    subst this
    rw [tour_done_last] at h
    exact absurd h.symm (pos_ne_start hc h0 hi)

/-- Every node `v` of the cycle is reached from `s` in direction `c` within one circuit: if `hc` says `c = 1` or `c = -1`, there is `j < m + 3` with `v = pos s c j`. The witness is the index `((v - s) * c).val`, using `c * c = 1` to undo the offset. -/
theorem exists_pos {s c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) (v : Fin (m + 3)) :
    ∃ j < m + 3, v = pos s c j := by
  refine ⟨((v - s) * c).val, ((v - s) * c).isLt, ?_⟩
  simp only [pos, Fin.cast_val_eq_self, mul_assoc, c_mul_c hc, mul_one]; abel

/-- An adjacency in `cycleGraph (m + 3)` is one step in direction `c` or in the opposite direction: if `hc` says `c = 1` or `c = -1` and `h` says `a` and `b` are adjacent, there is `j < m + 3` with either `a = pos s c j` and `b = pos s c (j + 1)`, or `b = pos s c j` and `a = pos s c (j + 1)`. -/
theorem adj_form {s c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) {a b : Fin (m + 3)}
    (h : (cycleGraph (m + 3)).Adj a b) :
    ∃ j < m + 3, (a = pos s c j ∧ b = pos s c (j + 1)) ∨ (b = pos s c j ∧ a = pos s c (j + 1)) := by
  rcases (ring_adj_c hc).1 h with h | h
  · obtain ⟨j, hj, rfl⟩ := exists_pos (s := s) hc a
    exact ⟨j, hj, Or.inl ⟨rfl, by rw [h, pos_succ]⟩⟩
  · obtain ⟨j, hj, rfl⟩ := exists_pos (s := s) hc b
    exact ⟨j, hj, Or.inr ⟨rfl, by rw [pos_succ, h]; abel⟩⟩

/-- Consecutive positions in direction `c` are adjacent in `cycleGraph (m + 3)`: if `hc` says `c = 1` or `c = -1`, then `pos s c j` and `pos s c (j + 1)` are adjacent for every `j`, by `pos_succ`. -/
theorem adj_pos {s c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) (j : ℕ) :
    (cycleGraph (m + 3)).Adj (pos s c j) (pos s c (j + 1)) :=
  (ring_adj_c hc).2 (Or.inl (pos_succ s c j))

/-- Distinct step counts below `m + 3` give distinct directed edges: if `hc` says `c = 1` or `c = -1`, `hi` and `hj` bound `i` and `j` by `m + 3`, and `h` says the unordered edge `s(pos s c i, pos s c (i + 1))` equals `s(pos s c j, pos s c (j + 1))`, then `i = j`. The swapped case would force `c + c = 0`, which `c_add_c_ne` rules out. -/
theorem edge_inj {s c : Fin (m + 3)} (hc : c = 1 ∨ c = -1) {i j : ℕ} (hi : i < m + 3)
    (hj : j < m + 3) (h : s(pos s c i, pos s c (i + 1)) = s(pos s c j, pos s c (j + 1))) : i = j := by
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact pos_inj hc hi hj h1
  · exfalso
    rw [pos_succ] at h1 h2
    rw [h1] at h2
    apply c_add_c_ne hc
    have := congrArg (· - pos s c j) h2
    simpa [add_assoc] using this

/-- The weight of the `j`-th edge in direction `c`. -/
def f (w : Sym2 (Fin (m + 3)) → ℝ) (s c : Fin (m + 3)) (j : ℕ) : ℝ :=
  w s(pos s c j, pos s c (j + 1))

/-- The weight of the first `j` edges in direction `c`. -/
def S (w : Sym2 (Fin (m + 3)) → ℝ) (s c : Fin (m + 3)) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, f w s c i

variable (w : Sym2 (Fin (m + 3)) → ℝ) (s c : Fin (m + 3))

/-- The prefix sum `S w s c` over no edges is `0`: the sum over `Finset.range 0` is empty. -/
theorem S_zero : S w s c 0 = 0 := by simp [S]

/-- Extending the prefix sum by one edge adds the new edge's weight: `S w s c (j + 1) = S w s c j + f w s c j`, where `f w s c j` is `w` on the edge from `pos s c j` to `pos s c (j + 1)`. -/
theorem S_succ (j : ℕ) : S w s c (j + 1) = S w s c j + f w s c j := by
  simp [S, Finset.sum_range_succ]

/-- Prefix sums are monotone when all edge weights are non-negative: if `hw` says `0 ≤ w e` for every edge `e` and `h` says `i ≤ j`, then `S w s c i ≤ S w s c j`, since the sum over `Finset.range i` is a sub-sum of the sum over `Finset.range j` with non-negative terms. -/
theorem S_mono (hw : ∀ e, 0 ≤ w e) {i j : ℕ} (h : i ≤ j) : S w s c i ≤ S w s c j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => hw _

/-- The `j`-th edge weight in direction `-c` is a forward edge weight read from the far side: if `hj` says `j < m + 3`, then `f w s (-c) j = f w s c (m + 2 - j)`, using `pos_neg` and `Sym2.eq_swap` (the unordered edge is unchanged when its endpoints are swapped). The index `m + 2 - j` is the complementary step count. -/
theorem f_neg {j : ℕ} (hj : j < m + 3) : f w s (-c) j = f w s c (m + 2 - j) := by
  unfold f
  rw [pos_neg s c hj.le, pos_neg s c hj, Sym2.eq_swap,
    show m + 3 - (j + 1) = m + 2 - j by omega, show m + 3 - j = m + 2 - j + 1 by omega]

/-- Edge weights in direction `c` are periodic with period `m + 3`: `f w s c (j + (m + 3)) = f w s c j`, since both endpoints shift by one full circuit and `pos_per` leaves each endpoint unchanged. -/
theorem f_per (j : ℕ) : f w s c (j + (m + 3)) = f w s c j := by
  unfold f
  rw [pos_per, show j + (m + 3) + 1 = j + 1 + (m + 3) by omega, pos_per]

/-- The prefix sum in the opposite direction is the complementary suffix of the forward prefix sum: if `hJ` says `J ≤ m + 3`, then the first `J` edges in direction `-c` have the same total weight as the last `J` edges in direction `c`, namely `S w s c (m + 3) - S w s c (m + 3 - J)`. -/
theorem S_neg {J : ℕ} (hJ : J ≤ m + 3) :
    S w s (-c) J = S w s c (m + 3) - S w s c (m + 3 - J) := by
  induction J with
  | zero => simp [S_zero]
  | succ J ih =>
    have h1 := S_succ w s c (m + 2 - J)
    rw [show m + 2 - J + 1 = m + 3 - J by omega] at h1
    rw [S_succ, ih (by omega), f_neg w s c (by omega), show m + 3 - (J + 1) = m + 2 - J by omega, h1]
    ring

/-- One full circuit has the same total weight in either direction: the sum `S w s (-c) (m + 3)` over the first `m + 3` edges in direction `-c` equals the sum `S w s c (m + 3)` over the first `m + 3` edges in direction `c`. -/
theorem S_total : S w s (-c) (m + 3) = S w s c (m + 3) := by
  rw [S_neg w s c le_rfl]; simp [S_zero]

/-- A window of edge weights starting at index `i` is a difference of prefix sums: the sum of `f w s d (i + x)` for `x` in `Finset.range J` equals `S w s d (i + J) - S w s d i`. -/
theorem sum_shift (d : Fin (m + 3)) (i J : ℕ) :
    ∑ x ∈ Finset.range J, f w s d (i + x) = S w s d (i + J) - S w s d i := by
  unfold S; rw [Finset.sum_range_add]; ring

/-- Prefix sums are periodic after one full circuit: if the first `m + 3` edges are followed by `J` more edges in direction `d`, the total is `S w s d (m + 3) + S w s d J`, since the edges after a full circuit repeat the first `J` edges by `f_per`. -/
theorem S_per (d : Fin (m + 3)) (J : ℕ) :
    S w s d (m + 3 + J) = S w s d (m + 3) + S w s d J := by
  unfold S; rw [Finset.sum_range_add]
  congr 1; apply Finset.sum_congr rfl; intro x _; rw [Nat.add_comm, f_per]

/-- The edges behind a node at position `r`: back to the start, then `J` more. -/
theorem back_sum {r : ℕ} (hr : r ≤ m + 3) (J : ℕ) :
    ∑ x ∈ Finset.range (r + J), f w s (-c) (m + 3 - r + x) = S w s c r + S w s (-c) J := by
  rw [sum_shift, show m + 3 - r + (r + J) = m + 3 + J by omega, S_per, S_total,
    S_neg w s c (show m + 3 - r ≤ m + 3 by omega), show m + 3 - (m + 3 - r) = r by omega]
  ring

/-- Going `x` steps in direction `-c` from the position reached after `m + 3 - r` steps in direction `-c` lands at the forward position `r - x`: if `hr` says `r ≤ m + 3` and `hx` says `x ≤ r`, then `pos s (-c) (m + 3 - r + x) = pos s c (r - x)`, so walking back `x` steps from position `r` reaches position `r - x` in direction `c`. -/
theorem bpos {r x : ℕ} (hr : r ≤ m + 3) (hx : x ≤ r) :
    pos s (-c) (m + 3 - r + x) = pos s c (r - x) := by
  rw [pos_neg s c (by omega)]; congr 1; omega

/-- Continuing past position `r` in direction `-c`: if `hr` says `r ≤ m + 3` and `hy` says `y ≤ m + 3`, then `pos s (-c) (m + 3 - r + (r + y)) = pos s c (m + 3 - y)`, i.e. `r + y` steps back from the start wraps once round the cycle to `m + 3 - y` steps forward. -/
theorem bpos' {r y : ℕ} (hr : r ≤ m + 3) (hy : y ≤ m + 3) :
    pos s (-c) (m + 3 - r + (r + y)) = pos s c (m + 3 - y) := by
  rw [show m + 3 - r + (r + y) = y + (m + 3) by omega, pos_per, pos_neg s c hy]

/-! ## The optimum from below -/

/-- The function on the nodes given by the positions. -/
def onPos (F : ℕ → ℝ) (v : Fin (m + 3)) : ℝ := F ((v - s) * c).val

variable {s c}

/-- `onPos s c F` reads `F` at the step count of a position: if `hc` says `c = 1` or `c = -1` and `hj` says `j < m + 3`, then `onPos s c F (pos s c j) = F j`, since `((pos s c j - s) * c).val = j` by `c * c = 1` and `pos_inj`. -/
theorem onPos_pos (hc : c = 1 ∨ c = -1) (F : ℕ → ℝ) {j : ℕ} (hj : j < m + 3) :
    onPos s c F (pos s c j) = F j := by
  unfold onPos
  congr 1
  apply pos_inj (s := s) hc (Fin.isLt _) hj
  simp only [pos, Fin.cast_val_eq_self]
  rw [add_sub_cancel_left, mul_assoc, mul_assoc, c_mul_c hc, mul_one]

/-- After a full circuit `onPos s c F` reads `F 0`: if `hc` says `c = 1` or `c = -1`, then `onPos s c F (pos s c (m + 3)) = F 0`, because `pos s c (m + 3)` is the start `pos s c 0` (`tour_done_last`, `pos_zero`) and `onPos_pos` applies at `j = 0`. -/
theorem onPos_last (hc : c = 1 ∨ c = -1) (F : ℕ → ℝ) :
    onPos s c F (pos s c (m + 3)) = F 0 := by
  rw [tour_done_last, ← onPos_pos hc F (by omega : 0 < m + 3), pos_zero]

/-- Lower bound on any closed tour of the cycle ([Miyazaki2009Restricted] Fact 1): if `hw` says every edge weight `w e` is non-negative, `hc` says `c = 1` or `c = -1`, `hl` says the walk `s :: l` ends at `s`, `hch` says consecutive nodes of `s :: l` are adjacent in `cycleGraph (m + 3)`, and `hcov` says every node `v` lies on `s :: l`, then either `walkWeight w (s :: l)` is at least the total weight `S w s c (m + 3)` of the cycle (the walk crosses every edge), or there is an edge index `z < m + 3` such that `walkWeight w (s :: l)` is at least `2 * (S w s c (m + 3) - f w s c z)`, twice the weight of all edges but the `z`-th. The second case uses a potential `onPos s c F` that every step except edge `z` respects, with `lip_closed`. -/
theorem tour_lower (hw : ∀ e, 0 ≤ w e) (hc : c = 1 ∨ c = -1) (l : List (Fin (m + 3)))
    (hl : l.getLastD s = s) (hch : (s :: l).IsChain (cycleGraph (m + 3)).Adj)
    (hcov : ∀ v, v ∈ s :: l) :
    S w s c (m + 3) ≤ walkWeight w (s :: l) ∨
      ∃ z < m + 3, 2 * (S w s c (m + 3) - f w s c z) ≤ walkWeight w (s :: l) := by
  by_cases hall : ∀ z < m + 3, s(pos s c z, pos s c (z + 1)) ∈ eds (s :: l)
  · left
    rw [ww_eds]
    have h := sum_le_list hw (eds (s :: l))
      ((Finset.range (m + 3)).image fun z => s(pos s c z, pos s c (z + 1))) (by
        intro e he
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
        exact hall z (Finset.mem_range.1 hz))
    rw [Finset.sum_image] at h
    · exact h
    · intro i hi j hj hij
      exact edge_inj hc (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij
  · right
    push Not at hall
    obtain ⟨z, hz, hne⟩ := hall
    refine ⟨z, hz, ?_⟩
    set L := S w s c (m + 3) with hL
    set F : ℕ → ℝ := fun j => if j ≤ z then L + S w s c j else S w s c j with hF
    have hstep : ∀ j < m + 3, j ≠ z →
        |onPos s c F (pos s c j) - onPos s c F (pos s c (j + 1))| ≤ f w s c j := by
      intro j hj hjz
      have h0 : 0 ≤ f w s c j := hw _
      have hS := S_succ w s c j
      rw [onPos_pos hc F hj]
      rcases Nat.lt_or_ge (j + 1) (m + 3) with h1 | h1
      · rw [onPos_pos hc F h1]
        simp only [hF]
        split_ifs <;> first | omega | (rw [hS, abs_le]; constructor <;> linarith)
      · have : j = m + 2 := by omega
        subst this
        rw [onPos_last hc F]
        simp only [hF, S_zero]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), hL, show m + 3 = m + 2 + 1 from rfl, hS, abs_le]
        constructor <;> linarith
    have hlip : (s :: l).IsChain fun a b => |onPos s c F a - onPos s c F b| ≤ w s(a, b) := by
      apply chain_of_eds _ hch
      intro a b hab hm
      obtain ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := adj_form (s := s) hc hab
      · exact hstep j hj (by rintro rfl; exact hne hm)
      · rw [abs_sub_comm, Sym2.eq_swap]
        exact hstep j hj (by rintro rfl; rw [Sym2.eq_swap] at hm; exact hne hm)
    have hcl := lip_closed _ s l hl hlip (pos s c z) (pos s c (z + 1)) (hcov _) (hcov _)
    refine le_trans ?_ hcl
    have hS := S_succ w s c z
    rw [onPos_pos hc F hz]
    rcases Nat.lt_or_ge (z + 1) (m + 3) with h1 | h1
    · rw [onPos_pos hc F h1]
      simp only [hF]
      rw [ite_eq_left le_rfl, ite_eq_right (by omega), hS]
      have := le_abs_self (L + S w s c z - (S w s c z + f w s c z))
      linarith
    · have : z = m + 2 := by omega
      subst this
      rw [onPos_last hc F]
      simp only [hF, S_zero]
      rw [ite_eq_left le_rfl, ite_eq_left (by omega)]
      have := le_abs_self (L + S w s c (m + 2) - (L + 0))
      have h5 : L = S w s c (m + 2) + f w s c (m + 2) := hS
      linarith

/-! ## What the agent computes from its view -/

variable (label : Fin (m + 3) → ℕ) (hinj : Function.Injective label) (hw : ∀ e, 0 ≤ w e)

/-- The cycle on `m + 3` nodes with the given labels, weights and start. -/
abbrev cyc (label : Fin (m + 3) → ℕ) (hinj : Function.Injective label)
    (w : Sym2 (Fin (m + 3)) → ℝ) (hw : ∀ e, 0 ≤ w e) (s : Fin (m + 3)) : Instance :=
  cycInst (m + 3) (by omega) label hinj w hw s

/-- Two steps in a genuine direction do not return to the starting position: if `hc` says `c = 1` or `c = -1`, then `pos s c (j + 2) ≠ pos s c j` for every `j`, since equality would force `c + c = 0`. -/
theorem pos_two_ne (hc : c = 1 ∨ c = -1) (j : ℕ) : pos s c (j + 2) ≠ pos s c j := by
  rw [pos_succ, pos_succ]
  intro h
  apply c_add_c_ne hc
  have := congrArg (· - pos s c j) h
  simpa [add_assoc] using this

/-- In the view of `cyc label hinj w hw s` on the visited list `h`, the neighbour of `pos s c (j + 1)` other than `pos s c j` is `pos s c (j + 2)`: if `hc` says `c = 1` or `c = -1` and `hj` says `pos s c (j + 1) ∈ h`, then `other` at the label of `pos s c (j + 1)` excluding the label of `pos s c j` is the label of `pos s c (j + 2)`, by `pos_two_ne` and `adj_pos`. -/
theorem other_view (hc : c = 1 ∨ c = -1) (h : List (Fin (m + 3))) (j : ℕ)
    (hj : pos s c (j + 1) ∈ h) :
    other ((cyc label hinj w hw s).view h) (label (pos s c (j + 1))) (label (pos s c j)) =
      label (pos s c (j + 2)) := by
  have key : ∀ b, ((cyc label hinj w hw s).view h).Nbr (label (pos s c (j + 1))) b ∧
      b ≠ label (pos s c j) ↔ b = label (pos s c (j + 2)) := by
    intro b
    have h1 := Instance.view_known_isSome (I := cyc label hinj w hw s) (h := h) hj b
    unfold View.Nbr
    constructor
    · rintro ⟨h2, hne⟩
      obtain ⟨v, hv, rfl⟩ := h1.1 h2
      rcases (ring_adj_c hc).1 hv with h3 | h3
      · rw [h3, ← pos_succ]
      · exact absurd (by rw [h3, pos_succ, add_sub_cancel_right]) hne
    · rintro rfl
      exact ⟨h1.2 ⟨pos s c (j + 2), adj_pos hc (j + 1), rfl⟩, fun h => pos_two_ne hc j (hinj h)⟩
  have hex : ∃ b, ((cyc label hinj w hw s).view h).Nbr (label (pos s c (j + 1))) b ∧
      b ≠ label (pos s c j) := ⟨_, (key _).2 rfl⟩
  unfold other
  rw [dite_eq_left hex]
  exact (key _).1 (Nat.find_spec hex)

/-- Walking through visited nodes in the view of `cyc label hinj w hw s`: if `hc` says `c = 1` or `c = -1` and `hold` says every intermediate position `pos s c (i + x)` with `1 ≤ x < J` is in `h`, then for every `x ≤ J`, `chain` starting at `pos s c i` and `pos s c (i + 1)` reaches the label of `pos s c (i + x)` after `x` steps, by repeated use of `other_view`. -/
theorem chain_view (hc : c = 1 ∨ c = -1) (h : List (Fin (m + 3))) (i J : ℕ)
    (hold : ∀ x, 1 ≤ x → x < J → pos s c (i + x) ∈ h) :
    ∀ x ≤ J, chain ((cyc label hinj w hw s).view h) (label (pos s c i)) (label (pos s c (i + 1))) x =
      label (pos s c (i + x))
  | 0, _ => rfl
  | 1, _ => rfl
  | x + 2, hx => by
    rw [chain, chain_view hc h i J hold (x + 1) (by omega), chain_view hc h i J hold x (by omega)]
    exact other_view w label hinj hw hc h (i + x) (hold (x + 1) (by omega) (by omega))

/-- In the view of `cyc label hinj w hw s` on `h`, the weight the view records between the labels of `pos s c j` and `pos s c (j + 1)` is the true edge weight `f w s c j`. The hypothesis `hc` says `c` is a genuine direction, `c = 1` or `c = -1`, and `hj` says `pos s c j ∈ h`, so the view knows that edge. -/
theorem wt_view (hc : c = 1 ∨ c = -1) (h : List (Fin (m + 3))) (j : ℕ) (hj : pos s c j ∈ h) :
    ((cyc label hinj w hw s).view h).wt (label (pos s c j)) (label (pos s c (j + 1))) =
      f w s c j := by
  have h1 := Instance.view_known_label (I := cyc label hinj w hw s) h (pos s c j) (pos s c (j + 1))
  have h2 : (pos s c j ∈ h ∨ pos s c (j + 1) ∈ h) ∧
      (cyc label hinj w hw s).G.Adj (pos s c j) (pos s c (j + 1)) := ⟨Or.inl hj, adj_pos hc j⟩
  rw [ite_eq_left h2] at h1
  unfold View.wt
  show (((cyc label hinj w hw s).view h).known (label (pos s c j)) (label (pos s c (j + 1)))).getD 0
    = _
  have h3 : ((cyc label hinj w hw s).view h).known (label (pos s c j)) (label (pos s c (j + 1))) =
      some (w s(pos s c j, pos s c (j + 1))) := h1
  rw [h3]; rfl

/-! ## The states of the exploration -/

/-- **The agent has just visited a new node**: it stands at position `q + 1` in direction `c`, came
from position `q`, and the visited nodes are the positions `0, …, q + 1` and `t, …, n`. -/
structure St (s c : Fin (m + 3)) (q t : ℕ) (h : List (Fin (m + 3))) : Prop where
  hc : c = 1 ∨ c = -1
  lt : q + 1 < t
  le : t ≤ m + 3
  form : ∃ l, h = (s :: l) ++ [pos s c (q + 1)] ∧ (s :: l).getLastD s = pos s c q ∧
    pos s c (q + 1) ∉ s :: l
  vis : ∀ j ≤ m + 3, pos s c j ∈ h ↔ j ≤ q + 1 ∨ t ≤ j

variable {w label hinj hw}

section Facts

set_option linter.unusedSectionVars false

variable {q t : ℕ} {h : List (Fin (m + 3))} (H : St s c q t h)

include H

/-- Under `H : St s c q t h`, dropping the last entry of the view's walk gives the labels of all but the last entry of `h`: the view's walk is `h.map label`, so `dropLast` commutes with `map label`. -/
theorem St.walk_dropLast : ((cyc label hinj w hw s).view h).walk.dropLast =
    (h.dropLast).map label := by
  show (h.map label).dropLast = _
  rw [List.map_dropLast]

/-- Under `H : St s c q t h`, the view's current node `cur` is the label of `pos s c (q + 1)`, the last entry of `h`: by `H.form`, `h = (s :: l) ++ [pos s c (q + 1)]`, and `cur` is the last label in the view's walk. -/
theorem St.cur : ((cyc label hinj w hw s).view h).cur = label (pos s c (q + 1)) := by
  obtain ⟨l, rfl, -, -⟩ := H.form
  show ((s :: l ++ [pos s c (q + 1)]).map label).getLastD 0 = _
  rw [List.map_append, List.map_singleton, List.getLastD_concat]

/-- Under `H : St s c q t h`, the view's previous node `prev` is the label of `pos s c q`, the node before the current one: by `H.form`, `(s :: l).getLastD s = pos s c q`, and `prev` is the last label of the walk with its final entry dropped. -/
theorem St.prev : ((cyc label hinj w hw s).view h).prev = label (pos s c q) := by
  obtain ⟨l, rfl, h2, -⟩ := H.form
  show ((s :: l ++ [pos s c (q + 1)]).map label).dropLast.getLastD 0 = _
  rw [List.map_append, List.map_singleton, List.dropLast_concat, ← h2]
  simp only [List.map_cons, List.getLastD_cons]
  clear h2 H
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.getLastD_cons]; exact ih

/-- Under `H : St s c q t h`, the view's start node is the label of `s`: by `H.form`, `h` begins with `s`, and `start` is the first label in the view's walk. -/
theorem St.start : ((cyc label hinj w hw s).view h).start = label s := by
  obtain ⟨l, rfl, -, -⟩ := H.form
  rfl

/-- Under `H : St s c q t h`, the current node is new: its label does not occur in the view's walk with the last entry dropped. By `H.form`, `pos s c (q + 1) ∉ s :: l`, and `hinj` transfers this from positions to their labels. -/
theorem St.new : ((cyc label hinj w hw s).view h).cur ∉
    ((cyc label hinj w hw s).view h).walk.dropLast := by
  rw [H.cur, H.walk_dropLast]
  obtain ⟨l, rfl, -, h3⟩ := H.form
  rw [List.dropLast_concat]
  intro h4
  obtain ⟨v, hv, h5⟩ := List.mem_map.1 h4
  exact h3 (hinj h5 ▸ hv)

/-- Under `H : St s c q t h`, the view's walk has length greater than `1`: by `H.form`, `h = (s :: l) ++ [pos s c (q + 1)]` has at least two entries, so its image under `label` does too. -/
theorem St.long : ¬ ((cyc label hinj w hw s).view h).walk.length ≤ 1 := by
  obtain ⟨l, rfl, -, -⟩ := H.form
  show ¬ ((s :: l ++ [pos s c (q + 1)]).map label).length ≤ 1
  simp

/-- Under `H : St s c q t h`, a label occurs in the view's walk exactly when its position occurs in `h`: the view's walk is `h.map label`, and `hinj` is the injectivity of `label` that makes membership transfer. -/
theorem St.mem_view {v : Fin (m + 3)} :
    label v ∈ ((cyc label hinj w hw s).view h).walk ↔ v ∈ h := by
  show label v ∈ h.map label ↔ _
  exact List.mem_map_of_injective hinj

/-- The nodes behind the agent are visited. -/
theorem St.old : ∀ x, x < q + 1 + (m + 4 - t) → pos s (-c) (m + 3 - (q + 1) + x) ∈ h := by
  intro x hx
  have h1 := H.lt
  have h2 := H.le
  rcases Nat.lt_or_ge (q + 1) x with h3 | h3
  · obtain ⟨y, rfl⟩ : ∃ y, x = q + 1 + y := ⟨x - (q + 1), by omega⟩
    rw [bpos' s c (by omega) (by omega)]
    exact (H.vis _ (by omega)).2 (Or.inr (by omega))
  · rw [bpos s c (by omega) h3]
    exact (H.vis _ (by omega)).2 (Or.inl (by omega))

theorem St.chain : ∀ x ≤ q + 1 + (m + 4 - t), chain ((cyc label hinj w hw s).view h)
    ((cyc label hinj w hw s).view h).cur ((cyc label hinj w hw s).view h).prev x =
      label (pos s (-c) (m + 3 - (q + 1) + x)) := by
  have h1 := H.lt
  have h2 := H.le
  have e0 : pos s c (q + 1) = pos s (-c) (m + 3 - (q + 1)) := by
    have := bpos s c (show q + 1 ≤ m + 3 by omega) (Nat.zero_le _)
    simpa using this.symm
  have e1 : pos s c q = pos s (-c) (m + 3 - (q + 1) + 1) := by
    rw [bpos s c (show q + 1 ≤ m + 3 by omega) (by omega)]; rfl
  rw [H.cur, H.prev, e0, e1]
  exact chain_view w label hinj hw (neg_dir H.hc) h _ _ fun x _ hx => H.old x hx

theorem St.behind : ∀ x ≤ q + 1 + (m + 4 - t), behind ((cyc label hinj w hw s).view h) x =
    ∑ i ∈ Finset.range x, f w s (-c) (m + 3 - (q + 1) + i) := by
  intro x hx
  unfold CycleWalks.behind
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [H.chain i (by omega), H.chain (i + 1) (by omega)]
  exact wt_view w label hinj hw (neg_dir H.hc) h _ (H.old i (by omega))

theorem St.toStart : toStart ((cyc label hinj w hw s).view h) = q + 1 := by
  have h1 := H.lt
  have h2 := H.le
  apply IsLeast.csInf_eq
  constructor
  · show CycleWalks.chain _ _ _ _ = _
    rw [H.chain _ (by omega), H.start, bpos s c (by omega) le_rfl, Nat.sub_self, pos_zero]
  · intro x hx
    by_contra hlt
    push Not at hlt
    have h3 : CycleWalks.chain _ _ _ _ = _ := hx
    rw [H.chain _ (by omega), H.start, bpos s c (by omega) hlt.le] at h3
    exact pos_ne_start H.hc (by omega) (by omega) (hinj h3)

theorem St.toNew : toNew ((cyc label hinj w hw s).view h) = q + 1 + (m + 4 - t) := by
  have h1 := H.lt
  have h2 := H.le
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by omega, ?_⟩
    rw [H.chain _ le_rfl, H.cur, H.mem_view, bpos' s c (by omega) (by omega),
      show m + 3 - (m + 4 - t) = t - 1 by omega]
    rcases Nat.lt_or_ge (q + 2) t with h3 | h3
    · left
      rw [H.vis _ (by omega)]; omega
    · right
      rw [show t - 1 = q + 1 by omega]
  · rintro x ⟨hx0, hx⟩
    by_contra hlt
    push Not at hlt
    rw [H.chain _ hlt.le, H.cur, H.mem_view] at hx
    rcases hx with hx | hx
    · exact hx (H.old x hlt)
    · have hx := hinj hx
      rcases Nat.lt_or_ge (q + 1) x with h3 | h3
      · obtain ⟨y, rfl⟩ : ∃ y, x = q + 1 + y := ⟨x - (q + 1), by omega⟩
        rw [bpos' s c (by omega) (by omega)] at hx
        have := pos_inj' H.hc (by omega) (by omega) (by omega) hx
        omega
      · rw [bpos s c (by omega) h3] at hx
        have := pos_inj' H.hc (by omega) (by omega) (by omega) hx
        omega

/-- Under `H : St s c q t h`, the weight of the first `q + 1` edges behind the agent, `behind` of the view at `q + 1`, is the forward prefix sum `S w s c (q + 1)`: going `q + 1` steps back from `pos s c (q + 1)` reaches the start `s`, retracing those forward edges. -/
theorem St.behind_start : CycleWalks.behind ((cyc label hinj w hw s).view h) (q + 1) =
    S w s c (q + 1) := by
  have h1 := H.lt
  have h2 := H.le
  rw [H.behind _ (by omega)]
  have := back_sum w s c (show q + 1 ≤ m + 3 by omega) 0
  rw [S_zero, add_zero, add_zero] at this
  exact this

/-- Under `H : St s c q t h`, the weight of the first `q + 1 + (m + 4 - t)` edges behind the agent is `S w s c (q + 1) + (S w s c (m + 3) - S w s c (t - 1))`: the first `q + 1` edges retrace the forward walk to the start, and the further `m + 4 - t` edges past the start contribute the suffix of the full circuit from index `t - 1` onward. -/
theorem St.behind_new : CycleWalks.behind ((cyc label hinj w hw s).view h) (q + 1 + (m + 4 - t)) =
    S w s c (q + 1) + (S w s c (m + 3) - S w s c (t - 1)) := by
  have h1 := H.lt
  have h2 := H.le
  rw [H.behind _ le_rfl, back_sum w s c (show q + 1 ≤ m + 3 by omega),
    S_neg w s c (by omega), show m + 3 - (m + 4 - t) = t - 1 by omega]

/-- Under `H : St s c q t h`, the current position `pos s c (q + 1)` is in `h`: `H.vis` characterises membership in `h` by `j ≤ q + 1 ∨ t ≤ j`, and `q + 1 ≤ m + 3` follows from `H.lt` and `H.le`. -/
theorem St.mem_cur : pos s c (q + 1) ∈ h :=
  (H.vis _ (by have := H.lt; have := H.le; omega)).2 (Or.inl le_rfl)

/-- Under `H : St s c q t h`, the neighbour of the view's current node other than its previous node is the label of `pos s c (q + 2)`, the next position in direction `c`: this is `H.cur`, `H.prev` and `H.mem_cur` combined with `other_view` at `q`. -/
theorem St.ahead : other ((cyc label hinj w hw s).view h) ((cyc label hinj w hw s).view h).cur
    ((cyc label hinj w hw s).view h).prev = label (pos s c (q + 2)) := by
  rw [H.cur, H.prev]
  exact other_view w label hinj hw H.hc h q H.mem_cur

theorem St.last : h.getLastD s = pos s c (q + 1) := by
  obtain ⟨l, rfl, -, -⟩ := H.form
  rw [List.getLastD_concat]

theorem St.head : ∃ l, h = s :: l := by
  obtain ⟨l, rfl, -, -⟩ := H.form
  exact ⟨_, rfl⟩

/-- The next state, once a new node has been visited. -/
theorem St.next {c' : Fin (m + 3)} {q' t' : ℕ} {h' l : List (Fin (m + 3))}
    (hc' : c' = 1 ∨ c' = -1) (h1 : q' + 1 < t') (h2 : t' ≤ m + 3)
    (hf : h' = l ++ [pos s c' (q' + 1)]) (hl : ∃ l', l = s :: l')
    (hlast : l.getLastD s = pos s c' q') (hsub : ∀ v, v ∈ l ↔ v ∈ h)
    (hv : ∀ j ≤ m + 3, pos s c' j ∈ h ↔ (j ≤ q' ∨ t' ≤ j)) : St s c' q' t' h' := by
  obtain ⟨l', rfl⟩ := hl
  refine ⟨hc', h1, h2, ⟨l', hf, hlast, ?_⟩, ?_⟩
  · rw [hsub, hv _ (by omega)]; omega
  · intro j hj
    rw [hf, List.mem_append, hsub, hv j hj, List.mem_singleton]
    constructor
    · rintro (h3 | h3)
      · omega
      · have := pos_inj' hc' (by omega) (by omega) hj h3
        omega
    · intro h3
      by_cases h4 : j = q' + 1
      · right; rw [h4]
      · left; omega

end Facts

/-! ## Marching in one direction -/

/-- The nodes at the positions `i + 1, …, i + x`. -/
def way (s d : Fin (m + 3)) (i x : ℕ) : List (Fin (m + 3)) :=
  (List.range x).map fun y => pos s d (i + 1 + y)

theorem way_succ (d : Fin (m + 3)) (i x : ℕ) : way s d i (x + 1) = way s d i x ++ [pos s d (i + x + 1)] := by
  simp only [way, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  rw [show i + 1 + x = i + x + 1 by omega]

theorem way_last {d : Fin (m + 3)} {i : ℕ} {h : List (Fin (m + 3))} (hl : h.getLastD s = pos s d i)
    (x : ℕ) : (h ++ way s d i x).getLastD s = pos s d (i + x) := by
  cases x with
  | zero => simpa [way] using hl
  | succ x => rw [way_succ, ← List.append_assoc, List.getLastD_concat]; rfl

theorem mem_way {d : Fin (m + 3)} {i x : ℕ} {v : Fin (m + 3)} :
    v ∈ way s d i x ↔ ∃ y < x, v = pos s d (i + 1 + y) := by
  simp only [way, List.mem_map, List.mem_range]
  constructor <;> rintro ⟨y, h1, h2⟩ <;> exact ⟨y, h1, h2.symm⟩

theorem ww_way {d : Fin (m + 3)} {i : ℕ} (l : List (Fin (m + 3)))
    (hl : (s :: l).getLastD s = pos s d i) (x : ℕ) :
    walkWeight w (s :: l ++ way s d i x) =
      walkWeight w (s :: l) + ∑ y ∈ Finset.range x, f w s d (i + y) := by
  induction x with
  | zero => simp [way]
  | succ x ih =>
    have h1 := way_last hl x
    rw [List.cons_append, List.getLastD_cons] at h1
    rw [way_succ, ← List.append_assoc, List.cons_append, ww_snoc, ← List.cons_append, ih, h1,
      Finset.sum_range_succ]
    simp only [f]; ring

theorem map_last (l : List (Fin (m + 3))) (hl : ∃ l', l = s :: l') (d : ℕ) :
    (l.map label).getLastD d = label (l.getLastD s) := by
  obtain ⟨l', rfl⟩ := hl
  simp only [List.map_cons, List.getLastD_cons]
  induction l' generalizing s with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.getLastD_cons]; exact ih
theorem f_le_S (hw : ∀ e, 0 ≤ w e) {z j : ℕ} (h : z < j) : f w s c z ≤ S w s c j := by
  have h1 := S_mono w s c hw (show z + 1 ≤ j from h)
  have h2 := S_mono w s c hw (Nat.zero_le z)
  rw [S_succ] at h1; rw [S_zero] at h2; linarith

/-! ## The next states -/

theorem way_one (d : Fin (m + 3)) (i : ℕ) : way s d i 1 = [pos s d (i + 1)] := by simp [way]

/-- What the agent sees on its way through visited nodes. -/
theorem way_view {i x : ℕ} {h : List (Fin (m + 3))} {d : Fin (m + 3)} (hd : d = 1 ∨ d = -1)
    (hh : ∃ l, h = s :: l) (hl : h.getLastD s = pos s d i) (hmem : pos s d (i + x + 1) ∈ h) :
    ¬ ((cyc label hinj w hw s).view (h ++ way s d i (x + 1))).walk.length ≤ 1 ∧
    ((cyc label hinj w hw s).view (h ++ way s d i (x + 1))).cur ∈
      ((cyc label hinj w hw s).view (h ++ way s d i (x + 1))).walk.dropLast ∧
    other ((cyc label hinj w hw s).view (h ++ way s d i (x + 1)))
      ((cyc label hinj w hw s).view (h ++ way s d i (x + 1))).cur
      ((cyc label hinj w hw s).view (h ++ way s d i (x + 1))).prev = label (pos s d (i + x + 2)) := by
  have hhead : ∃ l', h ++ way s d i x = s :: l' := by
    obtain ⟨l, rfl⟩ := hh; exact ⟨_, rfl⟩
  have hform : h ++ way s d i (x + 1) = h ++ way s d i x ++ [pos s d (i + x + 1)] := by
    rw [way_succ, List.append_assoc]
  have hcur : ((cyc label hinj w hw s).view (h ++ way s d i (x + 1))).cur =
      label (pos s d (i + x + 1)) := by
    show ((h ++ way s d i (x + 1)).map label).getLastD 0 = _
    rw [hform, List.map_append, List.map_singleton, List.getLastD_concat]
  have hdrop : ((cyc label hinj w hw s).view (h ++ way s d i (x + 1))).walk.dropLast =
      (h ++ way s d i x).map label := by
    show ((h ++ way s d i (x + 1)).map label).dropLast = _
    rw [hform, List.map_append (l₂ := [_]), List.map_singleton, List.dropLast_concat]
  have hprev : ((cyc label hinj w hw s).view (h ++ way s d i (x + 1))).prev =
      label (pos s d (i + x)) := by
    show ((cyc label hinj w hw s).view (h ++ way s d i (x + 1))).walk.dropLast.getLastD 0 = _
    rw [hdrop, map_last _ hhead, way_last hl]
  refine ⟨?_, ?_, ?_⟩
  · show ¬ ((h ++ way s d i (x + 1)).map label).length ≤ 1
    obtain ⟨l, rfl⟩ := hh
    rw [hform]; simp
  · rw [hcur, hdrop]
    exact List.mem_map_of_mem (List.mem_append_left _ hmem)
  · rw [hcur, hprev]
    exact other_view w label hinj hw hd _ (i + x) (List.mem_append_left _ hmem)

/-- The exploration is not over on the way through visited nodes. -/
theorem way_not_done {i J : ℕ} {h : List (Fin (m + 3))} {d : Fin (m + 3)}
    (hl : h.getLastD s = pos s d i) (hold : ∀ x, 1 ≤ x → x < J → pos s d (i + x) ∈ h)
    (hnd : ∀ x < J, pos s d (i + x) ≠ s ∨ ∃ v, v ∉ h) (x : ℕ) (hx : x < J) :
    ¬ Done (cyc label hinj w hw s) (h ++ way s d i x) := by
  rintro ⟨h1, h2⟩
  have h1' : (h ++ way s d i x).getLastD s = s := h1
  rw [way_last hl] at h1'
  rcases hnd x hx with h3 | ⟨v, h3⟩
  · exact h3 h1'
  · rcases List.mem_append.1 (h2 v) with h4 | h4
    · exact h3 h4
    · obtain ⟨y, hy, rfl⟩ := mem_way.1 h4
      exact h3 (by rw [show i + 1 + y = i + (1 + y) by omega]
                   exact hold (1 + y) (by omega) (by omega))

/-- The current node, as a position in the other direction. -/
theorem St.last_neg {q t : ℕ} {h : List (Fin (m + 3))} (H : St s c q t h) :
    h.getLastD s = pos s (-c) (m + 3 - (q + 1)) := by
  have h1 := H.lt
  have h2 := H.le
  rw [H.last]
  have := bpos s c (show q + 1 ≤ m + 3 by omega) (Nat.zero_le _)
  simpa using this.symm

/-- Going ahead to the next new node. -/
theorem St.step_ahead {q t : ℕ} {h : List (Fin (m + 3))} (H : St s c q t h) (hq : q + 2 < t) :
    St s c (q + 1) t (h ++ CycleWalks.way s c (q + 1) 1) ∧
    walkWeight w (h ++ CycleWalks.way s c (q + 1) 1) = walkWeight w h + f w s c (q + 1) := by
  have hle := H.le
  constructor
  · refine H.next (l := h) H.hc (by omega) (by omega) ?_ H.head H.last (fun _ => Iff.rfl) ?_
    · rw [way_one]
    · intro j hj; exact H.vis j hj
  · obtain ⟨l, hhl⟩ := H.head
    have hw' := ww_way (w := w) l (by rw [← hhl]; exact H.last) 1
    rw [← hhl, Finset.sum_range_one, add_zero] at hw'
    exact hw'

/-- Turning back, to the new node at the other end. -/
theorem St.step_back {q t : ℕ} {h : List (Fin (m + 3))} (H : St s c q t h) (hq : q + 2 < t) :
    St s (-c) (m + 3 - t) (m + 2 - q)
      (h ++ CycleWalks.way s (-c) (m + 3 - (q + 1)) (q + 1 + (m + 3 - t) + 1)) ∧
    walkWeight w (h ++ CycleWalks.way s (-c) (m + 3 - (q + 1)) (q + 1 + (m + 3 - t) + 1)) =
      walkWeight w h + S w s c (q + 1) + (S w s c (m + 3) - S w s c (t - 1)) := by
  have hle := H.le
  have hlast' := H.last_neg
  obtain ⟨l, hhl⟩ := H.head
  constructor
  · refine H.next (l := h ++ CycleWalks.way s (-c) (m + 3 - (q + 1)) (q + 1 + (m + 3 - t)))
      (neg_dir H.hc) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · rw [way_succ, List.append_assoc]
      congr 3
      rw [show m + 3 - (q + 1) + (q + 1 + (m + 3 - t)) + 1 = m + 3 - t + 1 + (m + 3) by omega,
        pos_per]
    · rw [hhl]; exact ⟨_, rfl⟩
    · rw [way_last hlast', show m + 3 - (q + 1) + (q + 1 + (m + 3 - t)) = m + 3 - t + (m + 3) by
        omega, pos_per]
    · intro v
      rw [List.mem_append]
      refine ⟨?_, Or.inl⟩
      rintro (h1 | h1)
      · exact h1
      · obtain ⟨y, hy, rfl⟩ := mem_way.1 h1
        rw [show m + 3 - (q + 1) + 1 + y = m + 3 - (q + 1) + (1 + y) by omega]
        exact H.old _ (by omega)
    · intro j hj
      rw [pos_neg s c hj, H.vis _ (by omega)]; omega
  · have hw' := ww_way (w := w) l (by rw [← hhl]; exact hlast') (q + 1 + (m + 4 - t))
    rw [← hhl, back_sum w s c (show q + 1 ≤ m + 3 by omega), S_neg w s c (by omega),
      show m + 3 - (m + 4 - t) = t - 1 by omega,
      show q + 1 + (m + 4 - t) = q + 1 + (m + 3 - t) + 1 by omega] at hw'
    rw [hw']; ring

/-- The state after the first step. -/
theorem St.init (hc : c = 1 ∨ c = -1) : St s c 0 (m + 3) [s, pos s c 1] := by
  refine ⟨hc, by omega, le_rfl, ⟨[], rfl, by simp [pos_zero], ?_⟩, ?_⟩
  · rw [List.mem_singleton]; exact pos_ne_start hc (by omega) (by omega)
  · intro j hj
    rw [List.mem_cons, List.mem_singleton]
    constructor
    · rintro (h | h)
      · by_contra h2
        exact pos_ne_start hc (by omega) (by omega) h
      · have := pos_inj' hc (by omega) (by omega) hj h; omega
    · intro h
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = m + 3) with rfl | rfl | rfl
      · left; exact pos_zero s c
      · right; rfl
      · left; exact tour_done_last s c

theorem not_done_start : ¬ Done (cyc label hinj w hw s) [s] := by
  rintro ⟨-, hall⟩
  exact pos_ne_start (s := s) (c := 1) (Or.inl rfl) (by omega) (by omega : 1 < m + 3)
    (List.mem_singleton.1 (hall (pos s 1 1)))

variable (label hinj w hw s)

/-- The first step: the lighter edge at the start. -/
theorem lighter_first : ∃ c : Fin (m + 3), (c = 1 ∨ c = -1) ∧
    (cycleGraph (m + 3)).Adj s (pos s c 1) ∧
    ((cyc label hinj w hw s).view [s]).lighter = some (label (pos s c 1)) ∧
    f w s c 0 ≤ f w s c (m + 2) := by
  set I := cyc label hinj w hw s with hI
  have hadj1 : (cycleGraph (m + 3)).Adj s (s + 1) := ring_adj.2 (Or.inr rfl)
  have hadj2 : (cycleGraph (m + 3)).Adj s (s - 1) := ring_adj.2 (Or.inl rfl)
  have hwt : ∀ v, (cycleGraph (m + 3)).Adj s v → (I.view [s]).wt (label s) (label v) = w s(s, v) := by
    intro v hv
    have h1 := Instance.view_known_label (I := I) [s] s v
    have h2 : (s ∈ [s] ∨ v ∈ [s]) ∧ I.G.Adj s v := ⟨Or.inl (List.mem_singleton_self _), hv⟩
    rw [ite_eq_left h2] at h1
    have h3 : (I.view [s]).known (label s) (label v) = some (w s(s, v)) := h1
    unfold View.wt; rw [h3]; rfl
  have hcur : (I.view [s]).cur = label s := rfl
  have hmem : s ∈ [s] := List.mem_singleton_self _
  have hex : ∃ v, I.G.Adj s v ∧ ∀ z, (I.view [s]).Nbr (I.view [s]).cur z →
      (I.view [s]).wt (I.view [s]).cur (label v) ≤ (I.view [s]).wt (I.view [s]).cur z := by
    have hz : ∀ v, (cycleGraph (m + 3)).Adj s v → w s(s, v) ≤ w s(s, s + 1) →
        w s(s, v) ≤ w s(s, s - 1) → ∀ z, (I.view [s]).Nbr (I.view [s]).cur z →
        (I.view [s]).wt (I.view [s]).cur (label v) ≤ (I.view [s]).wt (I.view [s]).cur z := by
      intro v hv h1 h2 z hz
      obtain ⟨u, hu, rfl⟩ := (Instance.view_known_isSome (I := I) hmem z).1 hz
      rw [hcur, hwt v hv]
      show _ ≤ (I.view [s]).wt (label s) (label u)
      rw [hwt u hu]
      rcases ring_adj.1 hu with rfl | rfl
      · exact h2
      · exact h1
    rcases le_total (w s(s, s + 1)) (w s(s, s - 1)) with h | h
    · exact ⟨s + 1, hadj1, hz _ hadj1 le_rfl h⟩
    · exact ⟨s - 1, hadj2, hz _ hadj2 h le_rfl⟩
  obtain ⟨v, hv, hP, hpick⟩ := pick_view (I := I) (h := [s]) (u := s)
    (P := fun y => ∀ z, (I.view [s]).Nbr (I.view [s]).cur z →
      (I.view [s]).wt (I.view [s]).cur y ≤ (I.view [s]).wt (I.view [s]).cur z) hmem hcur hex
  have hvc : v = s - 1 ∨ v = s + 1 := ring_adj.1 hv
  obtain ⟨c, hc, hvp⟩ : ∃ c : Fin (m + 3), (c = 1 ∨ c = -1) ∧ v = pos s c 1 := by
    rcases hvc with rfl | rfl
    · exact ⟨-1, Or.inr rfl, by simp [pos, sub_eq_add_neg]⟩
    · exact ⟨1, Or.inl rfl, by simp [pos]⟩
  refine ⟨c, hc, hvp ▸ hv, hvp ▸ hpick, ?_⟩
  have e1 : pos s c 0 = s := pos_zero s c
  have e2 : pos s c (m + 2 + 1) = s := tour_done_last s c
  have hadj := adj_pos (s := s) hc (m + 2)
  rw [e2] at hadj
  have h1 := hP (label (pos s c (m + 2)))
    ((Instance.view_known_isSome (I := I) hmem _).2 ⟨_, hadj.symm, rfl⟩)
  have h2 : (I.view [s]).wt (label s) (label v) ≤
    (I.view [s]).wt (label s) (label (pos s c (m + 2))) := h1
  rw [hwt _ hv, hwt _ hadj.symm] at h2
  unfold f
  rw [e1, e2, zero_add, ← hvp, Sym2.eq_swap (a := pos s c (m + 2))]
  exact h2

end Ring

theorem tour_cons_form {I : Instance} {P : List (Fin I.n)} (h : IsTour I P) :
    ∃ l, P = I.s :: l ∧ l.getLastD I.s = I.s := by
  obtain ⟨h1, h2, -, -⟩ := h
  cases P with
  | nil => simp at h1
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    refine ⟨l, rfl, ?_⟩
    rw [List.getLast?_cons, Option.some.injEq] at h2
    rw [List.getLastD_eq_getLast?]; exact h2

end MobilityMatters.Survey.OnlineExploration.CycleWalks
