module

public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PortTree
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PortRuleEngine
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# The tree-mining game of [Cosson2026Polylog] with any set of active robots

The part of the proof of [Cosson2026Polylog] that does not depend on the scheduler (hub task 6302).
It comes from the proof of the synchronous row (`Rows/TreeGlobal/Polylog.lean`, hub task 6293). The
one generalisation is the round: the robots of a set `J` move (`mv K J`), and the state counts the
moves `tm`. All robots move in the synchronous model (`J = K`); the asynchronous rows
(`Rows/TreeAsyncGlobal/Polylog.lean`) use any `J`.

**The game.** The live nodes `A` and the live leaves `L` form a weighted tree with the values `c`
(`VT`); the fractional team `yy` is the minimiser of the power regulariser in closed form. The
operations `op_grow`, `op_expand`, `op_delete` raise the value of the root, which pays for the
walks (`Raised.drop`, `Raised.gn_le`), and `rebalance` chooses the targets.

**The invariant after each activation** (`SInv`, `Nor`): the map known to the team, a target leaf
for each robot, no two robots in one child subtree of a leaf, and the account `SInv.acc`: moves +
remaining walks + potential are at most `2 · visited + k + 13000 k Q² (c [] - 1)`. A move pays 1. It
is paid by a new node (2, for the way down and up) or by the walk to the target. A robot that is
not activated keeps its position, and its walk does not get longer.

| source | Lean name | status |
|---|---|---|
| [Cosson2026Polylog] Lemma 3.4, p. 7 (first-order condition), for the closed form | `VT.zstep`, `VT.fo`, `VT.fo'` | PROVED |
| [Cosson2026Polylog] Proposition 3.3, p. 6, with other constants, for the operations of this file | `Raised.drop`, `Raised.gn_le` | PROVED |
| [Cosson2026Polylog] Proposition 3.2, p. 6, with other constants, for the operations of this file | `rebalance`, `op_grow`, `op_expand`, `op_delete` | PROVED |
| a round in which any set `J` of robots moves keeps the invariant (no paper statement) | `SInv.mv`, `Good.step` | PROVED |
| the number of moves, `2 n + k + 13000 k Q² (D + 2)` with `Q = 4 log₂ k + 20` | `SInv.tm_le`, `Good.step_tm` | PROVED |
| the port tree of an instance (no paper statement) | `nodeOf_inj`, `nodeOf_surj`, `tree_chT` | PROVED in `Lemmas/PortTree.lean`, exported here |
| the program of a rule: one activation, and the lights a robot reads (no paper statement) | `engine_step`, `engine_idle`, `lights_viewE` (stated in `Lemmas/PortRuleEngine`, exported here) | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.PolylogGame

export MobilityMatters.Survey.CollaborativeExploration.PortTree (Tree tree_chT Nd nxt arr nodeOf upL chOf chT nxt_eq arr_eq nxt_adj nxt_inj nxt_arr mem_chT closer_unique dist_nodeOf_aux dist_nodeOf nodeOf_inj nodeOf_surj Rnd Pay exists_enc enc dec dec_enc dec_zero lastObs histOf upsOf obsOf image_fst_pair obsOf_pair rd toAct onePort oneInst rt Kw Kw_nonempty suffix_strict suffix_tail suffix_unique rev_rev adj_nbr dist_eq_zero_iff adj_dist exists_upPort upPort_unique tree_not_mem_support tree_parent_unique tree_adj_dist tree_last_step)

/-! ## Addresses -/

/-- `v` is a proper ancestor of `p`; a node is the list of the child ports on its path from the
root, last port first. -/
def SB (v p : List ℕ) : Prop := v <:+ p ∧ v ≠ p

/-- A list extended on the left by `q` is not a suffix of the original list: for every `q : ℕ` and `p : List ℕ`, `¬ (q :: p) <:+ p`. -/
theorem not_cons_suffix (q : ℕ) (p : List ℕ) : ¬ (q :: p) <:+ p :=
  MobilityMatters.Survey.CollaborativeExploration.PortTree.not_cons_suffix q p

/-- Suffix is antisymmetric: if `p <:+ r` and `r <:+ p`, then `p = r`. -/
theorem suffix_antisymm {p r : List ℕ} (h : p <:+ r) (h' : r <:+ p) : p = r :=
  h.eq_of_length (le_antisymm h.length_le h'.length_le)

/-- Every list `p` is a suffix of its left extension: `p <:+ q :: p` for every `q : ℕ`. -/
theorem sfx_cons {q : ℕ} {p : List ℕ} : p <:+ q :: p := List.suffix_cons q p

/-- If `h : SB v p`, that is, `v <:+ p` and `v ≠ p`, then `v` is strictly shorter than `p`: `v.length < p.length`. -/
theorem SB.lt {v p : List ℕ} (h : SB v p) : v.length < p.length :=
  lt_of_le_of_ne h.1.length_le fun e => h.2 (h.1.eq_of_length e)

/-- A list is a proper ancestor of its left extension: `SB p (q :: p)`, that is, `p <:+ q :: p` and `p ≠ q :: p`, for every `q : ℕ`. -/
theorem SB.cons {q : ℕ} {p : List ℕ} : SB p (q :: p) :=
  ⟨sfx_cons, fun e => by have := congrArg List.length e; simp at this⟩

/-- A proper ancestor of an ancestor is a proper ancestor: from `h : SB v p` and `h' : p <:+ r`, conclude `SB v r`, that is, `v <:+ r` and `v ≠ r`. -/
theorem SB.trans_sfx {v p r : List ℕ} (h : SB v p) (h' : p <:+ r) : SB v r :=
  ⟨h.1.trans h', fun e => by have := h.lt; have := h'.length_le; rw [← e] at this; omega⟩

/-- An ancestor of a proper ancestor is a proper ancestor: from `h : v <:+ p` and `h' : SB p r`, conclude `SB v r`, that is, `v <:+ r` and `v ≠ r`. -/
theorem SB.sfx_trans {v p r : List ℕ} (h : v <:+ p) (h' : SB p r) : SB v r :=
  ⟨h.trans h'.1, fun e => by have := h'.lt; have := h.length_le; rw [e] at this; omega⟩

/-- A proper ancestor of `q :: p` is `p` or an ancestor of it. -/
theorem SB.of_cons {q : ℕ} {v p : List ℕ} (h : SB v (q :: p)) : v <:+ p :=
  (List.suffix_cons_iff.1 h.1).resolve_left h.2

/-! ## The weighted tree

`A` is the set of the live nodes, `L` the set of the live leaves. Every live node `p` has a value
`c p`: a leaf has a value between `1` and `3`, and at an inner node `c p` is the power mean
`(∑ (1 + c u) ^ (-Q)) ^ (-1 / Q)` over the live children `u`. -/

/-- The part `(y p / k) ^ (1 / Q)` of the team at `p`. -/
noncomputable def zz (c : List ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | q :: p => zz c p * (c p / (1 + c (q :: p)))

/-- Unfolding one step of `zz` at a cons: for every `c : List ℕ → ℝ`, `q : ℕ` and `p : List ℕ`, `zz c (q :: p) = zz c p * (c p / (1 + c (q :: p)))`. -/
theorem zz_cons (c : List ℕ → ℝ) (q : ℕ) (p : List ℕ) :
    zz c (q :: p) = zz c p * (c p / (1 + c (q :: p))) := rfl

/-- **The fractional team** at `p`: the minimiser of the power regulariser with exponent
`1 + 1 / Q`, in closed form. -/
noncomputable def yy (k Q : ℕ) (c : List ℕ → ℝ) (p : List ℕ) : ℝ := k * zz c p ^ Q

open Classical in
/-- The live children of `p`. -/
noncomputable def kids (A : Finset (List ℕ)) (p : List ℕ) : Finset (List ℕ) :=
  A.filter fun u => ∃ q, u = q :: p

/-- Membership in the live children of `p` is membership in `A` together with being a one-step left extension: `u ∈ kids A p` if and only if `u ∈ A` and `∃ q, u = q :: p`. -/
theorem mem_kids {A : Finset (List ℕ)} {p u : List ℕ} : u ∈ kids A p ↔ u ∈ A ∧ ∃ q, u = q :: p := by
  classical
  simp [kids]

/-- The weighted tree. -/
structure VT (Q : ℕ) (L A : Finset (List ℕ)) (c : List ℕ → ℝ) : Prop where
  root : [] ∈ A
  cl : ∀ q p, q :: p ∈ A → p ∈ A
  LA : L ⊆ A
  lk : ∀ q p, q :: p ∈ A → p ∉ L
  one : ∀ p ∈ A, 1 ≤ c p
  le3 : ∀ p ∈ L, c p ≤ 3
  eq : ∀ p ∈ A, p ∉ L → (c p)⁻¹ ^ Q = ∑ u ∈ kids A p, (1 + c u)⁻¹ ^ Q

section
variable {Q : ℕ} {L A : Finset (List ℕ)} {c c' : List ℕ → ℝ}

/-- Membership in `A` is closed under suffixes: if `h : VT Q L A c`, `hr : r ∈ A` and `hp : p <:+ r`, then `p ∈ A`. -/
theorem VT.sfx (h : VT Q L A c) {p r : List ℕ} (hr : r ∈ A) (hp : p <:+ r) : p ∈ A := by
  induction r with
  | nil => rw [List.suffix_nil.1 hp]; exact hr
  | cons q r ih =>
    rcases List.suffix_cons_iff.1 hp with rfl | hp
    · exact hr
    · exact ih (h.cl _ _ hr) hp

/-- A live leaf is not a proper ancestor of a live node: if `h : VT Q L A c`, `hv : v ∈ L`, `hl : l ∈ A` and `hs : v <:+ l`, then `v = l`. -/
theorem VT.anti (h : VT Q L A c) {v l : List ℕ} (hv : v ∈ L) (hl : l ∈ A) (hs : v <:+ l) :
    v = l := by
  by_contra hne
  obtain ⟨q, hq⟩ := suffix_strict hs hne
  exact h.lk q v (h.sfx hl hq) hv

/-- At a live child `q :: p` of `p`, the parent value is at most one plus the child value: from `h : VT Q L A c`, `hQ : Q ≠ 0` and `hp : q :: p ∈ A`, conclude `c p ≤ 1 + c (q :: p)`. -/
theorem VT.cle (h : VT Q L A c) (hQ : Q ≠ 0) {q : ℕ} {p : List ℕ} (hp : q :: p ∈ A) :
    c p ≤ 1 + c (q :: p) := by
  have h1 := h.one _ hp
  have h2 := h.one _ (h.cl _ _ hp)
  have h3 : (1 + c (q :: p))⁻¹ ^ Q ≤ (c p)⁻¹ ^ Q := by
    rw [h.eq p (h.cl _ _ hp) (h.lk _ _ hp)]
    exact Finset.single_le_sum (f := fun u => (1 + c u)⁻¹ ^ Q) (fun u hu => by
      have := h.one _ (mem_kids.1 hu).1
      positivity) (mem_kids.2 ⟨hp, q, rfl⟩)
  have h4 := le_of_pow_le_pow_left₀ hQ (by positivity) h3
  exact (inv_le_inv₀ (by positivity) (by positivity)).1 h4

/-- For `h : VT Q L A c` and `hp : p ∈ A`, the fractional-team factor is positive: `0 < zz c p`. Each step down from `[]` multiplies by a factor built from values `≥ 1` by `h.one`. -/
theorem VT.zpos (h : VT Q L A c) {p : List ℕ} (hp : p ∈ A) : 0 < zz c p := by
  induction p with
  | nil => simp [zz]
  | cons q p ih =>
    have h1 := h.one _ hp
    have h2 := h.one _ (h.cl _ _ hp)
    have := ih (h.cl _ _ hp)
    rw [zz_cons]; positivity

/-- The first-order condition along one edge. -/
theorem VT.zstep (h : VT Q L A c) {q : ℕ} {p : List ℕ} (hp : q :: p ∈ A) :
    zz c (q :: p) * (1 + c (q :: p)) = zz c p * c p := by
  have h1 := h.one _ hp
  have h2 : (1 + c (q :: p)) ≠ 0 := by positivity
  rw [zz_cons]; field_simp

/-- One edge does not increase `zz`: if `h : VT Q L A c`, `hQ : Q ≠ 0` and `hp : q :: p ∈ A`, then `zz c (q :: p) ≤ zz c p`. This uses `h.cle hQ hp`, i.e. `c p ≤ 1 + c (q :: p)`, so the factor `c p / (1 + c (q :: p))` is at most `1`. -/
theorem VT.zanti1 (h : VT Q L A c) (hQ : Q ≠ 0) {q : ℕ} {p : List ℕ} (hp : q :: p ∈ A) :
    zz c (q :: p) ≤ zz c p := by
  have h1 := h.one _ hp
  have h2 := h.zpos (h.cl _ _ hp)
  have h3 : c p / (1 + c (q :: p)) ≤ 1 := (div_le_one (by positivity)).2 (h.cle hQ hp)
  rw [zz_cons]
  exact mul_le_of_le_one_right h2.le h3

/-- `zz` is antitone along suffixes: if `h : VT Q L A c`, `hQ : Q ≠ 0`, `hl : l ∈ A` and `hp : p <:+ l`, then `zz c l ≤ zz c p`. This is `VT.zanti1` applied along the path from `p` to `l`. -/
theorem VT.zanti (h : VT Q L A c) (hQ : Q ≠ 0) {p l : List ℕ} (hl : l ∈ A) (hp : p <:+ l) :
    zz c l ≤ zz c p := by
  induction l with
  | nil => rw [List.suffix_nil.1 hp]
  | cons q l ih =>
    rcases List.suffix_cons_iff.1 hp with rfl | hp
    · exact le_rfl
    · exact (h.zanti1 hQ hl).trans (ih (h.cl _ _ hl) hp)

/-- For `h : VT Q L A c`, `hQ : Q ≠ 0` and `hp : p ∈ A`, `zz c p ≤ 1`. This is `VT.zanti` with the root `[]`, since `zz c [] = 1`. -/
theorem VT.zle (h : VT Q L A c) (hQ : Q ≠ 0) {p : List ℕ} (hp : p ∈ A) : zz c p ≤ 1 :=
  h.zanti hQ hp List.nil_suffix

/-- Depth against value, lower side. -/
theorem VT.fo (h : VT Q L A c) (hQ : Q ≠ 0) {p l : List ℕ} (hl : l ∈ A) (hp : p <:+ l) :
    ((l.length : ℝ) - p.length) * zz c l + zz c l * c l ≤ zz c p * c p := by
  induction l with
  | nil => rw [List.suffix_nil.1 hp]; simp
  | cons q l ih =>
    rcases List.suffix_cons_iff.1 hp with rfl | hp'
    · simp
    · have h1 := ih (h.cl _ _ hl) hp'
      have h2 := h.zstep hl
      have h3 := h.zanti1 hQ hl
      have h4 : (0 : ℝ) ≤ (l.length : ℝ) - p.length := by
        rw [sub_nonneg]; exact_mod_cast hp'.length_le
      have h5 := mul_le_mul_of_nonneg_left h3 h4
      rw [List.length_cons]; push_cast
      linarith

/-- Depth against value, upper side. -/
theorem VT.fo' (h : VT Q L A c) (hQ : Q ≠ 0) {p l : List ℕ} (hl : l ∈ A) (hp : p <:+ l) :
    zz c p * c p ≤ ((l.length : ℝ) - p.length) * zz c p + zz c l * c l := by
  induction l with
  | nil => rw [List.suffix_nil.1 hp]; simp
  | cons q l ih =>
    rcases List.suffix_cons_iff.1 hp with rfl | hp'
    · simp
    · have h1 := ih (h.cl _ _ hl) hp'
      have h2 := h.zstep hl
      have h3 := h.zanti hQ hl hp
      rw [List.length_cons]; push_cast
      linarith

/-- A non-leaf live node has a live child: if `h : VT Q L A c`, `hp : p ∈ A` and `hL : p ∉ L`, then `(kids A p).Nonempty`. If there were no child, `h.eq` would give `(c p)⁻¹ ^ Q = 0`, contradicting `1 ≤ c p`. -/
theorem VT.kids_ne (h : VT Q L A c) {p : List ℕ} (hp : p ∈ A) (hL : p ∉ L) :
    (kids A p).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  have h1 := h.eq p hp hL
  have h2 := h.one p hp
  rw [he, Finset.sum_empty] at h1
  have : (0 : ℝ) < (c p)⁻¹ ^ Q := by positivity
  linarith

/-- Below every live node there is a live leaf. -/
theorem VT.leaf (h : VT Q L A c) {p : List ℕ} (hp : p ∈ A) : ∃ l ∈ L, p <:+ l := by
  classical
  obtain ⟨l, hl, hm⟩ := (A.filter fun l => p <:+ l).exists_max_image List.length
    ⟨p, by simp [hp]⟩
  rw [Finset.mem_filter] at hl
  refine ⟨l, ?_, hl.2⟩
  by_contra hL
  obtain ⟨u, hu⟩ := h.kids_ne hl.1 hL
  obtain ⟨hu, q, rfl⟩ := mem_kids.1 hu
  have := hm _ (Finset.mem_filter.2 ⟨hu, hl.2.trans sfx_cons⟩)
  simp at this

/-- The fractional team at a non-leaf node is the sum over its live children: if `h : VT Q L A c`, `hp : p ∈ A` and `hL : p ∉ L`, then `∑ u ∈ kids A p, yy k Q c u = yy k Q c p`. This is `h.eq` rewritten with `zz_cons` for each child `q :: p`. -/
theorem VT.ysum (h : VT Q L A c) (k : ℕ) {p : List ℕ} (hp : p ∈ A) (hL : p ∉ L) :
    ∑ u ∈ kids A p, yy k Q c u = yy k Q c p := by
  have h1 := h.eq p hp hL
  have h2 := h.one p hp
  have : ∀ u ∈ kids A p, yy k Q c u = k * zz c p ^ Q * c p ^ Q * (1 + c u)⁻¹ ^ Q := by
    intro u hu
    obtain ⟨hu, q, rfl⟩ := mem_kids.1 hu
    simp only [yy, zz, mul_pow, div_eq_mul_inv]; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← h1, mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (by positivity), one_pow, mul_one]; rfl

/-! ## Raising the value of one node -/

/-- The gain is monotone under a longer edge. -/
theorem persp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (Q : ℕ) :
    a * (1 - (a / b) ^ Q) ≤ (1 + a) * (1 - ((1 + a) / (1 + b)) ^ Q) := by
  have hb : 0 < b := ha.trans_le hab
  have hr : a / b ≤ (1 + a) / (1 + b) := by
    rw [div_le_div_iff₀ hb (by positivity)]; nlinarith
  have h1 : a * (1 - a / b) ≤ (1 + a) * (1 - (1 + a) / (1 + b)) := by
    have e1 : a * (1 - a / b) = (b - a) * (a / b) := by field_simp
    have e2 : (1 + a) * (1 - (1 + a) / (1 + b)) = (b - a) * ((1 + a) / (1 + b)) := by
      field_simp; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hr (by linarith)
  have hs : (1 + a) / (1 + b) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  induction Q with
  | zero => simp
  | succ Q ih =>
    have h2 : 0 ≤ a * (1 - (a / b) ^ Q) :=
      mul_nonneg ha.le (sub_nonneg.2 (pow_le_one₀ (by positivity) (hr.trans hs)))
    have h3 := mul_le_mul hr ih h2 (by positivity)
    rw [pow_succ, pow_succ]
    nlinarith

/-- Every positive real has a positive `Q`-th root: for `hQ : Q ≠ 0` and `hS : 0 < S`, there exists `x : ℝ` with `0 < x` and `x ^ Q = S`. -/
theorem exists_root {Q : ℕ} (hQ : Q ≠ 0) {S : ℝ} (hS : 0 < S) : ∃ x : ℝ, 0 < x ∧ x ^ Q = S :=
  ⟨S ^ ((Q : ℝ)⁻¹), Real.rpow_pos_of_pos hS _, Real.rpow_inv_natCast_pow hS.le hQ⟩

/-- `c'` is `c` after the value of the node `p` went up. -/
structure Raised (Q : ℕ) (A : Finset (List ℕ)) (c c' : List ℕ → ℝ) (p : List ℕ) : Prop where
  off : ∀ w, ¬ w <:+ p → c' w = c w
  up : ∀ w, w <:+ p → c w ≤ c' w
  eq : ∀ q w, (q :: w) <:+ p → (c' w)⁻¹ ^ Q = ∑ u ∈ kids A w, (1 + c' u)⁻¹ ^ Q
  edge : ∀ q w, (q :: w) <:+ p → ∃ S : ℝ, 0 ≤ S ∧
    (c w / (1 + c (q :: w))) ^ Q + S * c w ^ Q = 1 ∧
    (c' w / (1 + c' (q :: w))) ^ Q + S * c' w ^ Q = 1
  gain : ∀ w, w <:+ p → zz c w ^ Q * zz c w * c w * (1 - (c w / c' w) ^ Q) ≤
    c [] * (1 - (c [] / c' []) ^ Q)

/-- Raising the value of one node: if `hQ : Q ≠ 0`, `h : VT Q L A c`, `p ∈ A` and `c p ≤ c1`, then there exists `c'` with `Raised Q A c c' p` and `c' p = c1`. The values off the suffixes of `p` are unchanged, the values on them do not decrease, and the `VT.eq` and edge relations hold for the suffixes of `p`. -/
theorem raise (hQ : Q ≠ 0) (h : VT Q L A c) (p : List ℕ) : p ∈ A → ∀ c1, c p ≤ c1 →
    ∃ c', Raised Q A c c' p ∧ c' p = c1 := by
  classical
  induction p with
  | nil =>
    intro _ c1 h1
    refine ⟨Function.update c [] c1, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp⟩
    · intro w hw
      have : w ≠ [] := fun e => hw (e ▸ List.suffix_rfl)
      simp [this]
    · intro w hw; rw [List.suffix_nil.1 hw]; simpa using h1
    · intro q w hw; simp at hw
    · intro q w hw; simp at hw
    · intro w hw; rw [List.suffix_nil.1 hw]; simp [zz]
  | cons q p ih =>
    intro hu c1 h1
    have hp := h.cl _ _ hu
    have hcu := h.one _ hu
    have hcp := h.one _ hp
    set S := ∑ u ∈ (kids A p).erase (q :: p), (1 + c u)⁻¹ ^ Q with hS
    have hmem : q :: p ∈ kids A p := mem_kids.2 ⟨hu, q, rfl⟩
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun u hu => by
      have := h.one _ (mem_kids.1 (Finset.mem_of_mem_erase hu)).1
      positivity
    have e1 : (c p)⁻¹ ^ Q = (1 + c (q :: p))⁻¹ ^ Q + S := by
      rw [h.eq p hp (h.lk _ _ hu), ← Finset.add_sum_erase _ _ hmem]
    have hc1 : 0 < c1 := by linarith
    obtain ⟨x, hx, hxe⟩ := exists_root hQ (S := (1 + c1)⁻¹ ^ Q + S) (by positivity)
    have hle : c p ≤ x⁻¹ := by
      have h2 : x ^ Q ≤ (c p)⁻¹ ^ Q := by
        rw [hxe, e1]; gcongr
      have h3 := le_of_pow_le_pow_left₀ hQ (by positivity) h2
      have := inv_anti₀ hx h3
      rwa [inv_inv] at this
    obtain ⟨c', hr, hc'⟩ := ih hp x⁻¹ hle
    have hnot : ∀ w, w <:+ p → w ≠ q :: p := fun w hw e => not_cons_suffix q p (e ▸ hw)
    have hsame : ∀ w, w <:+ p → Function.update c' (q :: p) c1 w = c' w := fun w hw => by
      simp [hnot w hw]
    have hkid : ∀ u ∈ (kids A p).erase (q :: p), Function.update c' (q :: p) c1 u = c u := by
      intro u hu
      rw [Finset.mem_erase, mem_kids] at hu
      obtain ⟨h1, h2, q', rfl⟩ := hu
      rw [Function.update_of_ne h1, hr.off _ (not_cons_suffix q' p)]
    refine ⟨Function.update c' (q :: p) c1, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp⟩
    · intro w hw
      have h2 : w ≠ q :: p := fun e => hw (e ▸ List.suffix_rfl)
      rw [Function.update_of_ne h2]
      exact hr.off w fun h => hw (h.trans sfx_cons)
    · intro w hw
      rcases List.suffix_cons_iff.1 hw with rfl | hw
      · simpa using h1
      · rw [hsame w hw]; exact hr.up w hw
    · intro q' w hw
      rcases List.suffix_cons_iff.1 hw with he | hw
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [hsame w List.suffix_rfl, hc', inv_inv, hxe, ← Finset.add_sum_erase _ _ hmem,
          Function.update_self, Finset.sum_congr rfl fun u hu => by rw [hkid u hu]]
      · rw [hsame w (sfx_cons.trans hw), hr.eq q' w hw]
        refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨-, q2, rfl⟩ := mem_kids.1 hu
        rw [Function.update_of_ne]
        intro e
        have h2 := hw.length_le
        obtain ⟨-, rfl⟩ := List.cons.inj e
        simp at h2
    · intro q' w hw
      rcases List.suffix_cons_iff.1 hw with he | hw
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        refine ⟨S, hS0, ?_, ?_⟩
        · have : c w ^ Q * (c w)⁻¹ ^ Q = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
          rw [div_eq_mul_inv, mul_pow]; linear_combination this - c w ^ Q * e1
        · rw [hsame w List.suffix_rfl, hc', Function.update_self]
          have : x⁻¹ ^ Q * x ^ Q = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hx.ne', one_pow]
          rw [div_eq_mul_inv, mul_pow]; linear_combination this - x⁻¹ ^ Q * hxe
      · rw [hsame w (sfx_cons.trans hw), hsame _ hw]; exact hr.edge q' w hw
    · have hnil : Function.update c' (q :: p) c1 [] = c' [] := hsame _ List.nil_suffix
      intro w hw
      rw [hnil]
      rcases List.suffix_cons_iff.1 hw with rfl | hw
      · refine le_trans ?_ (hr.gain p List.suffix_rfl)
        rw [Function.update_self, hc']
        have hz := h.zpos hp
        have e3 : (c p / x⁻¹) ^ Q = 1 - (c p / (1 + c (q :: p))) ^ Q *
            (1 - ((1 + c (q :: p)) / (1 + c1)) ^ Q) := by
          have h2 : c p ^ Q * (c p)⁻¹ ^ Q = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
          have h3 : (1 + c (q :: p))⁻¹ ^ Q * (1 + c (q :: p)) ^ Q = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
          rw [div_inv_eq_mul, mul_pow, hxe, div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow]
          linear_combination h2 - c p ^ Q * e1 - (c p ^ Q * (1 + c1)⁻¹ ^ Q) * h3
        rw [e3]
        have h4 := persp (by linarith : 0 < c (q :: p)) h1 Q
        have h5 : zz c (q :: p) = zz c p * (c p / (1 + c (q :: p))) := rfl
        set β := c p / (1 + c (q :: p)) with hβ
        have hβ0 : 0 < β := by positivity
        have h6 : β * (1 + c (q :: p)) = c p := by rw [hβ]; field_simp
        calc zz c (q :: p) ^ Q * zz c (q :: p) * c (q :: p) * (1 - (c (q :: p) / c1) ^ Q)
            = zz c p ^ Q * β ^ Q * zz c p * β *
              (c (q :: p) * (1 - (c (q :: p) / c1) ^ Q)) := by rw [h5, mul_pow]; ring
          _ ≤ zz c p ^ Q * β ^ Q * zz c p * β * ((1 + c (q :: p)) *
              (1 - ((1 + c (q :: p)) / (1 + c1)) ^ Q)) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = zz c p ^ Q * zz c p * (β * (1 + c (q :: p))) * (β ^ Q *
              (1 - ((1 + c (q :: p)) / (1 + c1)) ^ Q)) := by ring
          _ = _ := by rw [h6]; ring
      · rw [hsame w hw]; exact hr.gain w hw

end

section
variable {Q k : ℕ} {L A : Finset (List ℕ)} {c c' : List ℕ → ℝ} {p : List ℕ}

/-- A raised value is still at least `1`: if `hr : Raised Q A c c' p`, `h : VT Q L A c` and `hw : w ∈ A`, then `1 ≤ c' w`. Off the suffixes of `p`, `c' w = c w`; on them, `c w ≤ c' w`, and `h.one` gives `1 ≤ c w`. -/
theorem Raised.one (hr : Raised Q A c c' p) (h : VT Q L A c) {w : List ℕ} (hw : w ∈ A) :
    1 ≤ c' w := by
  by_cases hs : w <:+ p
  · exact (h.one w hw).trans (hr.up w hs)
  · rw [hr.off w hs]; exact h.one w hw

/-- For `hr : Raised Q A c c' p`, `h : VT Q L A c` and `hw : w ∈ A`, the raised fractional-team factor is positive: `0 < zz c' w`. This is the same induction as `VT.zpos`, using `Raised.one` in place of `h.one`. -/
theorem Raised.zpos (hr : Raised Q A c c' p) (h : VT Q L A c) {w : List ℕ} (hw : w ∈ A) :
    0 < zz c' w := by
  induction w with
  | nil => simp [zz]
  | cons q w ih =>
    have h1 := hr.one h hw
    have h2 := hr.one h (h.cl _ _ hw)
    have := ih (h.cl _ _ hw)
    rw [zz_cons]; positivity

/-- On the raised path `z c` goes up. -/
theorem Raised.gup (hr : Raised Q A c c' p) (h : VT Q L A c) (hp : p ∈ A) {w : List ℕ}
    (hw : w <:+ p) : zz c w * c w ≤ zz c' w * c' w := by
  induction w with
  | nil => simpa [zz] using hr.up [] hw
  | cons q w ih =>
    have h1 := ih (sfx_cons.trans hw)
    have hA := h.sfx hp hw
    have h2 := h.one _ hA
    have h3 := hr.up _ hw
    have h4 := h.one _ (h.cl _ _ hA)
    have h5 := h.zpos (h.cl _ _ hA)
    have h6 : c (q :: w) / (1 + c (q :: w)) ≤ c' (q :: w) / (1 + c' (q :: w)) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have e : ∀ d : List ℕ → ℝ, zz d (q :: w) * d (q :: w) =
        zz d w * d w * (d (q :: w) / (1 + d (q :: w))) := fun d => by rw [zz_cons]; ring
    rw [e, e]
    exact mul_le_mul h1 h6 (by positivity) (le_trans (by positivity) h1)

/-- Off the raised path the fractional team goes up. -/
theorem Raised.zoff (hr : Raised Q A c c' p) (h : VT Q L A c) (hp : p ∈ A) {w : List ℕ}
    (hw : w ∈ A) (hs : ¬ w <:+ p) : zz c w ≤ zz c' w := by
  induction w with
  | nil => exact absurd List.nil_suffix hs
  | cons q w ih =>
    have hA := h.cl _ _ hw
    have h2 := h.one _ hw
    have e : ∀ d : List ℕ → ℝ, zz d (q :: w) = zz d w * d w * (1 / (1 + d (q :: w))) :=
      fun d => by rw [zz_cons]; ring
    rw [e, e, hr.off _ hs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases h3 : w <:+ p
    · exact hr.gup h hp h3
    · rw [hr.off _ h3]
      have := h.one _ hA
      exact mul_le_mul_of_nonneg_right (ih hA h3) (by positivity)

/-- One edge of the raised path. -/
theorem Raised.step (hr : Raised Q A c c' p) (h : VT Q L A c) (hp : p ∈ A) (hQ : Q ≠ 0) {q : ℕ}
    {w : List ℕ} (hw : (q :: w) <:+ p) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ zz c' (q :: w) = zz c' w * r ∧
      yy k Q c (q :: w) - yy k Q c' (q :: w) = r ^ Q * (yy k Q c w - yy k Q c' w) +
        (1 - r ^ Q) * (yy k Q c w * (1 - (c w / c' w) ^ Q)) := by
  have hA := h.sfx hp hw
  have h1 := hr.one h hA
  have h2 := hr.one h (h.cl _ _ hA)
  have h3 := h.one _ (h.cl _ _ hA)
  obtain ⟨S, hS, e1, e2⟩ := hr.edge q w hw
  refine ⟨c' w / (1 + c' (q :: w)), by positivity, ?_, zz_cons _ _ _, ?_⟩
  · refine le_of_pow_le_pow_left₀ hQ zero_le_one ?_
    rw [one_pow]
    have : 0 ≤ S * c' w ^ Q := by positivity
    linarith
  · simp only [yy, zz_cons, mul_pow]
    have e3 : (c w / c' w) ^ Q * c' w ^ Q = c w ^ Q := by
      rw [← mul_pow, div_mul_cancel₀ _ (by positivity)]
    linear_combination (k * zz c w ^ Q) * e1 - (k * zz c w ^ Q) * (c w / c' w) ^ Q * e2 +
      (k * zz c w ^ Q) * S * e3

/-- On the raised path, `zz` for `c'` is still at most `1`: if `hr : Raised Q A c c' p`, `h : VT Q L A c`, `hp : p ∈ A`, `hQ : Q ≠ 0` and `hw : w <:+ p`, then `zz c' w ≤ 1`. This follows from `Raised.step` along the path from `[]` to `w`, each step multiplying by a factor `r ≤ 1`. -/
theorem Raised.zle (hr : Raised Q A c c' p) (h : VT Q L A c) (hp : p ∈ A) (hQ : Q ≠ 0)
    {w : List ℕ} (hw : w <:+ p) : zz c' w ≤ 1 := by
  induction w with
  | nil => simp [zz]
  | cons q w ih =>
    obtain ⟨r, h0, h1, h2, -⟩ := hr.step (k := 0) h hp hQ hw
    rw [h2]
    exact (mul_le_of_le_one_left h0.le (ih (sfx_cons.trans hw))).trans h1

/-- On the raised path the ratio of old to new values is at most `1` to the power `Q`: if `hr : Raised Q A c c' p`, `h : VT Q L A c`, `hp : p ∈ A` and `hw : w <:+ p`, then `0 ≤ 1 - (c w / c' w) ^ Q`. This uses `hr.up w hw`, i.e. `c w ≤ c' w`, and `1 ≤ c w`. -/
theorem ratio_le (hr : Raised Q A c c' p) (h : VT Q L A c) (hp : p ∈ A) {w : List ℕ}
    (hw : w <:+ p) : 0 ≤ 1 - (c w / c' w) ^ Q := by
  have h1 := h.one _ (h.sfx hp hw)
  have h2 := hr.up w hw
  exact sub_nonneg.2 (pow_le_one₀ (div_nonneg (by linarith) (by linarith))
    ((div_le_one (by linarith)).2 h2))

/-- On the raised path the fractional team goes down. -/
theorem Raised.ydown (hr : Raised Q A c c' p) (h : VT Q L A c) (hp : p ∈ A) (hQ : Q ≠ 0)
    {w : List ℕ} (hw : w <:+ p) : yy k Q c' w ≤ yy k Q c w := by
  induction w with
  | nil => simp [yy, zz]
  | cons q w ih =>
    obtain ⟨r, h0, h1, -, h3⟩ := hr.step (k := k) h hp hQ hw
    have h4 := ih (sfx_cons.trans hw)
    have h5 := ratio_le hr h hp (sfx_cons.trans hw)
    have h6 : 0 ≤ yy k Q c w := by
      have := h.zpos (h.cl _ _ (h.sfx hp hw)); unfold yy; positivity
    have h7 : 0 ≤ 1 - r ^ Q := sub_nonneg.2 (pow_le_one₀ h0.le h1)
    have h8 : 0 ≤ r ^ Q * (yy k Q c w - yy k Q c' w) := mul_nonneg (by positivity) (by linarith)
    have h9 := mul_nonneg h7 (mul_nonneg h6 h5)
    linarith

/-- The gain of a raise, times `k`. -/
noncomputable def gn (k Q : ℕ) (c c' : List ℕ → ℝ) : ℝ := k * (c [] * (1 - (c [] / c' []) ^ Q))

/-- For `hr : Raised Q A c c' p` and `w <:+ p`, the gain of the raise at `w`, `yy k Q c w * (1 - (c w / c' w) ^ Q) * (zz c w * c w)`, is at most `gn k Q c c'`, the gain at the root `[]` times `k`. This follows from the `Raised.gain` field of `hr`, scaled by `k`. -/
theorem Raised.gain' (hr : Raised Q A c c' p) {w : List ℕ} (hw : w <:+ p) :
    yy k Q c w * (1 - (c w / c' w) ^ Q) * (zz c w * c w) ≤ gn k Q c c' := by
  have h1 := mul_le_mul_of_nonneg_left (hr.gain w hw) (Nat.cast_nonneg (α := ℝ) k)
  unfold yy gn
  linarith

/-- For `hr : Raised Q A c c' p` and a weighted tree `h : VT Q L A c`, the gain `gn k Q c c'` is at most `Q * k * (c' [] - c [])`: the root value can rise by only so much for a given gain, using the root bound `VT.one` and the monotonicity `Raised.up`. -/
theorem Raised.gn_le (hr : Raised Q A c c' p) (h : VT Q L A c) :
    gn k Q c c' ≤ Q * k * (c' [] - c []) := by
  have h1 := h.one _ h.root
  have h2 := hr.up [] List.nil_suffix
  have h3 : (0 : ℝ) < c' [] := by linarith
  have h4 := one_add_mul_le_pow (a := c [] / c' [] - 1)
    (by have : 0 ≤ c [] / c' [] := by positivity
        linarith) Q
  rw [add_sub_cancel] at h4
  have h5 : c [] * (1 - (c [] / c' []) ^ Q) ≤ Q * (c' [] - c []) := by
    calc c [] * (1 - (c [] / c' []) ^ Q) ≤ c [] * (Q * (1 - c [] / c' [])) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Q * ((c' [] - c []) * (c [] / c' [])) := by field_simp
      _ ≤ Q * ((c' [] - c []) * 1) := by
          have := (div_le_one h3).2 h2
          gcongr
      _ = _ := by ring
  unfold gn
  have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) k)
  linarith

open Classical in
/-- **The movement of the fractional team on the raised path.** -/
theorem Raised.drop (hr : Raised Q A c c' p) (h : VT Q L A c) (hp : p ∈ A) (hQ : Q ≠ 0)
    (hz : 1 / 2 ≤ zz c p) (hz' : 1 / 2 ≤ zz c' p) :
    ∑ w ∈ (A.erase []).filter (· <:+ p), (yy k Q c w - yy k Q c' w) ≤ 2 * Q * gn k Q c c' := by
  have hX : 0 ≤ gn k Q c c' :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith [h.one _ h.root])
      (ratio_le hr h hp List.nil_suffix))
  have key : ∀ u, u <:+ p → ∑ w ∈ (A.erase []).filter (· <:+ u), (yy k Q c w - yy k Q c' w) +
      (yy k Q c u - yy k Q c' u) * ((p.length : ℝ) - u.length) ≤
      2 * Q * gn k Q c c' * ((zz c' u)⁻¹ - 1) := by
    intro u
    induction u with
    | nil =>
      intro _
      have : (A.erase []).filter (· <:+ []) = ∅ := by
        ext w; simp +contextual [List.suffix_nil]
      rw [this]; simp [yy, zz]
    | cons q w ih =>
      intro hu
      have hw := sfx_cons.trans hu
      have hA := h.sfx hp hu
      have hwA := h.cl _ _ hA
      have h1 := ih hw
      have hset : (A.erase []).filter (· <:+ q :: w) =
          insert (q :: w) ((A.erase []).filter (· <:+ w)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, List.suffix_cons_iff]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inl h2
          · exact Or.inr ⟨h1, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨⟨by simp, hA⟩, Or.inl rfl⟩
          · exact ⟨h1, Or.inr h2⟩
      rw [hset, Finset.sum_insert (by
        rw [Finset.mem_filter]; exact fun h => not_cons_suffix q w h.2)]
      obtain ⟨r, h0, h2, h3, h4⟩ := hr.step (k := k) h hp hQ hu
      set e := yy k Q c w - yy k Q c' w with he
      set eu := yy k Q c (q :: w) - yy k Q c' (q :: w) with heu
      have he0 : 0 ≤ e := sub_nonneg.2 (hr.ydown h hp hQ hw)
      have hd : (1 : ℝ) ≤ (p.length : ℝ) - w.length := by
        have := hu.length_le
        rw [List.length_cons] at this
        rw [le_sub_iff_add_le]; exact_mod_cast (by omega : 1 + w.length ≤ p.length)
      set d := (p.length : ℝ) - w.length with hdd
      have hzw := h.zpos hwA
      have hcw := h.one _ hwA
      have h5 : d ≤ 2 * (zz c w * c w) := by
        have h6 := h.fo hQ hp hw
        have h7 : 0 ≤ zz c p * c p := by have := h.one _ hp; positivity
        have h8 := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ d)
        linarith
      have h6 := hr.gain' (k := k) hw
      set Y := yy k Q c w * (1 - (c w / c' w) ^ Q) with hY
      have hY0 : 0 ≤ Y := mul_nonneg (by unfold yy; positivity) (ratio_le hr h hp hw)
      have h7 : Y * d ≤ 2 * gn k Q c c' := by
        have := mul_le_mul_of_nonneg_left h5 hY0
        linarith
      have hrQ : r ^ Q ≤ 1 := pow_le_one₀ h0.le h2
      have h8 : 1 - r ^ Q ≤ Q * (1 - r) := by
        have := one_add_mul_le_pow (a := r - 1) (by linarith) Q
        rw [add_sub_cancel] at this
        linarith
      have h9 : (1 - r) ≤ (zz c' (q :: w))⁻¹ - (zz c' w)⁻¹ := by
        have z0 := hr.zpos h hwA
        have z1 : 1 ≤ (zz c' w)⁻¹ := (one_le_inv₀ z0).2 (hr.zle h hp hQ hw)
        have z2 : 1 ≤ r⁻¹ := (one_le_inv₀ h0).2 h2
        have z3 : 1 - r ≤ r⁻¹ - 1 := by
          have : r⁻¹ - 1 - (1 - r) = r⁻¹ * (1 - r) ^ 2 := by field_simp
          nlinarith [mul_nonneg (inv_nonneg.2 h0.le) (sq_nonneg (1 - r))]
        rw [h3, mul_inv]
        nlinarith
      have h10 : eu * d ≤ e * d + 2 * Q * gn k Q c c' * ((zz c' (q :: w))⁻¹ - (zz c' w)⁻¹) := by
        rw [h4]
        have a1 : r ^ Q * e * d ≤ 1 * e * d := by gcongr
        have a2 : (1 - r ^ Q) * (Y * d) ≤ (Q * (1 - r)) * (2 * gn k Q c c') :=
          mul_le_mul h8 h7 (by positivity) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        have a3 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 2 * Q * gn k Q c c')
        nlinarith
      have h11 : eu * ((p.length : ℝ) - (q :: w).length) = eu * d - eu := by
        rw [List.length_cons, hdd]; push_cast; ring
      rw [h11]
      linarith
  have h1 := key p List.suffix_rfl
  rw [sub_self, mul_zero, add_zero] at h1
  refine h1.trans ?_
  have h2 : (zz c' p)⁻¹ ≤ 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hz'
    simpa using this
  have h3 : 0 ≤ 2 * Q * gn k Q c c' := by positivity
  nlinarith

/-! ## Distances -/

/-- A walk of `n` steps joins `a` and `b`. -/
def Near (a b : List ℕ) (n : ℕ) : Prop :=
  ∃ g, g <:+ a ∧ g <:+ b ∧ a.length + b.length ≤ n + 2 * g.length

/-- Every pair of nodes `a b` is `Near` for some `n`: take the common suffix `[]` and `n = a.length + b.length`, which satisfies the length bound in `Near` with equality up to the term `2 * [].length`. -/
theorem near_ex (a b : List ℕ) : ∃ n, Near a b n :=
  ⟨a.length + b.length, [], List.nil_suffix, List.nil_suffix, by simp⟩

open Classical in
/-- The distance of two nodes. -/
noncomputable def dst (a b : List ℕ) : ℕ := Nat.find (near_ex a b)

/-- The distance `dst a b`, defined as the least `n` for which `Near a b n` holds, is itself witnessed: `Near a b (dst a b)`. This is the minimality specification of `Nat.find` for `near_ex`. -/
theorem dst_near (a b : List ℕ) : Near a b (dst a b) := by
  classical exact Nat.find_spec (near_ex a b)

/-- If `h : Near a b n`, then `dst a b ≤ n`: the distance is the least such `n`. This is `Nat.find_min'` for `near_ex` applied to `h`. -/
theorem dst_le {a b : List ℕ} {n : ℕ} (h : Near a b n) : dst a b ≤ n := by
  classical exact Nat.find_min' (near_ex a b) h

/-- The distance from a node `a` to itself is `0`: `a` is a common suffix of itself, so `Near a a 0` holds and `dst_le` forces `dst a a ≤ 0`. -/
theorem dst_self (a : List ℕ) : dst a a = 0 :=
  Nat.le_zero.1 (dst_le ⟨a, List.suffix_rfl, List.suffix_rfl, by omega⟩)

/-- If `h : a ≠ b`, then `1 ≤ dst a b`: distance `0` would give a common suffix `g` with `g.length = a.length = b.length`, forcing `a = b = g` by `List.suffix` equality, contradicting `h`. -/
theorem dst_pos {a b : List ℕ} (h : a ≠ b) : 1 ≤ dst a b := by
  by_contra h0
  obtain ⟨g, h1, h2, h3⟩ := dst_near a b
  have h4 := h1.length_le
  have h5 := h2.length_le
  exact h ((h1.eq_of_length (by omega)).symm.trans (h2.eq_of_length (by omega)))

/-- The distance satisfies the triangle inequality: `dst a c ≤ dst a b + dst b c`. The common suffixes witnessing `dst_near a b` and `dst_near b c` are comparable, so one of them is a common suffix of `a` and `c`, and `dst_le` gives the bound. -/
theorem dst_tri (a b c : List ℕ) : dst a c ≤ dst a b + dst b c := by
  obtain ⟨g, h1, h2, h3⟩ := dst_near a b
  obtain ⟨g', h1', h2', h3'⟩ := dst_near b c
  have l1 := h2.length_le
  have l2 := h1'.length_le
  rcases List.suffix_or_suffix_of_suffix h2 h1' with h | h
  · exact dst_le ⟨g, h1, h.trans h2', by omega⟩
  · exact dst_le ⟨g', h.trans h1, h2', by omega⟩

/-- One step towards the target. -/
theorem dst_up {q : ℕ} {t v : List ℕ} (h : ¬ (q :: t) <:+ v) : dst t v + 1 ≤ dst (q :: t) v := by
  obtain ⟨g, h1, h2, h3⟩ := dst_near (q :: t) v
  rcases List.suffix_cons_iff.1 h1 with rfl | h1
  · exact absurd h2 h
  · rw [List.length_cons] at h3
    have := h1.length_le
    have := h2.length_le
    have : dst t v ≤ dst (q :: t) v - 1 := dst_le ⟨g, h1, h2, by omega⟩
    omega

/-- Stepping down towards the target strictly decreases the distance: if `h : (q :: p) <:+ v`, then `dst (q :: p) v + 1 ≤ dst p v`. The node `q :: p` itself is a common suffix of `q :: p` and `v`, so `dst_le` bounds `dst (q :: p) v` by `dst p v - 1`. -/
theorem dst_dn {q : ℕ} {p v : List ℕ} (h : (q :: p) <:+ v) : dst (q :: p) v + 1 ≤ dst p v := by
  obtain ⟨g, h1, h2, h3⟩ := dst_near p v
  have l1 := h1.length_le
  have l2 := h.length_le
  rw [List.length_cons] at l2
  have : dst (q :: p) v ≤ dst p v - 1 :=
    dst_le ⟨q :: p, List.suffix_rfl, h, by rw [List.length_cons]; omega⟩
  omega

open Classical in
/-- For a weighted tree `h : VT Q L A c`, `hl : l ∈ A` and `hv : v <:+ l`, the number of nodes strictly below `v` and on the path to `l` — the elements of `(A.erase []).filter fun w => SB v w ∧ w <:+ l` — is exactly `l.length - v.length`, one for each step from `v` up to `l`. -/
theorem card_between (h : VT Q L A c) {v l : List ℕ} (hl : l ∈ A) (hv : v <:+ l) :
    ((A.erase []).filter fun w => SB v w ∧ w <:+ l).card = l.length - v.length := by
  induction l with
  | nil =>
    have : (A.erase []).filter (fun w => SB v w ∧ w <:+ []) = ∅ := by
      ext w; simp +contextual [List.suffix_nil]
    rw [this]; simp
  | cons q l ih =>
    rcases List.suffix_cons_iff.1 hv with rfl | hv'
    · rw [Nat.sub_self, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro w - ⟨h1, h2⟩
      exact h1.2 (suffix_antisymm h1.1 h2)
    · have hset : (A.erase []).filter (fun w => SB v w ∧ w <:+ q :: l) =
          insert (q :: l) ((A.erase []).filter fun w => SB v w ∧ w <:+ l) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, List.suffix_cons_iff]
        constructor
        · rintro ⟨h1, h2, h3 | h3⟩
          · exact Or.inl h3
          · exact Or.inr ⟨h1, h2, h3⟩
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨⟨by simp, hl⟩, SB.sfx_trans hv' SB.cons, Or.inl rfl⟩
          · exact ⟨h1, h2, Or.inr h3⟩
      rw [hset, Finset.card_insert_of_notMem (by
        rw [Finset.mem_filter]; exact fun h => not_cons_suffix q l h.2.2), ih (h.cl _ _ hl) hv']
      have := hv'.length_le
      rw [List.length_cons]; omega

/-! ## The repair rule -/

/-- **Repair**: from an overloaded leaf `l` go up to the first node `v` that is not overloaded and
down through underloaded nodes to a leaf `l'`. -/
theorem repair (h : VT Q L A c) (x : List ℕ → ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (h0 : (x [] : ℝ) = k)
    (hx : ∀ p ∈ A, p ∉ L → ∑ u ∈ kids A p, x u = x p) {l : List ℕ} (hl : l ∈ A)
    (hov : yy k Q c l + 1 + θ ≤ x l) : ∃ v l', SB v l ∧ l' ∈ L ∧ v <:+ l' ∧
      (∀ w, SB v w → w <:+ l → yy k Q c w + 1 + θ ≤ x w) ∧
      (∀ w, SB v w → w <:+ l' → (x w : ℝ) < yy k Q c w) ∧
      ∀ w, SB v w → w <:+ l → ¬ w <:+ l' := by
  classical
  have up : ∀ l, l ∈ A → yy k Q c l + 1 + θ ≤ x l → ∃ v, SB v l ∧ (x v : ℝ) < yy k Q c v + 1 + θ ∧
      ∀ w, SB v w → w <:+ l → yy k Q c w + 1 + θ ≤ x w := by
    intro l
    induction l with
    | nil => intro _ h1; exfalso; rw [h0] at h1; simp [yy, zz] at h1; linarith
    | cons q p ih =>
      intro hl h1
      by_cases h2 : (x p : ℝ) < yy k Q c p + 1 + θ
      · refine ⟨p, SB.cons, h2, fun w hw hw' => ?_⟩
        rcases List.suffix_cons_iff.1 hw' with rfl | h3
        · exact h1
        · exact absurd (suffix_antisymm hw.1 h3) hw.2
      · obtain ⟨v, h3, h4, h5⟩ := ih (h.cl _ _ hl) (not_lt.1 h2)
        refine ⟨v, h3.trans_sfx sfx_cons, h4, fun w hw hw' => ?_⟩
        rcases List.suffix_cons_iff.1 hw' with rfl | h6
        · exact h1
        · exact h5 w hw h6
  obtain ⟨v, h1, h2, h3⟩ := up l hl hov
  obtain ⟨q, hq⟩ := suffix_strict h1.1 h1.2
  have hqA := h.sfx hl hq
  have hvA := h.cl _ _ hqA
  have sums : ∀ p ∈ A, p ∉ L → ∑ u ∈ kids A p, ((x u : ℝ) - yy k Q c u) = x p - yy k Q c p := by
    intro p hp hpL
    rw [Finset.sum_sub_distrib, h.ysum k hp hpL, ← hx p hp hpL]; push_cast; rfl
  have h4 := sums v hvA (h.lk _ _ hqA)
  have hmem : q :: v ∈ kids A v := mem_kids.2 ⟨hqA, q, rfl⟩
  rw [← Finset.add_sum_erase _ _ hmem] at h4
  have h5 := h3 _ SB.cons hq
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ (kids A v).erase (q :: v), (x u : ℝ) - yy k Q c u < 0 := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonneg hcon
    linarith
  rw [Finset.mem_erase, mem_kids] at hu
  obtain ⟨hne, huA, q', rfl⟩ := hu
  obtain ⟨m, hm, hmax⟩ := (A.filter fun m => (q' :: v) <:+ m ∧ ∀ w, (q' :: v) <:+ w → w <:+ m →
      (x w : ℝ) < yy k Q c w).exists_max_image List.length ⟨q' :: v, by
        rw [Finset.mem_filter]
        refine ⟨huA, List.suffix_rfl, fun w a b => ?_⟩
        rw [← suffix_antisymm a b]; linarith⟩
  rw [Finset.mem_filter] at hm
  obtain ⟨hmA, hum, hmw⟩ := hm
  have hmL : m ∈ L := by
    by_contra hmL
    have h6 := sums m hmA hmL
    have h7 := hmw m hum List.suffix_rfl
    obtain ⟨u, hu, hux'⟩ : ∃ u ∈ kids A m, (x u : ℝ) - yy k Q c u < 0 := by
      by_contra hcon
      push Not at hcon
      have := Finset.sum_nonneg hcon
      linarith
    obtain ⟨huA, q2, rfl⟩ := mem_kids.1 hu
    have := hmax (q2 :: m) (by
      rw [Finset.mem_filter]
      refine ⟨huA, hum.trans sfx_cons, fun w a b => ?_⟩
      rcases List.suffix_cons_iff.1 b with rfl | b
      · linarith
      · exact hmw w a b)
    simp at this
  have below : ∀ {q w m}, SB v w → w <:+ m → (q :: v) <:+ m → (q :: v) <:+ w := by
    intro q w m a b d
    refine List.suffix_of_suffix_length_le d b ?_
    have := a.lt
    rw [List.length_cons]; omega
  refine ⟨v, m, h1, hmL, sfx_cons.trans hum, h3, fun w a b => hmw w (below a b hum) b,
    fun w a b d => hne ?_⟩
  exact suffix_unique (below a d hum) (below a b hq) (by simp)

end

/-! ## The state of the team -/

/-- **The state of the team**, which every robot computes from the shared history: the visited
nodes `vis`, the nodes `kn` whose child ports `cs` are known, the positions `pos` of the robots
(named by their labels), the number `tm` of moves (activations), the leaves `L` and the nodes `A` of the
weighted tree with its values `c`, and the target leaf `tgt` of every robot. -/
structure St where
  /-- the visited nodes -/
  vis : Finset (List ℕ)
  /-- the nodes whose child ports are known -/
  kn : Finset (List ℕ)
  /-- the known child ports -/
  cs : List ℕ → Finset ℕ
  /-- the positions -/
  pos : ℕ → List ℕ
  /-- the number of moves -/
  tm : ℕ
  /-- the live leaves -/
  L : Finset (List ℕ)
  /-- the live nodes -/
  A : Finset (List ℕ)
  /-- the targets -/
  tgt : ℕ → List ℕ
  /-- the values of the live nodes -/
  c : List ℕ → ℝ

/-- The initial state: every robot at the root, which is the only leaf. -/
noncomputable def St.init : St where
  vis := {[]}
  kn := ∅
  cs := fun _ => ∅
  pos := fun _ => []
  tm := 0
  L := {[]}
  A := {[]}
  tgt := fun _ => []
  c := fun _ => 1

/-- The exponent `Q`, of the order of `log k`. -/
def qq (k : ℕ) : ℕ := 4 * Nat.log2 k + 20

/-- The exponent `qq k = 4 * Nat.log2 k + 20` is never `0`, since the constant term `20` makes it positive for every `k`. -/
theorem qq_ne (k : ℕ) : qq k ≠ 0 := by unfold qq; omega

/-- For every `k`, `k < 2 ^ (Nat.log2 k + 1)`: the next power of two above `Nat.log2 k` exceeds `k`, by `Nat.lt_pow_succ_log_self`. -/
theorem lt_two_pow_log2 (k : ℕ) : k < 2 ^ (Nat.log2 k + 1) := by
  rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) k

theorem qq_two (k : ℕ) : (48 * k : ℝ) ≤ 2 ^ qq k := by
  have h1 := lt_two_pow_log2 k
  have h2 : 48 * k ≤ 2 ^ qq k := by
    calc 48 * k ≤ 2 ^ 6 * 2 ^ (Nat.log2 k + 1) := by omega
      _ = 2 ^ (Nat.log2 k + 7) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by unfold qq; omega)
  exact_mod_cast h2

theorem qq_root (k : ℕ) : (k : ℝ) ≤ (6 / 5) ^ qq k := by
  have h1 : (k : ℝ) ≤ 2 ^ (Nat.log2 k + 1) := by exact_mod_cast (lt_two_pow_log2 k).le
  calc (k : ℝ) ≤ 2 ^ (Nat.log2 k + 1) := h1
    _ ≤ ((6 / 5) ^ 4) ^ (Nat.log2 k + 1) := by gcongr; norm_num
    _ = (6 / 5) ^ (4 * (Nat.log2 k + 1)) := by rw [← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold qq; omega)

open Classical in
/-- The number of the robots with target at or below `w`. -/
noncomputable def xc (K : Finset ℕ) (g : ℕ → List ℕ) (w : List ℕ) : ℕ :=
  (K.filter fun i => w <:+ g i).card

open Classical in
/-- The number of the robots strictly below `v`. -/
noncomputable def dp (K : Finset ℕ) (pos : ℕ → List ℕ) (v : List ℕ) : ℕ :=
  (K.filter fun i => SB v (pos i)).card

/-- The fractional team. -/
noncomputable abbrev yK (K : Finset ℕ) (c : List ℕ → ℝ) (w : List ℕ) : ℝ :=
  yy K.card (qq K.card) c w

/-- **The potential** of the difference between the team and the fractional team. -/
noncomputable def pot (K : Finset ℕ) (A : Finset (List ℕ)) (c : List ℕ → ℝ) (g : ℕ → List ℕ) : ℝ :=
  ∑ w ∈ A.erase [], max 0 ((xc K g w : ℝ) - yK K c w - 15 / 16)

open Classical in
/-- The walking budget of a robot at `p` with target `t`. -/
noncomputable def ec (kn : Finset (List ℕ)) (p t : List ℕ) : ℕ :=
  if SB t p then p.length - t.length else 2 * dst p t + if t ∈ kn then 0 else 1

/-- **The invariant of the run.** It speaks only of what the team knows. -/
structure SInv (K : Finset ℕ) (s : St) : Prop where
  root : [] ∈ s.vis
  knvis : s.kn ⊆ s.vis
  par : ∀ q p, q :: p ∈ s.vis → p ∈ s.kn ∧ q ∈ s.cs p
  kp : ∀ p ∈ s.vis, p ∈ s.kn ∨ ∃ i ∈ K, s.pos i = p
  posv : ∀ i ∈ K, s.pos i ∈ s.vis
  vt : VT (qq K.card) s.L s.A s.c
  inner : ∀ p ∈ s.A, p ∉ s.L → p ∈ s.kn
  akid : ∀ q p, q :: p ∈ s.A → q ∈ s.cs p
  tgtL : ∀ i ∈ K, s.tgt i ∈ s.L
  near : ∀ i ∈ K, ∀ v ∈ s.L, SB v (s.pos i) → s.tgt i = v
  /-- two robots below a leaf are below different children of it -/
  sep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → ∀ u, SB (s.tgt i) u → u <:+ s.pos i → ¬ u <:+ s.pos j
  /-- a robot below a leaf left no dangling port behind -/
  hole : ∀ u ∈ s.kn, ∀ q ∈ s.cs u, q :: u ∉ s.vis → ∀ v ∈ s.L, SB v u → ∃ i ∈ K, u <:+ s.pos i
  cov1 : ∀ u ∈ s.kn, ∀ q ∈ s.cs u, q :: u ∉ s.vis → ∃ v ∈ s.L, v <:+ q :: u
  cov2 : ∀ u ∈ s.vis, u ∉ s.kn → ∃ v ∈ s.L, v <:+ u
  floor : ∀ l ∈ s.L, 1 ≤ 48 * yK K s.c l ∧ (dp K s.pos l : ℝ) ≤ 48 * yK K s.c l
  /-- the account of the moves -/
  acc : (s.tm : ℝ) + ∑ i ∈ K, (ec s.kn (s.pos i) (s.tgt i) : ℝ) +
    60 * pot K s.A s.c s.tgt ≤
    2 * s.vis.card + K.card + 13000 * K.card * (qq K.card : ℝ) ^ 2 * (s.c [] - 1)

/-- No leaf is overloaded, but by robots below it. -/
def Bal (K : Finset ℕ) (s : St) : Prop := ∀ l ∈ s.L,
  (xc K s.tgt l : ℝ) < yK K s.c l + 1 + 15 / 16 ∨ ∀ i ∈ K, s.tgt i = l → SB l (s.pos i)

/-- Every node is visited. -/
def AllVis (s : St) : Prop := ∀ u ∈ s.vis, u ∈ s.kn ∧ ∀ q ∈ s.cs u, q :: u ∈ s.vis

section
variable {K : Finset ℕ} {s : St}

theorem SInv.vsfx (h : SInv K s) {p r : List ℕ} (hr : r ∈ s.vis) (hp : p <:+ r) : p ∈ s.vis := by
  induction r with
  | nil => rw [List.suffix_nil.1 hp]; exact hr
  | cons q r ih =>
    rcases List.suffix_cons_iff.1 hp with rfl | hp
    · exact hr
    · exact ih (h.knvis (h.par _ _ hr).1) hp

theorem zhalf {k : ℕ} {c : List ℕ → ℝ} {l : List ℕ} (hz : 0 < zz c l)
    (h : 1 ≤ 48 * yy k (qq k) c l) : 1 / 2 ≤ zz c l := by
  by_contra hlt
  push Not at hlt
  have h1 : zz c l ^ qq k < (1 / 2) ^ qq k := pow_lt_pow_left₀ hlt hz.le (qq_ne k)
  have h2 := qq_two k
  have h3 : (2 : ℝ) ^ qq k * (1 / 2) ^ qq k = 1 := by rw [← mul_pow]; norm_num
  unfold yy at h
  have h4 : 0 < zz c l ^ qq k := by positivity
  have h5 := mul_le_mul_of_nonneg_right h2 h4.le
  have h6 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 2 ^ qq k)
  linarith

theorem SInv.half (h : SInv K s) {l : List ℕ} (hl : l ∈ s.L) : 1 / 2 ≤ zz s.c l :=
  zhalf (h.vt.zpos (h.vt.LA hl)) (h.floor l hl).1

/-! ## Counting targets -/

open Classical in
theorem xc_leaf {Q : ℕ} {L A : Finset (List ℕ)} {c : List ℕ → ℝ} (h : VT Q L A c)
    {g : ℕ → List ℕ} (hg : ∀ i ∈ K, g i ∈ L) {l : List ℕ} (hl : l ∈ L) :
    xc K g l = (K.filter fun i => g i = l).card := by
  unfold xc
  congr 1
  refine Finset.filter_congr fun i hi => ⟨fun h1 => (h.anti hl (h.LA (hg i hi)) h1).symm, ?_⟩
  rintro rfl; exact List.suffix_rfl

theorem xc_nil (g : ℕ → List ℕ) : xc K g [] = K.card := by
  classical
  unfold xc; rw [Finset.filter_true_of_mem fun _ _ => List.nil_suffix]

theorem xc_sum {Q : ℕ} {L A : Finset (List ℕ)} {c : List ℕ → ℝ} (h : VT Q L A c)
    {g : ℕ → List ℕ} (hg : ∀ i ∈ K, g i ∈ L) : ∀ p ∈ A, p ∉ L →
    ∑ u ∈ kids A p, xc K g u = xc K g p := by
  classical
  intro p hp hL
  unfold xc
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨u, hu, hi, hs⟩
      obtain ⟨-, q, rfl⟩ := mem_kids.1 hu
      exact ⟨hi, sfx_cons.trans hs⟩
    · rintro ⟨hi, hs⟩
      obtain ⟨q, hq⟩ := suffix_strict hs fun e => hL (e ▸ hg i hi)
      exact ⟨q :: p, mem_kids.2 ⟨h.sfx (h.LA (hg i hi)) hq, q, rfl⟩, hi, hq⟩
  · intro u hu u' hu' hne
    obtain ⟨-, q, rfl⟩ := mem_kids.1 hu
    obtain ⟨-, q', rfl⟩ := mem_kids.1 hu'
    rw [Function.onFun, Finset.disjoint_left]
    intro i h1 h2
    exact hne (suffix_unique (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 (by simp))

open Classical in
theorem xc_upd (g : ℕ → List ℕ) {i : ℕ} (hi : i ∈ K) (l' w : List ℕ) :
    xc K (Function.update g i l') w + (if w <:+ g i then 1 else 0) =
      xc K g w + (if w <:+ l' then 1 else 0) := by
  unfold xc
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ hi,
    ← Finset.add_sum_erase K (fun j => if w <:+ g j then 1 else 0) hi]
  have : ∑ j ∈ K.erase i, (if w <:+ Function.update g i l' j then 1 else 0) =
      ∑ j ∈ K.erase i, (if w <:+ g j then 1 else 0) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  omega

theorem ec_retarget {kn : Finset (List ℕ)} {p t t' : List ℕ} (h : t = t' ∨ ¬ SB t p ∧ ¬ SB t' p) :
    ec kn p t' ≤ ec kn p t + 3 * dst t t' := by
  classical
  rcases h with rfl | ⟨h1, h2⟩
  · omega
  · by_cases he : t = t'
    · subst he; omega
    have h3 := dst_pos he
    have h4 := dst_tri p t t'
    unfold ec
    rw [ite_eq_right h1, ite_eq_right h2]
    split_ifs <;> omega

/-! ## Rebalancing -/

theorem pot_repair {Q : ℕ} {L A : Finset (List ℕ)} {c : List ℕ → ℝ} (h : VT Q L A c)
    {g : ℕ → List ℕ} {i : ℕ} (hi : i ∈ K) {v l' : List ℕ} (hgi : g i ∈ A) (hl' : l' ∈ A)
    (h1 : SB v (g i)) (h2 : v <:+ l')
    (h3 : ∀ w, SB v w → w <:+ g i → yK K c w + 1 + 15 / 16 ≤ xc K g w)
    (h4 : ∀ w, SB v w → w <:+ l' → (xc K g w : ℝ) < yK K c w)
    (h5 : ∀ w, SB v w → w <:+ g i → ¬ w <:+ l') :
    pot K A c (Function.update g i l') ≤ pot K A c g - ((g i).length - v.length : ℕ) +
      1 / 16 * (l'.length - v.length : ℕ) := by
  classical
  rw [← card_between h hgi h1.1, ← card_between h hl' h2, Finset.card_filter, Finset.card_filter]
  unfold pot
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have h6 := xc_upd g hi l' w
  by_cases a : w <:+ g i <;> by_cases b : w <:+ l' <;> by_cases d : SB v w <;>
    simp only [a, b, d, and_true, and_false, ite_true, ite_false] at h6 ⊢
  · exact absurd b (h5 w d a)
  · have : xc K (Function.update g i l') w = xc K g w := by omega
    rw [this]; simp
  · have e : (xc K (Function.update g i l') w : ℝ) = xc K g w - 1 := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast h6
    have := h3 w d a
    rw [e, max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  · exfalso
    rcases List.suffix_or_suffix_of_suffix h1.1 a with e | e
    · by_cases hvw : v = w
      · exact b (hvw ▸ h2)
      · exact d ⟨e, hvw⟩
    · exact b (e.trans h2)
  · have e : (xc K (Function.update g i l') w : ℝ) = xc K g w + 1 := by exact_mod_cast h6
    have := h4 w d b
    rw [e]
    have h7 : max 0 ((xc K g w : ℝ) + 1 - yK K c w - 15 / 16) ≤ 1 / 16 :=
      max_le (by norm_num) (by linarith)
    have h8 := le_max_left (0 : ℝ) ((xc K g w : ℝ) - yK K c w - 15 / 16)
    linarith
  · exfalso
    rcases List.suffix_or_suffix_of_suffix h2 b with e | e
    · by_cases hvw : v = w
      · exact a (hvw ▸ h1.1)
      · exact d ⟨e, hvw⟩
    · exact a (e.trans h1.1)
  · have : xc K (Function.update g i l') w = xc K g w := by omega
    rw [this]; simp
  · have : xc K (Function.update g i l') w = xc K g w := by omega
    rw [this]; simp

/-- **Rebalancing**: some choice of targets, with the robots below a leaf kept, leaves no leaf
overloaded; the potential pays for the walks. The choice minimises the walks plus the potential. -/
theorem rebalance (h : SInv K s) : ∃ g, SInv K { s with tgt := g } ∧ Bal K { s with tgt := g } := by
  classical
  set S : Set (ℕ → List ℕ) := {g | (∀ i ∈ K, g i ∈ s.L) ∧ (∀ i, i ∉ K → g i = s.tgt i) ∧
    ∀ i ∈ K, SB (s.tgt i) (s.pos i) → g i = s.tgt i} with hS
  have hfin : S.Finite := by
    refine (Set.finite_range fun f : K → s.L =>
      fun i => if hi : i ∈ K then (f ⟨i, hi⟩).1 else s.tgt i).subset ?_
    rintro g ⟨h1, h2, -⟩
    refine ⟨fun i => ⟨g i.1, h1 i.1 i.2⟩, funext fun i => ?_⟩
    by_cases hi : i ∈ K
    · simp [hi]
    · simp [hi, h2 i hi]
  set J : (ℕ → List ℕ) → ℝ := fun g =>
    3 * ∑ i ∈ K, (dst (s.tgt i) (g i) : ℝ) + 60 * pot K s.A s.c g with hJ
  obtain ⟨g, ⟨g1, g2, g3⟩, hmin⟩ := Set.exists_min_image S J hfin
    ⟨s.tgt, h.tgtL, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hJ0 : J g ≤ 60 * pot K s.A s.c s.tgt := by
    refine (hmin s.tgt ⟨h.tgtL, fun _ _ => rfl, fun _ _ _ => rfl⟩).trans ?_
    simp [hJ, dst_self]
  have deep : ∀ i ∈ K, SB (g i) (s.pos i) → s.tgt i = g i := fun i hi hd =>
    h.near i hi _ (g1 i hi) hd
  refine ⟨g, ⟨h.root, h.knvis, h.par, h.kp, h.posv, h.vt, h.inner, h.akid, g1, ?_, ?_, h.hole,
    h.cov1, h.cov2, h.floor, ?_⟩, ?_⟩
  · intro i hi v hv hd
    have := h.near i hi v hv hd
    exact (g3 i hi (this ▸ hd)).trans this
  · intro i hi j hj hij u hu hui
    refine h.sep i hi j hj hij u ?_ hui
    rw [deep i hi (hu.trans_sfx hui)]; exact hu
  · refine le_trans ?_ h.acc
    have h1 : ∑ i ∈ K, (ec s.kn (s.pos i) (g i) : ℝ) ≤
        ∑ i ∈ K, (ec s.kn (s.pos i) (s.tgt i) : ℝ) + 3 * ∑ i ∈ K, (dst (s.tgt i) (g i) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have := ec_retarget (kn := s.kn) (p := s.pos i) (t := s.tgt i) (t' := g i) (by
        by_cases hd : SB (s.tgt i) (s.pos i)
        · exact Or.inl (g3 i hi hd).symm
        · refine Or.inr ⟨hd, fun hd' => hd ?_⟩
          rw [deep i hi hd']; exact hd')
      exact_mod_cast this
    simp only [hJ] at hJ0
    show (s.tm : ℝ) + ∑ i ∈ K, (ec s.kn (s.pos i) (g i) : ℝ) + 60 * pot K s.A s.c g ≤ _
    linarith
  · intro l hl
    by_contra hcon
    push Not at hcon
    obtain ⟨hov, i, hi, hil, hnd⟩ := hcon
    replace hil : g i = l := hil
    replace hnd : ¬ SB l (s.pos i) := hnd
    replace hov : yK K s.c l + 1 + 15 / 16 ≤ xc K g l := hov
    subst hil
    obtain ⟨v, l', r1, r2, r3, r4, r5, r6⟩ := repair (k := K.card) h.vt (xc K g) (15 / 16)
      (by norm_num) (by rw [xc_nil]) (xc_sum h.vt g1) (h.vt.LA hl) hov
    have hS' : Function.update g i l' ∈ S := by
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj hd => ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa using r2
        · simpa [hji] using g1 j hj
      · have hji : j ≠ i := fun e => hj (e ▸ hi)
        simpa [hji] using g2 j hj
      · have hji : j ≠ i := by
          rintro rfl
          exact hnd (g3 j hi hd ▸ hd)
        simpa [hji] using g3 j hj hd
    have hm := hmin _ hS'
    have p1 := pot_repair h.vt hi (h.vt.LA hl) (h.vt.LA r2) r1 r3 r4 r5 r6
    have p2 : ∑ j ∈ K, (dst (s.tgt j) (Function.update g i l' j) : ℝ) ≤
        ∑ j ∈ K, (dst (s.tgt j) (g j) : ℝ) + dst (g i) l' := by
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase K
        (fun j => (dst (s.tgt j) (g j) : ℝ)) hi, Function.update_self]
      have e1 : ∑ j ∈ K.erase i, (dst (s.tgt j) (Function.update g i l' j) : ℝ) =
          ∑ j ∈ K.erase i, (dst (s.tgt j) (g j) : ℝ) :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have e2 : (dst (s.tgt i) l' : ℝ) ≤ dst (s.tgt i) (g i) + dst (g i) l' := by
        exact_mod_cast dst_tri _ _ _
      rw [e1]; linarith
    have l1 := r1.lt
    have l2 := r3.length_le
    have p3 : (dst (g i) l' : ℝ) ≤ ((g i).length - v.length : ℕ) + (l'.length - v.length : ℕ) := by
      have : dst (g i) l' ≤ ((g i).length - v.length) + (l'.length - v.length) :=
        dst_le ⟨v, r1.1, r3, by omega⟩
      exact_mod_cast this
    have hQ := qq_ne K.card
    have f1 := h.vt.fo hQ (h.vt.LA r2) r3
    have f2 := h.vt.fo' hQ (h.vt.LA hl) r1.1
    have f3 := h.vt.zanti hQ (h.vt.LA hl) r1.1
    have f4 := h.vt.zle hQ (h.vt.sfx (h.vt.LA hl) r1.1)
    have f5 := h.half r2
    have f6 := h.vt.le3 _ hl
    have f7 := h.vt.one _ (h.vt.LA r2)
    have f8 := h.vt.zpos (h.vt.LA hl)
    have a1 : (1 : ℝ) ≤ ((g i).length - v.length : ℕ) := by exact_mod_cast (by omega)
    have b1 : (0 : ℝ) ≤ (l'.length - v.length : ℕ) := Nat.cast_nonneg _
    rw [← Nat.cast_sub l2] at f1
    rw [← Nat.cast_sub l1.le] at f2
    set a : ℝ := (((g i).length - v.length : ℕ) : ℝ) with ha
    set b : ℝ := ((l'.length - v.length : ℕ) : ℝ) with hb
    have b2 : b ≤ 8 * a := by
      have e1 : b * (1 / 2) ≤ b * zz s.c l' := mul_le_mul_of_nonneg_left f5 b1
      have e2 : 0 ≤ zz s.c l' * s.c l' := by positivity
      have e3 : zz s.c (g i) * s.c (g i) ≤ 1 * 3 :=
        mul_le_mul (f3.trans f4) f6 (by have := h.vt.one _ (h.vt.LA hl); linarith) (by norm_num)
      have e4 : a * zz s.c v ≤ a * 1 := mul_le_mul_of_nonneg_left f4 (by linarith)
      linarith
    simp only [hJ] at hm
    linarith

end

/-! ## The three operations on the weighted tree -/

section
variable {K : Finset ℕ} {s : St}

open Classical in
/-- **The unfinished children** of the leaf `v`, by their ports: not visited, or with a robot at or
below them. -/
noncomputable def uk (K : Finset ℕ) (s : St) (v : List ℕ) : Finset ℕ :=
  (s.cs v).filter fun q => q :: v ∉ s.vis ∨ ∃ i ∈ K, (q :: v) <:+ s.pos i

theorem mem_uk {v : List ℕ} {q : ℕ} :
    q ∈ uk K s v ↔ q ∈ s.cs v ∧ (q :: v ∉ s.vis ∨ ∃ i ∈ K, (q :: v) <:+ s.pos i) := by
  classical
  simp [uk]

theorem SInv.uk_of_pos (h : SInv K s) {v : List ℕ} {q i : ℕ} (hi : i ∈ K)
    (hq : (q :: v) <:+ s.pos i) : q ∈ uk K s v :=
  mem_uk.2 ⟨(h.par q v (h.vsfx (h.posv i hi) hq)).2, Or.inr ⟨i, hi, hq⟩⟩

/-- The robots below a leaf are below different unfinished children. -/
theorem SInv.dp_le (h : SInv K s) {v : List ℕ} (hv : v ∈ s.L) :
    dp K s.pos v ≤ (uk K s v).card := by
  classical
  unfold dp
  have hex : ∀ i, SB v (s.pos i) → ∃ q, (q :: v) <:+ s.pos i := fun i hd =>
    suffix_strict hd.1 hd.2
  refine Finset.card_le_card_of_injOn
    (fun i => if hd : SB v (s.pos i) then (hex i hd).choose else 0) ?_ ?_
  · intro i hi
    obtain ⟨hi, hd⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    simp only [hd, dite_true]
    exact h.uk_of_pos hi (hex i hd).choose_spec
  · intro i hi j hj hij
    obtain ⟨hi, hd⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    obtain ⟨hj, hd'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    simp only [hd, hd', dite_true] at hij
    by_contra hne
    refine h.sep i hi j hj hne ((hex i hd).choose :: v) ?_ (hex i hd).choose_spec ?_
    · rw [h.near i hi v hv hd]; exact SB.cons
    · rw [hij]; exact (hex j hd').choose_spec

/-- A leaf with more targets than unfinished children has a large fractional team. -/
theorem SInv.y_big (h : SInv K s) (hb : Bal K s) {v : List ℕ} (hv : v ∈ s.L)
    (hm : (uk K s v).card < xc K s.tgt v) :
    ((uk K s v).card : ℝ) < yK K s.c v + 15 / 16 ∧ (xc K s.tgt v : ℝ) < yK K s.c v + 2 := by
  classical
  have h1 := h.dp_le hv
  rcases hb v hv with h2 | h2
  · have : ((uk K s v).card : ℝ) + 1 ≤ xc K s.tgt v := by exact_mod_cast hm
    constructor <;> linarith
  · exfalso
    rw [xc_leaf h.vt h.tgtL hv] at hm
    have : (K.filter fun i => s.tgt i = v).card ≤ dp K s.pos v :=
      Finset.card_le_card fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, h2 i hi.1 hi.2⟩
    omega

theorem SInv.x_le (h : SInv K s) (hb : Bal K s) {v : List ℕ} (hv : v ∈ s.L) :
    (xc K s.tgt v : ℝ) ≤ 97 * yK K s.c v := by
  classical
  obtain ⟨f1, f2⟩ := h.floor v hv
  rcases hb v hv with h2 | h2
  · linarith
  · have h3 : xc K s.tgt v ≤ dp K s.pos v := by
      rw [xc_leaf h.vt h.tgtL hv]
      exact Finset.card_le_card fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, h2 i hi.1 hi.2⟩
    have : (xc K s.tgt v : ℝ) ≤ dp K s.pos v := by exact_mod_cast h3
    linarith

theorem yy_pos {k Q : ℕ} {c : List ℕ → ℝ} {w : List ℕ} (h : 0 < zz c w) : 0 ≤ yy k Q c w := by
  unfold yy; positivity

theorem Raised.yoff {Q k : ℕ} {L A : Finset (List ℕ)} {c c' : List ℕ → ℝ} {p w : List ℕ}
    (hr : Raised Q A c c' p) (h : VT Q L A c) (hp : p ∈ A) (hw : w ∈ A) (hs : ¬ w <:+ p) :
    yy k Q c w ≤ yy k Q c' w := by
  have := hr.zoff h hp hw hs
  have := h.zpos hw
  unfold yy; gcongr

/-- The equation at the nodes that are not above the raised node. -/
theorem Raised.eq_all {Q : ℕ} {L A : Finset (List ℕ)} {c c' : List ℕ → ℝ} {p w : List ℕ}
    (hr : Raised Q A c c' p) (h : VT Q L A c) (hw : w ∈ A) (hL : w ∉ L) (hne : w ≠ p) :
    (c' w)⁻¹ ^ Q = ∑ u ∈ kids A w, (1 + c' u)⁻¹ ^ Q := by
  by_cases hs : w <:+ p
  · obtain ⟨q, hq⟩ := suffix_strict hs hne
    exact hr.eq q w hq
  · rw [hr.off w hs, h.eq w hw hL]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨-, q, rfl⟩ := mem_kids.1 hu
    rw [hr.off _ fun hs' => hs (sfx_cons.trans hs')]

/-- The potential after a raise, on a smaller tree. -/
theorem pot_raise {L A A' : Finset (List ℕ)} {c c' : List ℕ → ℝ} {p : List ℕ}
    (hr : Raised (qq K.card) A c c' p) (h : VT (qq K.card) L A c) (hp : p ∈ A)
    (hz : 1 / 2 ≤ zz c p) (hz' : 1 / 2 ≤ zz c' p) (hA : A' ⊆ A) (g : ℕ → List ℕ) :
    pot K A' c' g ≤ pot K A c g + 2 * qq K.card * gn K.card (qq K.card) c c' := by
  classical
  have h1 := hr.drop (k := K.card) h hp (qq_ne _) hz hz'
  refine le_trans ?_ (add_le_add_right h1 _)
  unfold pot
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ hA)
    fun _ _ _ => le_max_left _ _).trans (Finset.sum_le_sum fun w hw => ?_)
  have hwA := Finset.mem_of_mem_erase hw
  have h3 := le_max_left (0 : ℝ) ((xc K g w : ℝ) - yK K c w - 15 / 16)
  have h4 := le_max_right (0 : ℝ) ((xc K g w : ℝ) - yK K c w - 15 / 16)
  split_ifs with hs
  · have h2 := hr.ydown (k := K.card) h hp (qq_ne _) hs
    exact max_le (by linarith) (by linarith)
  · have h2 := hr.yoff (k := K.card) h hp hwA hs
    exact max_le (by linarith) (by linarith)

/-- The factor of one raise of a leaf. -/
theorem fac_bounds (k : ℕ) : (1 : ℝ) ≤ 1 + 1 / qq k ∧ (1 : ℝ) + 1 / qq k ≤ 21 / 20 ∧
    (1 + 1 / qq k : ℝ) ^ qq k ≤ 3 ∧ (2 : ℝ) ≤ (1 + 1 / qq k) ^ qq k := by
  have h20 : (20 : ℝ) ≤ qq k := by
    unfold qq; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log2 k)]
  have h0 : (0 : ℝ) < qq k := by linarith
  refine ⟨by have : (0 : ℝ) ≤ 1 / qq k := by positivity
             linarith, ?_, ?_, ?_⟩
  · have : (1 : ℝ) / qq k ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) h20
    linarith
  · have h1 : (1 : ℝ) + 1 / qq k ≤ Real.exp (1 / qq k) := by
      have := Real.add_one_le_exp ((1 : ℝ) / qq k); linarith
    calc (1 + 1 / qq k : ℝ) ^ qq k ≤ Real.exp (1 / qq k) ^ qq k := by gcongr
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  · have := one_add_mul_le_pow (a := (1 : ℝ) / qq k)
      (by have : (0 : ℝ) ≤ 1 / qq k := by positivity
          linarith) (qq k)
    have h2 : (qq k : ℝ) * (1 / qq k) = 1 := by field_simp
    linarith

/-- What one raise of a leaf `v` by the factor `1 + 1 / Q` does. -/
theorem raise_leaf (h : SInv K s) {v : List ℕ} (hv : v ∈ s.L) {m : ℕ} (hm1 : 1 ≤ m)
    (hy : (m : ℝ) < yK K s.c v + 15 / 16) :
    ∃ c', Raised (qq K.card) s.A s.c c' v ∧ c' v = (1 + 1 / qq K.card) * s.c v ∧
      (m : ℝ) ≤ 48 * yK K c' v ∧ 1 / 2 ≤ zz c' v ∧
      yK K s.c v * s.c v ≤ 4 * gn K.card (qq K.card) s.c c' := by
  have hA := h.vt.LA hv
  obtain ⟨b1, b2, b3, b4⟩ := fac_bounds K.card
  set F : ℝ := 1 + 1 / qq K.card with hF
  have hc := h.vt.one v hA
  obtain ⟨c', hr, hc'⟩ := raise (qq_ne _) h.vt v hA (F * s.c v) (by nlinarith)
  have hz := h.vt.zpos hA
  have hz' := hr.zpos h.vt hA
  have h1 := hr.gup h.vt hA List.suffix_rfl
  rw [hc'] at h1
  have h2 : zz s.c v ≤ zz c' v * F := by
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < s.c v)
    linarith
  have h3 : yK K s.c v ≤ 3 * yK K c' v := by
    have h4 : zz s.c v ^ qq K.card ≤ zz c' v ^ qq K.card * 3 := by
      calc zz s.c v ^ qq K.card ≤ (zz c' v * F) ^ qq K.card := by gcongr
        _ = zz c' v ^ qq K.card * F ^ qq K.card := mul_pow _ _ _
        _ ≤ _ := by gcongr
    have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) K.card)
    simp only [yK, yy]; linarith
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h5 : (m : ℝ) ≤ 48 * yK K c' v := by linarith
  refine ⟨c', hr, hc', h5, zhalf hz' (hm.trans h5), ?_⟩
  have h6 := hr.gain' (k := K.card) (w := v) List.suffix_rfl
  have h7 : (s.c v / c' v) ^ qq K.card ≤ 1 / 2 := by
    have e : s.c v / c' v = F⁻¹ := by rw [hc']; field_simp
    rw [e, inv_pow]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) b4
    simpa using this
  have h8 := h.half hv
  have hy0 : 0 ≤ yK K s.c v := yy_pos hz
  have h9 : yK K s.c v * (1 / 2) * (1 / 2 * s.c v) ≤ yK K s.c v *
      (1 - (s.c v / c' v) ^ qq K.card) * (zz s.c v * s.c v) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hy0) (by gcongr) (by positivity)
      (mul_nonneg hy0 (by linarith))
  linarith

/-- The account after an operation. -/
theorem acc_op {k Q : ℕ} (hQ : 1 ≤ Q) {T E E' P P' X N c c' : ℝ} (hX : 0 ≤ X)
    (hgn : X ≤ Q * k * (c' - c))
    (h1 : T + E + 60 * P ≤ N + 13000 * k * (Q : ℝ) ^ 2 * (c - 1))
    (h2 : E' + 60 * P' ≤ E + 60 * P + 12804 * X + 120 * Q * X) :
    T + E' + 60 * P' ≤ N + 13000 * k * (Q : ℝ) ^ 2 * (c' - 1) := by
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h3 : X ≤ Q * X := by nlinarith
  have h4 : Q * X ≤ Q * (Q * k * (c' - c)) := mul_le_mul_of_nonneg_left hgn (by linarith)
  have h5 : 0 ≤ Q * X := by positivity
  nlinarith

theorem one_le_qq (k : ℕ) : 1 ≤ qq k := by unfold qq; omega

/-- **Growing** a leaf `v` with more targets than unfinished children. -/
theorem op_grow (h : SInv K s) (hb : Bal K s) {v : List ℕ} (hv : v ∈ s.L)
    (h1 : 1 ≤ (uk K s v).card) (hm : (uk K s v).card < xc K s.tgt v) (hc : s.c v ≤ 2) :
    ∃ c', SInv K { s with c := c' } ∧ 1 / 192 ≤ qq K.card * K.card * (c' [] - s.c []) := by
  obtain ⟨y1, y2⟩ := h.y_big hb hv hm
  have hA := h.vt.LA hv
  obtain ⟨c', hr, hc', r1, r2, r3⟩ := raise_leaf h hv h1 y1
  have hgl := hr.gn_le (k := K.card) h.vt
  have f1 := (h.floor v hv).1
  have hcv := h.vt.one v hA
  have hy0 : 0 ≤ yK K s.c v := yy_pos (h.vt.zpos hA)
  have hX : 1 / 192 ≤ gn K.card (qq K.card) s.c c' := by nlinarith
  have hanti : ∀ l ∈ s.L, l ≠ v → ¬ l <:+ v := fun l hl hne hs => hne (h.vt.anti hl hA hs)
  refine ⟨c', ⟨h.root, h.knvis, h.par, h.kp, h.posv, ?_, h.inner, h.akid, h.tgtL, h.near, h.sep,
    h.hole, h.cov1, h.cov2, ?_, ?_⟩, hX.trans hgl⟩
  · refine ⟨h.vt.root, h.vt.cl, h.vt.LA, h.vt.lk, fun w hw => hr.one h.vt hw, ?_, ?_⟩
    · intro l hl
      by_cases hlv : l = v
      · subst hlv
        have := (fac_bounds K.card).2.1
        show c' l ≤ 3
        rw [hc']; nlinarith
      · show c' l ≤ 3
        rw [hr.off l (hanti l hl hlv)]; exact h.vt.le3 l hl
    · intro w hw hwL
      exact hr.eq_all h.vt hw hwL fun e => hwL (e ▸ hv)
  · intro l hl
    show 1 ≤ 48 * yK K c' l ∧ (dp K s.pos l : ℝ) ≤ 48 * yK K c' l
    by_cases hlv : l = v
    · subst hlv
      have a1 : (1 : ℝ) ≤ (uk K s l).card := by exact_mod_cast h1
      have a2 : (dp K s.pos l : ℝ) ≤ (uk K s l).card := by exact_mod_cast h.dp_le hl
      exact ⟨a1.trans r1, a2.trans r1⟩
    · have := hr.yoff (k := K.card) h.vt hA (h.vt.LA hl) (hanti l hl hlv)
      obtain ⟨g1, g2⟩ := h.floor l hl
      constructor <;> linarith
  · refine acc_op (one_le_qq _) (by linarith) hgl h.acc ?_
    have := pot_raise hr h.vt hA (h.half hv) r2 (Finset.Subset.refl _) s.tgt
    show _ + 60 * pot K s.A c' s.tgt ≤ _
    linarith

theorem zz_congr {A : Finset (List ℕ)} {c c' : List ℕ → ℝ} (hcl : ∀ q p, q :: p ∈ A → p ∈ A)
    (hc : ∀ w ∈ A, c w = c' w) {w : List ℕ} (hw : w ∈ A) : zz c w = zz c' w := by
  induction w with
  | nil => rfl
  | cons q w ih => rw [zz_cons, zz_cons, ih (hcl _ _ hw), hc _ hw, hc _ (hcl _ _ hw)]

/-- **Expanding** a leaf `v` of value at least `2` with more targets than unfinished children: the
unfinished children become leaves. -/
theorem op_expand (h : SInv K s) (hb : Bal K s) {v : List ℕ} (hv : v ∈ s.L) (hkn : v ∈ s.kn)
    (h1 : 1 ≤ (uk K s v).card) (hm : (uk K s v).card < xc K s.tgt v) (hc : 2 ≤ s.c v) :
    ∃ L A g c', SInv K { s with L := L, A := A, tgt := g, c := c' } ∧
      1 / 192 ≤ qq K.card * K.card * (c' [] - s.c []) := by
  classical
  obtain ⟨y1, y2⟩ := h.y_big hb hv hm
  have hA := h.vt.LA hv
  obtain ⟨c', hr, hc', r1, r2, r3⟩ := raise_leaf h hv h1 y1
  have hgl := hr.gn_le (k := K.card) h.vt
  have f1 := (h.floor v hv).1
  have hy0 : 0 ≤ yK K s.c v := yy_pos (h.vt.zpos hA)
  have hX : 1 / 192 ≤ gn K.card (qq K.card) s.c c' := by nlinarith
  have hanti : ∀ l ∈ s.L, l ≠ v → ¬ l <:+ v := fun l hl hne hs => hne (h.vt.anti hl hA hs)
  set m := (uk K s v).card with hmdef
  set Q := qq K.card with hQdef
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  obtain ⟨μ, hμ0, hμ⟩ := exists_root (qq_ne K.card) (S := (m : ℝ)) (by linarith)
  have hμ1 : 1 ≤ μ := by
    refine le_of_pow_le_pow_left₀ (qq_ne K.card) hμ0.le ?_
    rw [one_pow, hμ]; exact hm0
  have hμ2 : μ ≤ 6 / 5 := by
    refine le_of_pow_le_pow_left₀ (qq_ne K.card) (by norm_num) ?_
    rw [hμ]
    refine le_trans ?_ (qq_root K.card)
    have : xc K s.tgt v ≤ K.card := Finset.card_filter_le _ _
    exact_mod_cast (hm.le.trans this)
  set c1 := c' v with hc1
  obtain ⟨b1, b2, -, -⟩ := fac_bounds K.card
  have hc3 := h.vt.le3 v hv
  have hc1l : 2 ≤ c1 := by rw [hc']; nlinarith
  have hc1u : c1 ≤ 3.15 := by rw [hc']; nlinarith
  set im := (uk K s v).image (· :: v) with him
  have memim : ∀ {w}, w ∈ im ↔ ∃ q ∈ uk K s v, w = q :: v := by
    intro w; simp only [him, Finset.mem_image, eq_comm]
  have hdisj : ∀ w ∈ im, w ∉ s.A := by
    rintro w hw hwA
    obtain ⟨q, -, rfl⟩ := memim.1 hw
    exact h.vt.lk _ _ hwA hv
  set c2 : List ℕ → ℝ := fun w => if w ∈ im then μ * c1 - 1 else c' w with hc2
  have c2A : ∀ w ∈ s.A, c2 w = c' w := fun w hw => by
    simp only [hc2]; rw [ite_eq_right fun h' => hdisj w h' hw]
  have c2im : ∀ w ∈ im, c2 w = μ * c1 - 1 := fun w hw => by
    simp only [hc2]; rw [ite_eq_left hw]
  have zA : ∀ w ∈ s.A, zz c2 w = zz c' w := fun w hw => zz_congr h.vt.cl c2A hw
  have yA : ∀ w ∈ s.A, yK K c2 w = yK K c' w := fun w hw => by simp only [yK, yy, zA w hw]
  have yim : ∀ w ∈ im, yK K c2 w = yK K c' v / m := by
    intro w hw
    have e := c2im w hw
    obtain ⟨q, -, rfl⟩ := memim.1 hw
    simp only [yK, yy]
    rw [zz_cons, zA v hA, c2A v hA, e, ← hc1, ← hμ, ← hQdef]
    have : c1 / (1 + (μ * c1 - 1)) = 1 / μ := by
      have : (0 : ℝ) < c1 := by linarith
      field_simp; ring
    rw [this, mul_pow, div_pow, one_pow]; ring
  obtain ⟨q0, hq0⟩ := Finset.card_pos.1 h1
  set g : ℕ → List ℕ := fun i => if s.tgt i = v then
    (if hq : ∃ q, (q :: v) <:+ s.pos i then hq.choose :: v else q0 :: v) else s.tgt i with hg
  have g1 : ∀ i, s.tgt i ≠ v → g i = s.tgt i := fun i hi => by simp only [hg]; rw [ite_eq_right hi]
  have g2 : ∀ i ∈ K, s.tgt i = v → g i ∈ im := by
    intro i hi ht
    simp only [hg]; rw [ite_eq_left ht]
    split_ifs with hq
    · exact memim.2 ⟨_, h.uk_of_pos hi hq.choose_spec, rfl⟩
    · exact memim.2 ⟨_, hq0, rfl⟩
  have g3 : ∀ i q, s.tgt i = v → (q :: v) <:+ s.pos i → g i = q :: v := by
    intro i q ht hq
    have hex : ∃ q, (q :: v) <:+ s.pos i := ⟨q, hq⟩
    simp only [hg]; rw [ite_eq_left ht, dite_eq_left hex]
    exact suffix_unique hex.choose_spec hq (by simp)
  have g4 : ∀ i, s.tgt i <:+ g i := by
    intro i
    by_cases ht : s.tgt i = v
    · simp only [hg]; rw [ite_eq_left ht, ht]
      split_ifs <;> exact sfx_cons
    · rw [g1 i ht]
  have gL : ∀ i ∈ K, g i ∈ s.L.erase v ∪ im := by
    intro i hi
    by_cases ht : s.tgt i = v
    · exact Finset.mem_union_right _ (g2 i hi ht)
    · rw [g1 i ht]
      exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨ht, h.tgtL i hi⟩)
  have hkidv : kids (s.A ∪ im) v = im := by
    ext w
    rw [mem_kids, Finset.mem_union]
    constructor
    · rintro ⟨hw | hw, q, rfl⟩
      · exact absurd hv (h.vt.lk _ _ hw)
      · exact hw
    · intro hw
      obtain ⟨q, -, rfl⟩ := memim.1 hw
      exact ⟨Or.inr hw, q, rfl⟩
  have hkid : ∀ w, w ≠ v → kids (s.A ∪ im) w = kids s.A w := by
    intro w hw
    ext u
    rw [mem_kids, mem_kids, Finset.mem_union]
    constructor
    · rintro ⟨hu | hu, q, rfl⟩
      · exact ⟨hu, q, rfl⟩
      · obtain ⟨q', -, e⟩ := memim.1 hu
        exact absurd (List.cons.inj e).2 hw
    · rintro ⟨hu, hq⟩; exact ⟨Or.inl hu, hq⟩
  have hvt : VT Q (s.L.erase v ∪ im) (s.A ∪ im) c2 := by
    refine ⟨Finset.mem_union_left _ h.vt.root, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · exact Finset.mem_union_left _ (h.vt.cl _ _ hp)
      · obtain ⟨q', -, e⟩ := memim.1 hp
        rw [(List.cons.inj e).2]; exact Finset.mem_union_left _ hA
    · exact Finset.union_subset_union ((Finset.erase_subset _ _).trans h.vt.LA) subset_rfl
    · intro q p hp hpL
      rcases Finset.mem_union.1 hp with hp | hp
      · have hpA := h.vt.cl _ _ hp
        rcases Finset.mem_union.1 hpL with h' | h'
        · exact h.vt.lk _ _ hp (Finset.mem_of_mem_erase h')
        · exact hdisj _ h' hpA
      · obtain ⟨q', -, e⟩ := memim.1 hp
        rw [(List.cons.inj e).2] at hpL
        rcases Finset.mem_union.1 hpL with h' | h'
        · exact Finset.notMem_erase _ _ h'
        · exact hdisj _ h' hA
    · intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · rw [c2A p hp]; exact hr.one h.vt hp
      · rw [c2im p hp]; nlinarith
    · intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · rw [Finset.mem_erase] at hp
        rw [c2A p (h.vt.LA hp.2), hr.off p (hanti p hp.2 hp.1)]; exact h.vt.le3 p hp.2
      · rw [c2im p hp]; nlinarith
    · intro p hp hpL
      by_cases hpv : p = v
      · subst hpv
        rw [hkidv, c2A p hA, Finset.sum_congr rfl fun u hu => by rw [c2im u hu], Finset.sum_const,
          him, Finset.card_image_of_injective _ fun a b e => (List.cons.inj e).1, ← hmdef, ← hc1,
          add_sub_cancel, nsmul_eq_mul, ← hμ, mul_inv, mul_pow, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hμ0.ne', one_pow, one_mul]
      · rcases Finset.mem_union.1 hp with hp | hp
        · have hpL' : p ∉ s.L := fun h' =>
            hpL (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hpv, h'⟩))
          rw [hkid p hpv, c2A p hp, hr.eq_all h.vt hp hpL' hpv]
          exact Finset.sum_congr rfl fun u hu => by rw [c2A u (mem_kids.1 hu).1]
        · exact absurd (Finset.mem_union_right _ hp) hpL
  have hx : ∀ w ∈ s.A, xc K g w = xc K s.tgt w := by
    intro w hw
    unfold xc
    congr 1
    refine Finset.filter_congr fun i hi => ⟨fun hs => ?_, fun hs => hs.trans (g4 i)⟩
    by_cases ht : s.tgt i = v
    · obtain ⟨q, -, e⟩ := memim.1 (g2 i hi ht)
      rw [e] at hs
      rcases List.suffix_cons_iff.1 hs with rfl | hs
      · exact absurd hv (h.vt.lk _ _ hw)
      · rwa [ht]
    · rwa [g1 i ht] at hs
  refine ⟨s.L.erase v ∪ im, s.A ∪ im, g, c2, ⟨h.root, h.knvis, h.par, h.kp, h.posv, hvt, ?_, ?_,
    gL, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp hpL
    rcases Finset.mem_union.1 hp with hp | hp
    · by_cases hpv : p = v
      · rw [hpv]; exact hkn
      · exact h.inner p hp fun h' => hpL (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hpv, h'⟩))
    · exact absurd (Finset.mem_union_right _ hp) hpL
  · intro q p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact h.akid q p hp
    · obtain ⟨q', hq', e⟩ := memim.1 hp
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact (mem_uk.1 hq').1
  · intro i hi l hl hd
    rcases Finset.mem_union.1 hl with hl | hl
    · rw [Finset.mem_erase] at hl
      have := h.near i hi l hl.2 hd
      exact (g1 i (this ▸ hl.1)).trans this
    · obtain ⟨q, -, rfl⟩ := memim.1 hl
      exact g3 i q (h.near i hi v hv (SB.sfx_trans sfx_cons hd)) hd.1
  · intro i hi j hj hij u hu
    exact h.sep i hi j hj hij u (SB.sfx_trans (g4 i) hu)
  · intro u hu q hq hn l hl hd
    rcases Finset.mem_union.1 hl with hl | hl
    · exact h.hole u hu q hq hn l (Finset.mem_of_mem_erase hl) hd
    · obtain ⟨q', -, rfl⟩ := memim.1 hl
      exact h.hole u hu q hq hn v hv (SB.sfx_trans sfx_cons hd)
  · intro u hu q hq hn
    obtain ⟨l, hl, hs⟩ := h.cov1 u hu q hq hn
    by_cases hlv : l = v
    · subst hlv
      rcases List.suffix_cons_iff.1 hs with e | hs
      · exact absurd (h.knvis hkn) (e ▸ hn)
      by_cases e : l = u
      · subst e
        exact ⟨q :: l, Finset.mem_union_right _ (memim.2 ⟨q, mem_uk.2 ⟨hq, Or.inl hn⟩, rfl⟩),
          List.suffix_rfl⟩
      · obtain ⟨i, hi, hui⟩ := h.hole u hu q hq hn l hl ⟨hs, e⟩
        obtain ⟨q', hq'⟩ := suffix_strict hs e
        exact ⟨q' :: l, Finset.mem_union_right _ (memim.2 ⟨q', h.uk_of_pos hi (hq'.trans hui),
          rfl⟩), hq'.trans sfx_cons⟩
    · exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hs⟩
  · intro u hu hn
    obtain ⟨l, hl, hs⟩ := h.cov2 u hu hn
    by_cases hlv : l = v
    · subst hlv
      have e : l ≠ u := fun e => hn (e ▸ hkn)
      obtain ⟨q', hq'⟩ := suffix_strict hs e
      obtain ⟨i, hi, hiu⟩ := (h.kp u hu).resolve_left hn
      exact ⟨q' :: l, Finset.mem_union_right _ (memim.2 ⟨q', h.uk_of_pos hi (hiu ▸ hq'), rfl⟩),
        hq'⟩
    · exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hs⟩
  · intro l hl
    show 1 ≤ 48 * yK K c2 l ∧ (dp K s.pos l : ℝ) ≤ 48 * yK K c2 l
    rcases Finset.mem_union.1 hl with hl | hl
    · rw [Finset.mem_erase] at hl
      rw [yA l (h.vt.LA hl.2)]
      have := hr.yoff (k := K.card) h.vt hA (h.vt.LA hl.2) (hanti l hl.2 hl.1)
      obtain ⟨g1, g2⟩ := h.floor l hl.2
      constructor <;> linarith
    · rw [yim l hl]
      have a1 : 1 ≤ 48 * (yK K c' v / m) := by
        rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; linarith
      refine ⟨a1, le_trans ?_ a1⟩
      have : dp K s.pos l ≤ 1 := by
        unfold dp
        rw [Finset.card_le_one]
        intro i hi j hj
        rw [Finset.mem_filter] at hi hj
        obtain ⟨q, -, rfl⟩ := memim.1 hl
        by_contra hij
        refine h.sep i hi.1 j hj.1 hij (q :: v) ?_ hi.2.1 hj.2.1
        rw [h.near i hi.1 v hv (SB.sfx_trans sfx_cons hi.2)]; exact SB.cons
      exact_mod_cast this
  · have hc20 : c2 [] = c' [] := c2A [] h.vt.root
    show (s.tm : ℝ) + ∑ i ∈ K, (ec s.kn (s.pos i) (g i) : ℝ) +
      60 * pot K (s.A ∪ im) c2 g ≤ 2 * s.vis.card + K.card + 13000 * K.card * (Q : ℝ) ^ 2 *
        (c2 [] - 1)
    rw [hc20]
    refine acc_op (one_le_qq _) (by linarith) hgl h.acc ?_
    have e1 : ∑ i ∈ K, (ec s.kn (s.pos i) (g i) : ℝ) ≤
        ∑ i ∈ K, (ec s.kn (s.pos i) (s.tgt i) : ℝ) + 3 * xc K s.tgt v := by
      rw [xc_leaf h.vt h.tgtL hv, Finset.card_filter]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases ht : s.tgt i = v
      · rw [ite_eq_left ht, mul_one]
        suffices ec s.kn (s.pos i) (g i) ≤ ec s.kn (s.pos i) (s.tgt i) + 3 by exact_mod_cast this
        by_cases hd : SB v (s.pos i)
        · obtain ⟨q, hq⟩ := suffix_strict hd.1 hd.2
          rw [g3 i q ht hq, ht]
          unfold ec
          rw [ite_eq_left hd]
          by_cases hd' : SB (q :: v) (s.pos i)
          · rw [ite_eq_left hd', List.length_cons]; omega
          · have : q :: v = s.pos i := by
              by_contra h'; exact hd' ⟨hq, h'⟩
            rw [ite_eq_right hd', ← this, dst_self]
            split_ifs <;> omega
        · obtain ⟨q, -, e⟩ := memim.1 (g2 i hi ht)
          rw [e, ht]
          unfold ec
          rw [ite_eq_right hd, ite_eq_right fun h' => hd (SB.sfx_trans sfx_cons h')]
          have a1 := dst_tri (s.pos i) v (q :: v)
          have a2 : dst v (q :: v) ≤ 1 :=
            dst_le ⟨v, List.suffix_rfl, sfx_cons, by rw [List.length_cons]; omega⟩
          split_ifs <;> omega
      · rw [ite_eq_right ht, g1 i ht]; simp
    have e2 : pot K (s.A ∪ im) c2 g ≤ pot K s.A c' s.tgt + xc K s.tgt v := by
      have hun : (s.A ∪ im).erase [] = s.A.erase [] ∪ im := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (s := im)]
        intro h'; obtain ⟨q, -, e⟩ := memim.1 h'; exact absurd e (by simp)
      unfold pot
      rw [hun, Finset.sum_union (Finset.disjoint_left.2 fun w hw hw' =>
        hdisj w hw' (Finset.mem_of_mem_erase hw))]
      refine add_le_add (le_of_eq (Finset.sum_congr rfl fun w hw => ?_)) ?_
      · have := Finset.mem_of_mem_erase hw
        rw [hx w this, yA w this]
      · have e3 := xc_sum hvt gL v (Finset.mem_union_left _ hA) (by
          intro h'
          rcases Finset.mem_union.1 h' with h' | h'
          · exact Finset.notMem_erase _ _ h'
          · exact hdisj _ h' hA)
        rw [hkidv, hx v hA] at e3
        rw [← e3]; push_cast
        refine Finset.sum_le_sum fun w hw => max_le (Nat.cast_nonneg _) ?_
        have : 0 ≤ yK K c2 w := by
          rw [yim w hw]; exact div_nonneg (yy_pos (by linarith)) (by linarith)
        linarith
    have e3 := pot_raise hr h.vt hA (h.half hv) r2 (Finset.Subset.refl _) s.tgt
    have e4 : (xc K s.tgt v : ℝ) ≤ 97 * yK K s.c v := h.x_le hb hv
    have e5 : yK K s.c v ≤ 2 * gn K.card Q s.c c' := by nlinarith
    linarith
  · show _ ≤ (Q : ℝ) * K.card * (c2 [] - s.c [])
    rw [c2A [] h.vt.root]; exact hX.trans hgl

end

section
variable {K : Finset ℕ} {s : St}

/-- The live chain above a leaf: it ends at the root or at a node with another live child. -/
theorem VT.chain {Q : ℕ} {L A : Finset (List ℕ)} {c : List ℕ → ℝ} (h : VT Q L A c) {v : List ℕ}
    (hv : v ∈ L) : (∀ w ∈ A, w <:+ v) ∨ ∃ q p, (q :: p) <:+ v ∧
      (∀ w ∈ A, (q :: p) <:+ w → w <:+ v) ∧ ∃ q1, q1 ≠ q ∧ q1 :: p ∈ A := by
  have key : ∀ u, u <:+ v → (∀ w ∈ A, u <:+ w → w <:+ v) → (∀ w ∈ A, w <:+ v) ∨
      ∃ q p, (q :: p) <:+ v ∧ (∀ w ∈ A, (q :: p) <:+ w → w <:+ v) ∧
        ∃ q1, q1 ≠ q ∧ q1 :: p ∈ A := by
    intro u
    induction u with
    | nil => intro _ h2; exact Or.inl fun w hw => h2 w hw List.nil_suffix
    | cons q p ih =>
      intro h1 h2
      by_cases h3 : ∃ q1, q1 ≠ q ∧ q1 :: p ∈ A
      · exact Or.inr ⟨q, p, h1, h2, h3⟩
      · refine ih (sfx_cons.trans h1) fun w hw hs => ?_
        by_cases e : p = w
        · exact e ▸ sfx_cons.trans h1
        · obtain ⟨q', hq'⟩ := suffix_strict hs e
          have : q' = q := by
            by_contra hne; exact h3 ⟨q', hne, h.sfx hw hq'⟩
          exact h2 w hw (this ▸ hq')
  exact key v List.suffix_rfl fun w hw hs => (h.anti hv hw hs) ▸ List.suffix_rfl

/-- **Deleting** a leaf `v` without unfinished children, with the live chain above it. -/
theorem op_delete (h : SInv K s) (hb : Bal K s) {v : List ℕ} (hv : v ∈ s.L) (hkn : v ∈ s.kn)
    (h0 : uk K s v = ∅) : AllVis s ∨
    ∃ L A g c', SInv K { s with L := L, A := A, tgt := g, c := c' } ∧
      1 / 192 ≤ qq K.card * K.card * (c' [] - s.c []) := by
  classical
  have hno : ∀ q, ∀ i ∈ K, ¬ (q :: v) <:+ s.pos i := fun q i hi hs => by
    have := h.uk_of_pos hi hs; rw [h0] at this; exact Finset.notMem_empty _ this
  have hnd : ∀ i ∈ K, ¬ SB v (s.pos i) := fun i hi hd => by
    obtain ⟨q, hq⟩ := suffix_strict hd.1 hd.2; exact hno q i hi hq
  have hn1 : ∀ u ∈ s.kn, ∀ q ∈ s.cs u, q :: u ∉ s.vis → ¬ v <:+ q :: u := by
    intro u hu q hq hn hs
    rcases List.suffix_cons_iff.1 hs with e | hs
    · exact hn (e ▸ h.knvis hkn)
    by_cases e : v = u
    · subst e
      have := mem_uk (K := K).2 ⟨hq, Or.inl hn⟩
      rw [h0] at this; exact Finset.notMem_empty _ this
    · obtain ⟨i, hi, hui⟩ := h.hole u hu q hq hn v hv ⟨hs, e⟩
      exact hnd i hi (SB.trans_sfx ⟨hs, e⟩ hui)
  have hn2 : ∀ u ∈ s.vis, u ∉ s.kn → ¬ v <:+ u := by
    intro u hu hn hs
    obtain ⟨i, hi, hiu⟩ := (h.kp u hu).resolve_left hn
    exact hnd i hi ⟨hiu ▸ hs, fun e => hn (hiu ▸ e ▸ hkn)⟩
  rcases h.vt.chain hv with hall | ⟨q0, p, hp, hch, q1, hq1, hq1A⟩
  · left
    have hL : ∀ l ∈ s.L, l = v := fun l hl => h.vt.anti hl (h.vt.LA hv) (hall l (h.vt.LA hl))
    intro u hu
    have hk : u ∈ s.kn := by
      by_contra hn
      obtain ⟨l, hl, hs⟩ := h.cov2 u hu hn
      exact hn2 u hu hn (hL l hl ▸ hs)
    refine ⟨hk, fun q hq => ?_⟩
    by_contra hn
    obtain ⟨l, hl, hs⟩ := h.cov1 u hk q hq hn
    exact hn1 u hk q hq hn (hL l hl ▸ hs)
  right
  have hvA := h.vt.LA hv
  have huA := h.vt.sfx hvA hp
  have hpA := h.vt.cl _ _ huA
  have hpL := h.vt.lk _ _ huA
  have hcp := h.vt.one p hpA
  have hcu := h.vt.one _ huA
  have hQ := qq_ne K.card
  set Q := qq K.card with hQdef
  set u0 := q0 :: p with hu0
  have hmem : u0 ∈ kids s.A p := mem_kids.2 ⟨huA, q0, rfl⟩
  have hmem1 : q1 :: p ∈ (kids s.A p).erase u0 :=
    Finset.mem_erase.2 ⟨fun e => hq1 (List.cons.inj e).1, mem_kids.2 ⟨hq1A, q1, rfl⟩⟩
  set S := ∑ u ∈ (kids s.A p).erase u0, (1 + s.c u)⁻¹ ^ Q with hS
  have hS0 : 0 < S := Finset.sum_pos (fun u hu => by
    have := h.vt.one _ (mem_kids.1 (Finset.mem_of_mem_erase hu)).1
    positivity) ⟨_, hmem1⟩
  have e1 : (s.c p)⁻¹ ^ Q = (1 + s.c u0)⁻¹ ^ Q + S := by
    rw [h.vt.eq p hpA hpL, ← Finset.add_sum_erase _ _ hmem]
  obtain ⟨x, hx, hxe⟩ := exists_root hQ hS0
  have hle : s.c p ≤ x⁻¹ := by
    have h2 : x ^ Q ≤ (s.c p)⁻¹ ^ Q := by
      rw [hxe, e1]
      have : 0 ≤ (1 + s.c u0)⁻¹ ^ Q := by positivity
      linarith
    have := inv_anti₀ hx (le_of_pow_le_pow_left₀ hQ (by positivity) h2)
    rwa [inv_inv] at this
  obtain ⟨c', hr, hc'⟩ := raise hQ h.vt p hpA _ hle
  set A' := s.A.filter (¬ u0 <:+ ·) with hA'
  have mA : ∀ {w}, w ∈ A' ↔ w ∈ s.A ∧ ¬ u0 <:+ w := fun {w} => by rw [hA', Finset.mem_filter]
  have hpA' : p ∈ A' := mA.2 ⟨hpA, not_cons_suffix q0 p⟩
  have hLp : ∀ l ∈ s.L, ¬ l <:+ p := fun l hl hs => by
    have := h.vt.anti hl huA (hs.trans sfx_cons)
    rw [this] at hs; exact not_cons_suffix q0 p hs
  have hLA : s.L.erase v ⊆ A' := fun l hl => by
    rw [Finset.mem_erase] at hl
    exact mA.2 ⟨h.vt.LA hl.2, fun hs =>
      hl.1 (h.vt.anti hl.2 hvA (hch l (h.vt.LA hl.2) hs))⟩
  have hkidp : kids A' p = (kids s.A p).erase u0 := by
    ext u
    rw [mem_kids, Finset.mem_erase, mem_kids, mA]
    constructor
    · rintro ⟨⟨h1, h2⟩, q, rfl⟩
      exact ⟨fun e => h2 (e ▸ List.suffix_rfl), h1, q, rfl⟩
    · rintro ⟨h1, h2, q, rfl⟩
      exact ⟨⟨h2, fun hs => h1 (suffix_unique hs List.suffix_rfl (by simp [hu0])).symm⟩, q, rfl⟩
  have hkid : ∀ w ∈ A', w ≠ p → kids A' w = kids s.A w := by
    intro w hw hne
    ext u
    rw [mem_kids, mem_kids, mA]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, q, rfl⟩
      refine ⟨⟨h1, fun hs => ?_⟩, q, rfl⟩
      rcases List.suffix_cons_iff.1 hs with e | hs
      · exact hne (List.cons.inj e).2.symm
      · exact (mA.1 hw).2 hs
  have hvt : VT Q (s.L.erase v) A' c' := by
    refine ⟨mA.2 ⟨h.vt.root, fun hs => by simpa [hu0] using List.suffix_nil.1 hs⟩, ?_, hLA, ?_,
      fun w hw => hr.one h.vt (mA.1 hw).1, ?_, ?_⟩
    · intro q w hw
      obtain ⟨h1, h2⟩ := mA.1 hw
      exact mA.2 ⟨h.vt.cl _ _ h1, fun hs => h2 (hs.trans sfx_cons)⟩
    · intro q w hw hL
      exact h.vt.lk q w (mA.1 hw).1 (Finset.mem_of_mem_erase hL)
    · intro l hl
      have hl' := Finset.mem_of_mem_erase hl
      rw [hr.off l (hLp l hl')]; exact h.vt.le3 l hl'
    · intro w hw hwL
      by_cases hwp : w = p
      · subst hwp
        rw [hkidp, hc', inv_inv, hxe]
        refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨-, q, rfl⟩ := mem_kids.1 (Finset.mem_of_mem_erase hu)
        rw [hr.off _ (not_cons_suffix q w)]
      · have hw' := mA.1 hw
        have : w ∉ s.L := fun hL => hwL (Finset.mem_erase.2 ⟨fun e => hw'.2 (e ▸ hp), hL⟩)
        rw [hkid w hw hwp]
        exact hr.eq_all h.vt hw'.1 this hwp
  obtain ⟨l', hl', hpl'⟩ := hvt.leaf hpA'
  have hl'L := Finset.mem_of_mem_erase hl'
  have hl'v : l' ≠ v := Finset.ne_of_mem_erase hl'
  have hzp : 1 / 2 ≤ zz s.c p := (h.half hv).trans (h.vt.zanti hQ hvA (sfx_cons.trans hp))
  have hzp' : 1 / 2 ≤ zz c' p :=
    ((h.half hl'L).trans (hr.zoff h.vt hpA (h.vt.LA hl'L) (hLp l' hl'L))).trans
      (hvt.zanti hQ (hLA hl') hpl')
  have hgl := hr.gn_le (k := K.card) h.vt
  -- the gain pays for the walks
  have hG : yK K s.c v * (zz s.c p * s.c p) ≤ gn K.card Q s.c c' := by
    refine le_trans ?_ (hr.gain' (k := K.card) (w := p) List.suffix_rfl)
    have hz := h.vt.zpos hpA
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have e2 : yy K.card Q s.c p * (1 - (s.c p / c' p) ^ Q) = yy K.card Q s.c u0 := by
      have h2 : s.c p ^ Q * (s.c p)⁻¹ ^ Q = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
      simp only [yy, hu0, zz_cons, mul_pow]
      rw [hc', div_inv_eq_mul, mul_pow, hxe, div_eq_mul_inv, mul_pow]
      linear_combination (-(K.card * zz s.c p ^ Q : ℝ)) * h2 +
        (K.card * zz s.c p ^ Q * s.c p ^ Q : ℝ) * e1
    rw [e2]
    have h3 := h.vt.zanti hQ hvA hp
    have h4 := h.vt.zpos hvA
    show yy K.card Q s.c v ≤ _
    unfold yy; gcongr
  set G := zz s.c p * s.c p with hGdef
  have hG0 : 1 / 2 ≤ G := by nlinarith
  have f1 := (h.floor v hv).1
  have hX : 1 / 192 ≤ gn K.card Q s.c c' := by nlinarith
  have hxv := h.x_le hb hv
  have lp := (sfx_cons.trans hp).length_le
  have lp' := hpl'.length_le
  have a1 : ((v.length - p.length : ℕ) : ℝ) ≤ 2 * G := by
    have := h.vt.fo hQ hvA (sfx_cons.trans hp)
    rw [← Nat.cast_sub lp] at this
    have h2 := h.half hv
    have h3 := h.vt.one v hvA
    have h4 : (0 : ℝ) ≤ ((v.length - p.length : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have a2 : ((l'.length - p.length : ℕ) : ℝ) ≤ 2 * G := by
    have := h.vt.fo hQ (h.vt.LA hl'L) hpl'
    rw [← Nat.cast_sub lp'] at this
    have h2 := h.half hl'L
    have h3 := h.vt.one l' (h.vt.LA hl'L)
    have h4 : (0 : ℝ) ≤ ((l'.length - p.length : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  set g : ℕ → List ℕ := fun i => if s.tgt i = v then l' else s.tgt i with hg
  have g1 : ∀ i, s.tgt i ≠ v → g i = s.tgt i := fun i hi => by simp only [hg]; rw [ite_eq_right hi]
  have g2 : ∀ i, s.tgt i = v → g i = l' := fun i hi => by simp only [hg]; rw [ite_eq_left hi]
  refine ⟨s.L.erase v, A', g, c', ⟨h.root, h.knvis, h.par, h.kp, h.posv, hvt, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩, hX.trans hgl⟩
  · intro w hw hwL
    have hw' := mA.1 hw
    exact h.inner w hw'.1 fun hL =>
      hwL (Finset.mem_erase.2 ⟨fun e => hw'.2 (e ▸ hp), hL⟩)
  · intro q w hw; exact h.akid q w (mA.1 hw).1
  · intro i hi
    show g i ∈ s.L.erase v
    by_cases ht : s.tgt i = v
    · rw [g2 i ht]; exact hl'
    · rw [g1 i ht]; exact Finset.mem_erase.2 ⟨ht, h.tgtL i hi⟩
  · intro i hi l hl hd
    have hl := Finset.mem_erase.1 hl
    have := h.near i hi l hl.2 hd
    exact (g1 i (this ▸ hl.1)).trans this
  · intro i hi j hj hij u hu hui
    replace hu : SB (g i) u := hu
    by_cases ht : s.tgt i = v
    · rw [g2 i ht] at hu
      exact absurd ((h.near i hi l' hl'L (hu.trans_sfx hui)).symm.trans ht) hl'v
    · rw [g1 i ht] at hu
      exact h.sep i hi j hj hij u hu hui
  · intro u hu q hq hn l hl hd
    exact h.hole u hu q hq hn l (Finset.mem_of_mem_erase hl) hd
  · intro u hu q hq hn
    obtain ⟨l, hl, hs⟩ := h.cov1 u hu q hq hn
    exact ⟨l, Finset.mem_erase.2 ⟨fun e => hn1 u hu q hq hn (e ▸ hs), hl⟩, hs⟩
  · intro u hu hn
    obtain ⟨l, hl, hs⟩ := h.cov2 u hu hn
    exact ⟨l, Finset.mem_erase.2 ⟨fun e => hn2 u hu hn (e ▸ hs), hl⟩, hs⟩
  · intro l hl
    have hl := Finset.mem_of_mem_erase hl
    have := hr.yoff (k := K.card) h.vt hpA (h.vt.LA hl) (hLp l hl)
    obtain ⟨g1, g2⟩ := h.floor l hl
    show 1 ≤ 48 * yK K c' l ∧ (dp K s.pos l : ℝ) ≤ 48 * yK K c' l
    constructor <;> linarith
  · refine acc_op (one_le_qq _) (by linarith) hgl h.acc ?_
    have b1 : ∑ i ∈ K, (ec s.kn (s.pos i) (g i) : ℝ) ≤
        ∑ i ∈ K, (ec s.kn (s.pos i) (s.tgt i) : ℝ) + 3 * dst v l' * xc K s.tgt v := by
      rw [xc_leaf h.vt h.tgtL hv, Finset.card_filter]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases ht : s.tgt i = v
      · rw [ite_eq_left ht, mul_one, g2 i ht, ht]
        exact_mod_cast ec_retarget (Or.inr ⟨hnd i hi, fun hd =>
          hl'v ((h.near i hi l' hl'L hd).symm.trans ht)⟩)
      · rw [ite_eq_right ht, g1 i ht]; simp
    have b2 : (dst v l' : ℝ) ≤ (v.length - p.length : ℕ) + (l'.length - p.length : ℕ) := by
      have : dst v l' ≤ (v.length - p.length) + (l'.length - p.length) :=
        dst_le ⟨p, sfx_cons.trans hp, hpl', by omega⟩
      exact_mod_cast this
    have b3 : pot K A' c' g ≤ pot K A' c' s.tgt +
        (l'.length - p.length : ℕ) * xc K s.tgt v := by
      rw [← card_between hvt (hLA hl') hpl', Finset.card_filter]
      unfold pot
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have hle : xc K g w ≤ xc K s.tgt w + (if SB p w ∧ w <:+ l' then 1 else 0) * xc K s.tgt v := by
        by_cases hw : SB p w ∧ w <:+ l'
        · rw [ite_eq_left hw, one_mul, xc_leaf h.vt h.tgtL hv]
          unfold xc
          refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases ht : s.tgt i = v
          · exact Or.inr ⟨hi.1, ht⟩
          · rw [g1 i ht] at hi; exact Or.inl hi
        · rw [ite_eq_right hw, zero_mul, add_zero]
          unfold xc
          refine Finset.card_le_card fun i hi => ?_
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨hi.1, ?_⟩
          by_cases ht : s.tgt i = v
          · have hs := hi.2
            rw [g2 i ht] at hs
            rw [ht]
            rcases List.suffix_or_suffix_of_suffix hs hpl' with h1 | h1
            · exact h1.trans (sfx_cons.trans hp)
            · by_cases e : p = w
              · exact e ▸ sfx_cons.trans hp
              · exact absurd ⟨⟨h1, e⟩, hs⟩ hw
          · rw [← g1 i ht]; exact hi.2
      have hle' : (xc K g w : ℝ) ≤ xc K s.tgt w +
          (if SB p w ∧ w <:+ l' then 1 else 0) * xc K s.tgt v := by exact_mod_cast hle
      have h5 : (0 : ℝ) ≤ (if SB p w ∧ w <:+ l' then 1 else 0) * xc K s.tgt v := by
        split_ifs <;> simp
      have h3 := le_max_left (0 : ℝ) ((xc K s.tgt w : ℝ) - yK K c' w - 15 / 16)
      have h4 := le_max_right (0 : ℝ) ((xc K s.tgt w : ℝ) - yK K c' w - 15 / 16)
      exact max_le (by linarith) (by linarith)
    have b4 := pot_raise hr h.vt hpA hzp hzp' (Finset.filter_subset _ _ : A' ⊆ s.A) s.tgt
    have b5 : (3 * dst v l' + 60 * (l'.length - p.length : ℕ) : ℝ) * xc K s.tgt v ≤
        (132 * G) * (97 * yK K s.c v) :=
      mul_le_mul (by linarith) hxv (Nat.cast_nonneg _) (by linarith)
    show _ + 60 * pot K A' c' g ≤ _
    linarith

/-! ## Normal states -/

/-- **A normal state**: no leaf is overloaded, and every known leaf has at least as many unfinished
children as targets. -/
structure Nor (K : Finset ℕ) (s : St) : Prop where
  inv : SInv K s
  bal : Bal K s
  nrm : ∀ v ∈ s.L, v ∈ s.kn → (uk K s v).Nonempty ∧ xc K s.tgt v ≤ (uk K s v).card

theorem VT.cnil {Q : ℕ} {L A : Finset (List ℕ)} {c : List ℕ → ℝ} (h : VT Q L A c) (hQ : Q ≠ 0)
    {l : List ℕ} (hl : l ∈ L) : c [] ≤ l.length + 3 := by
  have h1 := h.fo' hQ (h.LA hl) List.nil_suffix
  have h2 := h.zle hQ (h.LA hl)
  have h3 := h.zpos (h.LA hl)
  have h4 := h.le3 l hl
  have h5 := h.one l (h.LA hl)
  simp only [zz, List.length_nil, Nat.cast_zero, sub_zero, one_mul, mul_one] at h1
  nlinarith

/-- **Every state can be made normal**, unless every node is visited. -/
theorem normalize (hK : K.Nonempty) : ∀ s : St, SInv K s → AllVis s ∨
    ∃ L A g c, Nor K { s with L := L, A := A, tgt := g, c := c } := by
  have hk : (0 : ℝ) < K.card := by exact_mod_cast Finset.card_pos.2 hK
  have hq : (0 : ℝ) < qq K.card := by exact_mod_cast one_le_qq K.card
  have hM : (0 : ℝ) < qq K.card * K.card := by positivity
  have key : ∀ N : ℕ, ∀ s : St, SInv K s →
      (qq K.card * K.card : ℝ) * ((s.kn.sup List.length : ℕ) + 4 - s.c []) < N * (1 / 192) →
      AllVis s ∨ ∃ L A g c, Nor K { s with L := L, A := A, tgt := g, c := c } := by
    intro N
    induction N with
    | zero =>
      intro s h hlt
      exfalso
      obtain ⟨l, hl, -⟩ := h.vt.leaf h.vt.root
      have h1 := h.vt.cnil (qq_ne _) hl
      have h2 : l.length ≤ s.kn.sup List.length + 1 := by
        cases l with
        | nil => simp
        | cons q p =>
          have hpA := h.vt.cl _ _ (h.vt.LA hl)
          have := Finset.le_sup (f := List.length)
            (h.inner p hpA (h.vt.lk _ _ (h.vt.LA hl)))
          rw [List.length_cons]; omega
      have h3 : (l.length : ℝ) ≤ (s.kn.sup List.length : ℕ) + 1 := by exact_mod_cast h2
      have h4 : 0 ≤ (qq K.card * K.card : ℝ) * ((s.kn.sup List.length : ℕ) + 4 - s.c []) :=
        mul_nonneg hM.le (by linarith)
      simp only [Nat.cast_zero, zero_mul] at hlt
      linarith
    | succ N ih =>
      intro s h hlt
      push_cast at hlt
      obtain ⟨g, hg, hb⟩ := rebalance h
      by_cases hn : ∀ v ∈ s.L, v ∈ s.kn → (uk K s v).Nonempty ∧ xc K g v ≤ (uk K s v).card
      · exact Or.inr ⟨s.L, s.A, g, s.c, ⟨hg, hb, hn⟩⟩
      push Not at hn
      obtain ⟨v, hv, hkn, hbad⟩ := hn
      have fin : ∀ L A g' c', SInv K { s with L := L, A := A, tgt := g', c := c' } →
          1 / 192 ≤ (qq K.card * K.card : ℝ) * (c' [] - s.c []) →
          AllVis s ∨ ∃ L A g c, Nor K { s with L := L, A := A, tgt := g, c := c } := by
        intro L A g' c' h1 h2
        refine ih { s with L := L, A := A, tgt := g', c := c' } h1 ?_
        show (qq K.card * K.card : ℝ) * ((s.kn.sup List.length : ℕ) + 4 - c' []) < _
        linarith
      by_cases h0 : uk K s v = ∅
      · rcases op_delete hg hb hv hkn h0 with h1 | ⟨L, A, g', c', h1, h2⟩
        · exact Or.inl h1
        · exact fin L A g' c' h1 h2
      · have hne := Finset.nonempty_iff_ne_empty.2 h0
        have h1 : 1 ≤ (uk K s v).card := Finset.card_pos.2 hne
        by_cases hc : s.c v ≤ 2
        · obtain ⟨c', h2, h3⟩ := op_grow hg hb hv h1 (hbad hne) hc
          exact fin s.L s.A g c' h2 h3
        · obtain ⟨L, A, g', c', h2, h3⟩ := op_expand hg hb hv hkn h1 (hbad hne) (not_le.1 hc).le
          exact fin L A g' c' h2 h3
  intro s h
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((qq K.card * K.card : ℝ) * ((s.kn.sup List.length : ℕ) + 4 - s.c []) * 192)
  exact key N s h (by linarith)

theorem SInv_init (hK : K.Nonempty) : SInv K St.init := by
  classical
  have hk : (1 : ℝ) ≤ K.card := by exact_mod_cast Finset.card_pos.2 hK
  have hy : yK K St.init.c [] = K.card := by simp [yK, yy, zz]
  have hnsb : ¬ SB [] [] := fun h => h.2 rfl
  have hA : ∀ {w}, w ∈ St.init.A ↔ w = [] := by simp [St.init]
  have hL : ∀ {w}, w ∈ St.init.L ↔ w = [] := by simp [St.init]
  have hv : ∀ {w}, w ∈ St.init.vis ↔ w = [] := by simp [St.init]
  have hkn : ∀ {w}, w ∉ St.init.kn := by simp [St.init]
  obtain ⟨i0, hi0⟩ := hK
  refine ⟨hv.2 rfl, fun w hw => absurd hw hkn, fun q p h => absurd (hv.1 h) (by simp),
    fun p hp => Or.inr ⟨i0, hi0, (hv.1 hp).symm⟩, fun i _ => hv.2 rfl,
    ⟨hA.2 rfl, fun q p h => absurd (hA.1 h) (by simp), fun w hw => hw,
      fun q p h => absurd (hA.1 h) (by simp), fun _ _ => le_rfl, fun _ _ => by simp [St.init],
      fun p hp hL' => absurd (hL.2 (hA.1 hp)) hL'⟩,
    fun p hp hL' => absurd (hL.2 (hA.1 hp)) hL', fun q p h => absurd (hA.1 h) (by simp),
    fun i _ => hL.2 rfl, fun i _ v hv' _ => (hL.1 hv').symm, ?_, fun u hu => absurd hu hkn,
    fun u hu => absurd hu hkn, fun u hu _ => ⟨[], hL.2 rfl, List.nil_suffix⟩, ?_, ?_⟩
  · intro i _ j _ _ u hu hui
    exact absurd (List.suffix_nil.1 hui) fun e => hu.2 e.symm
  · intro l hl
    rw [hL.1 hl, hy]
    have : dp K St.init.pos [] = 0 := by
      unfold dp; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ => hnsb
    rw [this]
    constructor
    · linarith
    · simp
  · have h1 : ∀ i, ec St.init.kn (St.init.pos i) (St.init.tgt i) = 1 := by
      intro i
      show ec ∅ [] [] = 1
      unfold ec; rw [ite_eq_right hnsb, dst_self]; simp
    have h2 : pot K St.init.A St.init.c St.init.tgt = 0 := by simp [pot, St.init]
    simp only [h1, h2]
    simp [St.init]

end

/-! ## One round -/

/-- The move of a robot: stay, go up, or go down through a child port. -/
inductive Go
  | stay
  | up
  | dn (q : ℕ)

/-- The position after a move. -/
def npos (p : List ℕ) : Go → List ℕ
  | .stay => p
  | .up => p.tail
  | .dn q => q :: p

/-- A choice of different dangling ports for the robots at their targets. -/
def Pick (K : Finset ℕ) (s : St) (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ K, s.tgt i = s.pos i → s.pos i ∈ s.kn → f i ∈ s.cs (s.pos i) ∧ f i :: s.pos i ∉ s.vis) ∧
  ∀ i ∈ K, ∀ j ∈ K, s.tgt i = s.pos i → s.tgt j = s.pos j → s.pos i ∈ s.kn → s.pos i = s.pos j →
    f i = f j → i = j

open Classical in
/-- The chosen ports. -/
noncomputable def pk (K : Finset ℕ) (s : St) : ℕ → ℕ := if h : ∃ f, Pick K s f then h.choose else 0

open Classical in
/-- **The move of robot `i`** that sees the child ports `c`. Below its target it goes depth-first;
at its target it takes its dangling port, or waits one round when the ports of the target are not
yet known to the team; elsewhere it walks to its target. -/
noncomputable def act (K : Finset ℕ) (s : St) (c : Finset ℕ) (i : ℕ) : Go :=
  if SB (s.tgt i) (s.pos i) then
    (if h : ∃ q ∈ c, q :: s.pos i ∉ s.vis then .dn h.choose else .up)
  else if s.tgt i = s.pos i then (if s.pos i ∈ s.kn then .dn (pk K s i) else .stay)
  else if h : ∃ q, (q :: s.pos i) <:+ s.tgt i then .dn h.choose else .up

open Classical in
/-- **The robots of `J` move** (all of them in the synchronous model, the activated ones in the
asynchronous model); `o i` is the set of the child ports robot `i` sees. -/
noncomputable def mv (K J : Finset ℕ) (s : St) (o : ℕ → Finset ℕ) : St where
  vis := s.vis ∪ J.image fun i => npos (s.pos i) (act K s (o i) i)
  kn := s.kn ∪ J.image s.pos
  cs := fun p => if h : ∃ i ∈ J, s.pos i = p then o h.choose else s.cs p
  pos := fun i => if i ∈ J then npos (s.pos i) (act K s (o i) i) else s.pos i
  tm := s.tm + J.card
  L := s.L
  A := s.A
  tgt := s.tgt
  c := s.c

section
variable {K : Finset ℕ} {s : St}

/-- At a normal state the robots at a known leaf find different dangling ports. -/
theorem Nor.pick (h : Nor K s) : Pick K s (pk K s) := by
  classical
  have key : ∀ v : List ℕ, ∃ f : ℕ → ℕ, v ∈ s.L → v ∈ s.kn →
      (∀ i ∈ K, s.tgt i = v → s.pos i = v → f i ∈ s.cs v ∧ f i :: v ∉ s.vis) ∧
      ∀ i ∈ K, ∀ j ∈ K, s.tgt i = v → s.pos i = v → s.tgt j = v → s.pos j = v →
        f i = f j → i = j := by
    intro v
    by_cases hv : v ∈ s.L ∧ v ∈ s.kn
    swap
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hv⟩
    obtain ⟨hvL, hkn⟩ := hv
    set R := K.filter fun i => s.tgt i = v ∧ s.pos i = v with hR
    set F := (s.cs v).filter fun q => q :: v ∉ s.vis with hF
    have hcard : R.card ≤ F.card := by
      have h1 := (h.nrm v hvL hkn).2
      rw [xc_leaf h.inv.vt h.inv.tgtL hvL] at h1
      have h2 : R.card + dp K s.pos v ≤ (K.filter fun i => s.tgt i = v).card := by
        unfold dp
        rw [← Finset.card_union_of_disjoint]
        · refine Finset.card_le_card fun i hi => ?_
          rw [Finset.mem_union, hR, Finset.mem_filter, Finset.mem_filter] at hi
          rw [Finset.mem_filter]
          rcases hi with hi | hi
          · exact ⟨hi.1, hi.2.1⟩
          · exact ⟨hi.1, h.inv.near i hi.1 v hvL hi.2⟩
        · rw [Finset.disjoint_left]
          intro i hi hi'
          rw [hR, Finset.mem_filter] at hi
          exact (Finset.mem_filter.1 hi').2.2 hi.2.2.symm
      have h3 : uk K s v ⊆ F ∪ (K.filter fun i => SB v (s.pos i)).image
          (fun i => if hd : ∃ q, (q :: v) <:+ s.pos i then hd.choose else 0) := by
        intro q hq
        obtain ⟨h4, h5⟩ := mem_uk.1 hq
        rw [Finset.mem_union]
        by_cases hn : q :: v ∉ s.vis
        · exact Or.inl (Finset.mem_filter.2 ⟨h4, hn⟩)
        · obtain ⟨i, hi, hs⟩ := h5.resolve_left hn
          refine Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, SB.cons.trans_sfx hs⟩, ?_⟩)
          have hex : ∃ q, (q :: v) <:+ s.pos i := ⟨q, hs⟩
          rw [dite_eq_left hex]
          exact (List.cons.inj (suffix_unique hex.choose_spec hs (by simp))).1
      have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
      have h5 := Finset.card_image_le (s := K.filter fun i => SB v (s.pos i))
        (f := fun i => if hd : ∃ q, (q :: v) <:+ s.pos i then hd.choose else 0)
      unfold dp at h2
      omega
    obtain ⟨e⟩ : Nonempty (R ↪ F) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
    refine ⟨fun i => if hi : i ∈ R then (e ⟨i, hi⟩).1 else 0, fun _ _ => ⟨?_, ?_⟩⟩
    · intro i hi h1 h2
      have hiR : i ∈ R := Finset.mem_filter.2 ⟨hi, h1, h2⟩
      simp only [hiR, dite_true]
      exact Finset.mem_filter.1 (e ⟨i, hiR⟩).2
    · intro i hi j hj h1 h2 h3 h4 he
      have hiR : i ∈ R := Finset.mem_filter.2 ⟨hi, h1, h2⟩
      have hjR : j ∈ R := Finset.mem_filter.2 ⟨hj, h3, h4⟩
      simp only [hiR, hjR, dite_true] at he
      exact congrArg Subtype.val (e.injective (Subtype.ext he))
  choose f hf using key
  have hex : ∃ f, Pick K s f := by
    refine ⟨fun i => f (s.pos i) i, ?_, ?_⟩
    · intro i hi ht hk
      exact (hf (s.pos i) (ht ▸ h.inv.tgtL i hi) hk).1 i hi ht rfl
    · intro i hi j hj ht ht' hk he hfe
      refine (hf (s.pos i) (ht ▸ h.inv.tgtL i hi) hk).2 i hi j hj ht rfl (ht'.trans he.symm)
        he.symm ?_
      simpa only [he] using hfe
  unfold pk
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- The cases of a move. -/
theorem act_cases (h : Nor K s) {i : ℕ} (hi : i ∈ K) (c : Finset ℕ)
    (hc : s.pos i ∈ s.kn → s.cs (s.pos i) = c) :
    -- depth-first, down
    (SB (s.tgt i) (s.pos i) ∧ ∃ q ∈ c, q :: s.pos i ∉ s.vis ∧ act K s c i = .dn q) ∨
    -- depth-first, up
    (SB (s.tgt i) (s.pos i) ∧ (∀ q ∈ c, q :: s.pos i ∈ s.vis) ∧ act K s c i = .up) ∨
    -- at the target, known
    (s.tgt i = s.pos i ∧ s.pos i ∈ s.kn ∧ ∃ q ∈ c, q :: s.pos i ∉ s.vis ∧ q = pk K s i ∧
      act K s c i = .dn q) ∨
    -- at the target, not known
    (s.tgt i = s.pos i ∧ s.pos i ∉ s.kn ∧ act K s c i = .stay) ∨
    -- towards the target, down
    (¬ SB (s.tgt i) (s.pos i) ∧ s.tgt i ≠ s.pos i ∧ ∃ q, (q :: s.pos i) <:+ s.tgt i ∧
      act K s c i = .dn q) ∨
    -- towards the target, up
    (¬ SB (s.tgt i) (s.pos i) ∧ s.tgt i ≠ s.pos i ∧ ¬ s.pos i <:+ s.tgt i ∧
      act K s c i = .up) := by
  classical
  by_cases h1 : SB (s.tgt i) (s.pos i)
  · by_cases h2 : ∃ q ∈ c, q :: s.pos i ∉ s.vis
    · refine Or.inl ⟨h1, _, h2.choose_spec.1, h2.choose_spec.2, ?_⟩
      unfold act; rw [ite_eq_left h1, dite_eq_left h2]
    · refine Or.inr (Or.inl ⟨h1, ?_, ?_⟩)
      · intro q hq; by_contra hn; exact h2 ⟨q, hq, hn⟩
      · unfold act; rw [ite_eq_left h1, dite_eq_right h2]
  · by_cases h2 : s.tgt i = s.pos i
    · by_cases h3 : s.pos i ∈ s.kn
      · obtain ⟨p1, p2⟩ := h.pick.1 i hi h2 h3
        refine Or.inr (Or.inr (Or.inl ⟨h2, h3, _, hc h3 ▸ p1, p2, rfl, ?_⟩))
        unfold act; rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3, ?_⟩)))
        unfold act; rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
    · by_cases h3 : ∃ q, (q :: s.pos i) <:+ s.tgt i
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, _, h3.choose_spec, ?_⟩))))
        unfold act; rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left h3]
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, ?_, ?_⟩))))
        · intro hs; exact h3 (suffix_strict hs (Ne.symm h2))
        · unfold act; rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right h3]

/-- **A round keeps the invariant.** -/
theorem SInv.mv {ch : List ℕ → Finset ℕ} (h : Nor K s) {J : Finset ℕ} (hJ : J ⊆ K)
    {o : ℕ → Finset ℕ} (hcs : ∀ p ∈ s.kn, s.cs p = ch p) (ho : ∀ i ∈ J, o i = ch (s.pos i)) :
    SInv K (mv K J s o) ∧ (∀ p ∈ (mv K J s o).kn, (mv K J s o).cs p = ch p) := by
  classical
  have I := h.inv
  set p' : ℕ → List ℕ := fun i => if i ∈ J then npos (s.pos i) (act K s (o i) i) else s.pos i
    with hp'
  have pJ : ∀ {i}, i ∈ J → p' i = npos (s.pos i) (act K s (o i) i) := fun hi => ite_eq_left hi
  have pN : ∀ {i}, i ∉ J → p' i = s.pos i := fun hi => ite_eq_right hi
  have cases := fun i (hi : i ∈ J) =>
    act_cases h (hJ hi) (o i) fun hk => (hcs _ hk).trans (ho i hi).symm
  have hcs' : ∀ p ∈ (PolylogGame.mv K J s o).kn, (PolylogGame.mv K J s o).cs p = ch p := by
    intro p hp
    show (if h : ∃ i ∈ J, s.pos i = p then o h.choose else s.cs p) = _
    split_ifs with he
    · rw [ho _ he.choose_spec.1, he.choose_spec.2]
    · rcases Finset.mem_union.1 hp with hp | hp
      · exact hcs p hp
      · obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hp
        exact absurd ⟨i, hi, e⟩ he
  have mkn : ∀ {p}, p ∈ (PolylogGame.mv K J s o).kn ↔ p ∈ s.kn ∨ ∃ i ∈ J, s.pos i = p := by
    intro p; show p ∈ s.kn ∪ _ ↔ _; rw [Finset.mem_union, Finset.mem_image]
  have mvis : ∀ {p}, p ∈ (PolylogGame.mv K J s o).vis ↔ p ∈ s.vis ∨ ∃ i ∈ J, p' i = p := by
    intro p; show p ∈ s.vis ∪ _ ↔ _; rw [Finset.mem_union, Finset.mem_image]
    refine or_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => ?_)
    rw [pJ hi]
  have knv : ∀ {p}, p ∈ (PolylogGame.mv K J s o).kn → p ∈ s.vis := by
    intro p hp
    rcases mkn.1 hp with hp | ⟨i, hi, rfl⟩
    · exact I.knvis hp
    · exact I.posv i (hJ hi)
  have posv' : ∀ i ∈ K, p' i ∈ (PolylogGame.mv K J s o).vis := by
    intro i hi
    by_cases hiJ : i ∈ J
    · exact mvis.2 (Or.inr ⟨i, hiJ, rfl⟩)
    · rw [pN hiJ]; exact mvis.2 (Or.inl (I.posv i hi))
  have newJ : ∀ i ∈ K, p' i ∉ s.vis → i ∈ J := by
    intro i hi hn; by_contra hiJ
    rw [pN hiJ] at hn; exact hn (I.posv i hi)
  have tL := I.tgtL
  have anti2 : ∀ {u v}, u ∈ s.L → v ∈ s.L → ¬ SB u v := fun hu hv hs =>
    hs.2 (I.vt.anti hu (I.vt.LA hv) hs.1)
  -- a new position is old, or a step towards the target, or a new node below the target
  have form : ∀ i ∈ K, (p' i <:+ s.pos i) ∨ (p' i <:+ s.tgt i) ∨
      (p' i ∉ s.vis ∧ s.tgt i <:+ s.pos i ∧ ∃ q ∈ ch (s.pos i), p' i = q :: s.pos i) := by
    intro i hiK
    by_cases hi : i ∈ J
    swap
    · rw [pN hi]; exact Or.inl List.suffix_rfl
    rw [pJ hi]
    rcases cases i hi with ⟨a, q, b, c, e⟩ | ⟨a, b, e⟩ | ⟨a, b, q, c, d, -, e⟩ | ⟨a, b, e⟩ |
      ⟨a, b, q, c, e⟩ | ⟨a, b, c, e⟩ <;> rw [e]
    · exact Or.inr (Or.inr ⟨c, a.1, q, ho i hi ▸ b, rfl⟩)
    · exact Or.inl (List.tail_suffix _)
    · exact Or.inr (Or.inr ⟨d, a ▸ List.suffix_rfl, q, ho i hi ▸ c, rfl⟩)
    · exact Or.inl List.suffix_rfl
    · exact Or.inr (Or.inl c)
    · exact Or.inl (List.tail_suffix _)
  have hnear : ∀ i ∈ K, ∀ v ∈ s.L, SB v (p' i) → s.tgt i = v := by
    intro i hi v hv hd
    rcases form i hi with a | a | ⟨-, a, q, -, e⟩
    · exact I.near i hi v hv (hd.trans_sfx a)
    · exact absurd (hd.trans_sfx a) (anti2 hv (tL i hi))
    · rw [e] at hd
      rcases List.suffix_or_suffix_of_suffix a hd.of_cons with b | b
      · exact I.vt.anti (tL i hi) (I.vt.LA hv) b
      · exact (I.vt.anti hv (I.vt.LA (tL i hi)) b).symm
  -- two robots do not enter the same new node below a leaf
  have ninj : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → s.tgt i <:+ s.pos i → s.tgt j <:+ s.pos j →
      p' i ∉ s.vis → p' i ≠ p' j := by
    intro i hi j hj hij ti tj hn he
    have down : ∀ i ∈ K, s.tgt i <:+ s.pos i → p' i ∉ s.vis → ∃ q, p' i = q :: s.pos i ∧
        (SB (s.tgt i) (s.pos i) ∨ s.tgt i = s.pos i ∧ s.pos i ∈ s.kn ∧ q = pk K s i) := by
      intro i hiK ti hn
      have hi := newJ i hiK hn
      rw [pJ hi] at hn ⊢
      rcases cases i hi with ⟨a, q, b, c, e⟩ | ⟨a, b, e⟩ | ⟨a, b, q, c, d, d', e⟩ | ⟨a, b, e⟩ |
        ⟨a, b, q, c, e⟩ | ⟨a, b, c, e⟩ <;> rw [e] at hn ⊢
      · exact ⟨q, rfl, Or.inl a⟩
      · exact absurd (I.vsfx (I.posv i hiK) (List.tail_suffix _)) hn
      · exact ⟨q, rfl, Or.inr ⟨a, b, d'⟩⟩
      · exact absurd (I.posv i hiK) hn
      · exact absurd ⟨ti, b⟩ a
      · exact absurd ⟨ti, b⟩ a
    obtain ⟨q, e1, d1⟩ := down i hi ti hn
    obtain ⟨q', e2, d2⟩ := down j hj tj (he ▸ hn)
    rw [e1, e2] at he
    obtain ⟨hq, hpos⟩ := List.cons.inj he
    rcases d1 with d1 | ⟨a1, b1, c1⟩
    · exact I.sep i hi j hj hij (s.pos i) d1 List.suffix_rfl (hpos ▸ List.suffix_rfl)
    · rcases d2 with d2 | ⟨a2, b2, c2⟩
      · exact I.sep j hj i hi (Ne.symm hij) (s.pos j) d2 List.suffix_rfl (hpos ▸ List.suffix_rfl)
      · exact hij (h.pick.2 i hi j hj a1 a2 b1 hpos (c1.symm.trans (hq.trans c2)))
  have hvis' : s.vis ⊆ (PolylogGame.mv K J s o).vis := fun p hp => mvis.2 (Or.inl hp)
  have hkn' : s.kn ⊆ (PolylogGame.mv K J s o).kn := fun p hp => mkn.2 (Or.inl hp)
  refine ⟨⟨hvis' I.root, fun p hp => hvis' (knv hp), ?_, ?_, ?_, I.vt, ?_, ?_, tL, hnear, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, hcs'⟩
  · intro q p hp
    have main : p ∈ (PolylogGame.mv K J s o).kn ∧ q ∈ ch p := by
      have old : q :: p ∈ s.vis → p ∈ (PolylogGame.mv K J s o).kn ∧ q ∈ ch p := fun hp => by
        obtain ⟨a, b⟩ := I.par q p hp
        exact ⟨hkn' a, hcs p a ▸ b⟩
      rcases mvis.1 hp with hp | ⟨i, hi, e⟩
      · exact old hp
      · rcases form i (hJ hi) with a | a | ⟨-, -, q', b, e'⟩
        · exact old (I.vsfx (I.posv i (hJ hi)) (e ▸ a))
        · have hA := I.vt.sfx (I.vt.LA (tL i (hJ hi))) (e ▸ a)
          have hk := I.inner p (I.vt.cl _ _ hA) (I.vt.lk _ _ hA)
          exact ⟨hkn' hk, hcs p hk ▸ I.akid q p hA⟩
        · rw [e] at e'
          obtain ⟨rfl, rfl⟩ := List.cons.inj e'
          exact ⟨mkn.2 (Or.inr ⟨i, hi, rfl⟩), b⟩
    exact ⟨main.1, by rw [hcs' p main.1]; exact main.2⟩
  · intro p hp
    rcases mvis.1 hp with hp | ⟨i, hi, e⟩
    · rcases I.kp p hp with a | a
      · exact Or.inl (hkn' a)
      · obtain ⟨i, hi, e⟩ := a
        by_cases hiJ : i ∈ J
        · exact Or.inl (mkn.2 (Or.inr ⟨i, hiJ, e⟩))
        · exact Or.inr ⟨i, hi, (pN hiJ).trans e⟩
    · exact Or.inr ⟨i, hJ hi, e⟩
  · exact posv'
  · intro p hp hpL; exact hkn' (I.inner p hp hpL)
  · intro q p hp
    have hk := I.inner p (I.vt.cl _ _ hp) (I.vt.lk _ _ hp)
    rw [hcs' p (hkn' hk), ← hcs p hk]; exact I.akid q p hp
  · -- sep
    intro i hi j hj hij u hu hui huj
    replace hu : SB (s.tgt i) u := hu
    replace hui : u <:+ p' i := hui
    replace huj : u <:+ p' j := huj
    have hnt : ∀ j ∈ K, ¬ u <:+ s.tgt j := fun j hj hs =>
      anti2 (tL i hi) (tL j hj) (hu.trans_sfx hs)
    have split : ∀ j ∈ K, u <:+ p' j → u <:+ s.pos j ∨
        (u = p' j ∧ p' j ∉ s.vis ∧ s.tgt j <:+ s.pos j) := by
      intro j hj huj
      rcases form j hj with a | a | ⟨a, b, q, -, e⟩
      · exact Or.inl (huj.trans a)
      · exact absurd (huj.trans a) (hnt j hj)
      · rw [e] at huj
        rcases List.suffix_cons_iff.1 huj with e' | e'
        · exact Or.inr ⟨e'.trans e.symm, a, b⟩
        · exact Or.inl e'
    rcases split i hi hui with a | ⟨a, a', a''⟩ <;> rcases split j hj huj with b | ⟨b, b', b''⟩
    · exact I.sep i hi j hj hij u hu a b
    · exact b' (b ▸ I.vsfx (I.posv i hi) a)
    · exact a' (a ▸ I.vsfx (I.posv j hj) b)
    · exact ninj i hi j hj hij a'' b'' a' (a.symm.trans b)
  · -- hole
    intro u hu q hq hn v hv hd
    have hqch : q ∈ ch u := by rw [← hcs' u hu]; exact hq
    have hn' : q :: u ∉ s.vis := fun h' => hn (hvis' h')
    obtain ⟨i, hi, hui⟩ : ∃ i ∈ K, u <:+ s.pos i := by
      rcases mkn.1 hu with hk | ⟨i, hi, e⟩
      · exact I.hole u hk q (by rw [hcs u hk]; exact hqch) hn' v hv hd
      · exact ⟨i, hJ hi, e ▸ List.suffix_rfl⟩
    refine ⟨i, hi, ?_⟩
    have ht := I.near i hi v hv (hd.trans_sfx hui)
    have hsb : SB (s.tgt i) (s.pos i) := ht ▸ hd.trans_sfx hui
    show u <:+ p' i
    by_cases hiJ : i ∈ J
    swap
    · rw [pN hiJ]; exact hui
    rw [pJ hiJ]
    rcases cases i hiJ with ⟨a, q', b, c, e⟩ | ⟨a, b, e⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
    · rw [e]; exact hui.trans sfx_cons
    · rw [e]
      show u <:+ (s.pos i).tail
      cases hp : s.pos i with
      | nil => rw [hp] at hui; exact hui
      | cons q' p =>
        rw [hp] at hui
        rcases List.suffix_cons_iff.1 hui with e' | e'
        · exfalso
          rw [← hp] at e'
          exact hn' (e' ▸ b q (by rw [ho i hiJ, ← e']; exact hqch))
        · exact e'
    · exact absurd a hsb.2
    · exact absurd a hsb.2
    · exact absurd hsb a
    · exact absurd hsb a
  · -- cov1
    intro u hu q hq hn
    have hqch : q ∈ ch u := by rw [← hcs' u hu]; exact hq
    by_cases hk : u ∈ s.kn
    · exact I.cov1 u hk q (by rw [hcs u hk]; exact hqch) fun h' => hn (hvis' h')
    · obtain ⟨v, hv, hs⟩ := I.cov2 u (knv hu) hk
      exact ⟨v, hv, hs.trans sfx_cons⟩
  · -- cov2
    intro u hu hn
    by_cases hstay : u ∈ s.vis
    · exact I.cov2 u hstay fun h' => hn (hkn' h')
    have old : u ∉ s.vis := hstay
    obtain ⟨i, hi', e⟩ := (mvis.1 hu).resolve_left old
    have hi := hJ hi'
    rcases form i hi with a | a | ⟨-, a, q, -, e'⟩
    · exact absurd (I.vsfx (I.posv i hi) (e ▸ a)) old
    · refine ⟨s.tgt i, tL i hi, ?_⟩
      by_contra hcon
      have hA := I.vt.sfx (I.vt.LA (tL i hi)) (e ▸ a)
      by_cases hL : u ∈ s.L
      · exact hcon ((I.vt.anti hL (I.vt.LA (tL i hi)) (e ▸ a)) ▸ List.suffix_rfl)
      · exact hn (hkn' (I.inner u hA hL))
    · exact ⟨s.tgt i, tL i hi, by rw [← e, e']; exact a.trans sfx_cons⟩
  · -- floor
    intro l hl
    obtain ⟨f1, f2⟩ := I.floor l hl
    refine ⟨f1, ?_⟩
    show (dp K p' l : ℝ) ≤ 48 * yK K s.c l
    have h1 : dp K p' l ≤ xc K s.tgt l := by
      rw [xc_leaf I.vt tL hl]
      exact Finset.card_le_card fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, hnear i hi.1 l hl hi.2⟩
    have h1' : (dp K p' l : ℝ) ≤ xc K s.tgt l := by exact_mod_cast h1
    rcases h.bal l hl with h2 | h2
    · by_cases h3 : xc K s.tgt l ≤ 1
      · have : (xc K s.tgt l : ℝ) ≤ 1 := by exact_mod_cast h3
        linarith
      · have : (2 : ℝ) ≤ xc K s.tgt l := by exact_mod_cast (by omega : 2 ≤ xc K s.tgt l)
        linarith
    · have h3 : xc K s.tgt l ≤ dp K s.pos l := by
        rw [xc_leaf I.vt tL hl]
        exact Finset.card_le_card fun i hi => by
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, h2 i hi.1 hi.2⟩
      have : (xc K s.tgt l : ℝ) ≤ dp K s.pos l := by exact_mod_cast h3
      linarith
  · -- the account
    set N := K.filter fun i => s.tgt i <:+ s.pos i ∧ p' i ∉ s.vis with hN
    have hNc : N.card + s.vis.card ≤ (PolylogGame.mv K J s o).vis.card := by
      rw [← Finset.card_image_of_injOn (s := N) (f := p') ?_, ← Finset.card_union_of_disjoint ?_]
      · refine Finset.card_le_card (Finset.union_subset (fun p hp => ?_) hvis')
        obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hp
        exact e ▸ posv' i (Finset.mem_filter.1 hi).1
      · rw [Finset.disjoint_left]
        intro p hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
        exact (Finset.mem_filter.1 hi).2.2
      · intro i hi j hj he
        obtain ⟨a, b, c⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
        obtain ⟨a', b', -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
        by_contra hij
        exact ninj i a j a' hij b b' c he
    have hE : ∀ i ∈ K, ec (PolylogGame.mv K J s o).kn (p' i) (s.tgt i) + (if i ∈ J then 1 else 0) ≤
        ec s.kn (s.pos i) (s.tgt i) +
          2 * (if s.tgt i <:+ s.pos i ∧ p' i ∉ s.vis then 1 else 0) := by
      intro i hi
      have hb : (if s.tgt i ∈ (PolylogGame.mv K J s o).kn then 0 else 1) ≤
          (if s.tgt i ∈ s.kn then 0 else 1) := by
        by_cases hk : s.tgt i ∈ s.kn
        · rw [ite_eq_left hk, ite_eq_left (hkn' hk)]
        · rw [ite_eq_right hk]; split_ifs <;> omega
      have hsb' : SB (s.tgt i) (p' i) → s.tgt i ≠ s.pos i → SB (s.tgt i) (s.pos i) := by
        intro hd hne
        rcases form i hi with a | a | ⟨-, a, -⟩
        · exact hd.trans_sfx a
        · exact absurd (hd.trans_sfx a) (anti2 (tL i hi) (tL i hi))
        · exact ⟨a, hne⟩
      by_cases hiJ : i ∈ J
      swap
      · rw [ite_eq_right hiJ, pN hiJ]
        unfold ec
        split_ifs at hb ⊢ <;> omega
      rw [ite_eq_left hiJ]
      rcases cases i hiJ with ⟨a, q, b, c, e⟩ | ⟨a, b, e⟩ | ⟨a, b, q, c, d, -, e⟩ | ⟨a, b, e⟩ |
        ⟨a, b, q, c, e⟩ | ⟨a, b, c, e⟩
      · have e1 : p' i = q :: s.pos i := by rw [pJ hiJ, e]; rfl
        have h1 : SB (s.tgt i) (q :: s.pos i) := a.trans_sfx sfx_cons
        rw [e1, ite_eq_left ⟨a.1, c⟩]
        unfold ec
        rw [ite_eq_left h1, ite_eq_left a, List.length_cons]
        have := a.lt; omega
      · have e1 : p' i = (s.pos i).tail := by rw [pJ hiJ, e]; rfl
        rw [e1]
        have hlt := a.lt
        obtain ⟨q, p, hp⟩ : ∃ q p, s.pos i = q :: p := by
          cases hp : s.pos i with
          | nil => rw [hp] at hlt; simp at hlt
          | cons q p => exact ⟨q, p, rfl⟩
        unfold ec
        rw [ite_eq_left a, hp, List.tail_cons]
        rw [hp] at a hlt
        rw [List.length_cons] at hlt ⊢
        by_cases ht : s.tgt i = p
        · have hk : p ∈ (PolylogGame.mv K J s o).kn := hkn' (I.par q p (hp ▸ I.posv i hi)).1
          rw [ht, ite_eq_right fun h' : SB p p => h'.2 rfl, dst_self, ite_eq_left hk]
          omega
        · rw [ite_eq_left ⟨a.of_cons, ht⟩]; omega
      · have e1 : p' i = q :: s.pos i := by rw [pJ hiJ, e]; rfl
        rw [e1, ite_eq_left ⟨a ▸ List.suffix_rfl, d⟩, a]
        unfold ec
        rw [ite_eq_left SB.cons, List.length_cons]; omega
      · have e1 : p' i = s.pos i := by rw [pJ hiJ, e]; rfl
        have hk : s.pos i ∈ (PolylogGame.mv K J s o).kn := mkn.2 (Or.inr ⟨i, hiJ, rfl⟩)
        rw [e1, a]
        unfold ec
        rw [ite_eq_right fun h' : SB (s.pos i) (s.pos i) => h'.2 rfl,
          ite_eq_right fun h' : SB (s.pos i) (s.pos i) => h'.2 rfl, dst_self, ite_eq_left hk,
          ite_eq_right b]
        omega
      · have e1 : p' i = q :: s.pos i := by rw [pJ hiJ, e]; rfl
        have h1 := dst_dn c
        have h2 : ¬ SB (s.tgt i) (p' i) := fun h' => a (hsb' h' b)
        rw [e1] at h2 ⊢
        unfold ec
        rw [ite_eq_right h2, ite_eq_right a]
        omega
      · have e1 : p' i = (s.pos i).tail := by rw [pJ hiJ, e]; rfl
        have h2 : ¬ SB (s.tgt i) (p' i) := fun h' => a (hsb' h' b)
        rw [e1] at h2 ⊢
        cases hp : s.pos i with
        | nil => rw [hp] at c; exact absurd List.nil_suffix c
        | cons q p =>
          rw [hp] at a c h2
          have h1 := dst_up c
          unfold ec
          rw [List.tail_cons] at h2 ⊢
          rw [ite_eq_right h2, ite_eq_right a]
          omega
    have hS := Finset.sum_le_sum hE
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter,
      ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hJ, ← hN] at hS
    have hS' : (∑ i ∈ K, (ec (PolylogGame.mv K J s o).kn (p' i) (s.tgt i) : ℝ)) + J.card ≤
        ∑ i ∈ K, (ec s.kn (s.pos i) (s.tgt i) : ℝ) + 2 * N.card := by exact_mod_cast hS
    have hNc' : (N.card : ℝ) + s.vis.card ≤ (PolylogGame.mv K J s o).vis.card := by exact_mod_cast hNc
    have hacc := I.acc
    show ((s.tm + J.card : ℕ) : ℝ) +
      ∑ i ∈ K, (ec (PolylogGame.mv K J s o).kn (p' i) (s.tgt i) : ℝ) + 60 * pot K s.A s.c s.tgt ≤
      2 * (PolylogGame.mv K J s o).vis.card + K.card +
        13000 * K.card * (qq K.card : ℝ) ^ 2 * (s.c [] - 1)
    push_cast
    linarith

end

/-! ## The whole run -/

open Classical in
/-- **A normal state** for the same map and positions. If there is none, every node is visited, and
no leaf is left. -/
noncomputable def nrm (K : Finset ℕ) (s : St) : St :=
  if h : ∃ x : Finset (List ℕ) × Finset (List ℕ) × (ℕ → List ℕ) × (List ℕ → ℝ),
      Nor K { s with L := x.1, A := x.2.1, tgt := x.2.2.1, c := x.2.2.2 }
  then { s with L := h.choose.1, A := h.choose.2.1, tgt := h.choose.2.2.1, c := h.choose.2.2.2 }
  else { s with L := ∅ }

theorem nrm_frame (K : Finset ℕ) (s : St) : (nrm K s).pos = s.pos ∧ (nrm K s).vis = s.vis ∧
    (nrm K s).tm = s.tm ∧ (nrm K s).kn = s.kn ∧ (nrm K s).cs = s.cs := by
  unfold nrm; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem nrm_spec {K : Finset ℕ} {s : St} (hK : K.Nonempty) (h : SInv K s) :
    Nor K (nrm K s) ∨ (nrm K s).L = ∅ ∧ AllVis (nrm K s) := by
  unfold nrm
  split_ifs with he
  · exact Or.inl he.choose_spec
  · refine Or.inr ⟨rfl, ?_⟩
    rcases normalize hK s h with h1 | ⟨L, A, g, c, h1⟩
    · exact h1
    · exact absurd ⟨(L, A, g, c), h1⟩ he

open Classical in
/-- **One round of the algorithm**, in which the robots of `J` move; nothing changes once no leaf is
left. -/
noncomputable def step (K J : Finset ℕ) (s : St) (o : ℕ → Finset ℕ) : St :=
  if s.L = ∅ then s else nrm K (mv K J s o)

/-- The invariant between two rounds. -/
structure Good (ch : List ℕ → Finset ℕ) (K : Finset ℕ) (s : St) : Prop where
  root : [] ∈ s.vis
  nd : ∀ p ∈ s.vis, Nd ch p
  posv : ∀ i ∈ K, s.pos i ∈ s.vis
  hcs : ∀ p ∈ s.kn, s.cs p = ch p
  main : Nor K s ∨ s.L = ∅ ∧ AllVis s

section
variable {ch : List ℕ → Finset ℕ} {K : Finset ℕ} {s : St}

theorem SInv.nd (h : SInv K s) (hcs : ∀ p ∈ s.kn, s.cs p = ch p) : ∀ p ∈ s.vis, Nd ch p := by
  intro p
  induction p with
  | nil => intro _; exact .root
  | cons q p ih =>
    intro hp
    obtain ⟨a, b⟩ := h.par q p hp
    exact .child (ih (h.knvis a)) (hcs p a ▸ b)

theorem Nor.init (hK : K.Nonempty) : Nor K St.init := by
  classical
  have h := SInv_init hK
  have hL : ∀ {w}, w ∈ St.init.L ↔ w = [] := by simp [St.init]
  refine ⟨h, fun l hl => Or.inl ?_, fun v _ hk => absurd hk (by simp [St.init])⟩
  rw [hL.1 hl, xc_nil]
  have : yK K St.init.c [] = K.card := by simp [yK, yy, zz]
  rw [this]; linarith

theorem Good.init (hK : K.Nonempty) : Good ch K St.init := by
  have h := SInv_init hK
  have hcs : ∀ p ∈ St.init.kn, St.init.cs p = ch p := fun p hp => absurd hp (by simp [St.init])
  exact ⟨h.root, h.nd hcs, h.posv, hcs, Or.inl (Nor.init hK)⟩

theorem Good.step (hK : K.Nonempty) (h : Good ch K s) {J : Finset ℕ} (hJ : J ⊆ K)
    {o : ℕ → Finset ℕ} (ho : ∀ i ∈ J, o i = ch (s.pos i)) : Good ch K (step K J s o) := by
  unfold PolylogGame.step
  split_ifs with he
  · exact h
  have hn : Nor K s := h.main.resolve_right fun h' => he h'.1
  obtain ⟨h1, h2⟩ := SInv.mv hn hJ h.hcs ho
  obtain ⟨f1, f2, -, f4, f5⟩ := nrm_frame K (PolylogGame.mv K J s o)
  refine ⟨f2 ▸ h1.root, ?_, ?_, ?_, nrm_spec hK h1⟩
  · rw [f2]; exact h1.nd h2
  · rw [f1, f2]; exact h1.posv
  · rw [f4, f5]; exact h2

/-- When no leaf is left, every node is visited. -/
theorem Good.complete (h : Good ch K s) (hK : K.Nonempty) (he : s.L = ∅) {p : List ℕ}
    (hp : Nd ch p) : p ∈ s.vis := by
  have hf : AllVis s := by
    rcases h.main with h1 | h1
    · obtain ⟨i, hi⟩ := hK
      have := h1.inv.tgtL i hi
      rw [he] at this; exact absurd this (Finset.notMem_empty _)
    · exact h1.2
  induction hp with
  | root => exact h.root
  | @child q p _ hq ih =>
    obtain ⟨a, b⟩ := hf p ih
    exact b q (by rw [h.hcs p a]; exact hq)

/-- **The number of moves** made so far. -/
theorem SInv.tm_le {n D : ℕ} (T : Tree ch n D) (h : SInv K s)
    (hcs : ∀ p ∈ s.kn, s.cs p = ch p) :
    s.tm ≤ 2 * n + K.card + 13000 * (K.card * qq K.card ^ 2 * (D + 2)) := by
  have h1 : s.vis.card ≤ n := T.card _ (h.nd hcs)
  obtain ⟨l, hl, -⟩ := h.vt.leaf h.vt.root
  have h2 : l.length ≤ D := by
    refine T.depth l ?_
    cases l with
    | nil => exact .root
    | cons q p =>
      have hA := h.vt.LA hl
      have hp := h.inner p (h.vt.cl _ _ hA) (h.vt.lk _ _ hA)
      exact .child (h.nd hcs p (h.knvis hp)) (hcs p hp ▸ h.akid q p hA)
  have h3 := h.vt.cnil (qq_ne _) hl
  have h4 : (l.length : ℝ) ≤ D := by exact_mod_cast h2
  have h5 : 0 ≤ ∑ i ∈ K, (ec s.kn (s.pos i) (s.tgt i) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h6 : 0 ≤ pot K s.A s.c s.tgt := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have h9 := h.acc
  have h10 : (13000 * K.card * (qq K.card : ℝ) ^ 2) * (s.c [] - 1) ≤
      (13000 * K.card * (qq K.card : ℝ) ^ 2) * (D + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h11 : (s.vis.card : ℝ) ≤ n := by exact_mod_cast h1
  have h12 : (s.tm : ℝ) ≤ 2 * n + K.card + 13000 * (K.card * (qq K.card : ℝ) ^ 2 * (D + 2)) := by
    linarith
  exact_mod_cast h12

/-- The bound on the number of moves is kept by a round. -/
theorem Good.step_tm {n D : ℕ} (T : Tree ch n D) (h : Good ch K s) {J : Finset ℕ} (hJ : J ⊆ K)
    {o : ℕ → Finset ℕ} (ho : ∀ i ∈ J, o i = ch (s.pos i))
    (hb : s.tm ≤ 2 * n + K.card + 13000 * (K.card * qq K.card ^ 2 * (D + 2))) :
    (PolylogGame.step K J s o).tm ≤
      2 * n + K.card + 13000 * (K.card * qq K.card ^ 2 * (D + 2)) := by
  unfold PolylogGame.step
  split_ifs with he
  · exact hb
  obtain ⟨h1, h2⟩ := SInv.mv (h.main.resolve_right fun h' => he h'.1) hJ h.hcs ho
  rw [(nrm_frame K _).2.2.1]
  exact h1.tm_le T h2

theorem step_pos {J : Finset ℕ} {o : ℕ → Finset ℕ} (h : s.L ≠ ∅) (i : ℕ) :
    (PolylogGame.step K J s o).pos i =
      if i ∈ J then npos (s.pos i) (act K s (o i) i) else s.pos i := by
  unfold PolylogGame.step
  rw [ite_eq_right h, (nrm_frame _ _).1]; rfl

end

/-! ## The port tree of an instance (shared in `Lemmas/PortTree.lean`) -/

open MobilityMatters.Assemble.GraphAgents

/-! ## The registers (shared in `Lemmas/PortTree.lean`) -/

variable {w : GraphAgentInstance} in
theorem Kw_card (hl : Function.Injective w.labels) : (Kw w).card = w.team := by
  unfold Kw; rw [Finset.card_image_of_injective _ hl]; simp

theorem one_le_log (k : ℕ) : 1 ≤ Nat.log2 (max 2 k) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_pos (by norm_num) (le_max_left _ _)

theorem qq_sq_le (k : ℕ) : qq k ^ 2 ≤ 576 * Nat.log2 (max 2 k) ^ 2 := by
  have h1 := one_le_log k
  have h2 : Nat.log2 k ≤ Nat.log2 (max 2 k) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (le_max_right _ _)
  calc qq k ^ 2 ≤ (24 * Nat.log2 (max 2 k)) ^ 2 := Nat.pow_le_pow_left (by unfold qq; omega) 2
    _ = _ := by ring

/-! ## The program of a rule, in the engine with the global view -/

export MobilityMatters.Survey.CollaborativeExploration.PortRule
  (Rule outV prog lightE viewE move_toAct engine_step engine_idle lights_viewE)


end MobilityMatters.Survey.CollaborativeExploration.PolylogGame
