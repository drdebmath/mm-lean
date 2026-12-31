module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

/-!
# Variant `patrolling/segment`: open fence, distinct speeds

**Model (survey `patrolling.json`, Kawamura2015Fence, p. 1-2).** A fence is the segment
`[0, l]`. There are `k` robots with maximal speeds `v 0, …, v (k-1)`. A *schedule* gives each
robot a position function `pos i : [0,∞) → [0,l]` with `|pos i s - pos i t| ≤ v i * |s - t|`;
robots move in both directions and may pass one another. A robot `i` *covers* `(x; t)` if
`pos i s = x` for some `s ∈ [t-1, t)`. A schedule *patrols* the fence if every `(x; t)` with
`x ∈ [0,l]` and `t ≥ 1` is covered (idle time 1, after scaling). The *partition strategy*
patrols length `(v 0 + … + v (k-1)) / 2`. No faults.

**Main lower bound (Theorem 1, p. 2, Fig. 1):** the partition strategy is not optimal. Six
robots with speeds `1,1,1,1,7/3,1/2` patrol a fence of length `7/2 > 41/12`. The proof is the
explicit period-7 schedule of Fig. 1, checked here for every `x ∈ [0,7/2]` and every
`t ≥ 1`.

| source (paper, statement, page) | Lean name | status |
|---|---|---|
| Kawamura2015Fence, model, p. 1-2 | `Schedule`, `Schedule.Covers`, `Schedule.Patrols` | model |
| Kawamura2015Fence, Thm 1, p. 2 (Fig. 1): six robots patrol `7/2 > 41/12` | `partition_not_optimal` | PROVED |
| the schedule is a legal one (speeds, fence) | `schedule6` | PROVED |
| Kawamura2015Fence, remark p. 2: non-optimality for every `k ≥ 6` | — | STATED ONLY |
| Kawamura2015Fence, Thm 2 (equal speeds), Thm 3 (`k = 2`), Thm 4 (`k = 3`): partition optimal | — | STATED ONLY |
| Czyzowicz2011Patrolling Thm 1 (`k=2`); Dumitrescu2014Fence Thm 3 (25/24); Kawamura2020Simple (4/3) | — | STATED ONLY |
| Kawamura2015Fence Fig. 2 (six speed-5 and three speed-1 robots, `50/3`) | — | STATED ONLY |

Reading of Fig. 1 (the paper only draws it): the four speed-1 robots visit the endpoint `0` at
times `1,2,3,4` (mod 7) and bounce between `0` and `7/2`; the speed-7/3 robot goes right in
`3/2`, zig-zags twice in `[7/3, 7/2]` (time 2), goes left in `3/2`, zig-zags twice in
`[0, 7/6]` (time 2); the speed-1/2 robot waits at `7/3` during `[7/6, 7/3]`, walks left to
`7/6` during `[7/3, 14/3]`, waits during `[14/3, 35/6]` and walks right. A numerical check and
the proof below show that this covers everything.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(c) result in its own model, no generated declaration**. Record
`patrolling/segment/lower_bound/Kawamura2015Fence` ("partition is not optimal", precondition
"counterexample with `k = 6` agents"): its catalogue linkage is `UNSUPPORTED_OR_COMMENT_ONLY`, with
no generated declaration, so there is no row to bridge to. `partition_not_optimal` (line 515) is
the content of that record, stated over the paper model of this file (`Schedule`, `Patrols`),
not over the generated `Survey.Patrolling.Models.model_segment`. A bridge needs (i) a generated
row stating non-optimality of the partition strategy and (ii) an embedding of `Schedule` (Lipschitz
position functions, idle time `1`) into that model. The record `result/Kawamura2015Fence`
(`obligation_Kawamura2015Fence_segment_1`, partition optimal for `k = 2, 3`) is STATED ONLY above.
Only the root `MobilityMatters.lean` imports this module.
-/

namespace MobilityMatters.Variants.Patrolling.Segment

/-! ### The model -/

/-- A schedule of `k` robots with maximal speeds `v` on the fence `[0,l]`
(Kawamura2015Fence, p. 1-2). -/
structure Schedule (k : ℕ) (l : ℝ) (v : Fin k → ℝ) where
  pos : Fin k → ℝ → ℝ
  in_fence : ∀ i t, 0 ≤ t → 0 ≤ pos i t ∧ pos i t ≤ l
  speed : ∀ i s t, 0 ≤ s → 0 ≤ t → |pos i s - pos i t| ≤ v i * |s - t|

/-- Some robot is at `x` at a time in `[t-1, t)`. -/
def Schedule.Covers {k : ℕ} {l : ℝ} {v : Fin k → ℝ} (S : Schedule k l v) (x t : ℝ) : Prop :=
  ∃ i s, 0 ≤ s ∧ t - 1 ≤ s ∧ s < t ∧ S.pos i s = x

/-- The schedule patrols `[0,l]` with idle time 1. -/
def Schedule.Patrols {k : ℕ} {l : ℝ} {v : Fin k → ℝ} (S : Schedule k l v) : Prop :=
  ∀ x, 0 ≤ x → x ≤ l → ∀ t, 1 ≤ t → S.Covers x t

/-! ### Periodic functions of period 7 -/

noncomputable def red (t : ℝ) : ℝ := t - 7 * ⌊t / 7⌋

lemma red_nonneg (t : ℝ) : 0 ≤ red t := by
  unfold red; have := Int.floor_le (t / 7); linarith

lemma red_lt (t : ℝ) : red t < 7 := by
  unfold red; have := Int.lt_floor_add_one (t / 7); linarith

lemma red_add_int (t : ℝ) (m : ℤ) : red (t + 7 * m) = red t := by
  have h : ⌊(t + 7 * (m : ℝ)) / 7⌋ = ⌊t / 7⌋ + m := by
    rw [show (t + 7 * (m : ℝ)) / 7 = t / 7 + (m : ℝ) by ring]
    exact Int.floor_add_intCast _ _
  unfold red; rw [h]; push_cast; ring

lemma red_id {t : ℝ} (h0 : 0 ≤ t) (h7 : t < 7) : red t = t := by
  have : ⌊t / 7⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩
  unfold red; rw [this]; simp

/-- The 7-periodic extension of a function on `[0,7]`. -/
noncomputable def per (g : ℝ → ℝ) (t : ℝ) : ℝ := g (red t)

lemma per_add_int (g : ℝ → ℝ) (s : ℝ) (m : ℤ) : per g (s + 7 * m) = per g s := by
  unfold per; rw [red_add_int]

lemma per_at (g : ℝ → ℝ) (h : g 0 = g 7) (w : ℝ) (hw0 : 0 ≤ w) (hw7 : w ≤ 7) (m : ℤ) :
    per g (w + 7 * m) = g w := by
  by_cases hw : w < 7
  · unfold per; rw [red_add_int, red_id hw0 hw]
  · have h7 : w = 7 := le_antisymm hw7 (not_lt.1 hw)
    subst h7
    have e : (7 : ℝ) + 7 * m = 0 + 7 * ((m + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [e]; unfold per; rw [red_add_int, red_id (le_refl 0) (by norm_num)]; exact h

lemma per_lip (g : ℝ → ℝ) (v : ℝ) (hv : 0 ≤ v)
    (hg : ∀ a b, 0 ≤ a → a ≤ 7 → 0 ≤ b → b ≤ 7 → |g a - g b| ≤ v * |a - b|)
    (h07 : g 0 = g 7) (s t : ℝ) : |per g s - per g t| ≤ v * |s - t| := by
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]; exact this t s (le_of_not_ge h)
  unfold per
  have hn : ⌊s / 7⌋ ≤ ⌊t / 7⌋ := Int.floor_le_floor (by linarith)
  rcases hn.lt_or_eq with hlt | heq
  · have h1 : ((⌊s / 7⌋ : ℤ) : ℝ) + 1 ≤ ((⌊t / 7⌋ : ℤ) : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.2 hlt
    have a1 := hg (red s) 7 (red_nonneg s) (red_lt s).le (by norm_num) le_rfl
    have a2 := hg 0 (red t) le_rfl (by norm_num) (red_nonneg t) (red_lt t).le
    have e1 : |red s - 7| = 7 - red s := by rw [abs_of_nonpos (by linarith [red_lt s])]; ring
    have e2 : |(0:ℝ) - red t| = red t := by rw [zero_sub, abs_neg, abs_of_nonneg (red_nonneg t)]
    have e3 : |s - t| = t - s := by rw [abs_of_nonpos (by linarith)]; ring
    have r1 : red s = s - 7 * ⌊s / 7⌋ := rfl
    have r2 : red t = t - 7 * ⌊t / 7⌋ := rfl
    rw [e1] at a1; rw [e2] at a2; rw [e3]
    have := abs_sub_le (g (red s)) (g 7) (g (red t))
    rw [← h07] at this a1
    have key : 7 - red s + red t ≤ t - s := by
      rw [r1, r2]; linarith
    have := mul_le_mul_of_nonneg_left key hv
    nlinarith [this]
  · have : red s - red t = s - t := by unfold red; rw [heq]; ring
    have := hg (red s) (red t) (red_nonneg s) (red_lt s).le (red_nonneg t) (red_lt t).le
    rw [‹red s - red t = s - t›] at this
    exact this

/-! ### The four speed-1 robots -/

noncomputable def g1 (r : ℝ) : ℝ := 7 / 2 - |7 / 2 - r|

lemma g1_zero : g1 0 = g1 7 := by unfold g1; norm_num [abs_of_nonneg, abs_of_nonpos]

lemma g1_lip (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 7) (_ : 0 ≤ b) (_ : b ≤ 7) :
    |g1 a - g1 b| ≤ 1 * |a - b| := by
  have e : g1 a - g1 b = |7 / 2 - b| - |7 / 2 - a| := by unfold g1; ring
  have e2 : (7 / 2 - b) - (7 / 2 - a) = a - b := by ring
  rw [e, one_mul]
  calc _ ≤ |(7 / 2 - b) - (7 / 2 - a)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |a - b| := by rw [e2]

lemma g1_range (r : ℝ) (h0 : 0 ≤ r) (h7 : r ≤ 7) : 0 ≤ g1 r ∧ g1 r ≤ 7 / 2 := by
  unfold g1
  have := abs_nonneg (7 / 2 - r)
  constructor
  · rcases le_total r (7/2) with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  · linarith

/-- Robot starting at `0` at time `φ`, bouncing between `0` and `7/2` at speed 1. -/
noncomputable def fast (φ t : ℝ) : ℝ := per g1 (t - φ)

lemma fast_eq {φ s w : ℝ} {m : ℤ} (hw0 : 0 ≤ w) (hw7 : w ≤ 7) (h : s = φ + w + 7 * m) :
    fast φ s = g1 w := by
  unfold fast
  rw [show s - φ = w + 7 * m by rw [h]; ring]
  exact per_at g1 g1_zero w hw0 hw7 m

lemma fast_up {φ x : ℝ} (m : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ 7 / 2) :
    fast φ (φ + x + 7 * m) = x := by
  rw [fast_eq (m := m) h0 (by linarith) rfl]
  unfold g1; rw [abs_of_nonneg (by linarith)]; ring

lemma fast_down {φ x : ℝ} (m : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ 7 / 2) :
    fast φ (φ + 7 - x + 7 * m) = x := by
  rw [fast_eq (w := 7 - x) (m := m) (by linarith) (by linarith) (by ring)]
  unfold g1; rw [abs_of_nonpos (by linarith)]; ring

lemma fast_add_int (φ s : ℝ) (m : ℤ) : fast φ (s + 7 * m) = fast φ s := by
  unfold fast; rw [show s + 7 * m - φ = (s - φ) + 7 * m by ring]; exact per_add_int _ _ _

/-! ### Lipschitz bound of a piecewise-affine function, piece by piece -/

def LipOn (g : ℝ → ℝ) (v p q : ℝ) : Prop :=
  ∀ a b, p ≤ a → a ≤ q → p ≤ b → b ≤ q → |g a - g b| ≤ v * |a - b|

lemma lipOn_affine {g : ℝ → ℝ} {v m c p q : ℝ} (hm : |m| ≤ v)
    (hg : ∀ r, p ≤ r → r ≤ q → g r = m * r + c) : LipOn g v p q := by
  intro a b ha1 ha2 hb1 hb2
  rw [hg a ha1 ha2, hg b hb1 hb2]
  have : m * a + c - (m * b + c) = m * (a - b) := by ring
  rw [this, abs_mul]
  exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)

lemma lipOn_union {g : ℝ → ℝ} {v p q r : ℝ} (hv : 0 ≤ v) (h1 : LipOn g v p q) (h2 : LipOn g v q r)
    (hpq : p ≤ q) (hqr : q ≤ r) : LipOn g v p r := by
  intro a b ha1 ha2 hb1 hb2
  rcases le_total a q with haq | haq <;> rcases le_total b q with hbq | hbq
  · exact h1 a b ha1 haq hb1 hbq
  · have x1 := h1 a q ha1 haq hpq le_rfl
    have x2 := h2 q b le_rfl hqr hbq hb2
    have := abs_sub_le (g a) (g q) (g b)
    rw [abs_of_nonpos (by linarith : a - q ≤ 0)] at x1
    rw [abs_of_nonpos (by linarith : q - b ≤ 0)] at x2
    rw [abs_of_nonpos (by linarith : a - b ≤ 0)]
    nlinarith
  · have x1 := h2 a q haq ha2 le_rfl hqr
    have x2 := h1 q b hpq le_rfl hb1 hbq
    have := abs_sub_le (g a) (g q) (g b)
    rw [abs_of_nonneg (by linarith : 0 ≤ a - q)] at x1
    rw [abs_of_nonneg (by linarith : 0 ≤ q - b)] at x2
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
    nlinarith
  · exact h2 a b haq ha2 hbq hb2

/-! ### The speed-7/3 robot -/

noncomputable def g5 (r : ℝ) : ℝ :=
  if r ≤ 3/2 then 7/3 * r
  else if r ≤ 2 then 7/2 - 7/3 * (r - 3/2)
  else if r ≤ 5/2 then 7/3 + 7/3 * (r - 2)
  else if r ≤ 3 then 7/2 - 7/3 * (r - 5/2)
  else if r ≤ 7/2 then 7/3 + 7/3 * (r - 3)
  else if r ≤ 5 then 7/2 - 7/3 * (r - 7/2)
  else if r ≤ 11/2 then 7/3 * (r - 5)
  else if r ≤ 6 then 7/6 - 7/3 * (r - 11/2)
  else if r ≤ 13/2 then 7/3 * (r - 6)
  else 7/6 - 7/3 * (r - 13/2)

lemma g5_zero : g5 0 = g5 7 := by unfold g5; norm_num

private lemma g5_piece0 : LipOn g5 (7/3) (0) (3/2) :=
  lipOn_affine (m := 7/3) (c := 0) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g5; split_ifs <;> linarith)
private lemma g5_piece1 : LipOn g5 (7/3) (3/2) (2) :=
  lipOn_affine (m := -7/3) (c := 7) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g5; split_ifs <;> linarith)
private lemma g5_piece2 : LipOn g5 (7/3) (2) (5/2) :=
  lipOn_affine (m := 7/3) (c := -7/3) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g5; split_ifs <;> linarith)
private lemma g5_piece3 : LipOn g5 (7/3) (5/2) (3) :=
  lipOn_affine (m := -7/3) (c := 28/3) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g5; split_ifs <;> linarith)
private lemma g5_piece4 : LipOn g5 (7/3) (3) (7/2) :=
  lipOn_affine (m := 7/3) (c := -14/3) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g5; split_ifs <;> linarith)
private lemma g5_piece5 : LipOn g5 (7/3) (7/2) (5) :=
  lipOn_affine (m := -7/3) (c := 35/3) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g5; split_ifs <;> linarith)
private lemma g5_piece6 : LipOn g5 (7/3) (5) (11/2) :=
  lipOn_affine (m := 7/3) (c := -35/3) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g5; split_ifs <;> linarith)
private lemma g5_piece7 : LipOn g5 (7/3) (11/2) (6) :=
  lipOn_affine (m := -7/3) (c := 14) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g5; split_ifs <;> linarith)
private lemma g5_piece8 : LipOn g5 (7/3) (6) (13/2) :=
  lipOn_affine (m := 7/3) (c := -14) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g5; split_ifs <;> linarith)
private lemma g5_piece9 : LipOn g5 (7/3) (13/2) (7) :=
  lipOn_affine (m := -7/3) (c := 49/3) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g5; split_ifs <;> linarith)

lemma g5_lip (a b : ℝ) (ha0 : 0 ≤ a) (ha7 : a ≤ 7) (hb0 : 0 ≤ b) (hb7 : b ≤ 7) :
    |g5 a - g5 b| ≤ 7 / 3 * |a - b| :=
  (lipOn_union (by norm_num) ((lipOn_union (by norm_num) ((lipOn_union (by norm_num) ((lipOn_union (by norm_num) ((lipOn_union (by norm_num) ((lipOn_union (by norm_num) ((lipOn_union (by norm_num) ((lipOn_union (by norm_num) ((lipOn_union (by norm_num) (g5_piece0) (g5_piece1) (by norm_num) (by norm_num))) (g5_piece2) (by norm_num) (by norm_num))) (g5_piece3) (by norm_num) (by norm_num))) (g5_piece4) (by norm_num) (by norm_num))) (g5_piece5) (by norm_num) (by norm_num))) (g5_piece6) (by norm_num) (by norm_num))) (g5_piece7) (by norm_num) (by norm_num))) (g5_piece8) (by norm_num) (by norm_num))) (g5_piece9) (by norm_num) (by norm_num)) a b ha0 ha7 hb0 hb7

lemma g5_range (r : ℝ) (h0 : 0 ≤ r) (h7 : r ≤ 7) : 0 ≤ g5 r ∧ g5 r ≤ 7 / 2 := by
  unfold g5; split_ifs <;> constructor <;> linarith

lemma g5_p1 {r : ℝ} (h1 : 3/2 ≤ r) (h2 : r ≤ 2) : g5 r = 7/2 - 7/3 * (r - 3/2) := by
  unfold g5; split_ifs <;> linarith
lemma g5_p2 {r : ℝ} (h1 : 5/2 ≤ r) (h2 : r ≤ 3) : g5 r = 7/2 - 7/3 * (r - 5/2) := by
  unfold g5; split_ifs <;> linarith
lemma g5_p3 {r : ℝ} (h1 : 7/2 ≤ r) (h2 : r ≤ 5) : g5 r = 7/2 - 7/3 * (r - 7/2) := by
  unfold g5; split_ifs <;> linarith
lemma g5_p4 {r : ℝ} (h1 : 5 ≤ r) (h2 : r ≤ 11/2) : g5 r = 7/3 * (r - 5) := by
  unfold g5; split_ifs <;> linarith
lemma g5_p5 {r : ℝ} (h1 : 6 ≤ r) (h2 : r ≤ 13/2) : g5 r = 7/3 * (r - 6) := by
  unfold g5; split_ifs <;> linarith
lemma g5_p6 {r : ℝ} (h1 : 13/2 ≤ r) (h2 : r ≤ 7) : g5 r = 7/6 - 7/3 * (r - 13/2) := by
  unfold g5; split_ifs <;> linarith

noncomputable def a5 (t : ℝ) : ℝ := per g5 t

lemma a5_eq {s w : ℝ} {m : ℤ} (hw0 : 0 ≤ w) (hw7 : w ≤ 7) (h : s = w + 7 * m) :
    a5 s = g5 w := by
  unfold a5; rw [h]; exact per_at g5 g5_zero w hw0 hw7 m

/-! ### The speed-1/2 robot -/

noncomputable def g6 (r : ℝ) : ℝ :=
  if r ≤ 7/6 then 7/4 + r/2
  else if r ≤ 7/3 then 7/3
  else if r ≤ 14/3 then 7/3 - (r - 7/3)/2
  else if r ≤ 35/6 then 7/6
  else 7/6 + (r - 35/6)/2

lemma g6_zero : g6 0 = g6 7 := by unfold g6; norm_num

private lemma g6_piece0 : LipOn g6 (1/2) (0) (7/6) :=
  lipOn_affine (m := 1/2) (c := 7/4) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g6; split_ifs <;> linarith)
private lemma g6_piece1 : LipOn g6 (1/2) (7/6) (7/3) :=
  lipOn_affine (m := 0) (c := 7/3) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g6; split_ifs <;> linarith)
private lemma g6_piece2 : LipOn g6 (1/2) (7/3) (14/3) :=
  lipOn_affine (m := -1/2) (c := 7/2) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g6; split_ifs <;> linarith)
private lemma g6_piece3 : LipOn g6 (1/2) (14/3) (35/6) :=
  lipOn_affine (m := 0) (c := 7/6) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g6; split_ifs <;> linarith)
private lemma g6_piece4 : LipOn g6 (1/2) (35/6) (7) :=
  lipOn_affine (m := 1/2) (c := -7/4) (by norm_num [abs_of_neg, abs_of_pos])
    (fun r h1 h2 => by unfold g6; split_ifs <;> linarith)

lemma g6_lip (a b : ℝ) (ha0 : 0 ≤ a) (ha7 : a ≤ 7) (hb0 : 0 ≤ b) (hb7 : b ≤ 7) :
    |g6 a - g6 b| ≤ 1 / 2 * |a - b| :=
  (lipOn_union (by norm_num) ((lipOn_union (by norm_num) ((lipOn_union (by norm_num) ((lipOn_union (by norm_num) (g6_piece0) (g6_piece1) (by norm_num) (by norm_num))) (g6_piece2) (by norm_num) (by norm_num))) (g6_piece3) (by norm_num) (by norm_num))) (g6_piece4) (by norm_num) (by norm_num)) a b ha0 ha7 hb0 hb7

lemma g6_range (r : ℝ) (h0 : 0 ≤ r) (h7 : r ≤ 7) : 0 ≤ g6 r ∧ g6 r ≤ 7 / 2 := by
  unfold g6; split_ifs <;> constructor <;> linarith

lemma g6_p1 {r : ℝ} (h1 : 7/3 ≤ r) (h2 : r ≤ 14/3) : g6 r = 7/3 - (r - 7/3)/2 := by
  unfold g6; split_ifs <;> linarith
lemma g6_p2 {r : ℝ} (h1 : 35/6 ≤ r) (h2 : r ≤ 7) : g6 r = 7/6 + (r - 35/6)/2 := by
  unfold g6; split_ifs <;> linarith

noncomputable def a6 (t : ℝ) : ℝ := per g6 t

lemma a6_eq {s w : ℝ} {m : ℤ} (hw0 : 0 ≤ w) (hw7 : w ≤ 7) (h : s = w + 7 * m) :
    a6 s = g6 w := by
  unfold a6; rw [h]; exact per_at g6 g6_zero w hw0 hw7 m

/-! ### The schedule of Fig. 1 -/

/-- Robots 0..3 are the speed-1 robots (start phases `1,2,3,4`), robot 4 has speed `7/3`,
robot 5 has speed `1/2`. -/
noncomputable def pos6 (i : Fin 6) (t : ℝ) : ℝ :=
  if i.val < 4 then fast ((i.val : ℝ) + 1) t else if i.val = 4 then a5 t else a6 t

noncomputable def speeds6 (i : Fin 6) : ℝ := if i.val < 4 then 1 else if i.val = 4 then 7 / 3 else 1 / 2

lemma pos6_add_int (i : Fin 6) (s : ℝ) (m : ℤ) : pos6 i (s + 7 * m) = pos6 i s := by
  unfold pos6
  split_ifs
  · exact fast_add_int _ _ _
  · exact per_add_int _ _ _
  · exact per_add_int _ _ _

/-- The schedule is a legal one: robots stay on the fence and respect their speed. -/
noncomputable def schedule6 : Schedule 6 (7 / 2) speeds6 where
  pos := pos6
  in_fence := by
    intro i t _
    unfold pos6
    split_ifs
    · exact g1_range _ (red_nonneg _) (red_lt _).le
    · exact g5_range _ (red_nonneg _) (red_lt _).le
    · exact g6_range _ (red_nonneg _) (red_lt _).le
  speed := by
    intro i s t _ _
    unfold pos6 speeds6
    split_ifs
    · unfold fast
      have := per_lip g1 1 zero_le_one g1_lip g1_zero (s - ((i.val : ℝ) + 1)) (t - ((i.val : ℝ) + 1))
      simpa using this
    · exact per_lip g5 (7/3) (by norm_num) g5_lip g5_zero s t
    · exact per_lip g6 (1/2) (by norm_num) g6_lip g6_zero s t

lemma exists_fast (φ : ℝ) (h : φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4) :
    ∃ i : Fin 6, ∀ t, pos6 i t = fast φ t := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨0, fun t => by simp [pos6]⟩
  · exact ⟨1, fun t => by simp [pos6]; norm_num⟩
  · exact ⟨2, fun t => by simp [pos6]; norm_num⟩
  · exact ⟨3, fun t => by simp [pos6]; norm_num⟩

lemma pos6_a5 : ∃ i : Fin 6, ∀ t, pos6 i t = a5 t := ⟨4, fun t => by simp [pos6]⟩
lemma pos6_a6 : ∃ i : Fin 6, ∀ t, pos6 i t = a6 t := ⟨5, fun t => by simp [pos6]⟩

/-! ### Coverage inside one period `ρ ∈ (0,7]` -/

abbrev Cov (x ρ : ℝ) : Prop := ∃ i s, ρ - 1 ≤ s ∧ s < ρ ∧ pos6 i s = x

lemma cov_up_phi (x ρ φ : ℝ) (m : ℤ) (hφ : φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4)
    (h0 : 0 ≤ x) (h1 : x ≤ 7 / 2) (hl : φ + x + 7 * m < ρ) (hu : ρ ≤ φ + x + 7 * m + 1) :
    Cov x ρ := by
  obtain ⟨i, hi⟩ := exists_fast φ hφ
  exact ⟨i, φ + x + 7 * m, by linarith, hl, by rw [hi]; exact fast_up m h0 h1⟩

lemma cov_down_phi (x ρ φ : ℝ) (m : ℤ) (hφ : φ = 1 ∨ φ = 2 ∨ φ = 3 ∨ φ = 4)
    (h0 : 0 ≤ x) (h1 : x ≤ 7 / 2) (hl : φ + 7 - x + 7 * m < ρ)
    (hu : ρ ≤ φ + 7 - x + 7 * m + 1) : Cov x ρ := by
  obtain ⟨i, hi⟩ := exists_fast φ hφ
  exact ⟨i, φ + 7 - x + 7 * m, by linarith, hl, by rw [hi]; exact fast_down m h0 h1⟩

/-- Up-legs: cover `(x+1, x+5]`. -/
lemma cov_up (x ρ : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 7 / 2) (hl : x + 1 < ρ) (hu : ρ ≤ x + 5) :
    Cov x ρ := by
  by_cases c1 : ρ ≤ x + 2
  · exact cov_up_phi x ρ 1 0 (by norm_num) h0 h1 (by simp; linarith) (by simp; linarith)
  by_cases c2 : ρ ≤ x + 3
  · exact cov_up_phi x ρ 2 0 (by norm_num) h0 h1 (by simp; linarith) (by simp; linarith)
  by_cases c3 : ρ ≤ x + 4
  · exact cov_up_phi x ρ 3 0 (by norm_num) h0 h1 (by simp; linarith) (by simp; linarith)
  · exact cov_up_phi x ρ 4 0 (by norm_num) h0 h1 (by simp; linarith) (by simp; linarith)

/-- Down-legs with shift `m`: cover `(8-x+7m, 12-x+7m]`. -/
lemma cov_down (x ρ : ℝ) (m : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ 7 / 2) (hl : 8 - x + 7 * m < ρ)
    (hu : ρ ≤ 12 - x + 7 * m) : Cov x ρ := by
  by_cases c1 : ρ ≤ 9 - x + 7 * m
  · exact cov_down_phi x ρ 1 m (by norm_num) h0 h1 (by linarith) (by linarith)
  by_cases c2 : ρ ≤ 10 - x + 7 * m
  · exact cov_down_phi x ρ 2 m (by norm_num) h0 h1 (by linarith) (by linarith)
  by_cases c3 : ρ ≤ 11 - x + 7 * m
  · exact cov_down_phi x ρ 3 m (by norm_num) h0 h1 (by linarith) (by linarith)
  · exact cov_down_phi x ρ 4 m (by norm_num) h0 h1 (by linarith) (by linarith)

lemma cov_down1 (x ρ : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 7 / 2) (hl : 1 - x < ρ) (hu : ρ ≤ 5 - x) :
    Cov x ρ := cov_down x ρ (-1) h0 h1 (by push_cast; linarith) (by push_cast; linarith)

lemma cov_down0 (x ρ : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 7 / 2) (hl : 8 - x < ρ) (hu : ρ ≤ 12 - x) :
    Cov x ρ := cov_down x ρ 0 h0 h1 (by push_cast; linarith) (by push_cast; linarith)

/-- The speed-7/3 robot, left zig-zags in `[0,7/6]`. -/
lemma cov_a5_left (x ρ : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 7 / 6) (hl : x + 5 < ρ) (hu : ρ ≤ 7) :
    Cov x ρ := by
  obtain ⟨i, hi⟩ := pos6_a5
  by_cases c : ρ ≤ 6 + 3 * x / 7
  · refine ⟨i, 5 + 3 * x / 7, by linarith, by linarith, ?_⟩
    rw [hi, a5_eq (m := 0) (w := 5 + 3 * x / 7) (by linarith) (by linarith) (by simp),
      g5_p4 (by linarith) (by linarith)]; ring
  · refine ⟨i, 6 + 3 * x / 7, by linarith, by linarith, ?_⟩
    rw [hi, a5_eq (m := 0) (w := 6 + 3 * x / 7) (by linarith) (by linarith) (by simp),
      g5_p5 (by linarith) (by linarith)]; ring

/-- Small `ρ` when `x ≤ 1`: the last zig-zag of the previous period. -/
lemma cov_a5_wrap (x ρ : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (hl : 0 < ρ) (hu : ρ ≤ 1 - x) :
    Cov x ρ := by
  obtain ⟨i, hi⟩ := pos6_a5
  refine ⟨i, -(3 * x / 7), by linarith, by linarith, ?_⟩
  rw [hi, a5_eq (m := -1) (w := 7 - 3 * x / 7) (by linarith) (by linarith) (by push_cast; ring),
    g5_p6 (by linarith) (by linarith)]; ring

/-- The speed-7/3 robot, right zig-zags in `[7/3,7/2]`. -/
lemma cov_a5_right (x ρ : ℝ) (h0 : 7 / 3 ≤ x) (h1 : x ≤ 7 / 2) (hl : 5 - x < ρ)
    (hu : ρ ≤ x + 1) : Cov x ρ := by
  obtain ⟨i, hi⟩ := pos6_a5
  set e : ℝ := 3 * (7 / 2 - x) / 7 with he
  have he0 : 0 ≤ e := by rw [he]; linarith
  have he1 : e ≤ 1 / 2 := by rw [he]; linarith
  by_cases c1 : ρ ≤ 5 / 2 + e
  · refine ⟨i, 3 / 2 + e, by linarith, by linarith, ?_⟩
    rw [hi, a5_eq (m := 0) (w := 3 / 2 + e) (by linarith) (by linarith) (by simp),
      g5_p1 (by linarith) (by linarith), he]; ring
  by_cases c2 : ρ ≤ 7 / 2 + e
  · refine ⟨i, 5 / 2 + e, by linarith, by linarith, ?_⟩
    rw [hi, a5_eq (m := 0) (w := 5 / 2 + e) (by linarith) (by linarith) (by simp),
      g5_p2 (by linarith) (by linarith), he]; ring
  · refine ⟨i, 7 / 2 + e, by linarith, by linarith, ?_⟩
    rw [hi, a5_eq (m := 0) (w := 7 / 2 + e) (by linarith) (by linarith) (by simp),
      g5_p3 (by linarith) (by linarith), he]; ring

/-- The speed-1/2 robot walking right: `x ∈ [7/6, 3/2]`. -/
lemma cov_a6_right (x ρ : ℝ) (h0 : 7 / 6 ≤ x) (h1 : x ≤ 3 / 2) (hl : x + 5 < ρ)
    (hu : ρ ≤ 8 - x) : Cov x ρ := by
  obtain ⟨i, hi⟩ := pos6_a6
  refine ⟨i, 2 * x + 7 / 2, by linarith, by linarith, ?_⟩
  rw [hi, a6_eq (m := 0) (w := 2 * x + 7 / 2) (by linarith) (by linarith) (by simp),
    g6_p2 (by linarith) (by linarith)]; ring

/-- The speed-1/2 robot walking left: `x ∈ [2, 7/3]`. -/
lemma cov_a6_left (x ρ : ℝ) (h0 : 2 ≤ x) (h1 : x ≤ 7 / 3) (hl : 5 - x < ρ)
    (hu : ρ ≤ x + 1) : Cov x ρ := by
  obtain ⟨i, hi⟩ := pos6_a6
  refine ⟨i, 7 - 2 * x, by linarith, by linarith, ?_⟩
  rw [hi, a6_eq (m := 0) (w := 7 - 2 * x) (by linarith) (by linarith) (by simp),
    g6_p1 (by linarith) (by linarith)]; ring

/-- Every `(x; ρ)` with `ρ ∈ (0,7]` is covered. -/
lemma cov_period (x ρ : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 7 / 2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 7) :
    Cov x ρ := by
  rcases le_or_gt x (7 / 6) with hA | hA
  · -- x ∈ [0, 7/6]
    by_cases c1 : ρ ≤ x + 5
    · by_cases c2 : ρ ≤ 1 - x
      · exact cov_a5_wrap x ρ h0 (by linarith) hρ0 c2
      · by_cases c3 : ρ ≤ 5 - x
        · exact cov_down1 x ρ h0 h1 (by linarith) c3
        · exact cov_up x ρ h0 h1 (by linarith) c1
    · exact cov_a5_left x ρ h0 hA (by linarith) hρ1
  rcases le_or_gt x (3 / 2) with hB | hB
  · -- x ∈ (7/6, 3/2]
    by_cases c1 : ρ ≤ x + 5
    · by_cases c3 : ρ ≤ 5 - x
      · exact cov_down1 x ρ h0 h1 (by linarith) c3
      · exact cov_up x ρ h0 h1 (by linarith) c1
    · by_cases c2 : ρ ≤ 8 - x
      · exact cov_a6_right x ρ hA.le hB (by linarith) c2
      · exact cov_down0 x ρ h0 h1 (by linarith) (by linarith)
  rcases le_or_gt x 2 with hC | hC
  · -- x ∈ (3/2, 2]
    by_cases c3 : ρ ≤ 5 - x
    · exact cov_down1 x ρ h0 h1 (by linarith) c3
    · by_cases c1 : ρ ≤ x + 5
      · exact cov_up x ρ h0 h1 (by linarith) c1
      · exact cov_down0 x ρ h0 h1 (by linarith) (by linarith)
  -- x > 2
  by_cases c3 : ρ ≤ 5 - x
  · exact cov_down1 x ρ h0 h1 (by linarith) c3
  · by_cases c4 : x + 1 < ρ
    · exact cov_up x ρ h0 h1 c4 (by linarith)
    · rcases le_or_gt x (7 / 3) with hD | hD
      · exact cov_a6_left x ρ hC.le hD (by linarith) (by linarith)
      · exact cov_a5_right x ρ hD.le h1 (by linarith) (by linarith)

/-! ### Theorem 1 -/

lemma schedule6_patrols : schedule6.Patrols := by
  intro x hx0 hx1 t ht
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = ⌈t / 7⌉ - 1 := ⟨⌈t / 7⌉ - 1, by push_cast; ring⟩
  have c1 := Int.ceil_lt_add_one (t / 7)
  have c2 := Int.le_ceil (t / 7)
  obtain ⟨i, s, hs1, hs2, hs3⟩ := cov_period x (t - 7 * n) hx0 hx1 (by linarith) (by linarith)
  refine ⟨i, s + 7 * n, by linarith, by linarith, by linarith, ?_⟩
  show pos6 i (s + 7 * n) = x
  rw [pos6_add_int]; exact hs3

/-- **Kawamura2015Fence, Theorem 1, p. 2 (Fig. 1).** The partition strategy is not optimal:
six robots with speeds `1,1,1,1,7/3,1/2` (partition length `41/12`) patrol a fence of
length `7/2 > 41/12`. -/
theorem partition_not_optimal :
    ∃ (v : Fin 6 → ℝ) (l : ℝ), (∀ i, 0 < v i) ∧ (∑ i, v i) / 2 < l ∧
      ∃ S : Schedule 6 l v, S.Patrols := by
  refine ⟨speeds6, 7 / 2, ?_, ?_, schedule6, schedule6_patrols⟩
  · intro i; unfold speeds6; split_ifs <;> norm_num
  · simp [Fin.sum_univ_succ, speeds6]; norm_num

end MobilityMatters.Variants.Patrolling.Segment
