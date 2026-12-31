module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: the charges of our rule are not linear

Hub task #7010, obligation O6 (`ChargeLinear`) of the design for `compact_skyline` in CompactDesign.lean
(hub task #7004). **O6 is false**: `not_chargeLinear`. This refutes *our own* rule (the order of the
rounds and the loop-erased routes), not `compact_skyline` (hub task #1765), and it says nothing about the
printed schedule of [Michail2019Transformation] Theorem 19 (p. 32), which the rule replaces.

| Source | Lean name | Status |
|---|---|---|
| O6 of hub task #7004 (own; cf. [Michail2019Transformation] Thm 19 p. 32) | `not_chargeLinear` : `¬ ChargeLinear` | PROVED (the negation; no hypothesis) |
| the first `3 m` rounds of the rule on the comb with `m` teeth (own) | `LComb.isRun` | PROVED (hypothesis: `0 < m`) |
| their charges add up to at least `3 (m - 1) ^ 2` (own) | `LComb.charge_ge` | PROVED (hypothesis: `M < m`, for `3 M + 1` rounds and `3 M ^ 2`) |
| the comb has at most `15 m + 10` modules (own) | `LComb.ncard_le` | PROVED |
| [Michail2019Transformation] Theorem 19 itself; `compact_skyline` (#1765) | none | NOT STATED here |

## The comb

A corridor closed on the left: floor `y = 0`, ceiling `y = 4` (both for `-1 ≤ x ≤ 3 m`), wall `x = -1`.
Tooth `j < m` hangs from the ceiling and has the shape of an L: `(3 j + 1, 3)`, `(3 j + 1, 2)` and the tip
`(3 j + 2, 2)`. The anchor is `(3 m, 0)`, and the line grows to its right.

The scan passes the floor, the wall and the ceiling up to the first tooth, all cut vertices
(`scan_tooth`), so the teeth leave from the closed end outwards, in three rounds each:

* the tip (`round1`): the corridor below the tooth has height 1, the contour visits its cell
  `(3 j + 1, 1)` before and after it goes round the closed end, and the loop erasure leaves a walk of
  `3 m + 1` moves straight to the line;
* the two other modules (`round2`, `round3`) walk round the closed end; the last one has
  `3 m + 6 j + 6` moves; it reaches the cell `(3 j + 4, 1)` with move `6 j + 6` and leaves it with move
  `6 j + 7` (moves counted from 0).

The first move of the next tip ends in `(3 j + 4, 1)`, so its local lag is at least `6 j + 8` (`lag_tip`).
No module is parked, no contact is plugged and nothing is released. The proof uses O1-O5, O7 and O8
nowhere.

**Consequence.** `exists_finished` and `compactSkyline_of_design` (CompactDesign.lean) have
`ChargeLinear` as a hypothesis, so they hold vacuously; the rule must be changed before the other
obligations help hub task #1765. In the simulations (notes of hub task #7010) the greedy timetable of the
same plan needed `29.66 n` steps at `n = 729`, as much as the charge, so another charge for the same plan
is not expected to help; that is a measurement, not a theorem.

Axioms: propext, Classical.choice, Quot.sound.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.LComb

open MobilityMatters.Problems (unit4 rot90)

/-! ## The contour steps by the direction of the support -/

section Steps
variable {S : Set Cell} {x y : ℤ}

theorem st_ext {a b c d : ℤ} {v : Cell} (h1 : a = c) (h2 : b = d) :
    (((a, b), v) : Cell × Cell) = ((c, d), v) := by rw [h1, h2]

theorem fwd_up1 (h : (x - 1, y) ∈ S) : fwd S ((x, y), (0, 1)) = ((x, y), (-1, 0)) := by
  simp [fwd, rot90, ← sub_eq_add_neg, h]

theorem fwd_up2 (h : (x - 1, y) ∉ S) (h' : (x - 1, y + 1) ∈ S) :
    fwd S ((x, y), (0, 1)) = ((x - 1, y), (0, 1)) := by
  simp [fwd, rot90, ← sub_eq_add_neg, h, h']

theorem fwd_up3 (h : (x - 1, y) ∉ S) (h' : (x - 1, y + 1) ∉ S) :
    fwd S ((x, y), (0, 1)) = ((x - 1, y + 1), (1, 0)) := by
  simp [fwd, rot90, ← sub_eq_add_neg, h, h']

theorem fwd_right1 (h : (x, y + 1) ∈ S) : fwd S ((x, y), (1, 0)) = ((x, y), (0, 1)) := by
  simp [fwd, rot90, h]

theorem fwd_right2 (h : (x, y + 1) ∉ S) (h' : (x + 1, y + 1) ∈ S) :
    fwd S ((x, y), (1, 0)) = ((x, y + 1), (1, 0)) := by
  simp [fwd, rot90, h, h']

theorem fwd_left1 (h : (x, y - 1) ∈ S) : fwd S ((x, y), (-1, 0)) = ((x, y), (0, -1)) := by
  simp [fwd, rot90, ← sub_eq_add_neg, h]

theorem fwd_left2 (h : (x, y - 1) ∉ S) (h' : (x - 1, y - 1) ∈ S) :
    fwd S ((x, y), (-1, 0)) = ((x, y - 1), (-1, 0)) := by
  simp [fwd, rot90, ← sub_eq_add_neg, h, h']

theorem fwd_left3 (h : (x, y - 1) ∉ S) (h' : (x - 1, y - 1) ∉ S) :
    fwd S ((x, y), (-1, 0)) = ((x - 1, y - 1), (0, 1)) := by
  simp [fwd, rot90, ← sub_eq_add_neg, h, h']

theorem fwd_down2 (h : (x + 1, y) ∉ S) (h' : (x + 1, y - 1) ∈ S) :
    fwd S ((x, y), (0, -1)) = ((x + 1, y), (0, -1)) := by
  simp [fwd, rot90, ← sub_eq_add_neg, h, h']

theorem fwd_down3 (h : (x + 1, y) ∉ S) (h' : (x + 1, y - 1) ∉ S) :
    fwd S ((x, y), (0, -1)) = ((x + 1, y - 1), (-1, 0)) := by
  simp [fwd, rot90, ← sub_eq_add_neg, h, h']

theorem bwd_left1 (h : (x, y + 1) ∈ S) : bwd S ((x, y), (-1, 0)) = ((x, y), (0, 1)) := by
  simp [bwd, rot90, h]

theorem bwd_left2 (h : (x, y + 1) ∉ S) (h' : (x - 1, y + 1) ∈ S) :
    bwd S ((x, y), (-1, 0)) = ((x, y + 1), (-1, 0)) := by
  simp [bwd, rot90, ← sub_eq_add_neg, h, h']

theorem bwd_left3 (h : (x, y + 1) ∉ S) (h' : (x - 1, y + 1) ∉ S) :
    bwd S ((x, y), (-1, 0)) = ((x - 1, y + 1), (0, -1)) := by
  simp [bwd, rot90, ← sub_eq_add_neg, h, h']

theorem bwd_down1 (h : (x - 1, y) ∈ S) : bwd S ((x, y), (0, -1)) = ((x, y), (-1, 0)) := by
  simp [bwd, rot90, h]

theorem bwd_down2 (h : (x - 1, y) ∉ S) (h' : (x - 1, y - 1) ∈ S) :
    bwd S ((x, y), (0, -1)) = ((x - 1, y), (0, -1)) := by
  simp [bwd, rot90, ← sub_eq_add_neg, h, h']

theorem bwd_up1 (h : (x + 1, y) ∈ S) : bwd S ((x, y), (0, 1)) = ((x, y), (1, 0)) := by
  simp [bwd, rot90, h]

theorem bwd_up2 (h : (x + 1, y) ∉ S) (h' : (x + 1, y + 1) ∈ S) :
    bwd S ((x, y), (0, 1)) = ((x + 1, y), (0, 1)) := by
  simp [bwd, rot90, h, h']

theorem bwd_up3 (h : (x + 1, y) ∉ S) (h' : (x + 1, y + 1) ∉ S) :
    bwd S ((x, y), (0, 1)) = ((x + 1, y + 1), (-1, 0)) := by
  simp [bwd, rot90, h, h']

theorem bwd_right2 (h : (x, y - 1) ∉ S) (h' : (x + 1, y - 1) ∈ S) :
    bwd S ((x, y), (1, 0)) = ((x, y - 1), (1, 0)) := by
  simp [bwd, rot90, h, h']

theorem bwd_right3 (h : (x, y - 1) ∉ S) (h' : (x + 1, y - 1) ∉ S) :
    bwd S ((x, y), (1, 0)) = ((x + 1, y - 1), (0, 1)) := by
  simp [bwd, rot90, h, h']

end Steps

/-! ## Connected and disconnected shapes -/

/-- Neighbours in coordinates. -/
theorem adj_iff {a b c d : ℤ} : grid.Adj (a, b) (c, d) ↔
    (c = a + 1 ∧ d = b) ∨ (c = a ∧ d = b + 1) ∨ (c = a - 1 ∧ d = b) ∨ (c = a ∧ d = b - 1) := by
  simp [grid, unit4, ← sub_eq_add_neg]

/-- A shape is connected if every module but one has a neighbour of smaller measure. -/
theorem conn_of_descent {S : Set Cell} {o : Cell} (ho : o ∈ S) (μ : Cell → ℕ)
    (h : ∀ p ∈ S, p ≠ o → ∃ q ∈ S, grid.Adj p q ∧ μ q < μ p) : ConnectedShape S := by
  have key : ∀ n : ℕ, ∀ p : S, μ p.1 = n → (inducedGrid S).Reachable p ⟨o, ho⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp
      by_cases hpo : p.1 = o
      · have : p = ⟨o, ho⟩ := Subtype.ext hpo
        rw [this]
      · obtain ⟨q, hq, had, hlt⟩ := h p.1 p.2 hpo
        have hadj : (inducedGrid S).Adj p ⟨q, hq⟩ := had
        exact hadj.reachable.trans (ih (μ q) (hp ▸ hlt) ⟨q, hq⟩ rfl)
  have hne : Nonempty S := ⟨⟨o, ho⟩⟩
  exact SimpleGraph.Connected.mk (preconnected := fun u v =>
    (key _ u rfl).trans (key _ v rfl).symm) (nonempty := hne)

/-- A shape with a part that no neighbour leaves is not connected. -/
theorem not_conn {S : Set Cell} (P : Cell → Prop) {a b : Cell} (ha : a ∈ S) (hb : b ∈ S)
    (hPa : P a) (hPb : ¬ P b) (hcl : ∀ p ∈ S, ∀ q ∈ S, grid.Adj p q → P p → P q) :
    ¬ ConnectedShape S := by
  intro hc
  obtain ⟨w⟩ := (show (inducedGrid S).Connected from hc).preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have key : ∀ (u v : S), (inducedGrid S).Walk u v → P u.1 → P v.1 := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons u v _ hadj _ ih => exact fun hu => ih (hcl u.1 u.2 v.1 v.2 hadj hu)
  exact hPb (key _ _ w hPa)

/-! ## The comb -/

/-- The comb with `m` L-shaped teeth in a corridor closed on the left, during the run: the floor `y = 0`
up to `3 m + L`, the ceiling `y = 4`, the wall `x = -1`, the tips `(3 i + 2, 2)` for `i ≥ A`, the
modules `(3 i + 1, 2)` for `i ≥ B` and `(3 i + 1, 3)` for `i ≥ C`. -/
def Sh (m A B C L : ℤ) : Set Cell :=
  {p | (p.2 = 0 ∧ -1 ≤ p.1 ∧ p.1 ≤ 3 * m + L) ∨ (p.2 = 4 ∧ -1 ≤ p.1 ∧ p.1 ≤ 3 * m) ∨
    (p.1 = -1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 4) ∨ (p.2 = 2 ∧ p.1 % 3 = 2 ∧ 3 * A + 2 ≤ p.1 ∧ p.1 ≤ 3 * m) ∨
    (p.2 = 2 ∧ p.1 % 3 = 1 ∧ 3 * B + 1 ≤ p.1 ∧ p.1 ≤ 3 * m) ∨
    (p.2 = 3 ∧ p.1 % 3 = 1 ∧ 3 * C + 1 ≤ p.1 ∧ p.1 ≤ 3 * m)}

theorem mem_Sh {m A B C L x y : ℤ} : (x, y) ∈ Sh m A B C L ↔
    (y = 0 ∧ -1 ≤ x ∧ x ≤ 3 * m + L) ∨ (y = 4 ∧ -1 ≤ x ∧ x ≤ 3 * m) ∨
    (x = -1 ∧ 0 ≤ y ∧ y ≤ 4) ∨ (y = 2 ∧ x % 3 = 2 ∧ 3 * A + 2 ≤ x ∧ x ≤ 3 * m) ∨
    (y = 2 ∧ x % 3 = 1 ∧ 3 * B + 1 ≤ x ∧ x ≤ 3 * m) ∨
    (y = 3 ∧ x % 3 = 1 ∧ 3 * C + 1 ≤ x ∧ x ≤ 3 * m) := Iff.rfl

theorem mem_del {m A B C L x y a b : ℤ} : (x, y) ∈ Sh m A B C L \ {(a, b)} ↔
    ((y = 0 ∧ -1 ≤ x ∧ x ≤ 3 * m + L) ∨ (y = 4 ∧ -1 ≤ x ∧ x ≤ 3 * m) ∨
    (x = -1 ∧ 0 ≤ y ∧ y ≤ 4) ∨ (y = 2 ∧ x % 3 = 2 ∧ 3 * A + 2 ≤ x ∧ x ≤ 3 * m) ∨
    (y = 2 ∧ x % 3 = 1 ∧ 3 * B + 1 ≤ x ∧ x ≤ 3 * m) ∨
    (y = 3 ∧ x % 3 = 1 ∧ 3 * C + 1 ≤ x ∧ x ≤ 3 * m)) ∧ ¬ (x = a ∧ y = b) := by
  rw [Set.mem_sdiff, mem_Sh, Set.mem_singleton_iff, Prod.mk.injEq]

/-- The distance of a cell of the comb to the corner `(-1, 0)` along the comb. -/
def mu (p : Cell) : ℕ :=
  if p.2 = 0 then (p.1 + 1).toNat else if p.1 = -1 then p.2.toNat else
    if p.2 = 4 then (p.1 + 5).toNat else if p.2 = 3 then (p.1 + 6).toNat else (p.1 + 7).toNat

theorem mu_spec (x y : ℤ) : (y = 0 ∧ mu (x, y) = (x + 1).toNat) ∨
    (y ≠ 0 ∧ x = -1 ∧ mu (x, y) = y.toNat) ∨ (x ≠ -1 ∧ y = 4 ∧ mu (x, y) = (x + 5).toNat) ∨
    (x ≠ -1 ∧ y = 3 ∧ mu (x, y) = (x + 6).toNat) ∨
    (x ≠ -1 ∧ y ≠ 0 ∧ y ≠ 4 ∧ y ≠ 3 ∧ mu (x, y) = (x + 7).toNat) := by
  unfold mu; dsimp only
  by_cases h1 : y = 0
  · simp [h1]
  by_cases h2 : x = -1
  · simp [h1, h2]
  by_cases h3 : y = 4
  · simp [h2, h3]
  by_cases h4 : y = 3 <;> simp [h1, h2, h3, h4]

theorem Sh_conn {m A B C L : ℤ} (hm : 0 ≤ m) (_hL : 0 ≤ L) (hC : 0 ≤ C) (h1 : C ≤ B) (h2 : B ≤ A) :
    ConnectedShape (Sh m A B C L) := by
  refine conn_of_descent (o := (-1, 0)) (by rw [mem_Sh]; omega)
    mu ?_
  rintro ⟨x, y⟩ hp hne
  have hne' : ¬ (x = -1 ∧ y = 0) := fun h => hne (by rw [h.1, h.2])
  have hμ := mu_spec x y
  rw [mem_Sh] at hp
  rcases hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · refine ⟨(x - 1, 0), Or.inl ⟨rfl, ?_⟩, by rw [adj_iff]; omega, ?_⟩
    · dsimp only; omega
    · have := mu_spec (x - 1) 0; omega
  · by_cases hx : x = -1
    · subst hx
      refine ⟨(-1, 3), Or.inr (Or.inr (Or.inl (by dsimp only; omega))), by rw [adj_iff]; omega, ?_⟩
      have := mu_spec (-1) 3; omega
    · refine ⟨(x - 1, 4), Or.inr (Or.inl ⟨rfl, ?_⟩), by rw [adj_iff]; omega, ?_⟩
      · dsimp only; omega
      · have := mu_spec (x - 1) 4; omega
  · refine ⟨(-1, y - 1), Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)), by rw [adj_iff]; omega, ?_⟩
    · dsimp only; omega
    · have := mu_spec (-1) (y - 1); omega
  · refine ⟨(x - 1, 2), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))),
      by rw [adj_iff]; omega, ?_⟩
    · dsimp only; omega
    · have := mu_spec (x - 1) 2; omega
  · refine ⟨(x, 3), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))),
      by rw [adj_iff]; omega, ?_⟩
    · dsimp only; omega
    · have := mu_spec x 3; omega
  · refine ⟨(x, 4), Or.inr (Or.inl ⟨rfl, ?_⟩), by rw [adj_iff]; omega, ?_⟩
    · dsimp only; omega
    · have := mu_spec x 4; omega

theorem Sh_sub_box {m : ℤ} (hm : 0 ≤ m) :
    Sh m 0 0 0 0 ⊆ ↑(Finset.Icc (-1 : ℤ) (3 * m) ×ˢ Finset.Icc (0 : ℤ) 4) := by
  rintro ⟨x, y⟩ hp
  rw [mem_Sh] at hp
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  omega

section Cut
variable {m A B C L : ℤ}

/-- A floor module left of the anchor is a cut vertex. -/
theorem cut_floor (hL : 0 ≤ L) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 3 * m) :
    ¬ ConnectedShape (Sh m A B C L \ {(x, 0)}) := by
  refine not_conn (fun p => p.2 = 0 ∧ x < p.1) (a := (x + 1, 0)) (b := (-1, 4)) ?_ ?_ ?_ ?_ ?_
  · rw [mem_del]; omega
  · rw [mem_del]; omega
  · dsimp only; omega
  · dsimp only; omega
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq had hP
    rw [adj_iff] at had
    rw [mem_del] at hp hq
    dsimp only at hP ⊢
    rcases had with had | had | had | had <;> omega

/-- A module of the wall is a cut vertex. -/
theorem cut_wall (hm : 0 ≤ m) (_hL : 0 ≤ L) (hC : 0 ≤ C) (_hA : C ≤ A) (hB : C ≤ B)
    {y : ℤ} (h0 : 1 ≤ y) (h1 : y ≤ 3) :
    ¬ ConnectedShape (Sh m A B C L \ {(-1, y)}) := by
  refine not_conn (fun p => p.2 = 0 ∨ (p.1 = -1 ∧ p.2 < y)) (a := (-1, 0)) (b := (-1, 4))
    ?_ ?_ ?_ ?_ ?_
  · rw [mem_del]; omega
  · rw [mem_del]; omega
  · dsimp only; omega
  · dsimp only; omega
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq had hP
    rw [adj_iff] at had
    rw [mem_del] at hp hq
    dsimp only at hP ⊢
    rcases had with had | had | had | had <;> omega

/-- A module of the ceiling before the first tooth is a cut vertex. -/
theorem cut_ceil (_hL : 0 ≤ L) (hA : C ≤ A) (hB : C ≤ B) (hC : C < m) {x : ℤ} (h0 : 0 ≤ x)
    (h1 : x ≤ 3 * C) : ¬ ConnectedShape (Sh m A B C L \ {(x, 4)}) := by
  refine not_conn (fun p => 2 ≤ p.2 ∧ x < p.1) (a := (x + 1, 4)) (b := (-1, 0)) ?_ ?_ ?_ ?_ ?_
  · rw [mem_del]; omega
  · rw [mem_del]; omega
  · dsimp only; omega
  · dsimp only; omega
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq had hP
    rw [adj_iff] at had
    rw [mem_del] at hp hq
    dsimp only at hP ⊢
    rcases had with had | had | had | had <;> omega

/-- The top module of a tooth is a cut vertex while the module below it is there. -/
theorem cut_top (hm : 0 ≤ m) (_hL : 0 ≤ L) (h0 : 0 ≤ C) (hC : C < m) :
    ¬ ConnectedShape (Sh m A C C L \ {(3 * C + 1, 3)}) := by
  refine not_conn (fun p => p.2 = 2 ∧ (p.1 = 3 * C + 1 ∨ p.1 = 3 * C + 2)) (a := (3 * C + 1, 2))
    (b := (-1, 0)) ?_ ?_ ?_ ?_ ?_
  · rw [mem_del]; omega
  · rw [mem_del]; omega
  · dsimp only; omega
  · dsimp only; omega
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq had hP
    rw [adj_iff] at had
    rw [mem_del] at hp hq
    dsimp only at hP ⊢
    rcases had with had | had | had | had <;> omega

/-- The middle module of a tooth is a cut vertex while the tip is there. -/
theorem cut_mid (hm : 0 ≤ m) (_hL : 0 ≤ L) (h0 : 0 ≤ C) (hC : C < m) :
    ¬ ConnectedShape (Sh m C C C L \ {(3 * C + 1, 2)}) := by
  refine not_conn (fun p => p.2 = 2 ∧ p.1 = 3 * C + 2) (a := (3 * C + 2, 2))
    (b := (-1, 0)) ?_ ?_ ?_ ?_ ?_
  · rw [mem_del]; omega
  · rw [mem_del]; omega
  · dsimp only; omega
  · dsimp only; omega
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq had hP
    rw [adj_iff] at had
    rw [mem_del] at hp hq
    dsimp only at hP ⊢
    rcases had with had | had | had | had <;> omega

end Cut

/-! ## The scan -/

/-- The scan reaches the contour state `s` without an event. -/
def Scan (r : Cell) (X : Cfg) (s : Cell × Cell) : Prop :=
  ∃ k, up r X k = s ∧ ∀ i < k, Quiet r X i

theorem not_releases {r : Cell} {X : Cfg} (hQ : X.Q = ∅) (x : Cell) : ¬ Releases r X x := by
  rintro ⟨-, ⟨y, hy⟩, hsub⟩
  have := hsub hy
  rw [hQ] at this
  exact this

/-- Without parked modules the scan passes a state whose module cannot leave, unless it crosses a
diagonal contact. -/
theorem Scan.step {r : Cell} {X : Cfg} (hQ : X.Q = ∅) {s s' : Cell × Cell} (h : Scan r X s)
    (hb : bwd X.S s = s') (hm : ¬ Movable r X (sup s))
    (hc : s'.1 = s.1 → sup s + sup s' - s.1 ∈ X.S) : Scan r X s' := by
  obtain ⟨k, hk, hq⟩ := h
  have hk' : up r X (k + 1) = s' := by
    rw [← hb, ← hk]; exact Function.iterate_succ_apply' _ _ _
  refine ⟨k + 1, hk', fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
  · exact hq i hlt
  refine ⟨not_releases hQ _, by rw [hk]; exact hm, ?_⟩
  rintro a ⟨e, -, p, x, x', w, _, _, _, _, hp, hx, hx', ⟨-, -, -, hw, d, -, n, -, e1, e2, e3⟩, -⟩
  rw [hk, hk'] at e
  rw [hk] at hp hx
  rw [hk'] at hx'
  refine hw ?_
  have : w = sup s + sup s' - s.1 := by
    rw [← hx, ← hx', ← hp, e1, e2, e3]; abel
  rw [this]
  exact hc e

/-- The configuration with counters `A`, `B`, `C` and `L` modules added to the line; nothing is
parked. -/
def K (m A B C L : ℕ) : Cfg := ⟨Sh m A B C L, ∅, L⟩

/-- The scan from the end of the line around the closed end to the first tooth. -/
theorem scan_tooth {m A B C L : ℕ} (hA : C ≤ A) (hB : C ≤ B) (hC : C < m) :
    Scan (3 * m, 0) (K m A B C L) ((3 * C, 3), (1, 0)) := by
  have hQ : (K m A B C L).Q = ∅ := rfl
  have h0 : Scan (3 * m, 0) (K m A B C L) ((3 * m + L + 1, 0), (-1, 0)) :=
    ⟨0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hfl : ∀ t : ℕ, t ≤ 3 * m + L →
      Scan (3 * m, 0) (K m A B C L) (((3 * m + L - t : ℤ), 1), (0, -1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine h0.step hQ ((bwd_left3 ?_ ?_).trans (st_ext (by push_cast; ring) (by ring))) ?_ ?_
      · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
      · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
      · rintro ⟨-, h, -⟩
        refine h ?_
        change _ ∧ _
        simp only [sup, Prod.mk_add_mk, K]; omega
      · intro h; simp at h
    | succ t ih =>
      intro ht
      refine (ih (by omega)).step hQ ((bwd_down2 ?_ ?_).trans
        (st_ext (by push_cast; ring) (by ring))) ?_ ?_
      · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
      · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
      · rintro ⟨-, h, -, hcon⟩
        by_cases hx : (3 * m : ℤ) ≤ 3 * m + L - t
        · refine h ?_
          change _ ∧ _
          simp only [sup, Prod.mk_add_mk, K]; omega
        · have e : sup (((3 * m + L - t : ℤ), 1), (0, -1)) = ((3 * m + L - t : ℤ), 0) := by
            simp [sup]
          rw [e] at hcon
          exact cut_floor (by omega) (by omega) (by omega) hcon
      · intro h; simp at h
  have h1 := hfl (3 * m + L) le_rfl
  have h2 : Scan (3 * m, 0) (K m A B C L) ((0, 1), (0, -1)) := by
    have e : ((3 * m + L - ((3 * m + L : ℕ) : ℤ) : ℤ)) = 0 := by push_cast; ring
    rwa [e] at h1
  have h3 : Scan (3 * m, 0) (K m A B C L) ((0, 1), (-1, 0)) := by
    refine h2.step hQ (bwd_down1 ?_) ?_ ?_
    · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · rintro ⟨-, -, -, hcon⟩
      exact cut_floor (x := 0) (by omega) (by omega) (by omega) hcon
    · intro _; change ((-1 : ℤ), (0 : ℤ)) ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
  have h4 : Scan (3 * m, 0) (K m A B C L) ((0, 2), (-1, 0)) := by
    refine h3.step hQ (bwd_left2 ?_ ?_) ?_ ?_
    · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · rintro ⟨-, -, -, hcon⟩
      exact cut_wall (y := 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) hcon
    · intro h; simp at h
  have h5 : Scan (3 * m, 0) (K m A B C L) ((0, 3), (-1, 0)) := by
    refine h4.step hQ (bwd_left2 ?_ ?_) ?_ ?_
    · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · rintro ⟨-, -, -, hcon⟩
      exact cut_wall (y := 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) hcon
    · intro h; simp at h
  have h6 : Scan (3 * m, 0) (K m A B C L) ((0, 3), (0, 1)) := by
    refine h5.step hQ (bwd_left1 ?_) ?_ ?_
    · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · rintro ⟨-, -, -, hcon⟩
      exact cut_wall (y := 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) hcon
    · intro _; change ((-1 : ℤ), (4 : ℤ)) ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
  have hce : ∀ t : ℕ, t ≤ 3 * C →
      Scan (3 * m, 0) (K m A B C L) (((t : ℤ), 3), (0, 1)) := by
    intro t
    induction t with
    | zero => exact fun _ => h6
    | succ t ih =>
      intro ht
      refine (ih (by omega)).step hQ ((bwd_up2 ?_ ?_).trans
        (st_ext (by push_cast; ring) (by ring))) ?_ ?_
      · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
      · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
      · rintro ⟨-, -, -, hcon⟩
        have e : sup (((t : ℤ), 3), (0, 1)) = ((t : ℤ), 4) := by simp [sup]
        rw [e] at hcon
        exact cut_ceil (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcon
      · intro h; simp at h
  have h7 := hce (3 * C) le_rfl
  push_cast at h7
  refine h7.step hQ (bwd_up1 ?_) ?_ ?_
  · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
  · rintro ⟨-, -, -, hcon⟩
    have e : sup (((3 * C : ℤ), 3), (0, 1)) = ((3 * C : ℤ), 4) := by simp [sup]
    rw [e] at hcon
    exact cut_ceil (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcon
  · intro _
    have e : sup (((3 * C : ℤ), 3), (0, 1)) + sup (((3 * C : ℤ), 3), (1, 0)) - ((3 * C : ℤ), 3)
        = ((3 * C + 1 : ℤ), 4) := by
      simp only [sup, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]; omega
    change sup (((3 * C : ℤ), 3), (0, 1)) + sup (((3 * C : ℤ), 3), (1, 0)) - ((3 * C : ℤ), 3)
      ∈ Sh _ _ _ _ _
    rw [e, mem_Sh]; omega

/-- While the module below it is there, the scan passes the top module of the first tooth. -/
theorem scan_mid {m A C L : ℕ} (hA : C ≤ A) (hC : C < m) :
    Scan (3 * m, 0) (K m A C C L) ((3 * C, 2), (1, 0)) := by
  refine (scan_tooth hA le_rfl hC).step rfl (bwd_right2 ?_ ?_) ?_ ?_
  · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
  · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
  · rintro ⟨-, -, -, hcon⟩
    exact cut_top (by omega) (by omega) (by omega) (by omega) hcon
  · intro h; simp at h

/-- While the tip is there, the scan passes the middle module of the first tooth. -/
theorem scan_tip {m C L : ℕ} (hC : C < m) :
    Scan (3 * m, 0) (K m C C C L) ((3 * C + 2, 1), (0, 1)) := by
  have h1 : Scan (3 * m, 0) (K m C C C L) ((3 * C + 1, 1), (0, 1)) := by
    refine (scan_mid le_rfl hC).step rfl (bwd_right3 ?_ ?_) ?_ ?_
    · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · rintro ⟨-, -, -, hcon⟩
      have e : sup (((3 * C : ℤ), 2), (1, 0)) = ((3 * C + 1 : ℤ), 2) := by simp [sup]
      rw [e] at hcon
      exact cut_mid (by omega) (by omega) (by omega) (by omega) hcon
    · intro h; simp at h
  refine h1.step rfl ((bwd_up2 ?_ ?_).trans (st_ext (by ring) rfl)) ?_ ?_
  · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
  · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
  · rintro ⟨-, -, -, hcon⟩
    have e : sup (((3 * C + 1 : ℤ), 1), (0, 1)) = ((3 * C + 1 : ℤ), 2) := by simp [sup]
    rw [e] at hcon
    exact cut_mid (by omega) (by omega) (by omega) (by omega) hcon
  · intro h; simp at h

/-! ## Rounds and routes from explicit data -/

/-- A `go` round from a scan, a route and the absence of stops. -/
theorem go_round {r : Cell} {X Y : Cfg} {s : Cell × Cell} {x : Cell} {len : ℕ} {c d : ℕ → Cell}
    (hQ : X.Q = ∅) (hs : Scan r X s) (hx : sup s = x) (hm : Movable r X x) (hl : 0 < len)
    (hr : Route r X s x len c d)
    (hsw : ∀ i j, i + 3 < j → j < len → ∀ p, p ∈ mvSwept (c i) (c (i + 1)) (d i) →
      p ∈ mvSwept (c j) (c (j + 1)) (d j) → False)
    (hY : (⟨insert (c len) (X.S \ {c 0}), X.Q, X.L + 1⟩ : Cfg) = Y) :
    Round r X ⟨.go, len, c, d⟩ Y := by
  obtain ⟨k, hk, hq⟩ := hs
  subst hk hx hY
  refine Round.go k len c d hq (not_releases hQ _) hm hl hr ?_
  rintro i ⟨-, ⟨j, h1, h2, ⟨p, hp, hp'⟩, -⟩ | ⟨v, -, -, -, -, h | h⟩⟩
  · exact hsw i j h1 h2 p hp hp'
  · rw [hQ] at h; exact h
  · rw [hQ] at h; exact h

/-- A route from an explicit contour `st` and the explicit indices `e` of the last visits. -/
theorem route_mk {r : Cell} {X : Cfg} {T : Set Cell} {s : Cell × Cell} {x : Cell} {len M : ℕ}
    {st : ℕ → Cell × Cell} {e : ℕ → ℕ} {s₁ : Cell × Cell} (hT : X.S \ {x} = T) (hs : sup s = x)
    (hf : fwd X.S s = s₁) (h1 : sup s₁ ≠ x) (h2 : s₁.1 ≠ x) (h3 : bwd T s₁ = st 0)
    (h4 : (st 0).1 = x) (hstep : ∀ i < M, fwd T (st i) = st (i + 1))
    (hM : (st M).1 = goalCell r X.L) (hne : ∀ i < M, (st i).1 ≠ goalCell r X.L) (he0 : e 0 = 0)
    (hel : e len = M) (he : ∀ j ≤ len, e j ≤ M)
    (he' : ∀ j < len, e j + 1 ≤ M)
    (hlast : ∀ j ≤ len, ∀ i, e j < i → i ≤ M → (st i).1 ≠ (st (e j)).1)
    (hnext : ∀ j < len, (st (e (j + 1))).1 = (st (e j + 1)).1) :
    Route r X s x len (fun j => (st (e j)).1) (fun j => (st (e j)).2) := by
  subst hT hf
  have key : ∀ i ≤ M, (fwd (X.S \ {x}))^[i] (st 0) = st i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), hstep i (by omega)]
  refine ⟨1, 1, M, fun i => (fwd (X.S \ {x}))^[i] (st 0), e, ?_, h1, ?_, h3.symm, h4,
    fun i => Function.iterate_succ_apply' _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact hs
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact h2
  · change ((fwd (X.S \ {x}))^[M] (st 0)).1 = _
    rw [key M le_rfl]; exact hM
  · intro i hi
    change ((fwd (X.S \ {x}))^[i] (st 0)).1 ≠ _
    rw [key i hi.le]; exact hne i hi
  · change (st (e 0)).1 = x
    rw [he0]; exact h4
  · change (st (e len)).1 = _
    rw [hel]; exact hM
  · intro j hj
    refine ⟨he j hj, ?_, fun i hi hi' => ?_⟩
    · change ((fwd (X.S \ {x}))^[e j] (st 0)).1 = _
      rw [key _ (he j hj)]
    · change ((fwd (X.S \ {x}))^[i] (st 0)).1 ≠ _
      rw [key i hi']; exact hlast j hj i hi hi'
  · intro j hj
    constructor
    · change _ = ((fwd (X.S \ {x}))^[e j + 1] (st 0)).1
      rw [key _ (he' j hj)]; exact hnext j hj
    · change _ = ((fwd (X.S \ {x}))^[e j] (st 0)).2
      rw [key _ (he j hj.le)]

/-! ## The common part of the routes: ceiling, closed end, floor -/

/-- The contour from `(X, 3)` below the ceiling, around the closed end and along the floor to the end of
the line at `(E + 1, 0)`. -/
def tl (X E i : ℕ) : Cell × Cell :=
  if i ≤ X then (((X : ℤ) - i, 3), (0, 1)) else if i ≤ X + 3 then ((0, (X : ℤ) + 4 - i), (-1, 0))
  else if i ≤ X + 4 + E then (((i : ℤ) - X - 4, 1), (0, -1)) else (((E : ℤ) + 1, 0), (-1, 0))

/-- The index of the last visit to the `i`-th cell of `tl`: the two corners are visited twice. -/
def ix (X i : ℕ) : ℕ := if i < X then i else if i ≤ X + 1 then i + 1 else i + 2

section Tail
variable {X E i : ℕ}

theorem tl_top (h : i ≤ X) : tl X E i = (((X : ℤ) - i, 3), (0, 1)) := by simp [tl, h]

theorem tl_wall (h : X < i) (h' : i ≤ X + 3) : tl X E i = ((0, (X : ℤ) + 4 - i), (-1, 0)) := by
  rw [tl, ite_eq_right (by omega), ite_eq_left h']

theorem tl_floor (h : X + 4 ≤ i) (h' : i ≤ X + 4 + E) :
    tl X E i = (((i : ℤ) - X - 4, 1), (0, -1)) := by
  rw [tl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h']

theorem tl_goal (h : X + 4 + E < i) : tl X E i = (((E : ℤ) + 1, 0), (-1, 0)) := by
  rw [tl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem tl_spec (X E i : ℕ) : (i ≤ X ∧ (tl X E i).1 = ((X : ℤ) - i, 3)) ∨
    (X < i ∧ i ≤ X + 3 ∧ (tl X E i).1 = (0, (X : ℤ) + 4 - i)) ∨
    (X + 4 ≤ i ∧ i ≤ X + 4 + E ∧ (tl X E i).1 = ((i : ℤ) - X - 4, 1)) ∨
    (X + 4 + E < i ∧ (tl X E i).1 = ((E : ℤ) + 1, 0)) := by
  rcases Nat.lt_or_ge X i with h | h
  · rcases Nat.lt_or_ge (X + 3) i with h1 | h1
    · rcases Nat.lt_or_ge (X + 4 + E) i with h2 | h2
      · exact Or.inr (Or.inr (Or.inr ⟨h2, by rw [tl_goal h2]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by rw [tl_floor h1 h2]⟩))
    · exact Or.inr (Or.inl ⟨h, h1, by rw [tl_wall h h1]⟩)
  · exact Or.inl ⟨h, by rw [tl_top h]⟩

theorem ix_spec (X i : ℕ) : (i < X ∧ ix X i = i) ∨ (X ≤ i ∧ i ≤ X + 1 ∧ ix X i = i + 1) ∨
    (X + 2 ≤ i ∧ ix X i = i + 2) := by
  unfold ix; split_ifs <;> omega

theorem tl_step {m A B C L : ℤ} (hE : (E : ℤ) = 3 * m + L) (_hL : 0 ≤ L) (hX : (X : ℤ) ≤ 3 * m)
    (hXC : (X : ℤ) ≤ 3 * C) (_hA : C ≤ A) (_hB : C ≤ B) (hi : i < X + 5 + E) :
    fwd (Sh m A B C L) (tl X E i) = tl X E (i + 1) := by
  rcases Nat.lt_or_ge i X with h | h
  · rw [tl_top h.le, tl_top (by omega : i + 1 ≤ X)]
    exact (fwd_up2 (by rw [mem_Sh]; omega) (by rw [mem_Sh]; omega)).trans
      (st_ext (by push_cast; ring) rfl)
  rcases Nat.eq_or_lt_of_le h with rfl | h1
  · rw [tl_top le_rfl, tl_wall (by omega) (by omega)]
    exact (fwd_up1 (by rw [mem_Sh]; omega)).trans (st_ext (by ring) (by push_cast; ring))
  rcases Nat.lt_or_ge i (X + 3) with h2 | h2
  · rw [tl_wall h1 h2.le, tl_wall (by omega) (by omega)]
    exact (fwd_left2 (by rw [mem_Sh]; omega) (by rw [mem_Sh]; omega)).trans
      (st_ext rfl (by push_cast; ring))
  rcases Nat.eq_or_lt_of_le h2 with rfl | h3
  · rw [tl_wall (by omega) le_rfl, tl_floor (by omega) (by omega)]
    exact (fwd_left1 (by rw [mem_Sh]; omega)).trans
      (st_ext (by push_cast; ring) (by push_cast; ring))
  rcases Nat.lt_or_ge i (X + 4 + E) with h4 | h4
  · rw [tl_floor h3 h4.le, tl_floor (by omega) (by omega)]
    exact (fwd_down2 (by rw [mem_Sh]; omega) (by rw [mem_Sh]; omega)).trans
      (st_ext (by push_cast; ring) rfl)
  · rw [tl_floor h3 (by omega), tl_goal (by omega)]
    exact (fwd_down3 (by rw [mem_Sh]; omega) (by rw [mem_Sh]; omega)).trans
      (st_ext (by omega) rfl)

theorem tc_top (h : i < X) : tl X E (ix X i) = (((X : ℤ) - i, 3), (0, 1)) := by
  rw [ix, ite_eq_left h, tl_top h.le]

theorem tc_wall (h : X ≤ i) (h' : i ≤ X + 1) :
    tl X E (ix X i) = ((0, (X : ℤ) + 3 - i), (-1, 0)) := by
  rw [ix, ite_eq_right (by omega), ite_eq_left h', tl_wall (by omega) (by omega)]
  exact st_ext rfl (by push_cast; ring)

theorem tc_floor (h : X + 2 ≤ i) (h' : i ≤ X + 2 + E) :
    tl X E (ix X i) = (((i : ℤ) - X - 2, 1), (0, -1)) := by
  rw [ix, ite_eq_right (by omega), ite_eq_right (by omega), tl_floor (by omega) (by omega)]
  exact st_ext (by push_cast; ring) rfl

theorem tc_goal (h : X + 2 + E < i) : tl X E (ix X i) = (((E : ℤ) + 1, 0), (-1, 0)) := by
  rw [ix, ite_eq_right (by omega), ite_eq_right (by omega), tl_goal (by omega)]

/-- The first cell of the common part. -/
theorem tc_zero (X E : ℕ) : (tl X E (ix X 0)).1 = ((X : ℤ), 3) := by
  rcases Nat.eq_zero_or_pos X with rfl | h
  · rw [tc_wall le_rfl (by omega)]; simp
  · rw [tc_top h]; simp

/-- Consecutive last visits. -/
theorem tc_next (h : i < X + 3 + E) :
    (tl X E (ix X (i + 1))).1 = (tl X E (ix X i + 1)).1 := by
  rcases ix_spec X i with ⟨h1, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, e1⟩ <;>
  rcases ix_spec X (i + 1) with ⟨h3, e2⟩ | ⟨h3, h4, e2⟩ | ⟨h3, e2⟩ <;>
  first
  | omega
  | (rw [e1, e2]; done)
  | (rw [e1, e2]
     rcases tl_spec X E (i + 1) with h5 | h5 | h5 | h5 <;>
     rcases tl_spec X E (i + 1 + 1) with h6 | h6 | h6 | h6 <;>
     rcases tl_spec X E (i + 1 + 2) with h7 | h7 | h7 | h7 <;>
     rcases tl_spec X E (i + 2 + 1) with h8 | h8 | h8 | h8 <;>
     first
     | omega
     | (simp only [h5, h6, h7, h8, Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;>
      omega))

/-- After the index `ix X j` the contour does not come back to the same cell. -/
theorem tc_last {j : ℕ} (hj : j ≤ X + 3 + E) (h : ix X j < i) (h' : i ≤ X + 5 + E) :
    (tl X E i).1 ≠ (tl X E (ix X j)).1 := by
  rcases ix_spec X j with ⟨h1, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, e1⟩ <;>
  rcases tl_spec X E i with ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;>
  rcases tl_spec X E (ix X j) with ⟨h7, h8⟩ | ⟨h7, h7', h8⟩ | ⟨h7, h7', h8⟩ | ⟨h7, h8⟩ <;>
  rw [h6, h8] <;> simp only [ne_eq, Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> omega

theorem tl_ne_goal (h : i < X + 5 + E) : (tl X E i).1 ≠ ((E : ℤ) + 1, 0) := by
  rcases tl_spec X E i with ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;>
  rw [h6] <;> simp only [ne_eq, Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> omega

/-- The cells swept by a move of the common part. -/
theorem tc_swept (hi : i < X + 3 + E) {a b : ℤ}
    (hp : (a, b) ∈ mvSwept (tl X E (ix X i)).1 (tl X E (ix X (i + 1))).1 (tl X E (ix X i)).2) :
    (i < X ∧ b = 3 ∧ (X : ℤ) - i - 1 ≤ a ∧ a ≤ X - i) ∨
    (X ≤ i ∧ i ≤ X + 1 ∧ a = 0 ∧ (X : ℤ) + 2 - i ≤ b ∧ b ≤ X + 3 - i) ∨
    (X + 2 ≤ i ∧ 0 ≤ b ∧ b ≤ 1 ∧ (i : ℤ) - X - 2 ≤ a ∧ a ≤ i - X - 1) := by
  change _ ∨ _ ∨ (_ ∧ _) at hp
  rcases Nat.lt_or_ge i X with h | h
  · have e : (tl X E (ix X (i + 1))).1 = ((X : ℤ) - i - 1, 3) := by
      rcases Nat.lt_or_ge (i + 1) X with h1 | h1
      · rw [tc_top h1]; simp only [Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> omega
      · rw [tc_wall h1 (by omega)]; simp only [Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> omega
    rw [e, tc_top h, adj_iff] at hp
    simp only [Prod.mk.injEq, Prod.mk_sub_mk,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] at hp
    omega
  rcases Nat.lt_or_ge (X + 1) i with h1 | h1
  · rcases Nat.lt_or_ge i (X + 2 + E) with h2 | h2
    · rw [tc_floor h1 h2.le, tc_floor (by omega) (by omega), adj_iff] at hp
      simp only [Prod.mk.injEq, Prod.mk_sub_mk,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] at hp
      omega
    · rw [tc_floor h1 (by omega), tc_goal (by omega), adj_iff] at hp
      simp only [Prod.mk.injEq, Prod.mk_sub_mk,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] at hp
      omega
  · have e : (tl X E (ix X (i + 1))).1 = (0, (X : ℤ) + 2 - i) := by
      rcases Nat.lt_or_ge i (X + 1) with h2 | h2
      · rw [tc_wall (by omega) (by omega)]; simp only [Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> omega
      · rw [tc_floor (by omega) (by omega)]; simp only [Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> omega
    rw [e, tc_wall h h1, adj_iff] at hp
    simp only [Prod.mk.injEq, Prod.mk_sub_mk,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] at hp
    omega

end Tail

/-! ## The three rounds of a tooth -/

/-- The contour of the tip `(3 j + 2, 2)`. -/
def st1 (j E : ℕ) : ℕ → Cell × Cell
  | 0 => ((3 * j + 2, 2), (-1, 0))
  | 1 => ((3 * j + 1, 1), (0, 1))
  | 2 => ((3 * j, 2), (1, 0))
  | 3 => ((3 * j, 3), (1, 0))
  | i + 4 => tl (3 * j) E i

/-- The last visits of the contour of the tip: it goes on along the floor. -/
def e1 (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 6 * j + 9 + i

/-- The contour of the middle module `(3 j + 1, 2)`. -/
def st2 (j E : ℕ) : ℕ → Cell × Cell
  | 0 => ((3 * j + 1, 2), (0, 1))
  | 1 => ((3 * j, 3), (1, 0))
  | i + 2 => tl (3 * j) E i

/-- The last visits of the contour of the middle module. -/
def e2 (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ix (3 * j) i + 2

/-- The short walk of the tip of tooth `j`. -/
def act1 (m j : ℕ) : Act :=
  ⟨.go, 3 * m + 1, fun i => (st1 j (3 * m + 3 * j) (e1 j i)).1,
    fun i => (st1 j (3 * m + 3 * j) (e1 j i)).2⟩

/-- The walk of the middle module of tooth `j` around the closed end. -/
def act2 (m j : ℕ) : Act :=
  ⟨.go, 3 * m + 6 * j + 5, fun i => (st2 j (3 * m + (3 * j + 1)) (e2 j i)).1,
    fun i => (st2 j (3 * m + (3 * j + 1)) (e2 j i)).2⟩

/-- The walk of the top module of tooth `j` around the closed end. -/
def act3 (m j : ℕ) : Act :=
  ⟨.go, 3 * m + 6 * j + 6, fun i => (tl (3 * j + 1) (3 * m + (3 * j + 2)) (ix (3 * j + 1) i)).1,
    fun i => (tl (3 * j + 1) (3 * m + (3 * j + 2)) (ix (3 * j + 1) i)).2⟩

theorem insert_goal {m A B C L : ℤ} (hm : 0 ≤ m) (hL : 0 ≤ L) :
    insert (3 * m + L + 1, 0) (Sh m A B C L) = Sh m A B C (L + 1) := by
  ext ⟨x, y⟩
  rw [Set.mem_insert_iff, Prod.mk.injEq, mem_Sh, mem_Sh]
  constructor
  · rintro (h | h | h | h | h | h | h)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · rintro (h | h | h | h | h | h)
    · by_cases hx : x = 3 * m + L + 1
      · exact Or.inl ⟨hx, h.1⟩
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))

theorem del_tip {m C L : ℤ} (_h0 : 0 ≤ C) :
    Sh m C C C L \ {(3 * C + 2, 2)} = Sh m (C + 1) C C L := by
  ext ⟨x, y⟩
  rw [mem_del, mem_Sh]
  constructor
  · rintro ⟨h | h | h | h | h | h, hne⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨Or.inl (by omega), by omega⟩
    · exact ⟨Or.inr (Or.inl (by omega)), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inl (by omega))), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (by omega)))), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))), by omega⟩

theorem del_mid {m C L : ℤ} (_h0 : 0 ≤ C) :
    Sh m (C + 1) C C L \ {(3 * C + 1, 2)} = Sh m (C + 1) (C + 1) C L := by
  ext ⟨x, y⟩
  rw [mem_del, mem_Sh]
  constructor
  · rintro ⟨h | h | h | h | h | h, hne⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨Or.inl (by omega), by omega⟩
    · exact ⟨Or.inr (Or.inl (by omega)), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inl (by omega))), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (by omega)))), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))), by omega⟩

theorem del_top {m C L : ℤ} (_h0 : 0 ≤ C) :
    Sh m (C + 1) (C + 1) C L \ {(3 * C + 1, 3)} = Sh m (C + 1) (C + 1) (C + 1) L := by
  ext ⟨x, y⟩
  rw [mem_del, mem_Sh]
  constructor
  · rintro ⟨h | h | h | h | h | h, hne⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨Or.inl (by omega), by omega⟩
    · exact ⟨Or.inr (Or.inl (by omega)), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inl (by omega))), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (by omega)))), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))), by omega⟩

/-- A walk to the end of the line changes the configuration as expected. -/
theorem next_cfg {m A B C A' B' C' L : ℕ} {x g : Cell}
    (h : Sh m A B C L \ {x} = Sh m A' B' C' L) (hg : g = (3 * (m : ℤ) + L + 1, 0)) :
    (⟨insert g ((K m A B C L).S \ {x}), (K m A B C L).Q, (K m A B C L).L + 1⟩ : Cfg) =
      K m A' B' C' (L + 1) := by
  change (⟨insert g (Sh m A B C L \ {x}), ∅, L + 1⟩ : Cfg) = ⟨Sh m A' B' C' (L + 1 : ℕ), ∅, L + 1⟩
  rw [h, hg, insert_goal (by omega) (by omega)]
  push_cast
  rfl

theorem not_line {m L : ℕ} {x y : ℤ} (h : y ≠ 0) : ((x, y) : Cell) ∉ lineC (3 * (m : ℤ), 0) L :=
  fun hc => h hc.1

theorem round3 {m j : ℕ} (hj : j < m) :
    Round (3 * m, 0) (K m (j + 1) (j + 1) j (3 * j + 2)) (act3 m j)
      (K m (j + 1) (j + 1) (j + 1) (3 * j + 3)) := by
  have hT : (K m (j + 1) (j + 1) j (3 * j + 2)).S \ {(3 * (j : ℤ) + 1, 3)} =
      Sh m (j + 1 : ℕ) (j + 1 : ℕ) (j + 1 : ℕ) (3 * j + 2 : ℕ) := by
    have := del_top (m := m) (C := j) (L := (3 * j + 2 : ℕ)) (by omega)
    push_cast at this ⊢; exact this
  have hlen : 3 * m + 6 * j + 6 = (3 * j + 1) + 3 + (3 * m + (3 * j + 2)) := by ring
  have hgoal : goalCell (3 * (m : ℤ), 0) (3 * j + 2) = (((3 * m + (3 * j + 2) : ℕ) : ℤ) + 1, 0) := by
    simp only [goalCell, Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> push_cast <;> omega
  have hc0 : (act3 m j).c 0 = (3 * (j : ℤ) + 1, 3) := by
    change (tl _ _ (ix _ 0)).1 = _
    rw [tc_zero]; push_cast; rfl
  refine go_round (x := (3 * (j : ℤ) + 1, 3)) rfl
    (scan_tooth (by omega) (by omega) hj) (by simp [sup]) ?_ (by omega) ?_ ?_ ?_
  · refine ⟨?_, not_line (by omega), fun h => h, ?_⟩
    · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · rw [hT]; exact Sh_conn (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine route_mk (M := (3 * j + 1) + 5 + (3 * m + (3 * j + 2)))
      (s₁ := ((3 * (j : ℤ), 3), (0, 1))) hT (by simp [sup]) (fwd_right1 ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_
    · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · simp [sup]
    · simp
    · rw [tl_top (Nat.zero_le _)]
      exact (bwd_up2 (by rw [mem_Sh]; omega) (by rw [mem_Sh]; omega)).trans
        (st_ext (by push_cast; ring) rfl)
    · rw [tl_top (Nat.zero_le _)]; simp
    · exact fun i hi => tl_step (by push_cast; ring) (by omega) (by omega) (by omega) (by omega)
        (by omega) hi
    · rw [tl_goal (by omega)]; exact hgoal.symm
    · intro i hi
      exact fun h => tl_ne_goal hi (h.trans hgoal)
    · simp [ix]
    · rcases ix_spec (3 * j + 1) (3 * m + 6 * j + 6) with h | h | h <;> omega
    · intro i hi
      rcases ix_spec (3 * j + 1) i with h | h | h <;> omega
    · intro i hi
      rcases ix_spec (3 * j + 1) i with h | h | h <;> omega
    · exact fun i hi k hk hk' => tc_last (by omega) hk hk'
    · exact fun i hi => tc_next (by omega)
  · rintro i k h1 h2 ⟨a, b⟩ hp hp'
    have := tc_swept (by omega) hp
    have := tc_swept (by omega) hp'
    omega
  · change (⟨insert _ (_ \ {(act3 m j).c 0}), _, _⟩ : Cfg) = _
    rw [hc0]
    refine next_cfg hT ?_
    rw [tc_goal (by omega)]
    simp only [Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> push_cast <;> omega

theorem round2 {m j : ℕ} (hj : j < m) :
    Round (3 * m, 0) (K m (j + 1) j j (3 * j + 1)) (act2 m j)
      (K m (j + 1) (j + 1) j (3 * j + 2)) := by
  have hT : (K m (j + 1) j j (3 * j + 1)).S \ {(3 * (j : ℤ) + 1, 2)} =
      Sh m (j + 1 : ℕ) (j + 1 : ℕ) j (3 * j + 1 : ℕ) := by
    have := del_mid (m := m) (C := j) (L := (3 * j + 1 : ℕ)) (by omega)
    push_cast at this ⊢; exact this
  have hgoal : goalCell (3 * (m : ℤ), 0) (3 * j + 1) = (((3 * m + (3 * j + 1) : ℕ) : ℤ) + 1, 0) := by
    simp only [goalCell, Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> push_cast <;> omega
  refine go_round (x := (3 * (j : ℤ) + 1, 2)) rfl
    (scan_mid (by omega) hj) (by simp [sup]) ?_ (by omega) ?_ ?_ ?_
  · refine ⟨?_, not_line (by omega), fun h => h, ?_⟩
    · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · rw [hT]; exact Sh_conn (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine route_mk (M := (3 * j + 5 + (3 * m + (3 * j + 1))) + 2)
      (s₁ := ((3 * (j : ℤ), 3), (1, 0))) hT (by simp [sup])
      ((fwd_right2 ?_ ?_).trans (st_ext rfl (by norm_num))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · simp [sup]
    · simp
    · exact (bwd_right3 (by rw [mem_Sh]; omega) (by rw [mem_Sh]; omega)).trans
        (st_ext rfl (by norm_num))
    · rfl
    · rintro (_ | _ | i) hi
      · exact (fwd_up3 (by rw [mem_Sh]; omega) (by rw [mem_Sh]; omega)).trans
          (st_ext (by ring) (by norm_num))
      · change _ = tl (3 * j) _ 0
        rw [tl_top (Nat.zero_le _)]
        exact (fwd_right1 (by rw [mem_Sh]; omega)).trans (st_ext (by push_cast; ring) rfl)
      · exact tl_step (by push_cast; ring) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
    · change (tl _ _ _).1 = _
      rw [tl_goal (by omega)]; exact hgoal.symm
    · rintro (_ | _ | i) hi h
      · have := congrArg Prod.snd h; simp [st2, goalCell] at this
      · have := congrArg Prod.snd h; simp [st2, goalCell] at this
      · exact tl_ne_goal (by omega) (h.trans hgoal)
    · rfl
    · change ix (3 * j) (3 * m + 6 * j + 4) + 2 = _
      rcases ix_spec (3 * j) (3 * m + 6 * j + 4) with h | h | h <;> omega
    · rintro (_ | i) hi
      · exact Nat.zero_le _
      · change ix (3 * j) i + 2 ≤ _
        rcases ix_spec (3 * j) i with h | h | h <;> omega
    · rintro (_ | i) hi
      · change 0 + 1 ≤ _; omega
      · change ix (3 * j) i + 2 + 1 ≤ _
        rcases ix_spec (3 * j) i with h | h | h <;> omega
    · rintro (_ | i) hi (_ | _ | k) hk hk'
      · exact absurd hk (Nat.lt_irrefl 0)
      · change ((3 * (j : ℤ), (3 : ℤ)) : Cell) ≠ (3 * (j : ℤ) + 1, 2)
        simp
      · change (tl _ _ k).1 ≠ (3 * (j : ℤ) + 1, 2)
        rcases tl_spec (3 * j) (3 * m + (3 * j + 1)) k with ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ |
          ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;>
        rw [h6] <;> simp only [ne_eq, Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> omega
      · exact absurd hk (Nat.not_lt_zero _)
      · change ix (3 * j) i + 2 < 0 + 1 at hk; omega
      · change ix (3 * j) i + 2 < k + 2 at hk
        exact tc_last (by omega) (by omega) (by omega)
    · rintro (_ | i) hi
      · change (tl (3 * j) _ (ix (3 * j) 0)).1 = ((3 * (j : ℤ), (3 : ℤ)) : Cell)
        rw [tc_zero]; push_cast; rfl
      · exact tc_next (by omega)
  · have h0 : ∀ a b : ℤ, (a, b) ∈ mvSwept (st2 j (3 * m + (3 * j + 1)) (e2 j 0)).1
        (st2 j (3 * m + (3 * j + 1)) (e2 j 1)).1 (st2 j (3 * m + (3 * j + 1)) (e2 j 0)).2 →
        3 * (j : ℤ) ≤ a ∧ 2 ≤ b := by
      intro a b hp
      change _ ∨ _ = (tl (3 * j) _ (ix (3 * j) 0)).1 ∨
        (_ ∧ _ = (tl (3 * j) _ (ix (3 * j) 0)).1 - _) at hp
      rw [tc_zero] at hp
      simp only [st2, e2, Prod.mk.injEq, Prod.mk_sub_mk,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] at hp
      push_cast at hp
      omega
    rintro (_ | i) (_ | k) h1 h2 ⟨a, b⟩ hp hp'
    · omega
    · have := h0 a b hp
      have := tc_swept (X := 3 * j) (E := 3 * m + (3 * j + 1)) (i := k) (by omega) hp'
      omega
    · omega
    · have := tc_swept (X := 3 * j) (E := 3 * m + (3 * j + 1)) (i := i) (by omega) hp
      have := tc_swept (X := 3 * j) (E := 3 * m + (3 * j + 1)) (i := k) (by omega) hp'
      omega
  · refine next_cfg hT ?_
    change (tl _ _ (ix _ (3 * m + 6 * j + 4))).1 = _
    rw [tc_goal (by omega)]
    simp only [Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> push_cast <;> omega

/-- The states of the tip's walk after its first move lie on the floor. -/
theorem act1_floor {j E i : ℕ} (h : 3 * j + i + 1 ≤ E) :
    st1 j E (e1 j (i + 1)) = ((3 * (j : ℤ) + i + 1, 1), (0, -1)) := by
  have : e1 j (i + 1) = (6 * j + 5 + i) + 4 := by change 6 * j + 9 + i = _; ring
  rw [this]
  change tl (3 * j) E (6 * j + 5 + i) = _
  rw [tl_floor (by omega) (by omega)]
  exact st_ext (by push_cast; ring) rfl

theorem act1_goal {j E i : ℕ} (h : E < 3 * j + i + 1) :
    st1 j E (e1 j (i + 1)) = (((E : ℤ) + 1, 0), (-1, 0)) := by
  have : e1 j (i + 1) = (6 * j + 5 + i) + 4 := by change 6 * j + 9 + i = _; ring
  rw [this]
  exact tl_goal (by omega)

theorem round1 {m j : ℕ} (hj : j < m) :
    Round (3 * m, 0) (K m j j j (3 * j)) (act1 m j) (K m (j + 1) j j (3 * j + 1)) := by
  have hT : (K m j j j (3 * j)).S \ {(3 * (j : ℤ) + 2, 2)} =
      Sh m (j + 1 : ℕ) j j (3 * j : ℕ) := by
    have := del_tip (m := m) (C := j) (L := (3 * j : ℕ)) (by omega)
    push_cast at this ⊢; exact this
  have hgoal : goalCell (3 * (m : ℤ), 0) (3 * j) = (((3 * m + 3 * j : ℕ) : ℤ) + 1, 0) := by
    simp only [goalCell, Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> push_cast <;> omega
  have hsw : ∀ i < 3 * m + 1, ∀ a b : ℤ, (a, b) ∈ mvSwept (st1 j (3 * m + 3 * j) (e1 j i)).1
        (st1 j (3 * m + 3 * j) (e1 j (i + 1))).1 (st1 j (3 * m + 3 * j) (e1 j i)).2 →
        3 * (j : ℤ) + i ≤ a ∧ a ≤ 3 * j + i + 2 ∧ (0 < i → a ≤ 3 * j + i + 1) := by
    rintro (_ | i) hi a b hp <;> change _ ∨ _ ∨ (_ ∧ _) at hp
    · rw [act1_floor (by omega)] at hp
      simp only [st1, e1, Prod.mk.injEq, Prod.mk_sub_mk,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] at hp
      push_cast at hp ⊢
      exact ⟨by omega, by omega, fun h => h.elim⟩
    · rcases Nat.lt_or_ge (3 * m + 3 * j) (3 * j + (i + 1) + 1) with h | h
      · rw [act1_floor (by omega), act1_goal h] at hp
        simp only [Prod.mk.injEq, Prod.mk_sub_mk,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] at hp
        push_cast at hp ⊢
        omega
      · rw [act1_floor (by omega), act1_floor h, adj_iff] at hp
        simp only [Prod.mk.injEq, Prod.mk_sub_mk,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] at hp
        push_cast at hp ⊢
        omega
  refine go_round (x := (3 * (j : ℤ) + 2, 2)) rfl
    (scan_tip hj) (by simp [sup]) ?_ (by omega) ?_ ?_ ?_
  · refine ⟨?_, not_line (by omega), fun h => h, ?_⟩
    · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · rw [hT]; exact Sh_conn (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine route_mk (M := (3 * j + 5 + (3 * m + 3 * j)) + 4)
      (s₁ := ((3 * (j : ℤ) + 1, 1), (0, 1))) hT (by simp [sup])
      ((fwd_up2 ?_ ?_).trans (st_ext (by ring) rfl)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change _ ∉ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · change _ ∈ Sh _ _ _ _ _; rw [mem_Sh]; omega
    · simp [sup]
    · simp
    · exact (bwd_up3 (by rw [mem_Sh]; omega) (by rw [mem_Sh]; omega)).trans
        (st_ext (by ring) (by norm_num))
    · rfl
    · rintro (_ | _ | _ | _ | i) hi
      · exact (fwd_left3 (by rw [mem_Sh]; omega) (by rw [mem_Sh]; omega)).trans
          (st_ext (by ring) (by norm_num))
      · exact (fwd_up3 (by rw [mem_Sh]; omega) (by rw [mem_Sh]; omega)).trans
          (st_ext (by ring) (by norm_num))
      · exact (fwd_right2 (by rw [mem_Sh]; omega) (by rw [mem_Sh]; omega)).trans
          (st_ext rfl (by norm_num))
      · change _ = tl (3 * j) _ 0
        rw [tl_top (Nat.zero_le _)]
        exact (fwd_right1 (by rw [mem_Sh]; omega)).trans (st_ext (by push_cast; ring) rfl)
      · exact tl_step (by push_cast; ring) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
    · change (tl _ _ _).1 = _
      rw [tl_goal (by omega)]; exact hgoal.symm
    · rintro (_ | _ | _ | _ | i) hi h
      · have := congrArg Prod.snd h; simp [st1, goalCell] at this
      · have := congrArg Prod.snd h; simp [st1, goalCell] at this
      · have := congrArg Prod.snd h; simp [st1, goalCell] at this
      · have := congrArg Prod.snd h; simp [st1, goalCell] at this
      · exact tl_ne_goal (by omega) (h.trans hgoal)
    · rfl
    · change 6 * j + 9 + 3 * m = _; ring
    · rintro (_ | i) hi
      · exact Nat.zero_le _
      · change 6 * j + 9 + i ≤ _; omega
    · rintro (_ | i) hi
      · change 0 + 1 ≤ _; omega
      · change 6 * j + 9 + i + 1 ≤ _; omega
    · intro i hi k hk hk'
      rcases i with _ | i
      · change (st1 j _ k).1 ≠ (3 * (j : ℤ) + 2, 2)
        rcases k with _ | _ | _ | _ | k
        · exact absurd hk (Nat.lt_irrefl 0)
        · simp [st1]
        · simp [st1]
        · simp [st1]
        · change (tl _ _ k).1 ≠ _
          rcases tl_spec (3 * j) (3 * m + 3 * j) k with ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ |
            ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;>
          rw [h6] <;> simp only [ne_eq, Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> omega
      · change 6 * j + 9 + i < k at hk
        obtain ⟨k, rfl⟩ : ∃ q, k = q + 4 := ⟨k - 4, by omega⟩
        change (tl (3 * j) _ k).1 ≠ _
        have e : (st1 j (3 * m + 3 * j) (e1 j (i + 1))).1 =
            (tl (3 * j) (3 * m + 3 * j) (6 * j + 5 + i)).1 := by
          have : e1 j (i + 1) = (6 * j + 5 + i) + 4 := by change 6 * j + 9 + i = _; ring
          rw [this]; rfl
        rw [e]
        rcases tl_spec (3 * j) (3 * m + 3 * j) k with ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ |
          ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;>
        rcases tl_spec (3 * j) (3 * m + 3 * j) (6 * j + 5 + i) with ⟨h7, h8⟩ | ⟨h7, h7', h8⟩ |
          ⟨h7, h7', h8⟩ | ⟨h7, h8⟩ <;>
        rw [h6, h8] <;> simp only [ne_eq, Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> omega
    · rintro (_ | i) hi
      · change (st1 j _ (e1 j (0 + 1))).1 = ((3 * (j : ℤ) + 1, (1 : ℤ)) : Cell)
        rw [act1_floor (by omega)]; simp
      · change (st1 j _ (6 * j + 9 + (i + 1))).1 = (st1 j _ (6 * j + 9 + i + 1)).1
        rfl
  · rintro i k h1 h2 ⟨a, b⟩ hp hp'
    have := hsw i (by omega) a b hp
    have := hsw k h2 a b hp'
    omega
  · refine next_cfg hT ?_
    rw [act1_goal (by omega)]
    simp only [Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> push_cast <;> omega

/-! ## The run and its charge -/

/-- The configurations of the run. -/
def cfg (m n : ℕ) : Cfg := K m ((n + 2) / 3) ((n + 1) / 3) (n / 3) n

/-- The actions of the run. -/
def act (m n : ℕ) : Act :=
  if n % 3 = 0 then act1 m (n / 3) else if n % 3 = 1 then act2 m (n / 3) else act3 m (n / 3)

theorem act_len_pos (m n : ℕ) : 0 < (act m n).len := by
  unfold act; split_ifs <;> exact Nat.succ_pos _

/-- The comb with `m ≥ 1` teeth has a run of `3 m` rounds. -/
theorem isRun {m : ℕ} (hm : 0 < m) :
    IsRun (Sh m 0 0 0 0) (3 * m, 0) (3 * m) (cfg m) (act m) where
  conn := Sh_conn (by omega) le_rfl le_rfl le_rfl le_rfl
  fin := (Finset.finite_toSet _).subset (Sh_sub_box (by omega))
  anchor := by
    refine ⟨by rw [mem_Sh]; omega, ?_⟩
    rintro ⟨x, y⟩ hp
    rw [mem_Sh] at hp
    omega
  init := by simp [cfg, K]
  round := by
    intro n hn
    obtain ⟨j, hj | hj | hj⟩ : ∃ j, n = 3 * j ∨ n = 3 * j + 1 ∨ n = 3 * j + 2 := ⟨n / 3, by omega⟩
    · have e1 : cfg m n = K m j j j (3 * j) := by unfold cfg; congr 1 <;> omega
      have e2 : cfg m (n + 1) = K m (j + 1) j j (3 * j + 1) := by unfold cfg; congr 1 <;> omega
      have e3 : act m n = act1 m j := by
        unfold act; rw [ite_eq_left (by omega)]; congr 1; omega
      rw [e1, e2, e3]; exact round1 (by omega)
    · have e1 : cfg m n = K m (j + 1) j j (3 * j + 1) := by unfold cfg; congr 1 <;> omega
      have e2 : cfg m (n + 1) = K m (j + 1) (j + 1) j (3 * j + 2) := by
        unfold cfg; congr 1 <;> omega
      have e3 : act m n = act2 m j := by
        unfold act; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
      rw [e1, e2, e3]; exact round2 (by omega)
    · have e1 : cfg m n = K m (j + 1) (j + 1) j (3 * j + 2) := by unfold cfg; congr 1 <;> omega
      have e2 : cfg m (n + 1) = K m (j + 1) (j + 1) (j + 1) (3 * j + 3) := by
        unfold cfg; congr 1 <;> omega
      have e3 : act m n = act3 m j := by
        unfold act; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
      rw [e1, e2, e3]; exact round3 (by omega)

/-- A conflict with a recent walk bounds the local lag from below. -/
theorem le_localLag {a : ℕ → Act} {m i j j' : ℕ} (hr : Recent a m i) (hj : j < (a i).len)
    (hj' : j' < (a m).len) (hc : Conflict (a i) (a m) j j') : j + 1 - j' ≤ localLag a m := by
  refine le_csSup ⟨∑ i ∈ Finset.range m, (a i).len, ?_⟩ ⟨i, j, j', hr, hj, hj', hc, rfl⟩
  rintro e ⟨i, j, j', hr, hj, -, -, rfl⟩
  have := Finset.single_le_sum (f := fun i => (a i).len) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hr.1)
  omega

/-- The tip of tooth `j + 1` waits until the last walk of tooth `j` has gone around the closed end. -/
theorem lag_tip {m j : ℕ} (hj : j + 1 < m) : 6 * j + 8 ≤ localLag (act m) (3 * j + 3) := by
  have e3 : act m (3 * j + 2) = act3 m j := by
    unfold act; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
  have e4 : act m (3 * j + 3) = act1 m (j + 1) := by
    unfold act; rw [ite_eq_left (by omega)]; congr 1; omega
  refine le_localLag (i := 3 * j + 2) (j := 6 * j + 7) (j' := 0) ⟨by omega, Or.inl
    ⟨act_len_pos _ _, fun q h1 h2 => by omega⟩⟩ ?_ (act_len_pos _ _) ?_
  · rw [e3]; change _ < 3 * m + 6 * j + 6; omega
  · rw [e3, e4]
    refine Or.inl ⟨(3 * (j : ℤ) + 4, 1), Or.inl ?_, Or.inl (Or.inr (Or.inl ?_))⟩
    · change _ = (tl _ _ (ix _ (6 * j + 7))).1
      rw [tc_floor (by omega) (by omega)]
      simp only [Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> push_cast <;> omega
    · change _ = (st1 (j + 1) _ (e1 (j + 1) (0 + 1))).1
      rw [act1_floor (by omega)]
      simp only [Prod.mk.injEq,
        not_true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true] <;> push_cast <;> omega

/-- The total charge of the run is at least quadratic in the number of teeth. -/
theorem charge_ge {m : ℕ} : ∀ M : ℕ, M < m →
    3 * M ^ 2 ≤ ∑ n ∈ Finset.range (3 * M + 1), charge (act m) n := by
  intro M
  induction M with
  | zero => intro _; exact Nat.zero_le _
  | succ M ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := lag_tip h
    have h3 : 6 * M + 8 ≤ charge (act m) (3 * M + 3) := by unfold charge; omega
    have e : 3 * (M + 1) + 1 = 3 * M + 1 + 1 + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have h4 : charge (act m) (3 * M + 1 + 1 + 1) = charge (act m) (3 * M + 3) := rfl
    rw [h4]
    nlinarith

/-- The comb has linearly many modules. -/
theorem ncard_le (m : ℕ) : (Sh m 0 0 0 0).ncard ≤ 15 * m + 10 := by
  refine (Set.ncard_le_ncard (Sh_sub_box (by omega)) (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have : (3 * (m : ℤ) + 1 - -1).toNat = 3 * m + 2 := by omega
  rw [this]
  norm_num
  omega

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.LComb

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign

/-- **O6 is false**: the charges of the rule of hub task #7004 do not add up to linearly many. On the
comb with `m` L-shaped teeth in a corridor (at most `15 m + 10` modules) the first `3 m` rounds have
total charge at least `3 (m - 1) ^ 2`. -/
theorem not_chargeLinear : ¬ ChargeLinear := by
  rintro ⟨K, hK⟩
  have h1 := hK _ _ _ _ _ (LComb.isRun (m := 10 * K + 6) (by omega))
  have h2 := LComb.charge_ge (m := 10 * K + 6) (10 * K + 5) (by omega)
  have h3 := LComb.ncard_le (10 * K + 6)
  have h4 : ∑ n ∈ Finset.range (3 * (10 * K + 5) + 1), charge (LComb.act (10 * K + 6)) n ≤
      ∑ n ∈ Finset.range (3 * (10 * K + 6)), charge (LComb.act (10 * K + 6)) n :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h5 := Nat.mul_le_mul_left K h3
  nlinarith

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign
