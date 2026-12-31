module

public import MobilityMatters.Survey.CentralisedTransformations.Models.Assumptions.Sliding

@[expose] public section

/-!
# Centralised transformations, variant `sliding`: `Ω(n²)` moves from a ladder to a line

[Michail2019Transformation], Lemma 17 and Theorem 18 (p. 30–31): any transformation strategy
based on rotations and slidings, performing a single movement per step, needs `Ω(n²)` steps to
transform a ladder into a line.  The Remark on p. 31 says the bound is independent of
connectivity preservation; the generated model does not ask for it either.

Since hub task 178 the model compares the shape reached with the target **up to placement**
(`Placed`: a translation and a quarter turn, [Michail2019Transformation] §2.1 p. 9, Definition 16
p. 30) and asks the start shape to be finite (`Instance.start_finite`).  The proof below is the
re-proof under that reading (task 178, ruling item 5); the statement of the row is unchanged.

## The argument

* **Instances** (`ladderInstance m`, size `n = 2 (m + 1)`): the start is the ladder
  `ladder n` -- the cells `((k + 1) / 2, k / 2)` for `k < n`, a staircase whose height grows by
  one every two cells, as in Figure 30 and the proof of Lemma 17 ("Every two nodes, the height
  increases by 1") -- and the target is the line `line n` of the cells `(k, 0)`, `k < n`, which
  the run may reach anywhere in the grid, horizontal or vertical.
* **Potential.** For a horizontal placement at height `d` we use `Σ |y - d|`, for a vertical one
  at abscissa `d` the potential `Σ |x - d|` (`potAlong`; the one-dimensional projections of the
  Manhattan potential of Definition 16).  One rotation or one sliding changes the moved module's
  coordinates by at most one each (`move_height`, `move_width`), so the potential drops by at most
  `1` per move (`potAlong_run`); it is `0` on the placed line (`potAlong_eq_zero`, `placed_line`).
  Pairing the cell `k` with the cell `2 M - 1 - k` of the ladder gives, for **every** `d`,
  `M (M - 1) ≤ 4 Σ |y - d|` and `M (M - 1) ≤ 4 Σ |x - d|` (`ladder_height`, `ladder_width`, the
  `Θ(n²)` of Lemma 17).
* **Bound.** A plan that reaches a placed target in `T` moves has `(m + 1) m ≤ 4 T`
  (`ladder_time`), so `n² = 4 (m + 1)² ≤ 32 T + 32`: the row holds with the constant `c = 32`.

## Non-vacuity

The generated model admits every pair of an algorithm and an instance (`model_sliding_admits`).
The theorem does not use its hypothesis that the algorithm solves every admitted instance: the
conclusion holds for **every** algorithm.  The goal is satisfiable: `solves_trivialInstance`, and
`solves_oneCell` (the target is reached up to translation with no move; task 178).  Not every
algorithm meets it: `not_solves_idle_ladder` (the plan that never moves fails on the ladder of four
cells).  Before task 178 the row was vacuous (the exact-placement model admitted unsolvable
instances); it is not now.

## Table

| Source | Lean name | Status |
|---|---|---|
| [Michail2019Transformation], Lemma 17, p. 30–31 (ladder potential `Θ(n²)`), for every placement of the line | `ladder_height`, `ladder_width` | PROVED |
| [Michail2019Transformation], Theorem 18 proof, p. 31 (one rotation or sliding changes the potential by at most 1) | `potAlong_run` (and the height-sum `potential_step_abs`, `potential_run`, kept from the proof before task 178 and no longer used by the row) | PROVED |
| sanity of the placed model (not from the paper) | `solves_trivialInstance`, `solves_oneCell`, `not_solves_idle_ladder` | PROVED |
| [Michail2019Transformation], Theorem 18, p. 31 (`Ω(n²)` moves, ladder → line placed anywhere) | `ladder_run`, `ladder_time` | PROVED |
| survey row `obligation_lb_Michail2019Transformation_sliding_0` over `model_sliding` | `obligation_lb_Michail2019Transformation_sliding_0` | PROVED |
| [Michail2019Transformation], Theorem 18, upper half (`O(n²)` suffices, Theorem 15) | -- | NOT STATED here |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.LadderLower

open MobilityMatters.Formalization
open MobilityMatters.Survey.CentralisedTransformations.Models

/-- The **potential** of a shape: the sum of the heights of its cells (finite shapes). -/
noncomputable def potential (S : Set Cell) : ℤ := ∑ᶠ x ∈ S, x.2

/-- One rotation or one sliding changes the height of the moved module by at most one. -/
theorem move_height {S : Set Cell} {p p' : Cell}
    (h : Problems.RotationOrSlidingMove S p p') : p.2 - 1 ≤ p'.2 ∧ p'.2 ≤ p.2 + 1 := by
  rcases h with ⟨-, u, hu, w, hw, -, -, rfl, -⟩ | ⟨-, w, hw, v, hv, -, -, rfl, -⟩
  · simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    simp only [Problems.rot90, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
      simp <;> omega
  · simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> (simp; try omega)

/-- The potential after one move: the moved module's height is replaced. -/
theorem potential_step {S : Set Cell} (hS : S.Finite) {p p' : Cell}
    (h : Problems.RotationOrSlidingMove S p p') :
    potential (insert p' (S \ {p})) = potential S - p.2 + p'.2 := by
  obtain ⟨hp, hp'⟩ := rotationOrSlidingMove_sound S p p' h
  have hfin : (S \ {p}).Finite := hS.sdiff
  have h1 : potential (insert p' (S \ {p})) = p'.2 + potential (S \ {p}) := by
    unfold potential
    exact finsum_mem_insert _ (fun hm => hp' hm.1) hfin
  have h2 : potential S = p.2 + potential (S \ {p}) := by
    have hS' : S = insert p (S \ {p}) := by simp [Set.insert_eq_of_mem hp]
    unfold potential
    conv_lhs => rw [hS']
    exact finsum_mem_insert _ (fun hm => hm.2 rfl) hfin
  rw [h1, h2]; ring

/-- **One move changes the potential by at most 1.** -/
theorem potential_step_abs {S : Set Cell} (hS : S.Finite) {p p' : Cell}
    (h : Problems.RotationOrSlidingMove S p p') :
    |potential (insert p' (S \ {p})) - potential S| ≤ 1 := by
  rw [potential_step hS h, abs_le]
  have := move_height h
  constructor <;> linarith [this.1, this.2]

/-- Along a run of moves from a finite shape, the potential drops by at most the number of moves. -/
theorem potential_run {c : ℕ → Set Cell} (h0 : (c 0).Finite) {T : ℕ}
    (hstep : ∀ t < T, ∃ p p', Problems.RotationOrSlidingMove (c t) p p' ∧
      c (t + 1) = insert p' (c t \ {p})) :
    ∀ t ≤ T, (c t).Finite ∧ potential (c 0) - potential (c t) ≤ t := by
  intro t
  induction t with
  | zero => intro _; simp [h0]
  | succ t ih =>
    intro ht
    obtain ⟨hf, hle⟩ := ih (by omega)
    obtain ⟨p, p', hm, hc⟩ := hstep t (by omega)
    have hd := potential_step hf hm
    have := move_height hm
    rw [hc]
    refine ⟨(hf.sdiff).insert p', ?_⟩
    rw [hd]; push_cast; linarith [this.1]

/-- One rotation or one sliding changes the abscissa of the moved module by at most one. -/
theorem move_width {S : Set Cell} {p p' : Cell}
    (h : Problems.RotationOrSlidingMove S p p') : p.1 - 1 ≤ p'.1 ∧ p'.1 ≤ p.1 + 1 := by
  rcases h with ⟨-, u, hu, w, hw, -, -, rfl, -⟩ | ⟨-, w, hw, v, hv, -, -, rfl, -⟩
  · simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    simp only [Problems.rot90, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
      simp <;> omega
  · simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> (simp; try omega)

/-- A coordinate that changes by at most one changes its distance to `c` by at most one. -/
theorem abs_step {a b c : ℤ} (h1 : a - 1 ≤ b) (h2 : b ≤ a + 1) : |a - c| ≤ |b - c| + 1 := by
  have := abs_sub_abs_le_abs_sub (a - c) (b - c)
  have h3 : |a - c - (b - c)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- The distance to the height `c` drops by at most one per move. -/
theorem height_lip (c : ℤ) : ∀ S p p', Problems.RotationOrSlidingMove S p p' →
    |(fun x : Cell => x.2 - c) p| ≤ |(fun x : Cell => x.2 - c) p'| + 1 := by
  intro S p p' h
  have := move_height h
  exact abs_step (by linarith [this.2]) (by linarith [this.1])

/-- The distance to the abscissa `c` drops by at most one per move. -/
theorem width_lip (c : ℤ) : ∀ S p p', Problems.RotationOrSlidingMove S p p' →
    |(fun x : Cell => x.1 - c) p| ≤ |(fun x : Cell => x.1 - c) p'| + 1 := by
  intro S p p' h
  have := move_width h
  exact abs_step (by linarith [this.2]) (by linarith [this.1])

/-! ## The instances -/

/-- The `k`-th cell of the ladder. -/
def ladderCell (k : ℕ) : Cell := (((k + 1) / 2 : ℕ), ((k / 2 : ℕ) : ℤ))

/-- The `k`-th cell of the line. -/
def lineCell (k : ℕ) : Cell := ((k : ℤ), 0)

/-- The **ladder** of `n` cells (Figure 30, Lemma 17). -/
def ladder (n : ℕ) : Set Cell := ladderCell '' Set.Iio n
/-- The horizontal **line** of `n` cells at height `0`. -/
def line (n : ℕ) : Set Cell := lineCell '' Set.Iio n

/-- A chain of grid-adjacent cells is a connected shape. -/
theorem connected_chain (f : ℕ → Cell) (n : ℕ) (hn : 0 < n)
    (hadj : ∀ k, k + 1 < n → grid.Adj (f k) (f (k + 1))) :
    ConnectedShape (f '' Set.Iio n) := by
  have hmem : ∀ k, k < n → f k ∈ f '' Set.Iio n := fun k hk => ⟨k, hk, rfl⟩
  have hreach : ∀ k (hk : k < n),
      (inducedGrid (f '' Set.Iio n)).Reachable ⟨f 0, hmem 0 hn⟩ ⟨f k, hmem k hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact hadj k hk
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := ⟨⟨f 0, hmem 0 hn⟩⟩)
  rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
  exact (hreach a ha).symm.trans (hreach b hb)

/-- `ladderCell` is injective: two indices `a` and `b` with the same ladder cell `((a + 1) / 2, a / 2)` are equal, since the second coordinate `a / 2` and the first `(a + 1) / 2` together determine `a`. -/
theorem ladderCell_injective : Function.Injective ladderCell := by
  intro a b h
  simp only [ladderCell, Prod.mk.injEq, Nat.cast_inj] at h
  omega

/-- `lineCell` is injective: the cell `(k, 0)` determines `k` through its first coordinate. -/
theorem lineCell_injective : Function.Injective lineCell := by
  intro a b h
  simp only [lineCell, Prod.mk.injEq, Nat.cast_inj] at h
  exact h.1

/-- For `n` with `0 < n` (hypothesis `hn`), the shape `ladder n` is a `ConnectedShape`.  Consecutive cells `ladderCell k` and `ladderCell (k + 1)` differ by `(1, 0)` when `k` is even and by `(0, 1)` when `k` is odd, so `connected_chain` applies. -/
theorem ladder_connected (n : ℕ) (hn : 0 < n) : ConnectedShape (ladder n) := by
  refine connected_chain _ n hn (fun k _ => ?_)
  rcases Nat.even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨(1, 0), by simp [Problems.unit4], ?_⟩
    simp only [ladderCell, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> push_cast <;> omega
  · refine ⟨(0, 1), by simp [Problems.unit4], ?_⟩
    simp only [ladderCell, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> push_cast <;> omega

/-- For `n` with `0 < n` (hypothesis `hn`), the shape `line n` is a `ConnectedShape`: consecutive cells `lineCell k` and `lineCell (k + 1)` differ by `(1, 0)`, so `connected_chain` applies. -/
theorem line_connected (n : ℕ) (hn : 0 < n) : ConnectedShape (line n) := by
  refine connected_chain _ n hn (fun k _ => ⟨(1, 0), by simp [Problems.unit4], ?_⟩)
  simp [lineCell]

/-- The ladder of `n` cells has exactly `n` cells (`ncard`), because `ladderCell` is injective (`ladderCell_injective`) and `ladder n` is its image of `Set.Iio n`. -/
theorem ladder_ncard (n : ℕ) : (ladder n).ncard = n := by
  rw [ladder, Set.ncard_image_of_injective _ ladderCell_injective]
  simp [Set.ncard_eq_toFinset_card']

/-- The line of `n` cells has exactly `n` cells (`ncard`), because `lineCell` is injective (`lineCell_injective`) and `line n` is its image of `Set.Iio n`. -/
theorem line_ncard (n : ℕ) : (line n).ncard = n := by
  rw [line, Set.ncard_image_of_injective _ lineCell_injective]
  simp [Set.ncard_eq_toFinset_card']

/-- The instance: the ladder of `2 (m + 1)` cells into the line of as many cells. -/
def ladderInstance (m : ℕ) : Instance where
  start := ladder (2 * (m + 1))
  target := line (2 * (m + 1))
  start_connected := ladder_connected _ (by omega)
  target_connected := line_connected _ (by omega)
  start_finite := (Set.finite_Iio _).image _
  same_size := by rw [ladder_ncard, line_ncard]

/-- The `potential` of the image `f  Set.Iio n` of an injective map `f : ℕ → Cell` (hypothesis `hf`) is the finite sum `∑ k ∈ Finset.range n, (f k).2` of the heights of the cells `f k`, `k < n`. -/
theorem potential_image (f : ℕ → Cell) (hf : Function.Injective f) (n : ℕ) :
    potential (f '' Set.Iio n) = ∑ k ∈ Finset.range n, (f k).2 := by
  unfold potential
  rw [finsum_mem_image (hf.injOn)]
  rw [← Finset.coe_range, finsum_mem_coe_finset]

/-- The `potential` of `line n` is `0`: every cell `lineCell k` has height `0`. -/
theorem potential_line (n : ℕ) : potential (line n) = 0 := by
  rw [line, potential_image _ lineCell_injective]
  simp [lineCell]

/-- The `potential` of the ladder of `2 * m` cells is `m * (m - 1)` (as an integer): the cell `ladderCell k` has height `k / 2`, and the heights sum to `0 + 0 + 1 + 1 + ... + (m - 1) + (m - 1)`, proved by induction on `m`. -/
theorem potential_ladder (m : ℕ) : potential (ladder (2 * m)) = m * (m - 1 : ℤ) := by
  rw [ladder, potential_image _ ladderCell_injective]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [ladderCell]
    rw [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega]
    push_cast; ring

/-! ## The ladder bound up to placement (task 178) -/

/-- The **potential along `f`** of a shape: the sum of `|f x|` over its cells. -/
noncomputable def potAlong (f : Cell → ℤ) (S : Set Cell) : ℤ := ∑ᶠ x ∈ S, |f x|

/-- The potential along `f` after one move: the moved module's term is replaced. -/
theorem potAlong_step (f : Cell → ℤ) {S : Set Cell} (hS : S.Finite) {p p' : Cell}
    (h : Problems.RotationOrSlidingMove S p p') :
    potAlong f (insert p' (S \ {p})) = potAlong f S - |f p| + |f p'| := by
  obtain ⟨hp, hp'⟩ := rotationOrSlidingMove_sound S p p' h
  have hfin : (S \ {p}).Finite := hS.sdiff
  have h1 : potAlong f (insert p' (S \ {p})) = |f p'| + potAlong f (S \ {p}) := by
    unfold potAlong
    exact finsum_mem_insert _ (fun hm => hp' hm.1) hfin
  have h2 : potAlong f S = |f p| + potAlong f (S \ {p}) := by
    have hS' : S = insert p (S \ {p}) := by simp [Set.insert_eq_of_mem hp]
    unfold potAlong
    conv_lhs => rw [hS']
    exact finsum_mem_insert _ (fun hm => hm.2 rfl) hfin
  rw [h1, h2]; ring

/-- Along a run of moves from a finite shape, a potential that drops by at most one per move
drops by at most the number of moves. -/
theorem potAlong_run (f : Cell → ℤ)
    (hf : ∀ S p p', Problems.RotationOrSlidingMove S p p' → |f p| ≤ |f p'| + 1)
    {c : ℕ → Set Cell} (h0 : (c 0).Finite) {T : ℕ}
    (hstep : ∀ t < T, ∃ p p', Problems.RotationOrSlidingMove (c t) p p' ∧
      c (t + 1) = insert p' (c t \ {p})) :
    ∀ t ≤ T, (c t).Finite ∧ potAlong f (c 0) - potAlong f (c t) ≤ t := by
  intro t
  induction t with
  | zero => intro _; simp [h0]
  | succ t ih =>
    intro ht
    obtain ⟨hfin, hle⟩ := ih (by omega)
    obtain ⟨p, p', hm, hc⟩ := hstep t (by omega)
    have hd := potAlong_step f hfin hm
    have := hf _ _ _ hm
    rw [hc]
    refine ⟨(hfin.sdiff).insert p', ?_⟩
    rw [hd]; push_cast; linarith

/-- The potential along `f` vanishes on a shape on which `f` vanishes. -/
theorem potAlong_eq_zero {f : Cell → ℤ} {S : Set Cell} (h : ∀ x ∈ S, f x = 0) :
    potAlong f S = 0 := by
  unfold potAlong
  have : (∑ᶠ x ∈ S, |f x|) = ∑ᶠ x ∈ S, (0 : ℤ) :=
    finsum_mem_congr rfl (fun x hx => by simp [h x hx])
  rw [this]; simp

/-- The potential along `f` of the image of `n` naturals under an injective map. -/
theorem potAlong_image (f : Cell → ℤ) (g : ℕ → Cell) (hg : Function.Injective g) (n : ℕ) :
    potAlong f (g '' Set.Iio n) = ∑ k ∈ Finset.range n, |f (g k)| := by
  unfold potAlong
  rw [finsum_mem_image (hg.injOn)]
  rw [← Finset.coe_range, finsum_mem_coe_finset]

/-- Gauss: twice `0 + 1 + ... + (M - 1)` is `M (M - 1)`. -/
theorem sum_range_id_two (M : ℕ) : (∑ k ∈ Finset.range M, (k : ℤ)) * 2 = M * (M - 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

/-- Pairing the cells `k` and `2 M - 1 - k` of the ladder: if each pair contributes at least
`M - 1 - k`, the potential is at least `M (M - 1) / 4`. -/
theorem ladder_pairs (f : Cell → ℤ) (M : ℕ)
    (hpair : ∀ k < M, ((M - 1 - k : ℕ) : ℤ) ≤
      |f (ladderCell k)| + |f (ladderCell (2 * M - 1 - k))|) :
    (M : ℤ) * ((M : ℤ) - 1) ≤ 4 * potAlong f (ladder (2 * M)) := by
  rw [ladder, potAlong_image _ _ ladderCell_injective]
  set g : ℕ → ℤ := fun k => |f (ladderCell k)| with hg
  have hrefl : ∑ k ∈ Finset.range (2 * M), g (2 * M - 1 - k)
      = ∑ k ∈ Finset.range (2 * M), g k := Finset.sum_range_reflect g (2 * M)
  have hnn : ∀ k, 0 ≤ g k := fun k => abs_nonneg _
  have hsub : ∑ k ∈ Finset.range M, (g k + g (2 * M - 1 - k))
      ≤ ∑ k ∈ Finset.range (2 * M), (g k + g (2 * M - 1 - k)) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
      (fun _ _ _ => add_nonneg (hnn _) (hnn _))
  have hlow : ∑ k ∈ Finset.range M, ((M - 1 - k : ℕ) : ℤ)
      ≤ ∑ k ∈ Finset.range M, (g k + g (2 * M - 1 - k)) :=
    Finset.sum_le_sum (fun k hk => hpair k (Finset.mem_range.mp hk))
  have hgauss : ∑ k ∈ Finset.range M, ((M - 1 - k : ℕ) : ℤ)
      = ∑ k ∈ Finset.range M, (k : ℤ) :=
    Finset.sum_range_reflect (fun k => (k : ℤ)) M
  have hid := sum_range_id_two M
  have hsum : ∑ k ∈ Finset.range (2 * M), (g k + g (2 * M - 1 - k))
      = 2 * ∑ k ∈ Finset.range (2 * M), g k := by
    rw [Finset.sum_add_distrib, hrefl]; ring
  linarith

/-- **Lemma 17, horizontal placements**: for every height `d`, the ladder of `2 M` cells has
`Σ |y - d| ≥ M (M - 1) / 4`. -/
theorem ladder_height (c : ℤ) (M : ℕ) :
    (M : ℤ) * ((M : ℤ) - 1) ≤ 4 * potAlong (fun x => x.2 - c) (ladder (2 * M)) := by
  refine ladder_pairs _ M (fun k hk => ?_)
  simp only [ladderCell]
  have h1 := neg_abs_le (((k / 2 : ℕ) : ℤ) - c)
  have h2 := le_abs_self ((((2 * M - 1 - k) / 2 : ℕ) : ℤ) - c)
  have hab : ((M - 1 - k : ℕ) : ℤ) ≤ (((2 * M - 1 - k) / 2 : ℕ) : ℤ) - ((k / 2 : ℕ) : ℤ) := by
    omega
  linarith

/-- **Lemma 17, vertical placements**: for every abscissa `d`, the ladder of `2 M` cells has
`Σ |x - d| ≥ M (M - 1) / 4`. -/
theorem ladder_width (c : ℤ) (M : ℕ) :
    (M : ℤ) * ((M : ℤ) - 1) ≤ 4 * potAlong (fun x => x.1 - c) (ladder (2 * M)) := by
  refine ladder_pairs _ M (fun k hk => ?_)
  simp only [ladderCell]
  have h1 := neg_abs_le ((((k + 1) / 2 : ℕ) : ℤ) - c)
  have h2 := le_abs_self ((((2 * M - 1 - k + 1) / 2 : ℕ) : ℤ) - c)
  have hab : ((M - 1 - k : ℕ) : ℤ) ≤
      (((2 * M - 1 - k + 1) / 2 : ℕ) : ℤ) - (((k + 1) / 2 : ℕ) : ℤ) := by
    omega
  linarith

/-- A placed line is horizontal or vertical: one coordinate is constant on it. -/
theorem placed_line {n : ℕ} {S : Set Cell} (h : Placed (line n) S) :
    (∃ c : ℤ, ∀ x ∈ S, x.2 - c = 0) ∨ (∃ c : ℤ, ∀ x ∈ S, x.1 - c = 0) := by
  obtain ⟨k, hk, v, rfl⟩ := h
  interval_cases k
  · left; exact ⟨v.2, by rintro _ ⟨_, ⟨j, -, rfl⟩, rfl⟩; simp [rotQ, lineCell]⟩
  · right; exact ⟨v.1, by rintro _ ⟨_, ⟨j, -, rfl⟩, rfl⟩; simp [rotQ, lineCell, Problems.rot90]⟩
  · left; exact ⟨v.2, by rintro _ ⟨_, ⟨j, -, rfl⟩, rfl⟩; simp [rotQ, lineCell, Problems.rot90]⟩
  · right; exact ⟨v.1, by rintro _ ⟨_, ⟨j, -, rfl⟩, rfl⟩; simp [rotQ, lineCell, Problems.rot90]⟩

/-- **The ladder bound on a run** (task 178): a run of rotations and slidings from the ladder of
`2 M` cells to the line of `2 M` cells **placed anywhere** (any translation, any quarter turn) makes
at least `M (M - 1) / 4` moves.  If the placed line is horizontal at height `d`, the potential
`Σ |y - d|` drops from at least `M (M - 1) / 4` to `0`; if it is vertical, `Σ |x - d|`. -/
theorem ladder_run (M : ℕ) {c : ℕ → Set Cell} {T : ℕ} (h0 : c 0 = ladder (2 * M))
    (hT : Placed (line (2 * M)) (c T))
    (hstep : ∀ t < T, ∃ p p', Problems.RotationOrSlidingMove (c t) p p' ∧
      c (t + 1) = insert p' (c t \ {p})) :
    (M : ℤ) * ((M : ℤ) - 1) ≤ 4 * T := by
  have hfin : (c 0).Finite := by rw [h0]; exact (Set.finite_Iio _).image _
  rcases placed_line hT with ⟨d, hd⟩ | ⟨d, hd⟩
  · obtain ⟨-, hpot⟩ := potAlong_run _ (height_lip d) hfin hstep T le_rfl
    rw [h0, potAlong_eq_zero hd] at hpot
    have := ladder_height d M
    linarith
  · obtain ⟨-, hpot⟩ := potAlong_run _ (width_lip d) hfin hstep T le_rfl
    rw [h0, potAlong_eq_zero hd] at hpot
    have := ladder_width d M
    linarith

/-! ## The lower bound over the generated model -/

/-- The model admits every pair of an algorithm and an instance. -/
theorem model_sliding_admits (alg : model_sliding.Algo) (w : model_sliding.World) :
    model_sliding.admits alg w := trivial

/-- **The ladder bound**: on the ladder instance of size `2 (m + 1)`, every plan of every
algorithm either has unbounded time or makes at least `(m + 1) m / 4` moves (the target line may
be reached anywhere, `Placed`). -/
theorem ladder_time (alg : model_sliding.Algo) (m : ℕ)
    (hb : model_sliding.timeBounded alg (ladderInstance m)) :
    (m + 1) * m ≤ 4 * model_sliding.time alg (ladderInstance m) := by
  have hspec : Assemble.Matter.Centralised.TimeBound parts_sliding (alg (ladderInstance m))
      (ladderInstance m) (model_sliding.time alg (ladderInstance m)) := by
    show Assemble.Matter.Centralised.TimeBound parts_sliding (alg (ladderInstance m))
      (ladderInstance m) (Assemble.Matter.Centralised.time parts_sliding
        (alg (ladderInstance m)) (ladderInstance m))
    unfold Assemble.Matter.Centralised.time
    split
    · rename_i h; classical exact Nat.find_spec h
    · exact absurd hb ‹_›
  obtain ⟨h0, T, hT, hTt, hstep⟩ := hspec
  have h := ladder_run (m + 1) (c := (alg (ladderInstance m)).shapes) h0 hTt hstep
  have : ((m + 1 : ℕ) : ℤ) * (m : ℤ) ≤ 4 * (T : ℤ) := by push_cast at h ⊢; linarith
  have : (m + 1) * m ≤ 4 * T := by exact_mod_cast this
  omega

/-- **[Michail2019Transformation], Lemma 17 and Theorem 18 (p. 30–31)**: `Ω(n²)` sequential
moves, on the generated row over the generated model `model_sliding`. -/
theorem obligation_lb_Michail2019Transformation_sliding_0 :
    Claims.centralised_transformations.obligation_lb_Michail2019Transformation_sliding_0
      model_sliding model_sliding_assumptions := by
  intro alg _
  refine ⟨32, by norm_num, fun N => ⟨ladderInstance N, trivial, trivial, ?_, ?_⟩⟩
  · show N ≤ (ladder (2 * (N + 1))).ncard ^ 2
    rw [ladder_ncard]; nlinarith
  · by_cases hb : model_sliding.timeBounded alg (ladderInstance N)
    · right
      have h := ladder_time alg N hb
      show (ladder (2 * (N + 1))).ncard ^ 2 ≤ _
      rw [ladder_ncard]; nlinarith
    · exact Or.inl hb

/-- **Non-vacuity**: an algorithm solves the trivial instance (no move at all). -/
theorem solves_trivialInstance :
    model_sliding.Solves (fun _ => ⟨fun _ => {(0, 0)}, 0⟩) trivialInstance :=
  ⟨rfl, 0, Placed_refl _, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩

/-- **Non-vacuity (task 178)**: the one-cell instance (target `{(1, 0)}`) is solved with no move,
the target being reached up to translation. -/
theorem solves_oneCell :
    model_sliding.Solves (fun _ => ⟨fun _ => {(0, 0)}, 0⟩) oneCellInstance :=
  runGoalPlaced_oneCell _

/-- **Sanity, negative (task 178)**: not every algorithm meets the placed goal.  The plan that never
moves does not solve the ladder instance of four cells: a run that reaches the line placed anywhere
makes at least one move (`ladder_run`), and a move changes the shape (`rotationOrSlidingMove_sound`). -/
theorem not_solves_idle_ladder :
    ¬ model_sliding.Solves (fun _ => ⟨fun _ => ladder (2 * (1 + 1)), 0⟩) (ladderInstance 1) := by
  rintro ⟨-, T, hT, hstep⟩
  have h := ladder_run (1 + 1) (c := fun _ => ladder (2 * (1 + 1))) rfl hT hstep
  have hT1 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · subst h0; norm_num at h
    · exact h0
  obtain ⟨p, p', hm, he⟩ := hstep 0 hT1
  have hs := rotationOrSlidingMove_sound _ p p' hm
  have he' : ladder (2 * (1 + 1)) = insert p' (ladder (2 * (1 + 1)) \ {p}) := he
  exact hs.2 (he' ▸ Set.mem_insert _ _)

end MobilityMatters.Survey.CentralisedTransformations.LadderLower
