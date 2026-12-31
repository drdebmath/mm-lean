module

public import MobilityMatters.Survey.CentralisedTransformations.LadderLower
public import MobilityMatters.Survey.CentralisedTransformations.Models.Sliding
public import MobilityMatters.Assemble.Matter.Centralised.Parallel
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Centralised transformations, variant `sliding`: two shapes at distance 2 that need linear time

[Michail2019Transformation], Proposition 15 (p. 34, Figure 31 on p. 35): "There are two shapes `A`
and `B` with `d(A, B) = 2`, such that `A` and `B` require `Ω(n)` parallel time to be transformed to
each other."  This file books no survey row: the row on `Ω(n)` is proved with the ladder-to-line
family in `Rows/SlidingParallel.lean`; here is the statement that the survey cites for it.

## The shapes

Both shapes are a square ring of side `2 m + 2`, empty inside, with a door of length 2 in the
bottom side: in the middle (`doorB`, the red shape) or one place to the left (`doorA`, the black
shape).  Each has `n = 8 m + 2` modules, for every `m ≥ 1`.

## The proof

The proof of the paper is a sketch, and one of its steps is not literally true: "no other node can
ever move unless first approached by some other node that could already move", with the corner of
the quadrant as the first place where a second node can move.  Once the end module `u` of an arm
has walked away from the end, the next module of the arm can move too.  The proof here is another
one; it does not use that step.

* **Rigidity** (`StepData.rigid`).  Take a straight stretch of the ring with nothing near it.  If
  the shape after a step still crosses the stretch on both sides of a module, then this module did
  not move: a module that turns around its neighbour leaves its column, and the modules that could
  repair the crossing would pass the same cells, which the disjoint swept areas forbid.
* **Counting** (`StepData.gap`).  Between an untouched column of an arm and the door there is one
  module fewer than columns.  So the door cannot close in a step.  As the shape stays connected,
  it is not cut at any other place, and rigidity applies to both arms and to the left side.
* **Time** (`RingState.step`).  Hence a step disturbs at most four more cells at each end of the
  two arms and of the left side.
* **Placement** (`RingState.not_placed`).  While `8 T + 15 < m`, the arms, the empty door and the
  left side fix the placement of a ring with a door, with no quarter turn and no translation, and
  its door is where it was at the start.  So the shape is not a placed copy of the other ring.

The bound is `m ≤ 8 T + 15`, that is `T ≥ n / 64 - 2`; the paper states `n / 4 - 2` steps, and the
constant is not claimed here.  The step is the literal valid step of the model
(`ValidParallelStep`): a module used as a pivot may itself move in the same step.

## Table

| source | Lean name | status |
|---|---|---|
| Definition 16, p. 30 (distance; placements are translations and quarter turns) | `shapeDist` | DEFINITION (for shapes of equal size; the paper's value for other sizes is infinite, here `0`) |
| Figure 31, p. 35 (the two shapes) | `doorRing`, `doorA`, `doorB` | DEFINITION |
| the shapes are connected and have `8 m + 2` modules (`m ≥ 1`) | `doorA_connected`, `doorB_connected`, `doorA_ncard`, `doorB_ncard` | PROVED |
| Proposition 15, `d(A, B) = 2` (exactly 2, for `m ≥ 2`) | `shapeDist_doorA_doorB` | PROVED |
| Proposition 15, `Ω(n)` parallel steps, both directions | `door_run` | PROVED |
| Proposition 15, all parts (`m ≥ 2`, `c = 1/64`, `C = 2`) | `proposition15` | PROVED |
| the bound from `A` to `B` on `model_sliding_parallel` (`m ≥ 1`, plan time-bounded) | `door_parTime` | PROVED |
| the constant of the proof, `n / 4 - 2` steps (p. 34) | none | NOT STATED |

Hypotheses: `m ≥ 2` for the distance only excludes the ring of side 4, whose door touches the
corner; the family still has infinitely many sizes.  The run is a run of valid parallel steps of
rotations and slidings (§2 fn. 1, p. 6) whose shape is connected after every step (§5.1, p. 32).

Axioms: propext, Classical.choice, Quot.sound.

[Michail2019Transformation]: https://arxiv.org/abs/1703.04381
-/

namespace MobilityMatters.Survey.CentralisedTransformations.DoorLower

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Survey.CentralisedTransformations.Models

/-! ## The shapes and the distance -/

/-- The cell `(x, y)` belongs to the square ring of side `2 m + 2` (corners `(0, 0)` and
`(2 m + 1, 2 m + 1)`), empty inside, whose bottom side has a door of length 2 at the columns `d`
and `d + 1`. -/
def InRing (m d x y : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ 2 * m + 1 ∧ 0 ≤ y ∧ y ≤ 2 * m + 1 ∧
    (x = 0 ∨ x = 2 * m + 1 ∨ y = 0 ∨ y = 2 * m + 1) ∧ ¬ (y = 0 ∧ (x = d ∨ x = d + 1))

/-- The square ring of side `2 m + 2` with a door of length 2 at the columns `d`, `d + 1` of its
bottom side ([Michail2019Transformation], Figure 31, p. 35). -/
def doorRing (m d : ℤ) : Set Cell := {c | InRing m d c.1 c.2}

/-- The shape `A` (black in Figure 31): the door is one place to the left of the middle. -/
def doorA (m : ℕ) : Set Cell := doorRing m (m - 1)

/-- The shape `B` (red in Figure 31): the door is in the middle of the bottom side. -/
def doorB (m : ℕ) : Set Cell := doorRing m m

/-- The Manhattan distance of two cells ([Michail2019Transformation], footnote 5, p. 30). -/
def manhattan (x y : Cell) : ℕ := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

/-- The **distance of two shapes** of equal size ([Michail2019Transformation], Definition 16,
p. 30): the least sum of the Manhattan distances of the pairs, over all placements `S` of `B`
(translations and quarter turns) and all pairings `σ` of the modules of `A` with those of `S`.
For shapes of different sizes there is no pairing and the value is `0` (the paper's is infinite);
it is used here only for shapes of equal size. -/
noncomputable def shapeDist (A B : Set Cell) : ℕ :=
  sInf {D | ∃ S, Placed B S ∧ ∃ σ : Cell → Cell, Set.BijOn σ A S ∧
    D = ∑ᶠ x ∈ A, manhattan x (σ x)}

/-- The perimeter of the square of side `2 m + 2`, counter-clockwise from the corner `(0, 0)`. -/
def perim (m s : ℤ) : Cell :=
  if s ≤ 2 * m + 1 then (s, 0)
  else if s ≤ 2 * (2 * m + 1) then (2 * m + 1, s - (2 * m + 1))
  else if s ≤ 3 * (2 * m + 1) then (3 * (2 * m + 1) - s, 2 * m + 1)
  else if s ≤ 4 * (2 * m + 1) then (0, 4 * (2 * m + 1) - s)
  else (s - 4 * (2 * m + 1), 0)

/-- Two cells are adjacent when they differ by one in exactly one coordinate. -/
theorem grid_adj {x y : Cell} : grid.Adj x y ↔
    (x.2 = y.2 ∧ (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1)) ∨
      (x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ x.2 = y.2 + 1)) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [grid, Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left, Prod.mk_add_mk, Prod.mk.injEq]
  omega

/-- The ring is the perimeter walked from the right end of the door to its left end. -/
theorem doorRing_eq {m : ℕ} {d : ℤ} (h0 : 0 ≤ d) (h1 : d < 2 * m) :
    doorRing m d = (fun k : ℕ => perim m (d + 2 + k)) '' Set.Iio (8 * m + 2) := by
  ext ⟨x, y⟩
  simp only [doorRing, InRing, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
  constructor
  · intro h
    have key : ∃ s : ℤ, d + 2 ≤ s ∧ s < d + 2 + (8 * m + 2) ∧ perim m s = (x, y) := by
      by_cases hy : y = 0
      · by_cases hx : x < d
        · refine ⟨x + 4 * (2 * m + 1), by omega, by omega, ?_⟩
          unfold perim; split_ifs <;> first | omega | (rw [Prod.mk.injEq]; omega)
        · refine ⟨x, by omega, by omega, ?_⟩
          unfold perim; split_ifs <;> first | omega | (rw [Prod.mk.injEq]; omega)
      · by_cases hx : x = 2 * m + 1
        · refine ⟨2 * m + 1 + y, by omega, by omega, ?_⟩
          unfold perim; split_ifs <;> first | omega | (rw [Prod.mk.injEq]; omega)
        · by_cases hy' : y = 2 * m + 1
          · refine ⟨3 * (2 * m + 1) - x, by omega, by omega, ?_⟩
            unfold perim; split_ifs <;> first | omega | (rw [Prod.mk.injEq]; omega)
          · refine ⟨4 * (2 * m + 1) - y, by omega, by omega, ?_⟩
            unfold perim; split_ifs <;> first | omega | (rw [Prod.mk.injEq]; omega)
    obtain ⟨s, h2, h3, h4⟩ := key
    refine ⟨(s - (d + 2)).toNat, by omega, ?_⟩
    rw [← h4]; congr 1; omega
  · rintro ⟨k, hk, h⟩
    unfold perim at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

/-- The perimeter walk visits every cell of the ring once. -/
theorem perim_injOn {m : ℕ} {d : ℤ} (h0 : 0 ≤ d) (h1 : d < 2 * m) :
    Set.InjOn (fun k : ℕ => perim m (d + 2 + k)) (Set.Iio (8 * m + 2)) := by
  intro a ha b hb h
  simp only [Set.mem_Iio] at ha hb
  simp only [perim] at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

/-- The ring with its door has `8 m + 2` modules. -/
theorem doorRing_ncard {m : ℕ} {d : ℤ} (h0 : 0 ≤ d) (h1 : d < 2 * m) :
    (doorRing m d).ncard = 8 * m + 2 := by
  rw [doorRing_eq h0 h1, (perim_injOn h0 h1).ncard_image, ← Finset.coe_Iio,
    Set.ncard_coe_finset, Nat.card_Iio]

/-- The ring with its door is finite. -/
theorem doorRing_finite {m : ℕ} {d : ℤ} (h0 : 0 ≤ d) (h1 : d < 2 * m) :
    (doorRing m d).Finite := by
  rw [doorRing_eq h0 h1]; exact (Set.finite_Iio _).image _

/-- The ring with its door is a connected shape. -/
theorem doorRing_connected {m : ℕ} {d : ℤ} (h0 : 0 ≤ d) (h1 : d < 2 * m) :
    ConnectedShape (doorRing m d) := by
  rw [doorRing_eq h0 h1]
  set q : ℕ → Cell := fun k => perim m (d + 2 + k) with hq
  have hm : ∀ k, k < 8 * m + 2 → q k ∈ q '' Set.Iio (8 * m + 2) := fun k hk => ⟨k, hk, rfl⟩
  have hr : ∀ k (hk : k < 8 * m + 2),
      (inducedGrid (q '' Set.Iio (8 * m + 2))).Reachable ⟨q k, hm k hk⟩
        ⟨q 0, hm 0 (by omega)⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih (by omega))
      show grid.Adj (q (k + 1)) (q k)
      rw [grid_adj]
      simp only [hq, perim]
      push_cast
      split_ifs <;> omega
  refine SimpleGraph.Connected.mk (preconnected := ?_)
    (nonempty := ⟨⟨q 0, hm 0 (by omega)⟩⟩)
  rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
  exact (hr a ha).trans (hr b hb).symm

/-- The four ways a ring with a door can be placed. -/
theorem placed_ring {m d : ℤ} {S : Set Cell} (h : Placed (doorRing m d) S) :
    ∃ v w : ℤ, (∀ x y, (x, y) ∈ S ↔ InRing m d (x - v) (y - w)) ∨
      (∀ x y, (x, y) ∈ S ↔ InRing m d (y - w) (v - x)) ∨
      (∀ x y, (x, y) ∈ S ↔ InRing m d (v - x) (w - y)) ∨
      (∀ x y, (x, y) ∈ S ↔ InRing m d (w - y) (x - v)) := by
  obtain ⟨k, hk, ⟨v, w⟩, rfl⟩ := h
  refine ⟨v, w, ?_⟩
  have key : ∀ (a b x y : ℤ), (∀ p : Cell, rotQ k p + (v, w) = (x, y) ↔ p = (a, b)) →
      ((x, y) ∈ (fun x => rotQ k x + (v, w)) '' doorRing m d ↔ InRing m d a b) := by
    intro a b x y h
    simp only [Set.mem_image, h]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hp; exact ⟨_, hp, rfl⟩
  interval_cases k
  · refine Or.inl fun x y => key _ _ _ _ ?_
    rintro ⟨a, b⟩
    simp only [rotQ, Prod.mk_add_mk, Prod.mk.injEq]; omega
  · refine Or.inr (Or.inl fun x y => key _ _ _ _ ?_)
    rintro ⟨a, b⟩
    simp only [rotQ, Problems.rot90, Prod.mk_add_mk, Prod.mk.injEq]; omega
  · refine Or.inr (Or.inr (Or.inl fun x y => key _ _ _ _ ?_))
    rintro ⟨a, b⟩
    simp only [rotQ, Problems.rot90, Prod.mk_add_mk, Prod.mk.injEq]; omega
  · refine Or.inr (Or.inr (Or.inr fun x y => key _ _ _ _ ?_))
    rintro ⟨a, b⟩
    simp only [rotQ, Problems.rot90, Prod.mk_add_mk, Prod.mk.injEq]; omega

/-- The pairing of `A` with `B` that moves one module by two places. -/
theorem shapeDist_le {m : ℕ} (hm : 2 ≤ m) : shapeDist (doorA m) (doorB m) ≤ 2 := by
  classical
  refine Nat.sInf_le ⟨doorB m, Placed_refl _,
    fun x => if x = ((m : ℤ) + 1, 0) then ((m : ℤ) - 1, 0) else x, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ h
    replace h : InRing m (m - 1) x y := h
    by_cases hx : x = (m : ℤ) + 1 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := hx
      beta_reduce
      rw [ite_eq_left rfl]
      show InRing m m (m - 1) 0
      unfold InRing at *; omega
    · beta_reduce
      rw [ite_eq_right (by rw [Prod.mk.injEq]; exact hx)]
      show InRing m m x y
      unfold InRing at *; omega
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' e
    simp only [doorA, doorRing, InRing, Set.mem_ofPred_eq, Prod.mk.injEq] at h h' e ⊢
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega
  · rintro ⟨x, y⟩ h
    replace h : InRing m m x y := h
    by_cases hx : x = (m : ℤ) - 1 ∧ y = 0
    · refine ⟨((m : ℤ) + 1, 0), ?_, ?_⟩
      · show InRing m (m - 1) (m + 1) 0
        unfold InRing at *; omega
      · dsimp only
        rw [ite_eq_left rfl, hx.1, hx.2]
    · refine ⟨(x, y), ?_, ?_⟩
      · show InRing m (m - 1) x y
        unfold InRing at *; omega
      · refine ite_eq_right ?_
        rw [Prod.mk.injEq]; unfold InRing at h; omega
  · have hmem : ((m : ℤ) + 1, (0 : ℤ)) ∈ doorA m := by
      show InRing m (m - 1) (m + 1) 0
      unfold InRing; omega
    symm
    rw [finsum_mem_eq_sum_of_subset (t := {((m : ℤ) + 1, (0 : ℤ))}) _ ?_ ?_,
      Finset.sum_singleton]
    · beta_reduce
      rw [ite_eq_left rfl]; unfold manhattan; omega
    · rintro b ⟨-, hb⟩
      rw [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne
      refine hb ?_
      simp only [hne, ↓reduceIte, manhattan, sub_self, Int.natAbs_zero, add_zero]
    · rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hmem

/-- A cell of the ring lies in the square. -/
theorem InRing.box {m d x y : ℤ} (h : InRing m d x y) :
    0 ≤ x ∧ x ≤ 2 * m + 1 ∧ 0 ≤ y ∧ y ≤ 2 * m + 1 := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Every pairing of `A` with a placed copy of `B` costs at least two. -/
theorem two_le_cost {m : ℕ} (hm : 2 ≤ m) {S : Set Cell} (hS : Placed (doorB m) S)
    {σ : Cell → Cell} (hσ : Set.BijOn σ (doorA m) S) :
    2 ≤ ∑ᶠ x ∈ doorA m, manhattan x (σ x) := by
  classical
  by_contra hlt
  have hfin : (doorA m).Finite := doorRing_finite (by omega) (by omega)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hlt
  have hmem : ∀ x y, (x, y) ∈ doorA m ↔ InRing m (m - 1) x y := fun _ _ => Iff.rfl
  have hman : ∀ x y : Cell, manhattan x y = 0 → y = x := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [manhattan, Prod.mk.injEq] at h ⊢; omega
  -- at most one module `z` is not paired with its own cell, and that one is close to its partner
  have hz : ∃ z ∈ doorA m, manhattan z (σ z) ≤ 1 ∧ ∀ x ∈ doorA m, x ≠ z → σ x = x := by
    by_cases hall : ∀ x ∈ doorA m, σ x = x
    · have h0 : ((0 : ℤ), (2 : ℤ)) ∈ doorA m := by rw [hmem]; unfold InRing; omega
      refine ⟨_, h0, ?_, fun x hx _ => hall x hx⟩
      rw [hall _ h0]; simp [manhattan]
    · push Not at hall
      obtain ⟨z, hz, hzn⟩ := hall
      have h1 : manhattan z (σ z) ≤ ∑ x ∈ hfin.toFinset, manhattan x (σ x) :=
        Finset.single_le_sum (f := fun x => manhattan x (σ x)) (fun _ _ => Nat.zero_le _)
          (hfin.mem_toFinset.mpr hz)
      refine ⟨z, hz, by omega, fun x hx hxz => ?_⟩
      by_contra hxn
      have h2 : ∑ u ∈ ({x, z} : Finset Cell), manhattan u (σ u) ≤
          ∑ u ∈ hfin.toFinset, manhattan u (σ u) := by
        refine Finset.sum_le_sum_of_subset ?_
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> exact hfin.mem_toFinset.mpr ‹_›
      rw [Finset.sum_pair hxz] at h2
      have h3 : manhattan x (σ x) ≠ 0 := fun h => hxn (hman _ _ h)
      have h4 : manhattan z (σ z) ≠ 0 := fun h => hzn (hman _ _ h)
      omega
  obtain ⟨⟨a, b⟩, hzA, hz1, hzu⟩ := hz
  obtain ⟨⟨a', b'⟩, he⟩ : ∃ p, p = σ (a, b) := ⟨_, rfl⟩
  rw [← he] at hz1
  simp only [manhattan] at hz1
  rw [hmem] at hzA
  have hAS : ∀ x y, InRing m (m - 1) x y → (x ≠ a ∨ y ≠ b) → (x, y) ∈ S := by
    intro x y h hne
    have := hσ.mapsTo ((hmem x y).mpr h)
    rwa [hzu _ ((hmem x y).mpr h) (by simp only [ne_eq, Prod.mk.injEq]; omega)] at this
  have hSA : ∀ x y, (x, y) ∈ S → InRing m (m - 1) x y ∨ (x = a' ∧ y = b') := by
    intro x y h
    obtain ⟨u, hu, hux⟩ := hσ.surjOn h
    by_cases hua : u = (a, b)
    · right; rw [hua, ← he] at hux
      simp only [Prod.mk.injEq] at hux; omega
    · left; rw [hzu u hu hua] at hux; rw [hux] at hu; exact hu
  -- one of two neighbouring cells of `A` is in `S`
  have two : ∀ x y x' y', InRing m (m - 1) x y → InRing m (m - 1) x' y' → (x ≠ x' ∨ y ≠ y') →
      (x, y) ∈ S ∨ (x', y') ∈ S := by
    intro x y x' y' h h' hne
    by_cases hc : x ≠ a ∨ y ≠ b
    · exact Or.inl (hAS x y h hc)
    · exact Or.inr (hAS x' y' h' (by omega))
  have sL := two 0 2 0 3 (by unfold InRing; omega) (by unfold InRing; omega) (by omega)
  have sR := two (2 * m + 1) 2 (2 * m + 1) 3 (by unfold InRing; omega) (by unfold InRing; omega)
    (by omega)
  have sT := two 2 (2 * m + 1) 3 (2 * m + 1) (by unfold InRing; omega) (by unfold InRing; omega)
    (by omega)
  have sB := two (2 * m) 0 (2 * m + 1) 0 (by unfold InRing; omega) (by unfold InRing; omega)
    (by omega)
  have eL := two 0 m 0 (m + 1) (by unfold InRing; omega) (by unfold InRing; omega) (by omega)
  have eR := two (2 * m + 1) m (2 * m + 1) (m + 1) (by unfold InRing; omega)
    (by unfold InRing; omega) (by omega)
  have eT := two m (2 * m + 1) (m + 1) (2 * m + 1) (by unfold InRing; omega)
    (by unfold InRing; omega) (by omega)
  obtain ⟨v, w, h | h | h | h⟩ := placed_ring hS
  · have bx := fun x y q => ((h x y).mp q).box
    have hv : v = 0 := by
      rcases sL with q | q <;> rcases sR with q' | q' <;> have := bx _ _ q <;>
        have := bx _ _ q' <;> omega
    have hw : w = 0 := by
      rcases sB with q | q <;> rcases sT with q' | q' <;> have := bx _ _ q <;>
        have := bx _ _ q' <;> omega
    subst hv hw
    have h1 := hAS (m + 1) 0 (by unfold InRing; omega)
    rw [h] at h1
    have h2 := hSA (m - 1) 0 ((h _ _).mpr (by unfold InRing; omega))
    unfold InRing at h1 h2
    omega
  · have bx := fun x y q => ((h x y).mp q).box
    have hv : v = 2 * m + 1 := by
      rcases sL with q | q <;> rcases sR with q' | q' <;> have := bx _ _ q <;>
        have := bx _ _ q' <;> omega
    have hw : w = 0 := by
      rcases sB with q | q <;> rcases sT with q' | q' <;> have := bx _ _ q <;>
        have := bx _ _ q' <;> omega
    subst hv hw
    rw [h, h] at eR
    unfold InRing at eR; omega
  · have bx := fun x y q => ((h x y).mp q).box
    have hv : v = 2 * m + 1 := by
      rcases sL with q | q <;> rcases sR with q' | q' <;> have := bx _ _ q <;>
        have := bx _ _ q' <;> omega
    have hw : w = 2 * m + 1 := by
      rcases sB with q | q <;> rcases sT with q' | q' <;> have := bx _ _ q <;>
        have := bx _ _ q' <;> omega
    subst hv hw
    rw [h, h] at eT
    unfold InRing at eT; omega
  · have bx := fun x y q => ((h x y).mp q).box
    have hv : v = 0 := by
      rcases sL with q | q <;> rcases sR with q' | q' <;> have := bx _ _ q <;>
        have := bx _ _ q' <;> omega
    have hw : w = 2 * m + 1 := by
      rcases sB with q | q <;> rcases sT with q' | q' <;> have := bx _ _ q <;>
        have := bx _ _ q' <;> omega
    subst hv hw
    rw [h, h] at eL
    unfold InRing at eL; omega

/-- **The distance of `A` and `B` is 2** ([Michail2019Transformation], Proposition 15, p. 34). -/
theorem shapeDist_doorA_doorB {m : ℕ} (hm : 2 ≤ m) : shapeDist (doorA m) (doorB m) = 2 := by
  refine le_antisymm (shapeDist_le hm) ?_
  have hne : {D | ∃ S, Placed (doorB m) S ∧ ∃ σ : Cell → Cell, Set.BijOn σ (doorA m) S ∧
      D = ∑ᶠ x ∈ doorA m, manhattan x (σ x)}.Nonempty := by
    have hA : (doorA m).Finite := doorRing_finite (by omega) (by omega)
    have hB : (doorB m).Finite := doorRing_finite (by omega) (by omega)
    obtain ⟨σ, hσ⟩ := hA.exists_bijOn_of_encard_eq (t := doorB m) (by
      rw [← hA.cast_ncard_eq, ← hB.cast_ncard_eq, doorA, doorB,
        doorRing_ncard (by omega) (by omega), doorRing_ncard (by omega) (by omega)])
    exact ⟨_, _, Placed_refl _, σ, hσ, rfl⟩
  obtain ⟨S, hS, σ, hσ, h⟩ := Nat.sInf_mem hne
  unfold shapeDist
  rw [h]
  exact two_le_cost hm hS hσ

/-! ## One valid parallel step, in coordinates -/

/-- An allowed movement from `p` to `p'`, said with neighbours only: a diagonal movement around a
module next to both cells, or a movement to a neighbour along two modules. -/
def Mv (S : Set Cell) (p p' : Cell) : Prop :=
  (∃ q ∈ S, grid.Adj p q ∧ grid.Adj q p' ∧ p.1 ≠ p'.1 ∧ p.2 ≠ p'.2) ∨
    (grid.Adj p p' ∧ ∃ a ∈ S, ∃ b ∈ S, grid.Adj p a ∧ grid.Adj p' b ∧ grid.Adj a b ∧
      a ≠ p' ∧ b ≠ p)

/-- The cell `c` is in the area swept by the movement from `p` to `p'`. -/
def Sw (S : Set Cell) (p p' c : Cell) : Prop :=
  c = p ∨ c = p' ∨ (c ∉ S ∧ grid.Adj p c ∧ grid.Adj c p')

/-- What the proof uses of a valid parallel step from `S` to `S'`; `g` sends each module to its
cell after the step. -/
structure StepData (S S' : Set Cell) (g : Cell → Cell) : Prop where
  /-- every module after the step comes from one before it -/
  onto : ∀ y ∈ S', ∃ x ∈ S, g x = y
  /-- every module before the step is there after it -/
  maps : ∀ x ∈ S, g x ∈ S'
  /-- two modules do not meet -/
  inj : ∀ x ∈ S, ∀ y ∈ S, g x = g y → x = y
  /-- a module stays or makes an allowed movement -/
  move : ∀ x ∈ S, g x = x ∨ Mv S x (g x)
  /-- the swept areas are disjoint -/
  sweep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x ≠ x → g y ≠ y → ∀ c, Sw S x (g x) c →
    Sw S y (g y) c → False
  /-- the shape after the step is connected: every proper part has a neighbour outside it -/
  conn : ∀ Q : Set Cell, (∃ x ∈ S', x ∈ Q) → (∃ x ∈ S', x ∉ Q) →
    ∃ x ∈ S', ∃ y ∈ S', x ∈ Q ∧ y ∉ Q ∧ grid.Adj x y

/-- An allowed movement in terms of neighbours. -/
theorem mv_of_move {S : Set Cell} {p p' : Cell} (h : Problems.RotationOrSlidingMove S p p') :
    Mv S p p' := by
  obtain ⟨a, b⟩ := p
  rcases h with ⟨-, u, hu, w, hw, h1, -, rfl, -⟩ | ⟨-, w, hw, v, hv, h1, h2, rfl, -⟩
  · left
    refine ⟨_, h1, ?_⟩
    simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    simp only [Problems.rot90, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    simp only [grid_adj]
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl <;> simp
  · right
    refine ⟨?_, _, h1, _, h2, ?_⟩ <;>
    · simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      simp only [Problems.rot90, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      simp only [grid_adj]
      rcases hw with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl <;> simp

/-- A valid parallel step gives the data above. -/
theorem stepData_of_valid {S S' : Set Cell} {P : Finset Cell} {f : Cell → Cell}
    (h : ValidParallelStep Problems.RotationOrSlidingMove S S' P f) :
    ∃ g, StepData S S' g := by
  classical
  obtain ⟨⟨hm, hn, hi, -, rfl⟩, hsw, hc⟩ := h
  have hPS : ∀ p ∈ P, p ∈ S := fun p hp => (rotationOrSlidingMove_sound _ _ _ (hm p hp)).1
  refine ⟨fun x => if x ∈ P then f x else x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y (⟨hy, hyP⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨y, hy, ite_eq_right hyP⟩
    · exact ⟨p, hPS p hp, ite_eq_left hp⟩
  · intro x hx
    split_ifs with hp
    · exact Or.inr ⟨x, hp, rfl⟩
    · exact Or.inl ⟨hx, hp⟩
  · intro x hx y hy e
    split_ifs at e with h1 h2 h2
    · exact hi x h1 y h2 e
    · exact absurd (e ▸ hy) (hn x h1)
    · exact absurd (e ▸ hx) (hn y h2)
    · exact e
  · intro x _
    split_ifs with hp
    · exact Or.inr (mv_of_move (hm x hp))
    · exact Or.inl rfl
  · intro x _ y _ hxy hx hy c hcx hcy
    split_ifs at hx hy hcx hcy with h1 h2
    · refine Set.disjoint_left.mp (hsw x h1 y h2 hxy) (?_ : c ∈ _) ?_
      · rcases hcx with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rcases hcy with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    all_goals first | exact hx rfl | exact hy rfl
  · rintro Q ⟨x, hx, hxQ⟩ ⟨y, hy, hyQ⟩
    obtain ⟨w⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨e, -, h1, h2⟩ := w.exists_boundary_dart (Subtype.val ⁻¹' Q) hxQ hyQ
    exact ⟨_, e.fst.2, _, e.snd.2, h1, h2, e.adj⟩

/-- The three changes of coordinates of the proof: none, a mirror at a vertical line, the exchange
of the two axes. -/
def IsFlip (ρ : Cell → Cell) : Prop :=
  ρ = id ∨ (∃ c : ℤ, ρ = fun x => (c - x.1, x.2)) ∨ ρ = Prod.swap

/-- A change of coordinates undoes itself. -/
theorem IsFlip.invol {ρ : Cell → Cell} (h : IsFlip ρ) (x : Cell) : ρ (ρ x) = x := by
  obtain ⟨a, b⟩ := x
  rcases h with rfl | ⟨c, rfl⟩ | rfl <;> simp

/-- A change of coordinates keeps neighbours. -/
theorem IsFlip.adj {ρ : Cell → Cell} (h : IsFlip ρ) {x y : Cell} (e : grid.Adj x y) :
    grid.Adj (ρ x) (ρ y) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  rw [grid_adj] at e ⊢
  rcases h with rfl | ⟨c, rfl⟩ | rfl <;>
    simp only [id_eq, Prod.swap_prod_mk] at e ⊢ <;> omega

/-- A change of coordinates keeps diagonal positions. -/
theorem IsFlip.diag {ρ : Cell → Cell} (h : IsFlip ρ) {x y : Cell}
    (e : x.1 ≠ y.1 ∧ x.2 ≠ y.2) : (ρ x).1 ≠ (ρ y).1 ∧ (ρ x).2 ≠ (ρ y).2 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  rcases h with rfl | ⟨c, rfl⟩ | rfl <;>
    simp only [id_eq, Prod.swap_prod_mk] at e ⊢ <;> omega

/-- A change of coordinates keeps allowed movements. -/
theorem IsFlip.mv {ρ : Cell → Cell} (h : IsFlip ρ) {S : Set Cell} {p p' : Cell}
    (e : Mv S p p') : Mv (ρ ⁻¹' S) (ρ p) (ρ p') := by
  have hm : ∀ {x}, x ∈ S → ρ x ∈ ρ ⁻¹' S := fun {x} hx => by
    rw [Set.mem_preimage, h.invol]; exact hx
  have hne : ∀ {x y}, x ≠ y → ρ x ≠ ρ y := fun {x y} hxy he => hxy (by
    rw [← h.invol x, he, h.invol])
  rcases e with ⟨q, hq, h1, h2, h3⟩ | ⟨h1, a, ha, b, hb, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨_, hm hq, h.adj h1, h.adj h2, h.diag h3⟩
  · exact Or.inr ⟨h.adj h1, _, hm ha, _, hm hb, h.adj h2, h.adj h3, h.adj h4, hne h5, hne h6⟩

/-- The step data in the changed coordinates. -/
theorem StepData.flip {S S' : Set Cell} {g : Cell → Cell} (N : StepData S S' g)
    {ρ : Cell → Cell} (h : IsFlip ρ) :
    StepData (ρ ⁻¹' S) (ρ ⁻¹' S') (fun x => ρ (g (ρ x))) := by
  have hinj : ∀ {x y}, ρ x = ρ y → x = y := fun {x y} he => by
    rw [← h.invol x, he, h.invol]
  have hsw : ∀ x c, Sw (ρ ⁻¹' S) x (ρ (g (ρ x))) c → Sw S (ρ x) (g (ρ x)) (ρ c) := by
    rintro x c (rfl | rfl | ⟨h1, h2, h3⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (h.invol _))
    · refine Or.inr (Or.inr ⟨h1, h.adj h2, ?_⟩)
      have := h.adj h3
      rwa [h.invol] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, e⟩ := N.onto _ hy
    refine ⟨ρ x, ?_, ?_⟩
    · rw [Set.mem_preimage, h.invol]; exact hx
    · rw [h.invol, e, h.invol]
  · intro x hx
    rw [Set.mem_preimage, h.invol]
    exact N.maps _ hx
  · intro x hx y hy e
    exact hinj (N.inj _ hx _ hy (hinj e))
  · intro x hx
    rcases N.move _ hx with e | e
    · left; rw [e, h.invol]
    · right
      have := h.mv e
      rwa [h.invol] at this
  · intro x hx y hy hxy h1 h2 c hc1 hc2
    refine N.sweep _ hx _ hy (fun e => hxy (hinj e)) (fun e => h1 ?_) (fun e => h2 ?_) (ρ c)
      (hsw _ _ hc1) (hsw _ _ hc2)
    · rw [e, h.invol]
    · rw [e, h.invol]
  · rintro Q ⟨x, hx, hxQ⟩ ⟨y, hy, hyQ⟩
    obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := N.conn (ρ ⁻¹' Q)
      ⟨ρ x, hx, by rw [Set.mem_preimage, h.invol]; exact hxQ⟩
      ⟨ρ y, hy, by rw [Set.mem_preimage, h.invol]; exact hyQ⟩
    exact ⟨ρ a, by rw [Set.mem_preimage, h.invol]; exact ha,
      ρ b, by rw [Set.mem_preimage, h.invol]; exact hb, h1, h2, h.adj h3⟩

section Step

variable {S S' : Set Cell} {g : Cell → Cell}

/-- A module changes each coordinate by at most one. -/
theorem StepData.near (N : StepData S S' g) {x : Cell} (hx : x ∈ S) :
    x.1 - 1 ≤ (g x).1 ∧ (g x).1 ≤ x.1 + 1 ∧ x.2 - 1 ≤ (g x).2 ∧ (g x).2 ≤ x.2 + 1 := by
  rcases N.move x hx with e | ⟨q, -, h1, h2, h3⟩ | ⟨h1, -⟩
  · have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    omega
  · rw [grid_adj] at h1 h2; omega
  · rw [grid_adj] at h1; omega

/-- A stretch of the row `0` is **thin**: in the columns `lo` to `hi`, up to the height `M`, the
shape is the row `0` and nothing else. -/
def Thin (S : Set Cell) (lo hi M : ℤ) : Prop :=
  ∀ x y, lo ≤ x → x ≤ hi → y ≤ M → ((x, y) ∈ S ↔ y = 0)

/-- A module of a thin stretch stays or turns around one of its two neighbours. -/
theorem StepData.row (N : StepData S S' g) {i M : ℤ} (hM : 1 ≤ M) (ht : Thin S (i - 1) (i + 1) M) :
    g (i, 0) = (i, 0) ∨ (((g (i, 0)).1 = i + 1 ∨ (g (i, 0)).1 = i - 1) ∧
      ((g (i, 0)).2 = 1 ∨ (g (i, 0)).2 = -1)) := by
  have hi : ((i, 0) : Cell) ∈ S := (ht i 0 (by omega) (by omega) (by omega)).mpr rfl
  have ht' : ∀ c ∈ S, i - 1 ≤ c.1 → c.1 ≤ i + 1 → c.2 ≤ M → c.2 = 0 :=
    fun c hc h1 h2 h3 => (ht c.1 c.2 h1 h2 h3).mp hc
  rcases N.move _ hi with e | ⟨q, hq, h1, h2, h3⟩ | ⟨h1, a, ha, b, hb, h2, h3, h4, h5, h6⟩
  · exact Or.inl e
  · right
    have := ht' q hq
    rw [grid_adj] at h1 h2
    simp only [] at h1 h2 h3
    omega
  · exfalso
    have ha' := ht' a ha
    have hb' := ht' b hb
    rw [grid_adj] at h1 h2 h3 h4
    rw [ne_eq, Prod.ext_iff] at h5 h6
    simp only [] at h1 h2 h3 h4 h5 h6
    omega

/-- Two modules of a thin stretch that turn on the same side of the row do not pass the same
cells. -/
theorem StepData.row_sweep (N : StepData S S' g) {i j M : ℤ} (hM : 1 ≤ M) (hij : i ≠ j)
    (hi : Thin S (i - 1) (i + 1) M) (hj : Thin S (j - 1) (j + 1) M)
    (h1 : g (i, 0) ≠ (i, 0)) (h2 : g (j, 0) ≠ (j, 0))
    (h3 : (g (i, 0)).2 = (g (j, 0)).2) :
    j ≠ (g (i, 0)).1 ∧ i ≠ (g (j, 0)).1 ∧ (g (i, 0)).1 ≠ (g (j, 0)).1 := by
  have mi : ((i, 0) : Cell) ∈ S := (hi i 0 (by omega) (by omega) (by omega)).mpr rfl
  have mj : ((j, 0) : Cell) ∈ S := (hj j 0 (by omega) (by omega) (by omega)).mpr rfl
  have ri := (N.row hM hi).resolve_left h1
  have rj := (N.row hM hj).resolve_left h2
  have hs := N.sweep _ mi _ mj (by simp only [ne_eq, Prod.mk.injEq]; omega) h1 h2
  have si : Sw S (i, 0) (g (i, 0)) (i, (g (i, 0)).2) := by
    refine Or.inr (Or.inr ⟨fun h => ?_, ?_, ?_⟩)
    · have := (hi _ _ (by omega) (by omega) (by omega)).mp h; omega
    · rw [grid_adj]; omega
    · rw [grid_adj]; omega
  have sj : Sw S (j, 0) (g (j, 0)) (j, (g (j, 0)).2) := by
    refine Or.inr (Or.inr ⟨fun h => ?_, ?_, ?_⟩)
    · have := (hj _ _ (by omega) (by omega) (by omega)).mp h; omega
    · rw [grid_adj]; omega
    · rw [grid_adj]; omega
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · refine hs _ (Or.inr (Or.inl rfl)) ?_
    have : g (i, 0) = (j, (g (j, 0)).2) := Prod.ext e.symm h3
    rw [this]; exact sj
  · refine hs _ si ?_
    have : ((i, (g (i, 0)).2) : Cell) = g (j, 0) := Prod.ext e h3
    rw [this]; exact Or.inr (Or.inl rfl)
  · refine hs _ (Or.inr (Or.inl rfl)) ?_
    rw [Prod.ext e h3]; exact Or.inr (Or.inl rfl)

/-- A module after the step in a thin stretch comes from a module of the row. -/
theorem StepData.from_row (N : StepData S S' g) {lo hi M : ℤ} (ht : Thin S lo hi M)
    (hu : ∀ x, lo ≤ x → x ≤ hi → (x, M + 1) ∉ S) {x y : ℤ} (hx : lo + 1 ≤ x) (hx' : x ≤ hi - 1)
    (hy : y ≤ M) (h : (x, y) ∈ S') :
    ∃ k, x - 1 ≤ k ∧ k ≤ x + 1 ∧ g (k, 0) = (x, y) := by
  obtain ⟨⟨a, b⟩, hc, e⟩ := N.onto _ h
  have hn := N.near hc
  rw [e] at hn
  simp only [] at hn
  have hb : b ≤ M := by
    by_contra hb
    have hb' : b = M + 1 := by omega
    subst hb'
    exact hu a (by omega) (by omega) hc
  have h0 := (ht a b (by omega) (by omega) hb).mp hc
  subst h0
  exact ⟨a, by omega, by omega, e⟩

/-- The shape crosses the line between the columns `i` and `i + 1`, below the height `M`. -/
def Link (S' : Set Cell) (M i : ℤ) : Prop := ∃ y ≤ M, (i, y) ∈ S' ∧ (i + 1, y) ∈ S'

/-- **A thin stretch is rigid**: if the shape after the step crosses the stretch on both sides of
the column `i`, then the module of the column `i` did not move. -/
theorem StepData.rigid (N : StepData S S' g) {i M : ℤ} (hM : 1 ≤ M)
    (ht : Thin S (i - 3) (i + 3) M) (hu : ∀ x, i - 3 ≤ x → x ≤ i + 3 → (x, M + 1) ∉ S)
    (l1 : Link S' M (i - 1)) (l2 : Link S' M i) : g (i, 0) = (i, 0) := by
  have sub : ∀ k, i - 2 ≤ k → k ≤ i + 2 → Thin S (k - 1) (k + 1) M :=
    fun k h1 h2 x y h3 h4 h5 => ht x y (by omega) (by omega) h5
  have R : ∀ k, i - 2 ≤ k → k ≤ i + 2 →
      (((g (k, 0)).1 = k ∧ (g (k, 0)).2 = 0) ∨ (((g (k, 0)).1 = k + 1 ∨ (g (k, 0)).1 = k - 1) ∧
      ((g (k, 0)).2 = 1 ∨ (g (k, 0)).2 = -1))) := by
    intro k h1 h2
    rcases N.row hM (sub k h1 h2) with e | e
    · left; rw [e]; exact ⟨rfl, rfl⟩
    · exact Or.inr e
  have W : ∀ k, i - 2 ≤ k → k + 1 ≤ i + 2 → (g (k, 0)).2 ≠ 0 →
      (g (k, 0)).2 = (g (k + 1, 0)).2 →
      k + 1 ≠ (g (k, 0)).1 ∧ k ≠ (g (k + 1, 0)).1 := by
    intro k h1 h2 h3 h4
    have := N.row_sweep hM (show k ≠ k + 1 by omega) (sub k h1 (by omega))
      (sub (k + 1) (by omega) h2) (fun e => h3 (by rw [e])) (fun e => h3 (by rw [h4, e])) h4
    exact ⟨this.1, this.2.1⟩
  by_contra hne
  have h0 := (N.row hM (sub i (by omega) (by omega))).resolve_left hne
  -- the column `i` after the step holds only modules on the other side of the row
  have col : ∀ y ≤ M, (i, y) ∈ S' → ∃ k, (k = i - 1 ∨ k = i + 1) ∧ g (k, 0) = (i, y) ∧
      y = -(g (i, 0)).2 := by
    intro y hy h
    obtain ⟨k, h1, h2, e⟩ := N.from_row ht hu (by omega) (by omega) hy h
    have hk : k = i - 1 ∨ k = i ∨ k = i + 1 := by omega
    have e1 : (g (k, 0)).1 = i := by rw [e]
    have e2 : (g (k, 0)).2 = y := by rw [e]
    have Rk := R k (by omega) (by omega)
    rcases hk with rfl | rfl | rfl
    · refine ⟨_, Or.inl rfl, e, ?_⟩
      have := W (i - 1) (by omega) (by omega)
      rw [sub_add_cancel] at this
      omega
    · omega
    · refine ⟨_, Or.inr rfl, e, ?_⟩
      have := W i (by omega) (by omega)
      omega
  obtain ⟨y1, hy1, p1, q1⟩ := l1
  obtain ⟨y2, hy2, p2, q2⟩ := l2
  rw [sub_add_cancel] at q1
  obtain ⟨k1, hk1, e1, f1⟩ := col y1 hy1 q1
  obtain ⟨k2, hk2, e2, f2⟩ := col y2 hy2 p2
  obtain ⟨j1, a1, b1, c1⟩ := N.from_row ht hu (by omega) (by omega) hy1 p1
  obtain ⟨j2, a2, b2, c2⟩ := N.from_row ht hu (by omega) (by omega) hy2 q2
  have hk : k1 = k2 := by
    have m1 := (ht k1 0 (by omega) (by omega) (by omega)).mpr rfl
    have m2 := (ht k2 0 (by omega) (by omega) (by omega)).mpr rfl
    have := N.inj _ m1 _ m2 (by rw [e1, e2, f1, f2])
    exact (Prod.mk.inj this).1
  subst hk
  have e11 : (g (k1, 0)).1 = i := by rw [e1]
  have e12 : (g (k1, 0)).2 = y1 := by rw [e1]
  have c11 : (g (j1, 0)).1 = i - 1 := by rw [c1]
  have c12 : (g (j1, 0)).2 = y1 := by rw [c1]
  have c21 : (g (j2, 0)).1 = i + 1 := by rw [c2]
  have c22 : (g (j2, 0)).2 = y2 := by rw [c2]
  have Rj1 := R j1 (by omega) (by omega)
  have Rj2 := R j2 (by omega) (by omega)
  have Rk1 := R k1 (by omega) (by omega)
  rcases hk1 with rfl | rfl
  · -- the module comes from the left; the crossing on the left needs a second one behind it
    have hj : j1 = i - 2 ∨ j1 = i - 1 ∨ j1 = i := by omega
    rcases hj with rfl | rfl | rfl
    · have := W (i - 2) (by omega) (by omega)
      rw [show i - 2 + 1 = i - 1 by ring] at this
      omega
    · omega
    · omega
  · have hj : j2 = i ∨ j2 = i + 1 ∨ j2 = i + 2 := by omega
    rcases hj with rfl | rfl | rfl
    · omega
    · omega
    · have := W (i + 1) (by omega) (by omega)
      rw [show i + 1 + 1 = i + 2 by ring] at this
      omega

/-- If the shape after the step crosses every line of a thin stretch, then the stretch did not
move, except for four columns at each end. -/
theorem StepData.thin_step (N : StepData S S' g) {lo hi M : ℤ} (hM : 1 ≤ M)
    (ht : Thin S lo hi M) (hu : ∀ x, lo ≤ x → x ≤ hi → (x, M + 1) ∉ S)
    (hl : ∀ i, lo + 1 ≤ i → i ≤ hi - 2 → Link S' M i) :
    (∀ i, lo + 3 ≤ i → i ≤ hi - 3 → g (i, 0) = (i, 0)) ∧ Thin S' (lo + 4) (hi - 4) M := by
  have key : ∀ i, lo + 3 ≤ i → i ≤ hi - 3 → g (i, 0) = (i, 0) := fun i h1 h2 =>
    N.rigid hM (fun x y h3 h4 h5 => ht x y (by omega) (by omega) h5)
      (fun x h3 h4 => hu x (by omega) (by omega)) (hl _ (by omega) (by omega))
      (hl _ (by omega) (by omega))
  refine ⟨key, fun x y h1 h2 h3 => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨k, h4, h5, e⟩ := N.from_row ht hu (by omega) (by omega) h3 h
    rw [key k (by omega) (by omega)] at e
    exact (Prod.mk.inj e).2.symm
  · rintro rfl
    rw [← key x (by omega) (by omega)]
    exact N.maps _ ((ht x 0 (by omega) (by omega) (by omega)).mpr rfl)

/-! ## The arm of the ring at the left of the door -/

/-- The modules in the columns `p` to `d`, up to the height `m`. -/
def Zone (S : Set Cell) (m d p : ℤ) : Set Cell := {c | c ∈ S ∧ p ≤ c.1 ∧ c.1 ≤ d ∧ c.2 ≤ m}

/-- **The state of an arm**: the row is untouched in the columns `r` to `d - 1 - r`, the column
`d` is empty near the bottom, and between an untouched column `p` and the column `d` there are at
most `d - p` modules, one fewer than columns. -/
structure Arm (S : Set Cell) (m d r : ℤ) : Prop where
  /-- the untouched part of the arm -/
  thin : Thin S r (d - 1 - r) m
  /-- the first column of the door is empty -/
  col : ∀ y ≤ m, (d, y) ∉ S
  /-- one module fewer than columns -/
  cnt : ∀ p, r ≤ p → p ≤ d - 1 - r → ((Zone S m d p).ncard : ℤ) ≤ d - p

/-- A module that is in the zone after the step was in the zone, or it is the module of the
column just before it. -/
theorem StepData.zone (N : StepData S S' g) {m d r p : ℤ} (A : Arm S m d r)
    (hcol : ∀ y ≤ m, (d + 1, y) ∉ S) (hu : ∀ x, r ≤ x → x ≤ d + 1 → (x, m + 1) ∉ S)
    (h1 : r + 1 ≤ p) (h2 : p ≤ d - 1 - r) {c : Cell} (hc : c ∈ Zone S' m d p) :
    (∃ a ∈ Zone S m d p, g a = c) ∨ g (p - 1, 0) = c := by
  obtain ⟨hc, h3, h4, h5⟩ := hc
  obtain ⟨⟨a, b⟩, ha, rfl⟩ := N.onto _ hc
  have hn := N.near ha
  simp only [] at hn
  have hb : b ≤ m := by
    by_contra hb
    have hb' : b = m + 1 := by omega
    subst hb'
    exact hu a (by omega) (by omega) ha
  have had : a ≠ d + 1 := by rintro rfl; exact hcol b hb ha
  by_cases hap : p ≤ a
  · exact Or.inl ⟨_, ⟨ha, hap, by simp only []; omega, hb⟩, rfl⟩
  · right
    have hap' : a = p - 1 := by omega
    subst hap'
    have := (A.thin _ b (by omega) (by omega) hb).mp ha
    rw [this]

/-- **The door does not close from this side**: after the step some column from `r + 1` to `d` is
empty near the bottom.  Otherwise all the columns are filled, so the arm got one more module past
every untouched column, and a row of modules that all step to the right falls apart. -/
theorem StepData.gap (N : StepData S S' g) {m d r : ℤ} (A : Arm S m d r) (hf : S.Finite)
    (hr : 0 ≤ r) (hd : 2 * r + 10 ≤ d) (hdm : d ≤ m)
    (hcol : ∀ y ≤ m, (d + 1, y) ∉ S) (hu : ∀ x, r ≤ x → x ≤ d + 1 → (x, m + 1) ∉ S) :
    ∃ j, r + 1 ≤ j ∧ j ≤ d ∧ ∀ y ≤ m, (j, y) ∉ S' := by
  by_contra hcon
  push Not at hcon
  have sub : ∀ k, r + 1 ≤ k → k ≤ d - 2 - r → Thin S (k - 1) (k + 1) m :=
    fun k h1 h2 x y h3 h4 h5 => A.thin x y (by omega) (by omega) h5
  have right : ∀ i, r ≤ i → i ≤ d - 2 - r → i + 1 ≤ (g (i, 0)).1 := by
    intro i h1 h2
    by_contra hlt
    have hZ : (Zone S m d (i + 1)).Finite := hf.subset fun c hc => hc.1
    have hsub : Zone S' m d (i + 1) ⊆ g '' Zone S m d (i + 1) := by
      intro c hc
      rcases N.zone A hcol hu (by omega) (by omega) hc with ⟨a, ha, e⟩ | e
      · exact ⟨a, ha, e⟩
      · exfalso
        rw [add_sub_cancel_right] at e
        have := hc.2.1
        rw [← e] at this
        omega
    have hcard : (Zone S' m d (i + 1)).ncard ≤ (Zone S m d (i + 1)).ncard :=
      (Set.ncard_le_ncard hsub (hZ.image g)).trans (Set.ncard_image_le hZ)
    have hZ' : (Zone S' m d (i + 1)).Finite := (hZ.image g).subset hsub
    have hcov : ((Finset.Icc (i + 1) d : Finset ℤ) : Set ℤ) ⊆
        Prod.fst '' Zone S' m d (i + 1) := by
      intro j hj
      rw [Finset.coe_Icc, Set.mem_Icc] at hj
      obtain ⟨y, hy, hjy⟩ := hcon j (by omega) hj.2
      exact ⟨(j, y), ⟨hjy, hj.1, hj.2, hy⟩, rfl⟩
    have h3 := (Set.ncard_le_ncard hcov (hZ'.image _)).trans (Set.ncard_image_le hZ')
    rw [Set.ncard_coe_finset, Int.card_Icc] at h3
    have h4 := A.cnt (i + 1) (by omega) (by omega)
    omega
  have mem : ∀ k, r ≤ k → k ≤ d - 1 - r → ((k, 0) : Cell) ∈ S :=
    fun k h1 h2 => (A.thin k 0 h1 h2 (by omega)).mpr rfl
  -- five consecutive modules turn to the right, on alternating sides
  have R : ∀ k, r + 1 ≤ k → k ≤ r + 5 →
      (g (k, 0)).1 = k + 1 ∧ ((g (k, 0)).2 = 1 ∨ (g (k, 0)).2 = -1) := by
    intro k h1 h2
    have h3 := right k (by omega) (by omega)
    rcases N.row (by omega) (sub k h1 (by omega)) with e | e
    · rw [e] at h3; simp only [] at h3; omega
    · omega
  have W : ∀ k, r + 1 ≤ k → k ≤ r + 4 → (g (k, 0)).2 ≠ (g (k + 1, 0)).2 := by
    intro k h1 h2 h3
    have h4 := R k h1 (by omega)
    have h5 := R (k + 1) (by omega) (by omega)
    have := N.row_sweep (by omega) (show k ≠ k + 1 by omega) (sub k h1 (by omega))
      (sub (k + 1) (by omega) (by omega)) (fun e => by rw [e] at h4; simp only [] at h4; omega)
      (fun e => by rw [e] at h5; simp only [] at h5; omega) h3
    omega
  obtain ⟨x, hx, y, hy, h1, h2, h3⟩ := N.conn {g (r + 2, 0)}
    ⟨_, N.maps _ (mem _ (by omega) (by omega)), rfl⟩
    ⟨g (r + 1, 0), N.maps _ (mem _ (by omega) (by omega)), fun e => by
      have := (Prod.mk.inj (N.inj _ (mem _ (by omega) (by omega)) _
        (mem _ (by omega) (by omega)) e)).1
      omega⟩
  rw [Set.mem_singleton_iff] at h1 h2
  subst h1
  obtain ⟨⟨a, b⟩, ha, rfl⟩ := N.onto _ hy
  have hn := N.near ha
  have R1 := R (r + 1) (by omega) (by omega)
  have R2 := R (r + 2) (by omega) (by omega)
  have R3 := R (r + 3) (by omega) (by omega)
  have R4 := R (r + 4) (by omega) (by omega)
  have R5 := R (r + 5) (by omega) (by omega)
  have W1 := W (r + 1) (by omega) (by omega)
  have W2 := W (r + 2) (by omega) (by omega)
  rw [show r + 1 + 1 = r + 2 by ring] at W1
  rw [show r + 2 + 1 = r + 3 by ring] at W2
  rw [grid_adj] at h3
  simp only [] at hn
  have hb := (A.thin a b (by omega) (by omega) (by omega)).mp ha
  subst hb
  have hak : a = r + 1 ∨ a = r + 2 ∨ a = r + 3 ∨ a = r + 4 ∨ a = r + 5 := by omega
  rcases hak with rfl | rfl | rfl | rfl | rfl
  · omega
  · exact h2 rfl
  · omega
  · omega
  · omega

/-- The lines of the arm are crossed after the step, if the first column of the door is empty. -/
theorem StepData.arm_link (N : StepData S S' g) {m d r : ℤ} (A : Arm S m d r) (hr : 0 ≤ r) (hm : 1 ≤ m)
    (hcol' : ∀ y ≤ m, (d, y) ∉ S') (hu' : ∀ x, r + 1 ≤ x → x ≤ d → (x, m) ∉ S')
    {i : ℤ} (h1 : r + 1 ≤ i) (h2 : i ≤ d - 3 - r) : Link S' m i := by
  have mem : ∀ k, r ≤ k → k ≤ d - 1 - r → ((k, 0) : Cell) ∈ S :=
    fun k h1 h2 => (A.thin k 0 h1 h2 (by omega)).mpr rfl
  have a1 := mem (i + 2) (by omega) (by omega)
  have a2 := mem (i - 1) (by omega) (by omega)
  have n1 := N.near a1
  have n2 := N.near a2
  simp only [] at n1 n2
  obtain ⟨⟨x, y⟩, hx, ⟨x', y'⟩, hx', h3, h4, h5⟩ := N.conn {c | i + 1 ≤ c.1 ∧ c.1 ≤ d ∧ c.2 ≤ m}
    ⟨_, N.maps _ a1, by simp only [Set.mem_ofPred_eq]; omega⟩
    ⟨_, N.maps _ a2, by simp only [Set.mem_ofPred_eq]; omega⟩
  rw [grid_adj] at h5
  simp only [Set.mem_ofPred_eq] at h3 h4 h5
  have hxd : x ≠ d := by rintro rfl; exact hcol' y h3.2.2 hx
  have hym : y ≠ m := by rintro rfl; exact hu' x (by omega) h3.2.1 hx
  have e1 : y' = y := by omega
  have e2 : x = i + 1 := by omega
  have e3 : x' = i := by omega
  subst e1 e2 e3
  exact ⟨y', h3.2.2, hx', hx⟩

/-- **The state of an arm is kept by a step**, four columns shorter at each end. -/
theorem StepData.arm_step (N : StepData S S' g) {m d r : ℤ} (A : Arm S m d r) (hf : S.Finite)
    (hr : 0 ≤ r) (hd : 2 * r + 10 ≤ d) (hdm : d ≤ m)
    (hcol : ∀ y ≤ m, (d + 1, y) ∉ S) (hu : ∀ x, r ≤ x → x ≤ d + 1 → (x, m + 1) ∉ S)
    (hcol' : ∀ y ≤ m, (d, y) ∉ S') (hu' : ∀ x, r + 1 ≤ x → x ≤ d → (x, m) ∉ S') :
    Arm S' m d (r + 4) := by
  obtain ⟨hrig, hthin⟩ := N.thin_step (by omega) A.thin
    (fun x h1 h2 => hu x h1 (by omega))
    (fun i h1 h2 => N.arm_link A hr (by omega) hcol' hu' h1 (by omega))
  refine ⟨fun x y h1 h2 h3 => hthin x y h1 (by omega) h3, hcol', fun p h1 h2 => ?_⟩
  have hZ : (Zone S m d p).Finite := hf.subset fun c hc => hc.1
  have hsub : Zone S' m d p ⊆ g '' Zone S m d p := by
    intro c hc
    rcases N.zone A hcol hu (by omega) (by omega) hc with ⟨a, ha, e⟩ | e
    · exact ⟨a, ha, e⟩
    · exfalso
      rw [hrig (p - 1) (by omega) (by omega)] at e
      have := hc.2.1
      rw [← e] at this
      simp only [] at this
      omega
  have h3 := (Set.ncard_le_ncard hsub (hZ.image g)).trans (Set.ncard_image_le hZ)
  have h4 := A.cnt p (by omega) (by omega)
  omega

end Step

/-! ## The state of the whole ring -/

/-- The mirror that exchanges the two columns `d` and `d + 1` of the door. -/
def mirror (d : ℤ) (x : Cell) : Cell := (2 * d + 1 - x.1, x.2)

/-- The mirror at the door is a change of coordinates. -/
theorem mirror_flip (d : ℤ) : IsFlip (mirror d) := Or.inr (Or.inl ⟨2 * d + 1, rfl⟩)

/-- The exchange of the axes is a change of coordinates. -/
theorem swap_flip : IsFlip (Prod.swap : Cell → Cell) := Or.inr (Or.inr rfl)

/-- **The state after `t` steps**: the inside of the square is empty up to `t` cells from the
sides, both arms are as in `Arm`, and the left side is untouched in the rows `r` to `m - r`. -/
structure RingState (S : Set Cell) (m d r t : ℤ) : Prop where
  /-- finitely many modules -/
  fin : S.Finite
  /-- the inside is empty -/
  hollow : ∀ c ∈ S, ¬ (t < c.1 ∧ c.1 < 2 * m + 1 - t ∧ t < c.2 ∧ c.2 < 2 * m + 1 - t)
  /-- the arm at the left of the door -/
  left : Arm S m d r
  /-- the arm at the right of the door -/
  right : Arm (mirror d ⁻¹' S) m d r
  /-- the left side of the ring -/
  side : Thin (Prod.swap ⁻¹' S) r (m - r) m

/-- The state of the ring at the start. -/
theorem ringState_start {m d : ℤ} (hd : 5 ≤ d) (hdm : d ≤ m) (hf : (doorRing m d).Finite) :
    RingState (doorRing m d) m d 2 0 := by
  have row : ∀ (Z : Set Cell) (p : ℤ), p ≤ d →
      (∀ c ∈ Z, c.2 = 0 ∧ p ≤ c.1 ∧ c.1 ≤ d - 1) → (Z.ncard : ℤ) ≤ d - p := by
    intro Z p hp h
    have hs : Z ⊆ (fun x : ℤ => ((x, 0) : Cell)) '' (Finset.Icc p (d - 1) : Finset ℤ) := by
      rintro ⟨x, y⟩ hc
      obtain ⟨h1, h2, h3⟩ := h _ hc
      simp only [] at h1 h2 h3
      subst h1
      exact ⟨x, by rw [Finset.coe_Icc]; exact ⟨h2, h3⟩, rfl⟩
    have h1 := (Set.ncard_le_ncard hs ((Finset.finite_toSet _).image _)).trans
      (Set.ncard_image_le (Finset.finite_toSet _))
    rw [Set.ncard_coe_finset, Int.card_Icc] at h1
    omega
  refine ⟨hf, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ h
    simp only [doorRing, InRing, Set.mem_ofPred_eq] at h ⊢; omega
  · intro x y h1 h2 h3
    simp only [doorRing, InRing, Set.mem_ofPred_eq]; omega
  · intro y h1
    show ¬ InRing m d d y
    unfold InRing; omega
  · intro p h1 h2
    refine row _ p (by omega) ?_
    rintro ⟨x, y⟩ ⟨h, h3, h4, h5⟩
    simp only [doorRing, InRing, Set.mem_ofPred_eq] at h h3 h4 h5 ⊢; omega
  · intro x y h1 h2 h3
    simp only [doorRing, InRing, mirror, Set.mem_preimage, Set.mem_ofPred_eq]; omega
  · intro y h1
    show ¬ InRing m d (2 * d + 1 - d) y
    unfold InRing; omega
  · intro p h1 h2
    refine row _ p (by omega) ?_
    rintro ⟨x, y⟩ ⟨h, h3, h4, h5⟩
    simp only [doorRing, InRing, mirror, Set.mem_preimage, Set.mem_ofPred_eq] at h h3 h4 h5 ⊢
    omega
  · intro x y h1 h2 h3
    simp only [doorRing, InRing, Set.mem_preimage, Prod.swap_prod_mk, Set.mem_ofPred_eq]; omega

/-- **The state is kept by a valid parallel step.** -/
theorem RingState.step {S S' : Set Cell} {m d r t : ℤ} (H : RingState S m d r t)
    {P : Finset Cell} {f : Cell → Cell}
    (hs : ValidParallelStep Problems.RotationOrSlidingMove S S' P f)
    (ht : 0 ≤ t) (htr : t + 1 < r) (hd : 2 * r + 10 ≤ d) (hdm : d ≤ m) (hmd : m ≤ d + 1) :
    RingState S' m d (r + 4) (t + 1) := by
  obtain ⟨g, N⟩ := stepData_of_valid hs
  have Nm := N.flip (mirror_flip d)
  have Ns := N.flip swap_flip
  have mm : ∀ (T : Set Cell) x y, (x, y) ∈ mirror d ⁻¹' T ↔ (2 * d + 1 - x, y) ∈ T :=
    fun _ _ _ => Iff.rfl
  have ms : ∀ (T : Set Cell) x y, (x, y) ∈ Prod.swap ⁻¹' T ↔ (y, x) ∈ T := fun _ _ _ => Iff.rfl
  have hf' : S'.Finite := (H.fin.image g).subset fun y hy => N.onto y hy
  have hol' : ∀ c ∈ S', ¬ (t + 1 < c.1 ∧ c.1 < 2 * m + 1 - (t + 1) ∧ t + 1 < c.2 ∧
      c.2 < 2 * m + 1 - (t + 1)) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := N.onto _ hc
    have h1 := N.near ha
    have h2 := H.hollow a ha
    omega
  have hfm : (mirror d ⁻¹' S).Finite :=
    H.fin.preimage fun x _ y _ e => by
      rw [← (mirror_flip d).invol x, e, (mirror_flip d).invol]
  -- the two empty columns of the door before the step
  have c0 : ∀ y ≤ m, (d, y) ∉ S := H.left.col
  have c1 : ∀ y ≤ m, (d + 1, y) ∉ S := by
    intro y hy h
    refine H.right.col y hy ?_
    rw [mm, show 2 * d + 1 - d = d + 1 by ring]; exact h
  have cm1 : ∀ y ≤ m, (d + 1, y) ∉ mirror d ⁻¹' S := by
    intro y hy h
    rw [mm, show 2 * d + 1 - (d + 1) = d by ring] at h; exact c0 y hy h
  -- the inside of the square just above the bottom half
  have u : ∀ x, r ≤ x → x ≤ d + 1 → (x, m + 1) ∉ S := by
    intro x h1 h2 h; have := H.hollow _ h; simp only [] at this; omega
  have um : ∀ x, r ≤ x → x ≤ d + 1 → (x, m + 1) ∉ mirror d ⁻¹' S := by
    intro x h1 h2 h; rw [mm] at h; have := H.hollow _ h; simp only [] at this; omega
  have u' : ∀ x, r + 1 ≤ x → x ≤ 2 * d - r → (x, m) ∉ S' := by
    intro x h1 h2 h; have := hol' _ h; simp only [] at this; omega
  have um' : ∀ x, r + 1 ≤ x → x ≤ d → (x, m) ∉ mirror d ⁻¹' S' := by
    intro x h1 h2 h; rw [mm] at h; exact u' _ (by omega) (by omega) h
  -- an empty column on each side after the step
  obtain ⟨j, j1, j2, hj⟩ := N.gap H.left H.fin (by omega) hd hdm c1 u
  obtain ⟨k, k1, k2, hk⟩ := Nm.gap H.right hfm (by omega) hd hdm cm1 um
  have hk' : ∀ y ≤ m, (2 * d + 1 - k, y) ∉ S' := fun y hy h => hk y hy h
  -- all columns between them are empty, since the shape is connected
  have empty : ∀ x y, j ≤ x → x ≤ 2 * d + 1 - k → y ≤ m → (x, y) ∉ S' := by
    intro x y h1 h2 h3 h
    have hr0 : ((r, 0) : Cell) ∈ S := (H.left.thin r 0 le_rfl (by omega) (by omega)).mpr rfl
    have hn := N.near hr0
    simp only [] at hn
    have hout : g (r, 0) ∉ {c : Cell | j ≤ c.1 ∧ c.1 ≤ 2 * d + 1 - k ∧ c.2 ≤ m} := by
      rintro ⟨h4, h5, h6⟩
      have h7 : (g (r, 0)).1 = j := by omega
      refine hj _ h6 ?_
      rw [← h7]; exact N.maps _ hr0
    obtain ⟨⟨a, b⟩, ha, ⟨a', b'⟩, -, h4, h5, h6⟩ := N.conn
      {c : Cell | j ≤ c.1 ∧ c.1 ≤ 2 * d + 1 - k ∧ c.2 ≤ m} ⟨(x, y), h, h1, h2, h3⟩
      ⟨_, N.maps _ hr0, hout⟩
    rw [grid_adj] at h6
    simp only [Set.mem_ofPred_eq] at h4 h5 h6
    have e1 : a ≠ j := by rintro rfl; exact hj b h4.2.2 ha
    have e2 : a ≠ 2 * d + 1 - k := by rintro rfl; exact hk' b h4.2.2 ha
    have e3 : b ≠ m := by rintro rfl; exact u' a (by omega) (by omega) ha
    omega
  have d0 : ∀ y ≤ m, (d, y) ∉ S' := fun y hy => empty d y j2 (by omega) hy
  have dm0 : ∀ y ≤ m, (d, y) ∉ mirror d ⁻¹' S' := fun y hy h =>
    empty _ y (by omega) (by omega) hy ((mm _ _ _).mp h)
  refine ⟨hf', hol', N.arm_step H.left H.fin (by omega) hd hdm c1 u d0
    (fun x h1 h2 => u' x h1 (by omega)),
    Nm.arm_step H.right hfm (by omega) hd hdm cm1 um dm0 um', ?_⟩
  -- the left side of the ring
  have smem : ∀ y, r ≤ y → y ≤ m - r → ((0, y) : Cell) ∈ S := fun y h1 h2 =>
    (H.side y 0 h1 h2 (by omega)).mpr rfl
  have hside := (Ns.thin_step (by omega) H.side
    (fun x h1 h2 h => by
      rw [ms] at h; have := H.hollow _ h; simp only [] at this; omega)
    (fun i h1 h2 => by
      have a1 := smem (i - 1) (by omega) (by omega)
      have a2 := smem (i + 2) (by omega) (by omega)
      have n1 := N.near a1
      have n2 := N.near a2
      simp only [] at n1 n2
      obtain ⟨⟨x, y⟩, hx, ⟨x', y'⟩, hx', h3, h4, h5⟩ := N.conn {c | c.1 ≤ j ∧ c.2 ≤ i}
        ⟨_, N.maps _ a1, by simp only [Set.mem_ofPred_eq]; omega⟩
        ⟨_, N.maps _ a2, by simp only [Set.mem_ofPred_eq]; omega⟩
      rw [grid_adj] at h5
      simp only [Set.mem_ofPred_eq] at h3 h4 h5
      have hxj : x ≠ j := by rintro rfl; exact hj y (by omega) hx
      have e1 : x' = x := by omega
      have e2 : y = i := by omega
      have e3 : y' = i + 1 := by omega
      subst e1 e2 e3
      exact ⟨x', by omega, hx, hx'⟩)).2
  exact fun x y h1 h2 h3 => hside x y h1 (by omega) h3

/-- **No placed copy of the other ring fits the state**: the bottom row with the empty door fixes
the side and the columns of the door, and the untouched left side fixes the column of the ring. -/
theorem RingState.not_placed {S : Set Cell} {m d d' r t : ℤ} (H : RingState S m d r t)
    (hr : 2 ≤ r) (hd : 2 * r + 10 ≤ d) (hdm : d ≤ m) (hd0 : 1 ≤ d') (hdm' : d' ≤ m)
    (hne : d ≠ d') : ¬ Placed (doorRing m d') S := by
  intro hP
  have a1 := (H.left.thin r 0 (by omega) (by omega) (by omega)).mpr rfl
  have a2 := (H.left.thin (r + 1) 0 (by omega) (by omega) (by omega)).mpr rfl
  have a3 := (H.left.thin (r + 2) 0 (by omega) (by omega) (by omega)).mpr rfl
  have a4 := H.left.col 0 (by omega)
  have a5 : (d + 1, 0) ∉ S := by
    intro h
    refine H.right.col 0 (by omega) ?_
    show (2 * d + 1 - d, (0 : ℤ)) ∈ S
    rw [show 2 * d + 1 - d = d + 1 by ring]; exact h
  have a6 : (2 * d + 1 - r, 0) ∈ S :=
    (H.right.thin r 0 (by omega) (by omega) (by omega)).mpr rfl
  have a7 : (0, r) ∈ S := (H.side r 0 (by omega) (by omega) (by omega)).mpr rfl
  have a8 : (0, r + 1) ∈ S := (H.side (r + 1) 0 (by omega) (by omega) (by omega)).mpr rfl
  clear H
  obtain ⟨v, w, h | h | h | h⟩ := placed_ring hP
  · simp only [h] at *
    have hw : w = 0 ∨ w = -(2 * m + 1) := by unfold InRing at *; omega
    unfold InRing at *; omega
  · simp only [h] at *
    unfold InRing at *; omega
  · simp only [h] at *
    have hw : w = 0 ∨ w = 2 * m + 1 := by unfold InRing at *; omega
    unfold InRing at *; omega
  · simp only [h] at *
    unfold InRing at *; omega

/-! ## The lower bound -/

/-- **The lower bound for both directions**: a run of valid parallel steps from the ring with its
door at `d` to a placed copy of the ring with its door at `d' ≠ d`, where both doors are in the
middle or one place to the left of it, has at least `(m - 15) / 8` steps. -/
theorem door_run {m : ℕ} {d d' : ℤ} (hd : d = m - 1 ∨ d = m) (hd' : d' = m - 1 ∨ d' = m)
    (hne : d ≠ d') {c : ℕ → Set Cell} {P : ℕ → Finset Cell} {f : ℕ → Cell → Cell} {T : ℕ}
    (h0 : c 0 = doorRing m d) (hT : Placed (doorRing m d') (c T))
    (hs : ∀ t < T, ValidParallelStep Problems.RotationOrSlidingMove (c t) (c (t + 1))
      (P t) (f t)) : m ≤ 8 * T + 15 := by
  by_contra hlt
  have key : ∀ t : ℕ, t ≤ T → RingState (c t) m d (4 * t + 2) t := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [h0]
      exact ringState_start (by omega) (by omega) (doorRing_finite (by omega) (by omega))
    | succ t ih =>
      intro ht
      have := (ih (by omega)).step (hs t (by omega)) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      rw [show 4 * ((t + 1 : ℕ) : ℤ) + 2 = 4 * (t : ℤ) + 2 + 4 by push_cast; ring,
        Nat.cast_succ]
      exact this
  exact (key T le_rfl).not_placed (by omega) (by omega) (by omega) (by omega) (by omega) hne hT

/-- `A` has `8 m + 2` modules. -/
theorem doorA_ncard {m : ℕ} (hm : 1 ≤ m) : (doorA m).ncard = 8 * m + 2 :=
  doorRing_ncard (by omega) (by omega)

/-- `B` has `8 m + 2` modules. -/
theorem doorB_ncard {m : ℕ} (hm : 1 ≤ m) : (doorB m).ncard = 8 * m + 2 :=
  doorRing_ncard (by omega) (by omega)

/-- `A` is connected. -/
theorem doorA_connected {m : ℕ} (hm : 1 ≤ m) : ConnectedShape (doorA m) :=
  doorRing_connected (by omega) (by omega)

/-- `B` is connected. -/
theorem doorB_connected {m : ℕ} (hm : 1 ≤ m) : ConnectedShape (doorB m) :=
  doorRing_connected (by omega) (by omega)

/-- The instance `A → B` of the family. -/
def doorInstance (m : ℕ) (hm : 1 ≤ m) : Instance where
  start := doorA m
  target := doorB m
  start_connected := doorA_connected hm
  target_connected := doorB_connected hm
  start_finite := doorRing_finite (by omega) (by omega)
  same_size := by rw [doorA_ncard hm, doorB_ncard hm]

/-- **[Michail2019Transformation], Proposition 15 (p. 34)**: there are constants `c > 0` and `C`
and, for every `m ≥ 2`, two connected shapes `A` and `B` of `n = 8 m + 2` modules at distance
`d(A, B) = 2`, such that every run of valid parallel steps (rotations and slidings, connected
after every step) from `A` to a placed copy of `B`, or from `B` to a placed copy of `A`, has at
least `c n - C` steps. -/
theorem proposition15 : ∃ c > (0 : ℚ), ∃ C : ℚ, ∀ m : ℕ, 2 ≤ m →
    ConnectedShape (doorA m) ∧ ConnectedShape (doorB m) ∧
    (doorA m).ncard = 8 * m + 2 ∧ (doorB m).ncard = 8 * m + 2 ∧
    shapeDist (doorA m) (doorB m) = 2 ∧
    ∀ (s : ℕ → Set Cell) (P : ℕ → Finset Cell) (f : ℕ → Cell → Cell) (T : ℕ),
      ((s 0 = doorA m ∧ Placed (doorB m) (s T)) ∨ (s 0 = doorB m ∧ Placed (doorA m) (s T))) →
      (∀ t < T, ValidParallelStep Problems.RotationOrSlidingMove (s t) (s (t + 1)) (P t) (f t)) →
      c * (doorA m).ncard - C ≤ T := by
  refine ⟨1 / 64, by norm_num, 2, fun m hm => ⟨doorA_connected (by omega),
    doorB_connected (by omega), doorA_ncard (by omega), doorB_ncard (by omega),
    shapeDist_doorA_doorB hm, fun s P f T h hs => ?_⟩⟩
  have hmT : m ≤ 8 * T + 15 := by
    rcases h with ⟨h0, hT⟩ | ⟨h0, hT⟩
    · exact door_run (Or.inl rfl) (Or.inr rfl) (by omega) h0 hT hs
    · exact door_run (Or.inr rfl) (Or.inl rfl) (by omega) h0 hT hs
  rw [doorA_ncard (by omega)]
  have : (m : ℚ) ≤ 8 * T + 15 := by exact_mod_cast hmT
  push_cast
  linarith

/-- The same bound read on the survey's model of parallel time: every time-bounded plan of
`model_sliding_parallel` on the instance `A → B` has parallel time at least `(m - 15) / 8`. -/
theorem door_parTime (alg : model_sliding_parallel.Algo) (m : ℕ) (hm : 1 ≤ m)
    (hb : model_sliding_parallel.timeBounded alg (doorInstance m hm)) :
    m ≤ 8 * model_sliding_parallel.time alg (doorInstance m hm) + 15 := by
  have hspec : ParTimeBound parts_sliding (alg (doorInstance m hm)) (doorInstance m hm)
      (parTime parts_sliding (alg (doorInstance m hm)) (doorInstance m hm)) := by
    unfold parTime
    split
    · rename_i h; classical exact Nat.find_spec h
    · exact absurd hb ‹_›
  obtain ⟨h0, T, hTm, hP, hs⟩ := hspec
  have h1 := door_run (d := m - 1) (d' := m) (Or.inl rfl) (Or.inr rfl) (by omega) h0 hP hs
  have h2 : T ≤ model_sliding_parallel.time alg (doorInstance m hm) := hTm
  omega

end MobilityMatters.Survey.CentralisedTransformations.DoorLower
