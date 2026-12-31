module

public import MobilityMatters.Survey.CentralisedTransformations.LadderLower
public import MobilityMatters.Survey.CentralisedTransformations.Shared.DupViAdd

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: invariance under placements

Hub task #1719 split (part B). Valid parallel steps of rotations and slidings are mapped to valid parallel steps by `x ↦ rotQ k x + v`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Michail2019Transformation] §2, footnote 1 p. 6 (valid parallel steps), invariance under placements | `validParallelStep_iso` | PROVED |

Proof: `g = vg k v` (`x ↦ rotQ k x + v`) has the inverse `vg (3k) (-rotQ (3k) v)` (`rotQ 4 = id`);
`rotQ k` is additive, commutes with `rot90` and maps `unit4` onto itself, so `g` maps rotations and
slidings to rotations and slidings (`vg_move`), grid adjacency to adjacency (`vg_adj_iff`), swept
areas into images of swept areas (`vg_sweep`) and connected shapes to connected shapes (a graph
isomorphism of induced grids, `vg_conn`). The step is `P' = g(P)`, `f' = g ∘ f ∘ g⁻¹`.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- `rotQ k` is additive: for every number `k` of quarter turns and cells `x y`, `rotQ k (x + y) = rotQ k x + rotQ k y`. Proved by induction on `k`, since `rot90` is additive. -/
theorem vi_add (k : ℕ) (x y : Cell) : rotQ k (x + y) = rotQ k x + rotQ k y := by
  exact dup_rotQ_add k x y

/-- Quarter turns compose by adding their counts: `rotQ a (rotQ b x) = rotQ (a + b) x` for all `a b : ℕ` and every cell `x`. -/
theorem vi_comp (a b : ℕ) (x : Cell) : rotQ a (rotQ b x) = rotQ (a + b) x := by
  exact dup_rotQ_comp a b x

/-- Four quarter turns are the identity: `rotQ 4 x = x` for every cell `x`. -/
theorem vi_four (x : Cell) : rotQ 4 x = x := by
  show Problems.rot90 (Problems.rot90 (Problems.rot90 (Problems.rot90 x))) = x
  simp [Problems.rot90]

/-- Any multiple of four quarter turns is the identity: `rotQ (4 * q) x = x` for all `q : ℕ` and every cell `x`. -/
theorem vi_mul4 (q : ℕ) (x : Cell) : rotQ (4 * q) x = x := by
  induction q with
  | zero => rfl
  | succ q ih => rw [show 4 * (q + 1) = 4 + 4 * q by ring, ← vi_comp, ih, vi_four]

/-- Every quarter-turn rotation fixes the origin: `rotQ k 0 = 0` for all `k : ℕ`. -/
theorem vi_zero (k : ℕ) : rotQ k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show Problems.rot90 (rotQ k 0) = 0
    rw [ih]
    simp [Problems.rot90]

theorem vi_neg (k : ℕ) (x : Cell) : rotQ k (-x) = -rotQ k x := by
  have h := vi_add k x (-x)
  rw [add_neg_cancel, vi_zero] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h.symm

theorem vi_rot_comm (k : ℕ) (x : Cell) : rotQ k (Problems.rot90 x) = Problems.rot90 (rotQ k x) := by
  have h : Problems.rot90 x = rotQ 1 x := rfl
  rw [h, vi_comp]
  rfl

theorem vi_rot90_unit4 {u : Cell} (hu : u ∈ Problems.unit4) : Problems.rot90 u ∈ Problems.unit4 := by
  simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl <;> simp [Problems.rot90]

theorem vi_unit4 (k : ℕ) {u : Cell} (hu : u ∈ Problems.unit4) : rotQ k u ∈ Problems.unit4 := by
  induction k with
  | zero => exact hu
  | succ k ih => exact vi_rot90_unit4 ih

/-- The placement `x ↦ rotQ k x + v`. -/
def vg (k : ℕ) (v : Cell) (x : Cell) : Cell := rotQ k x + v

theorem vg_add (k : ℕ) (v x d : Cell) : vg k v (x + d) = vg k v x + rotQ k d := by
  unfold vg
  rw [vi_add]
  abel

theorem vg_inv (k : ℕ) (v x : Cell) : vg (3 * k) (-rotQ (3 * k) v) (vg k v x) = x := by
  unfold vg
  rw [vi_add, vi_comp, show 3 * k + k = 4 * k by ring, vi_mul4]
  abel

theorem vg_inv' (k : ℕ) (v y : Cell) : vg k v (vg (3 * k) (-rotQ (3 * k) v) y) = y := by
  unfold vg
  rw [vi_add, vi_neg, vi_comp, vi_comp, show k + 3 * k = 4 * k by ring, vi_mul4, vi_mul4]
  abel

theorem vg_inj (k : ℕ) (v : Cell) : Function.Injective (vg k v) := fun x y h => by
  have h2 := congrArg (vg (3 * k) (-rotQ (3 * k) v)) h
  rwa [vg_inv, vg_inv] at h2

theorem vg_adj (k : ℕ) (v : Cell) {x y : Cell} (h : grid.Adj x y) :
    grid.Adj (vg k v x) (vg k v y) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨rotQ k u, vi_unit4 k hu, vg_add k v x u⟩

theorem vg_adj_iff (k : ℕ) (v x y : Cell) : grid.Adj (vg k v x) (vg k v y) ↔ grid.Adj x y :=
  ⟨fun h => by
    have h2 := vg_adj (3 * k) (-rotQ (3 * k) v) h
    rwa [vg_inv, vg_inv] at h2, vg_adj k v⟩

theorem vg_move (k : ℕ) (v : Cell) {S : Set Cell} {p q : Cell}
    (h : Problems.RotationOrSlidingMove S p q) :
    Problems.RotationOrSlidingMove (vg k v '' S) (vg k v p) (vg k v q) := by
  rcases h with ⟨hp, u, hu, w, hw, h1, h2, rfl, hq⟩ | ⟨hp, w, hw, u, hu, h1, h2, rfl, hq⟩
  · have hw' : rotQ k w ∈ ({Problems.rot90 (rotQ k u), -Problems.rot90 (rotQ k u)} : Set Cell) := by
      rcases hw with rfl | rfl
      · exact Or.inl (vi_rot_comm k u)
      · exact Or.inr (show rotQ k (-Problems.rot90 u) = -Problems.rot90 (rotQ k u) by
          rw [vi_neg, vi_rot_comm])
    refine Or.inl ⟨Set.mem_image_of_mem _ hp, rotQ k u, vi_unit4 k hu, rotQ k w, hw', ?_, ?_, ?_, ?_⟩
    · rw [← vg_add]; exact Set.mem_image_of_mem _ h1
    · rw [← vg_add, (vg_inj k v).mem_set_image]; exact h2
    · rw [vg_add, vg_add]
    · rw [(vg_inj k v).mem_set_image]; exact hq
  · have hu' : rotQ k u ∈ ({Problems.rot90 (rotQ k w), -Problems.rot90 (rotQ k w)} : Set Cell) := by
      rcases hu with rfl | rfl
      · exact Or.inl (vi_rot_comm k w)
      · exact Or.inr (show rotQ k (-Problems.rot90 w) = -Problems.rot90 (rotQ k w) by
          rw [vi_neg, vi_rot_comm])
    refine Or.inr ⟨Set.mem_image_of_mem _ hp, rotQ k w, vi_unit4 k hw, rotQ k u, hu', ?_, ?_, ?_, ?_⟩
    · rw [← vg_add]; exact Set.mem_image_of_mem _ h1
    · rw [← vg_add, ← vg_add]; exact Set.mem_image_of_mem _ h2
    · exact vg_add k v p w
    · rw [(vg_inj k v).mem_set_image]; exact hq

theorem vg_sweep (k : ℕ) (v : Cell) (S : Set Cell) (p q : Cell) :
    sweep (vg k v '' S) (vg k v p) (vg k v q) ⊆ vg k v '' sweep S p q := by
  intro c hc
  unfold sweep at hc ⊢
  rcases hc with hc | ⟨hcS, h1, h2⟩
  · rcases hc with rfl | rfl
    · exact ⟨p, Or.inl (Or.inl rfl), rfl⟩
    · exact ⟨q, Or.inl (Or.inr rfl), rfl⟩
  · refine ⟨vg (3 * k) (-rotQ (3 * k) v) c, Or.inr ⟨?_, ?_, ?_⟩, vg_inv' k v c⟩
    · intro hm
      apply hcS
      rw [← vg_inv' k v c]
      exact Set.mem_image_of_mem _ hm
    · rw [← vg_adj_iff k v, vg_inv']; exact h1
    · rw [← vg_adj_iff k v, vg_inv']; exact h2

theorem vg_conn (k : ℕ) (v : Cell) {T : Set Cell} (h : ConnectedShape T) :
    ConnectedShape (vg k v '' T) := by
  let e : SimpleGraph.Iso (inducedGrid T) (inducedGrid (vg k v '' T)) :=
    { toEquiv := Equiv.Set.image (vg k v) T (vg_inj k v)
      map_rel_iff' := fun {a b} => vg_adj_iff k v a.1 b.1 }
  exact e.connected_iff.1 h

/-- **Valid parallel steps are invariant under the placements of the grid**: a quarter-turn
rotation followed by a translation maps a valid parallel step to one. -/
theorem validParallelStep_iso (k : ℕ) (v : Cell) {S S' : Set Cell} {P : Finset Cell}
    {f : Cell → Cell} (h : ValidParallelStep Problems.RotationOrSlidingMove S S' P f) :
    ∃ (P' : Finset Cell) (f' : Cell → Cell),
      ValidParallelStep Problems.RotationOrSlidingMove ((fun x => rotQ k x + v) '' S)
        ((fun x => rotQ k x + v) '' S') P' f' := by
  show ∃ (P' : Finset Cell) (f' : Cell → Cell),
    ValidParallelStep Problems.RotationOrSlidingMove (vg k v '' S) (vg k v '' S') P' f'
  obtain ⟨⟨hmove, hfree, hinjf, hnotP, hS'⟩, hdisj, hconn⟩ := h
  refine ⟨P.image (vg k v), fun y => vg k v (f (vg (3 * k) (-rotQ (3 * k) v) y)), ?_⟩
  unfold ValidParallelStep ParallelStep
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, vg_conn k v hconn⟩
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    simp only [vg_inv]
    exact vg_move k v (hmove p hp)
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    simp only [vg_inv]
    rw [(vg_inj k v).mem_set_image]
    exact hfree p hp
  · intro p' hp' q' hq' he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    simp only [vg_inv] at he
    rw [hinjf p hp q hq ((vg_inj k v) he)]
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    simp only [vg_inv]
    intro hm
    obtain ⟨r, hr, he⟩ := Finset.mem_image.1 hm
    rw [(vg_inj k v) he] at hr
    exact hnotP p hp hr
  · rw [hS', Set.image_union, Set.image_sdiff (vg_inj k v), Finset.coe_image, Set.image_image,
      Set.image_image]
    congr 1
    apply Set.image_congr
    intro x _
    simp only [vg_inv]
  · intro p' hp' q' hq' hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    simp only [vg_inv]
    have hpq : p ≠ q := fun h => hne (by rw [h])
    exact Disjoint.mono (vg_sweep k v S p (f p)) (vg_sweep k v S q (f q))
      ((Set.disjoint_image_iff (vg_inj k v)).2 (hdisj p hp q hq hpq))

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
