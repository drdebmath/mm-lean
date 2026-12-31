module

public import MobilityMatters.Survey.CentralisedTransformations.LadderLower
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Reverse

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: schedules with static supports

Hub task #1737 split (bookkeeping part), proved in hub task #1751. A run of `n` modules is given by
the cell `x k t` of module `k < n` at time `t`. A step is **good** (`GoodStep`) when the modules sit
in distinct cells, every module that moves makes a rotation or sliding whose pivot / sliding line
consists of modules that do not move in this step (`staticAt`), the areas swept (computed against
the static modules) are pairwise disjoint, and the static modules form a connected shape.
`goodStep_valid`: a good step is a valid parallel step of the engine ([Michail2019Transformation]
§2 fn. 1 p. 6, §5.1 p. 32) whose moves are all undoable in the shape after the step.

| Source | Lean name | Status |
|---|---|---|
| bookkeeping for [Michail2019Transformation] Thm 19 p. 32 | `goodStep_valid` | PROVED |

Proof: `P` is the set of old cells of the moving modules and `gsF` sends the old cell of a module
to its new cell. A cell swept by a mover (against the static cells) that is not static is occupied,
before or after the step, by that mover only (`hown`, from the disjointness of the swept areas), so
the destination and the rotation corner are empty in both shapes, and the old cell is empty after
the step. The pivot / sliding line is static, hence in both shapes; the reverse rotation pivots on
the same cell (`gs_rot_rev`), the reverse sliding uses the same line (`gs_slide_rev`). The shape
after the step is the static shape plus the new cells, each adjacent to a static cell
(`gs_connected_union`). Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- The shape at time `t`: the cells of the modules `k < n`. -/
def shapeAt (n : ℕ) (x : ℕ → ℕ → Cell) (t : ℕ) : Set Cell := (fun k => x k t) '' Set.Iio n

/-- The **static** cells at time `t`: the cells of the modules that do not move from `t` to `t + 1`. -/
def staticAt (n : ℕ) (x : ℕ → ℕ → Cell) (t : ℕ) : Set Cell :=
  (fun k => x k t) '' {k | k < n ∧ x k (t + 1) = x k t}

/-- A **good step** from `t` to `t + 1`: distinct cells, every moving module rotates or slides using
static modules only, the areas swept against the static modules are pairwise disjoint, and the
static modules form a connected shape. -/
def GoodStep (n : ℕ) (x : ℕ → ℕ → Cell) (t : ℕ) : Prop :=
  (∀ i < n, ∀ j < n, x i t = x j t → i = j) ∧
  (∀ k < n, x k (t + 1) ≠ x k t →
    Problems.RotationOrSlidingMove (insert (x k t) (staticAt n x t)) (x k t) (x k (t + 1))) ∧
  (∀ i < n, ∀ j < n, i ≠ j → x i (t + 1) ≠ x i t → x j (t + 1) ≠ x j t →
    Disjoint (sweep (staticAt n x t) (x i t) (x i (t + 1)))
      (sweep (staticAt n x t) (x j t) (x j (t + 1)))) ∧
  ConnectedShape (staticAt n x t)

open Classical in
/-- The destination map of a step: the old cell of a module goes to its new cell (identity on
the other cells). -/
noncomputable def gsF (n : ℕ) (x : ℕ → ℕ → Cell) (t : ℕ) (c : Cell) : Cell :=
  if h : ∃ k, k < n ∧ x k t = c then x (Classical.choose h) (t + 1) else c

theorem gsF_eq {n : ℕ} {x : ℕ → ℕ → Cell} {t : ℕ}
    (hd : ∀ i < n, ∀ j < n, x i t = x j t → i = j) {k : ℕ} (hk : k < n) :
    gsF n x t (x k t) = x k (t + 1) := by
  unfold gsF
  split
  · next h =>
    rw [hd _ (Classical.choose_spec h).1 k hk (Classical.choose_spec h).2]
  · next h =>
    exact absurd ⟨k, hk, rfl⟩ h

/-- The four cells of a rotation are distinct where needed. -/
theorem gs_ne {a u w : Cell} (hu : u ∈ Problems.unit4)
    (hw : w ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell)) :
    a + u + w ≠ a ∧ a + u + w ≠ a + w ∧ a + w ≠ a ∧ a + u ≠ a := by
  have c1 := rv_unit_cases hu
  have c2 := rv_perp hw
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have h1 := congrArg Prod.fst h <;>
    have h2 := congrArg Prod.snd h <;> simp only [Prod.fst_add, Prod.snd_add] at h1 h2 <;> omega

/-- The reverse of the rotation `p ↦ p + u + w` turns about the same pivot: `u' = -w`, `w' = -u`. -/
theorem gs_rot_rev {u w : Cell} (hw : w ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell)) :
    -u ∈ ({Problems.rot90 (-w), -Problems.rot90 (-w)} : Set Cell) := by
  rcases hw with rfl | rfl
  · exact Set.mem_insert_iff.2 (Or.inr (Set.mem_singleton_iff.2
      (Prod.ext (by simp [Problems.rot90]) (by simp [Problems.rot90]))))
  · exact Set.mem_insert_iff.2 (Or.inl
      (Prod.ext (by simp [Problems.rot90]) (by simp [Problems.rot90])))

/-- The reverse of a sliding along `v` in direction `w` slides along `v` in direction `-w`. -/
theorem gs_slide_rev {w v : Cell} (hv : v ∈ ({Problems.rot90 w, -Problems.rot90 w} : Set Cell)) :
    v ∈ ({Problems.rot90 (-w), -Problems.rot90 (-w)} : Set Cell) := by
  rcases hv with rfl | rfl
  · exact Set.mem_insert_iff.2 (Or.inr (Set.mem_singleton_iff.2
      (Prod.ext (by simp [Problems.rot90]) (by simp [Problems.rot90]))))
  · exact Set.mem_insert_iff.2 (Or.inl
      (Prod.ext (by simp [Problems.rot90]) (by simp [Problems.rot90])))

/-- A swept area against fewer cells is larger. -/
theorem gs_sweep_mono {A B : Set Cell} (h : A ⊆ B) (p p' : Cell) :
    sweep B p p' ⊆ sweep A p p' := by
  intro c hc
  rcases hc with hc | ⟨hcB, h1, h2⟩
  · exact Or.inl hc
  · exact Or.inr ⟨fun hA => hcB (h hA), h1, h2⟩

/-- Adding cells each adjacent to a connected shape keeps it connected (as
`SlidingFlatten.connected_insert`, for a set of cells). -/
theorem gs_connected_union {A B : Set Cell} (hA : ConnectedShape A)
    (hB : ∀ c ∈ B, ∃ d ∈ A, grid.Adj d c) : ConnectedShape (A ∪ B) := by
  have hA' : (inducedGrid A).Connected := hA
  obtain ⟨⟨a0, ha0⟩⟩ := hA'.nonempty
  have key : ∀ (y z : A) (_ : (inducedGrid A).Walk y z),
      (inducedGrid (A ∪ B)).Reachable ⟨y.1, Set.mem_union_left B y.2⟩
        ⟨z.1, Set.mem_union_left B z.2⟩ := by
    intro y z p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons y y' z h p ih =>
      have h' : (inducedGrid (A ∪ B)).Adj ⟨y.1, Set.mem_union_left B y.2⟩
          ⟨y'.1, Set.mem_union_left B y'.2⟩ := h
      exact h'.reachable.trans ih
  have hr : ∀ y : (A ∪ B : Set Cell),
      (inducedGrid (A ∪ B)).Reachable ⟨a0, Set.mem_union_left B ha0⟩ y := by
    rintro ⟨y, hy⟩
    rcases hy with hyA | hyB
    · obtain ⟨p⟩ := hA'.preconnected ⟨a0, ha0⟩ ⟨y, hyA⟩
      exact key _ _ p
    · obtain ⟨d, hd, hdc⟩ := hB y hyB
      obtain ⟨p⟩ := hA'.preconnected ⟨a0, ha0⟩ ⟨d, hd⟩
      have h0 : (inducedGrid (A ∪ B)).Adj ⟨d, Set.mem_union_left B hd⟩
          ⟨y, Set.mem_union_right A hyB⟩ := hdc
      exact (key _ _ p).trans h0.reachable
  refine SimpleGraph.Connected.mk (preconnected := ?_)
    (nonempty := ⟨⟨a0, Set.mem_union_left B ha0⟩⟩)
  intro y z
  exact (hr y).symm.trans (hr z)

/-- A good step is a valid parallel step of rotations and slidings in which every move can be
undone in the shape after the step. -/
theorem goodStep_valid {n : ℕ} {x : ℕ → ℕ → Cell} {t : ℕ} (h : GoodStep n x t) :
    ∃ (P : Finset Cell) (f : Cell → Cell),
      ValidParallelStep Problems.RotationOrSlidingMove (shapeAt n x t) (shapeAt n x (t + 1)) P f ∧
      ∀ p ∈ P, Problems.RotationOrSlidingMove (shapeAt n x (t + 1)) (f p) p := by
  classical
  obtain ⟨hd, hmv, hdisj, hconn⟩ := h
  have hstatic_t : staticAt n x t ⊆ shapeAt n x t := by
    rintro c ⟨k, ⟨hk, -⟩, rfl⟩
    exact ⟨k, hk, rfl⟩
  have hstatic_t1 : staticAt n x t ⊆ shapeAt n x (t + 1) := by
    rintro c ⟨k, ⟨hk, hs⟩, rfl⟩
    exact ⟨k, hk, hs⟩
  -- a cell swept by a mover, not static, is occupied (before or after) by that mover only
  have hown : ∀ k, k < n → x k (t + 1) ≠ x k t →
      ∀ c ∈ sweep (staticAt n x t) (x k t) (x k (t + 1)), c ∉ staticAt n x t →
        ∀ j, j < n → (x j t = c ∨ x j (t + 1) = c) → j = k := by
    intro k hk hmk c hc hcS j hj hjc
    by_contra hjk
    by_cases hmj : x j (t + 1) = x j t
    · apply hcS
      rcases hjc with hh | hh
      · rw [← hh]
        exact ⟨j, ⟨hj, hmj⟩, rfl⟩
      · rw [← hh, hmj]
        exact ⟨j, ⟨hj, hmj⟩, rfl⟩
    · have hD := hdisj k hk j hj (Ne.symm hjk) hmk hmj
      have hcj : c ∈ sweep (staticAt n x t) (x j t) (x j (t + 1)) := by
        rcases hjc with hh | hh
        · rw [← hh]
          exact Or.inl (Or.inl rfl)
        · rw [← hh]
          exact Or.inl (Or.inr rfl)
      exact Set.disjoint_left.1 hD hc hcj
  have hnotSt : ∀ k, k < n → x k (t + 1) ≠ x k t → x k t ∉ staticAt n x t := by
    rintro k hk hmk ⟨j, ⟨hj, hsj⟩, hjk⟩
    have hjk' : j = k := hd j hj k hk hjk
    subst hjk'
    exact hmk hsj
  -- what a moving module does, read in the shapes before and after the step
  have hfacts : ∀ k, k < n → x k (t + 1) ≠ x k t →
      x k (t + 1) ∉ shapeAt n x t ∧ x k t ∉ shapeAt n x (t + 1) ∧
      Problems.RotationOrSlidingMove (shapeAt n x t) (x k t) (x k (t + 1)) ∧
      Problems.RotationOrSlidingMove (shapeAt n x (t + 1)) (x k (t + 1)) (x k t) ∧
      ∃ d ∈ staticAt n x t, grid.Adj d (x k (t + 1)) := by
    intro k hk hmk
    have hak : x k t ∉ staticAt n x t := hnotSt k hk hmk
    have hcS : ∀ c ∈ sweep (staticAt n x t) (x k t) (x k (t + 1)), c ∉ staticAt n x t →
        c ≠ x k t → c ∉ shapeAt n x t := by
      rintro c hc hcSt hca ⟨j, hj, hjc⟩
      have hjk := hown k hk hmk c hc hcSt j hj (Or.inl hjc)
      subst hjk
      exact hca hjc.symm
    have hcS' : ∀ c ∈ sweep (staticAt n x t) (x k t) (x k (t + 1)), c ∉ staticAt n x t →
        c ≠ x k (t + 1) → c ∉ shapeAt n x (t + 1) := by
      rintro c hc hcSt hcb ⟨j, hj, hjc⟩
      have hjk := hown k hk hmk c hc hcSt j hj (Or.inr hjc)
      subst hjk
      exact hcb hjc.symm
    have haS' : x k t ∉ shapeAt n x (t + 1) :=
      hcS' _ (Or.inl (Or.inl rfl)) hak (Ne.symm hmk)
    rcases hmv k hk hmk with ⟨-, u, hu, w, hw, hpiv, hcorn, hb, hbn⟩ |
        ⟨-, w, hw, v, hv, hl1, hl2, hb, hbn⟩
    · -- rotation about the static pivot `x k t + u`
      obtain ⟨-, n2, n3, n4⟩ := gs_ne (a := x k t) hu hw
      have hpivS : x k t + u ∈ staticAt n x t := (Set.mem_insert_iff.1 hpiv).resolve_left n4
      have hcornS : x k t + w ∉ staticAt n x t := fun hh => hcorn (Set.mem_insert_of_mem _ hh)
      have hbSt : x k (t + 1) ∉ staticAt n x t := fun hh => hbn (Set.mem_insert_of_mem _ hh)
      have hbS : x k (t + 1) ∉ shapeAt n x t := hcS _ (Or.inl (Or.inr rfl)) hbSt hmk
      have hcsw : x k t + w ∈ sweep (staticAt n x t) (x k t) (x k (t + 1)) :=
        Or.inr ⟨hcornS, ⟨w, rv_w_unit hu hw, rfl⟩, ⟨u, hu, by rw [hb]; abel⟩⟩
      have hc1 : x k t + w ∉ shapeAt n x t := hcS _ hcsw hcornS n3
      have hc2 : x k t + w ∉ shapeAt n x (t + 1) :=
        hcS' _ hcsw hcornS (by rw [hb]; exact Ne.symm n2)
      refine ⟨hbS, haS', Or.inl ⟨⟨k, hk, rfl⟩, u, hu, w, hw, hstatic_t hpivS, hc1, hb, hbS⟩,
        Or.inl ⟨⟨k, hk, rfl⟩, -w, neg_unit4 (rv_w_unit hu hw), -u, gs_rot_rev hw, ?_, ?_, ?_,
          haS'⟩, x k t + u, hpivS,
        (show grid.Adj (x k t + u) (x k (t + 1)) from ⟨w, rv_w_unit hu hw, hb⟩)⟩
      · rw [show x k (t + 1) + -w = x k t + u by rw [hb]; abel]
        exact hstatic_t1 hpivS
      · rw [show x k (t + 1) + -u = x k t + w by rw [hb]; abel]
        exact hc2
      · rw [hb]; abel
    · -- sliding along the static line `x k t + v`, `x k t + w + v`
      obtain ⟨n1, -, n3, -⟩ := gs_ne (a := x k t) hw hv
      have hl1S : x k t + v ∈ staticAt n x t := (Set.mem_insert_iff.1 hl1).resolve_left n3
      have hl2S : x k t + w + v ∈ staticAt n x t := (Set.mem_insert_iff.1 hl2).resolve_left n1
      have hbSt : x k (t + 1) ∉ staticAt n x t := fun hh => hbn (Set.mem_insert_of_mem _ hh)
      have hbS : x k (t + 1) ∉ shapeAt n x t := hcS _ (Or.inl (Or.inr rfl)) hbSt hmk
      refine ⟨hbS, haS', Or.inr ⟨⟨k, hk, rfl⟩, w, hw, v, hv, hstatic_t hl1S, hstatic_t hl2S, hb,
          hbS⟩,
        Or.inr ⟨⟨k, hk, rfl⟩, -w, neg_unit4 hw, v, gs_slide_rev hv, ?_, ?_, ?_, haS'⟩,
        x k t + w + v, hl2S,
        (show grid.Adj (x k t + w + v) (x k (t + 1)) from
          ⟨-v, neg_unit4 (rv_w_unit hw hv), by rw [hb]; abel⟩)⟩
      · rw [show x k (t + 1) + v = x k t + w + v by rw [hb]]
        exact hstatic_t1 hl2S
      · rw [show x k (t + 1) + -w + v = x k t + v by rw [hb]; abel]
        exact hstatic_t1 hl1S
      · rw [hb]; abel
  -- the moved cells and the destination map
  obtain ⟨P, hP⟩ : ∃ P : Finset Cell,
      ∀ p, p ∈ P ↔ ∃ k, (k < n ∧ x k (t + 1) ≠ x k t) ∧ x k t = p :=
    ⟨((Finset.range n).filter (fun k => x k (t + 1) ≠ x k t)).image (fun k => x k t),
      fun p => by simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]⟩
  have hf : ∀ k, k < n → gsF n x t (x k t) = x k (t + 1) := fun k hk => gsF_eq hd hk
  refine ⟨P, gsF n x t, ?_, ?_⟩
  · unfold ValidParallelStep ParallelStep
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨k, ⟨hk, hmk⟩, rfl⟩ := (hP p).1 hp
      rw [hf k hk]
      exact (hfacts k hk hmk).2.2.1
    · intro p hp
      obtain ⟨k, ⟨hk, hmk⟩, rfl⟩ := (hP p).1 hp
      rw [hf k hk]
      exact (hfacts k hk hmk).1
    · intro p hp q hq hpq
      obtain ⟨k, ⟨hk, hmk⟩, rfl⟩ := (hP p).1 hp
      obtain ⟨j, ⟨hj, hmj⟩, rfl⟩ := (hP q).1 hq
      rw [hf k hk, hf j hj] at hpq
      by_contra hne
      have hkj : k ≠ j := by
        rintro rfl
        exact hne rfl
      exact Set.disjoint_left.1 (hdisj k hk j hj hkj hmk hmj) (Or.inl (Or.inr rfl))
        (by rw [hpq]; exact Or.inl (Or.inr rfl))
    · intro p hp hfp
      obtain ⟨k, ⟨hk, hmk⟩, rfl⟩ := (hP p).1 hp
      rw [hf k hk] at hfp
      obtain ⟨j, ⟨hj, -⟩, hjb⟩ := (hP _).1 hfp
      exact (hfacts k hk hmk).1 ⟨j, hj, hjb⟩
    · ext c
      constructor
      · rintro ⟨j, hj, hjc⟩
        have hjc' : x j (t + 1) = c := hjc
        subst hjc'
        by_cases hmj : x j (t + 1) = x j t
        · left
          rw [hmj]
          refine ⟨⟨j, hj, rfl⟩, fun hP' => ?_⟩
          obtain ⟨k, ⟨hk, hmk⟩, hkj⟩ := (hP _).1 hP'
          have hkj' : k = j := hd k hk j hj hkj
          subst hkj'
          exact hmk hmj
        · right
          exact ⟨x j t, (hP _).2 ⟨j, ⟨hj, hmj⟩, rfl⟩, hf j hj⟩
      · rintro (⟨⟨j, hj, hjc⟩, hnP⟩ | ⟨p, hp, hpc⟩)
        · have hjc' : x j t = c := hjc
          subst hjc'
          have hmj : x j (t + 1) = x j t := by
            by_contra hmj
            exact hnP ((hP _).2 ⟨j, ⟨hj, hmj⟩, rfl⟩)
          exact ⟨j, hj, hmj⟩
        · obtain ⟨k, ⟨hk, hmk⟩, rfl⟩ := (hP p).1 hp
          rw [← hpc, hf k hk]
          exact ⟨k, hk, rfl⟩
    · intro p hp q hq hpq
      obtain ⟨k, ⟨hk, hmk⟩, rfl⟩ := (hP p).1 hp
      obtain ⟨j, ⟨hj, hmj⟩, rfl⟩ := (hP q).1 hq
      rw [hf k hk, hf j hj]
      have hkj : k ≠ j := by
        rintro rfl
        exact hpq rfl
      exact (hdisj k hk j hj hkj hmk hmj).mono (gs_sweep_mono hstatic_t _ _)
        (gs_sweep_mono hstatic_t _ _)
    · have hS'eq : shapeAt n x (t + 1) = staticAt n x t ∪
          {c | ∃ k, k < n ∧ x k (t + 1) ≠ x k t ∧ x k (t + 1) = c} := by
        ext c
        constructor
        · rintro ⟨j, hj, hjc⟩
          have hjc' : x j (t + 1) = c := hjc
          subst hjc'
          by_cases hmj : x j (t + 1) = x j t
          · left
            rw [hmj]
            exact ⟨j, ⟨hj, hmj⟩, rfl⟩
          · right
            exact ⟨j, hj, hmj, rfl⟩
        · rintro (hc | ⟨k, hk, -, hkc⟩)
          · exact hstatic_t1 hc
          · exact ⟨k, hk, hkc⟩
      rw [hS'eq]
      exact gs_connected_union hconn (by
        rintro c ⟨k, hk, hmk, rfl⟩
        exact (hfacts k hk hmk).2.2.2.2)
  · intro p hp
    obtain ⟨k, ⟨hk, hmk⟩, rfl⟩ := (hP p).1 hp
    rw [hf k hk]
    exact (hfacts k hk hmk).2.2.2.1

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
