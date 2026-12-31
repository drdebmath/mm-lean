module

public import MobilityMatters.Survey.CentralisedTransformations.Goal

@[expose] public section

/-!
# Centralised transformations, sliding: the phases of Theorem 14

[Michail2019Transformation] §5, Theorem 14 (p. 29) with the count of Theorem 15 (p. 29–30),
**conditional on** Lemma 11 (hypothesis `hB`, proved as `boundary_walk` in `Walk.lean`) and
Lemma 12 (hypothesis `hC`): every finite connected shape of `n` modules reaches a translate of the
horizontal line of `n` modules in at most `16 n² + 16` rotations and slidings.

**`flatten_of_walk_removable` is a conditional theorem whose hypothesis `hC` is not available**:
the stated form of Lemma 12 (`exists_removable`, hub task 1024) is false (16-cell counterexample,
notes of hub task 1024, 23 Nov 2026), and that task was cancelled.  `SlidingFlatten.flatten` does
not use this file's theorem; it is proved by its own carrier strategy (`SlidingFlatten.lean`).

Proof (the phases of Theorem 14): the anchor `u` is a module of `S` with the largest first
coordinate.  After `m` phases the shape is `R ∪ lineR u m`, where `R ⊆ S` is connected and contains
`u`, and `lineR u m` is the line of the `m` cells right of `u` in its row.  In a phase, Lemma 12
(`hC R u`) gives a removable external module `v ≠ u` of `R`; the walk of Lemma 12 is cut at its
first cell right of `u`, and continued through the empty half-plane right of `u` to the cell
`q` right of the end of the line; Lemma 11 (`hB`) moves `v` to `q` in at most `8 n` moves.  After
`n - 1` phases `R = {u}`.  Total: at most `(n - 1)(8 n + 8) ≤ 16 n² + 16` moves.

| Source | Lean name | Status |
|---|---|---|
| [Michail2019Transformation] Thm 14–15, given Lemmas 11–12 as hypotheses | `flatten_of_walk_removable` | PROVED (CONDITIONAL: Lemma 11 as `hB`, available as `boundary_walk`; Lemma 12 as `hC`, NOT available: its stated form is false, hub task 1024; not used by `flatten`) |
| Thm 14, one phase and its induction (helper) | `phase_run` | PROVED (CONDITIONAL: same hypotheses) |
| Thm 14, the walk of `v` around the shape built so far (helper) | `avoid_walk` | PROVED |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingFlatten

/-- One move of a sequential run of shapes. -/
abbrev MoveStep (C C' : Set Cell) : Prop :=
  ∃ p p', Problems.RotationOrSlidingMove C p p' ∧ C' = insert p' (C \ {p})

/-- The concatenation of a run `c₁` of `T₁` moves with a run `c₂`. -/
def catRun (c₁ c₂ : ℕ → Set Cell) (T₁ t : ℕ) : Set Cell :=
  if t ≤ T₁ then c₁ t else c₂ (t - T₁)

/-- Before and at the splice point `T₁`, the concatenated run `catRun c₁ c₂ T₁` agrees with its first run `c₁`: if `t ≤ T₁`, then `catRun c₁ c₂ T₁ t = c₁ t`. -/
theorem catRun_of_le {c₁ c₂ : ℕ → Set Cell} {T₁ t : ℕ} (h : t ≤ T₁) :
    catRun c₁ c₂ T₁ t = c₁ t := by
  simp only [catRun, h, ↓reduceIte]

/-- After the splice point, the concatenated run follows the second run, shifted by `T₁`: given that the first run ends where the second begins (`c₁ T₁ = c₂ 0`), for every `s` the value at `T₁ + s` is `c₂ s`. -/
theorem catRun_add {c₁ c₂ : ℕ → Set Cell} {T₁ : ℕ} (hj : c₁ T₁ = c₂ 0) (s : ℕ) :
    catRun c₁ c₂ T₁ (T₁ + s) = c₂ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [Nat.add_zero, catRun_of_le le_rfl, hj]
  · have h : ¬ (T₁ + s ≤ T₁) := by omega
    simp only [catRun, h, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Concatenating runs preserves single-step moves: if `c₁` makes a `MoveStep` at every `t < T₁`, `c₂` makes one at every `t < T₂`, and the runs meet at the splice (`c₁ T₁ = c₂ 0`), then the concatenated run `catRun c₁ c₂ T₁` makes a `MoveStep` at every `t < T₁ + T₂`. -/
theorem catRun_steps {c₁ c₂ : ℕ → Set Cell} {T₁ T₂ : ℕ}
    (h₁ : ∀ t < T₁, MoveStep (c₁ t) (c₁ (t + 1)))
    (h₂ : ∀ t < T₂, MoveStep (c₂ t) (c₂ (t + 1))) (hj : c₁ T₁ = c₂ 0) :
    ∀ t < T₁ + T₂, MoveStep (catRun c₁ c₂ T₁ t) (catRun c₁ c₂ T₁ (t + 1)) := by
  intro t ht
  by_cases h : t < T₁
  · rw [catRun_of_le (T₁ := T₁) (t := t) (by omega),
      catRun_of_le (T₁ := T₁) (t := t + 1) (by omega)]
    exact h₁ t h
  · obtain ⟨s, rfl⟩ : ∃ s, t = T₁ + s := ⟨t - T₁, by omega⟩
    rw [show T₁ + s + 1 = T₁ + (s + 1) by omega, catRun_add hj s, catRun_add hj (s + 1)]
    exact h₂ s (by omega)

/-- Removing a fresh inserted cell gives the set back. -/
theorem insert_diff_self' {s : Set Cell} {a : Cell} (h : a ∉ s) : insert a s \ {a} = s := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h1 h2
    · exact h1
  · intro hx
    exact ⟨Or.inr hx, fun he => h (by rw [← he]; exact hx)⟩

/-! ## Grid steps and walks -/

/-- The cell `(a + 1, b)` is a grid neighbour of `(a, b)`, one step to the right in the first coordinate. -/
theorem adj_right (a b : ℤ) : grid.Adj (a, b) (a + 1, b) := by
  show ∃ d ∈ Problems.unit4, (a + 1, b) = (a, b) + d
  exact ⟨(1, 0), by simp [Problems.unit4], by ext <;> simp⟩

/-- The cell `(a, b + 1)` is a grid neighbour of `(a, b)`, one step upwards in the second coordinate. -/
theorem adj_up (a b : ℤ) : grid.Adj (a, b) (a, b + 1) := by
  show ∃ d ∈ Problems.unit4, (a, b + 1) = (a, b) + d
  exact ⟨(0, 1), by simp [Problems.unit4], by ext <;> simp⟩

/-- A grid adjacency `h : grid.Adj a b` is one of the four unit steps: `b` is one step to the right of, above, to the left of, or below `a`, in the order stated. -/
theorem adj_cases {a b : Cell} (h : grid.Adj a b) :
    (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2 = a.2 + 1) ∨
      (b.1 = a.1 - 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2 = a.2 - 1) := by
  have h' : ∃ d ∈ Problems.unit4, b = a + d := h
  obtain ⟨d, hd, rfl⟩ := h'
  rcases unit4_cases hd with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨by simp, by simp⟩
  · exact Or.inr (Or.inl ⟨by simp, by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by simp; omega, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp; omega⟩))

/-- A walk along a row, to the right. -/
theorem row_walk (b : ℤ) (k : ℕ) : ∀ x₁ x₂ : ℤ, x₂ = x₁ + k →
    ∃ w : grid.Walk (x₁, b) (x₂, b), ∀ z ∈ w.support, z.2 = b ∧ x₁ ≤ z.1 := by
  induction k with
  | zero =>
    intro x₁ x₂ h
    have h' : x₂ = x₁ := by omega
    subst h'
    refine ⟨SimpleGraph.Walk.nil, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨rfl, le_rfl⟩
  | succ k ih =>
    intro x₁ x₂ h
    obtain ⟨w, hw⟩ := ih (x₁ + 1) x₂ (by omega)
    refine ⟨SimpleGraph.Walk.cons (adj_right x₁ b) w, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨rfl, le_rfl⟩
    · obtain ⟨h1, h2⟩ := hw z hz
      exact ⟨h1, by omega⟩

/-- A walk along a column, upwards. -/
theorem col_walk (a : ℤ) (k : ℕ) : ∀ y₁ y₂ : ℤ, y₂ = y₁ + k →
    ∃ w : grid.Walk (a, y₁) (a, y₂), ∀ z ∈ w.support, z.1 = a := by
  induction k with
  | zero =>
    intro y₁ y₂ h
    have h' : y₂ = y₁ := by omega
    subst h'
    refine ⟨SimpleGraph.Walk.nil, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    rfl
  | succ k ih =>
    intro y₁ y₂ h
    obtain ⟨w, hw⟩ := ih (y₁ + 1) y₂ (by omega)
    refine ⟨SimpleGraph.Walk.cons (adj_up a y₁) w, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rfl
    · exact hw z hz

/-- Given `x₁ ≤ x₂`, there is a grid walk from `(x₁, b)` to `(x₂, b)` along the row with second coordinate `b`; every cell in its support has second coordinate `b` and first coordinate at least `x₁`. -/
theorem row_walk' (b x₁ x₂ : ℤ) (h : x₁ ≤ x₂) :
    ∃ w : grid.Walk (x₁, b) (x₂, b), ∀ z ∈ w.support, z.2 = b ∧ x₁ ≤ z.1 :=
  row_walk b (x₂ - x₁).toNat x₁ x₂ (by have := Int.toNat_of_nonneg (sub_nonneg.2 h); omega)

/-- There is a grid walk from `(a, y₁)` to `(a, y₂)` along the column with first coordinate `a`, in either direction; every cell in its support has first coordinate `a`. -/
theorem col_walk' (a y₁ y₂ : ℤ) :
    ∃ w : grid.Walk (a, y₁) (a, y₂), ∀ z ∈ w.support, z.1 = a := by
  rcases le_total y₁ y₂ with h | h
  · exact col_walk a (y₂ - y₁).toNat y₁ y₂
      (by have := Int.toNat_of_nonneg (sub_nonneg.2 h); omega)
  · obtain ⟨w, hw⟩ := col_walk a (y₁ - y₂).toNat y₂ y₁
      (by have := Int.toNat_of_nonneg (sub_nonneg.2 h); omega)
    refine ⟨w.reverse, fun z hz => hw z ?_⟩
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz

/-- The prefix of a walk up to its first cell right of the column of `u`: that cell is in the
next column, and not in the row of `u` (its predecessor would be `u`). -/
theorem walk_prefix (u : Cell) {a b : Cell} (w : grid.Walk a b) :
    a.1 ≤ u.1 → u.1 < b.1 → (∀ x ∈ w.support, x ≠ u) →
    ∃ c, ∃ w' : grid.Walk a c, c.1 = u.1 + 1 ∧ c.2 ≠ u.2 ∧
      ∀ x ∈ w'.support, x ∈ w.support ∧ (x.1 ≤ u.1 ∨ x = c) := by
  induction w with
  | nil => intro h1 h2 _; omega
  | @cons a a' b h p ih =>
    intro h1 h2 hu
    by_cases h' : a'.1 ≤ u.1
    · obtain ⟨c, w', hc1, hc2, hw'⟩ := ih h' h2 (fun x hx => hu x (by simp [hx]))
      refine ⟨c, SimpleGraph.Walk.cons h w', hc1, hc2, ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨by simp, Or.inl h1⟩
      · obtain ⟨hx1, hx2⟩ := hw' x hx
        exact ⟨by simp [hx1], hx2⟩
    · have ha : a ≠ u := hu a (by simp)
      rcases adj_cases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · refine ⟨a', SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, by omega, ?_, ?_⟩
        · intro he
          exact ha (Prod.ext (by omega) (by omega))
        · intro x hx
          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ⟨by simp, Or.inl h1⟩
          · exact ⟨by simp, Or.inr rfl⟩
      all_goals exact absurd (by omega : a'.1 ≤ u.1) h'

/-! ## Connected shapes -/

/-- A vertex of a connected shape with another module has a neighbour in it. -/
theorem exists_adj_of_ne {R : Set Cell} (hR : ConnectedShape R) {v w : Cell} (hv : v ∈ R)
    (hw : w ∈ R) (hne : v ≠ w) : ∃ a ∈ R, a ≠ v ∧ grid.Adj v a := by
  have hR' : (inducedGrid R).Connected := hR
  obtain ⟨p⟩ := hR'.preconnected ⟨v, hv⟩ ⟨w, hw⟩
  have key : ∀ (x y : R) (_ : (inducedGrid R).Walk x y), x ≠ y →
      ∃ a ∈ R, a ≠ x.1 ∧ grid.Adj x.1 a := by
    intro x y q hxy
    cases q with
    | nil => exact absurd rfl hxy
    | @cons _ y' _ h _ =>
      have h' : grid.Adj x.1 y'.1 := h
      exact ⟨y'.1, y'.2, h'.ne.symm, h'⟩
  exact key _ _ p (fun h => hne (congrArg Subtype.val h))

/-- Adding a cell next to a connected shape keeps it connected. -/
theorem connected_insert {X : Set Cell} (hX : ConnectedShape X) {a b : Cell} (ha : a ∈ X)
    (hab : grid.Adj a b) : ConnectedShape (insert b X) := by
  have hX' : (inducedGrid X).Connected := hX
  have hbm : b ∈ insert b X := Set.mem_insert b X
  have key : ∀ (y z : X) (_ : (inducedGrid X).Walk y z),
      (inducedGrid (insert b X)).Reachable ⟨y.1, Set.mem_insert_of_mem b y.2⟩
        ⟨z.1, Set.mem_insert_of_mem b z.2⟩ := by
    intro y z p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons y y' z h p ih =>
      have h' : (inducedGrid (insert b X)).Adj ⟨y.1, Set.mem_insert_of_mem b y.2⟩
          ⟨y'.1, Set.mem_insert_of_mem b y'.2⟩ := h
      exact h'.reachable.trans ih
  have hr : ∀ y : (insert b X : Set Cell),
      (inducedGrid (insert b X)).Reachable ⟨b, hbm⟩ y := by
    rintro ⟨y, hy⟩
    rcases Set.mem_insert_iff.1 hy with hyb | hyX
    · subst hyb
      exact SimpleGraph.Reachable.refl _
    · have h0 : (inducedGrid (insert b X)).Adj ⟨b, hbm⟩ ⟨a, Set.mem_insert_of_mem b ha⟩ :=
        hab.symm
      obtain ⟨p⟩ := hX'.preconnected ⟨a, ha⟩ ⟨y, hyX⟩
      exact h0.reachable.trans (key _ _ p)
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := ⟨⟨b, hbm⟩⟩)
  intro y z
  exact (hr y).symm.trans (hr z)

/-! ## The line built so far -/

/-- The `m` cells right of `u` in its row. -/
def lineR (u : Cell) (m : ℕ) : Set Cell :=
  ↑((Finset.range m).image fun k : ℕ => (u.1 + (k : ℤ) + 1, u.2))

/-- `x` belongs to `lineR u m` if and only if `x` is one of the `m` cells to the right of `u` in its row: there is `k < m` with `x = (u.1 + (k : ℤ) + 1, u.2)`. -/
theorem mem_lineR {u x : Cell} {m : ℕ} :
    x ∈ lineR u m ↔ ∃ k < m, (u.1 + (k : ℤ) + 1, u.2) = x := by
  simp only [lineR, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]

/-- The line of length `0` to the right of `u` is empty: `lineR u 0 = ∅`. -/
theorem lineR_zero (u : Cell) : lineR u 0 = ∅ := by
  simp [lineR]

/-- Extending the line by one cell inserts the next cell to the right of `u` in its row: `lineR u (m + 1)` is `(u.1 + (m : ℤ) + 1, u.2)` inserted into `lineR u m`. -/
theorem lineR_succ (u : Cell) (m : ℕ) :
    lineR u (m + 1) = insert (u.1 + (m : ℤ) + 1, u.2) (lineR u m) := by
  simp only [lineR, Finset.range_add_one, Finset.image_insert, Finset.coe_insert]

/-- The line `lineR u m` of `m` cells to the right of `u` is a finite set. -/
theorem lineR_finite (u : Cell) (m : ℕ) : (lineR u m).Finite :=
  Finset.finite_toSet _

theorem lineR_card (u : Cell) (m : ℕ) : (lineR u m).ncard ≤ m := by
  unfold lineR
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (Finset.card_range m).le

theorem lineR_bound {u x : Cell} {m : ℕ} (h : x ∈ lineR u m) :
    u.1 < x.1 ∧ x.1 ≤ u.1 + m ∧ x.2 = u.2 := by
  obtain ⟨k, hk, rfl⟩ := mem_lineR.1 h
  refine ⟨?_, ?_, rfl⟩
  · show u.1 < u.1 + (k : ℤ) + 1
    omega
  · show u.1 + (k : ℤ) + 1 ≤ u.1 + (m : ℤ)
    omega

/-- The last cell of `X ∪ lineR u m` in the row of `u`. -/
theorem end_mem {X : Set Cell} {u : Cell} (hu : u ∈ X) (m : ℕ) :
    (u.1 + (m : ℤ), u.2) ∈ X ∪ lineR u m := by
  cases m with
  | zero =>
    left
    have h : (u.1 + ((0 : ℕ) : ℤ), u.2) = u := Prod.ext (by simp) rfl
    rw [h]
    exact hu
  | succ j =>
    right
    exact mem_lineR.2 ⟨j, by omega,
      Prod.ext (by show u.1 + (j : ℤ) + 1 = u.1 + ((j + 1 : ℕ) : ℤ); push_cast; ring) rfl⟩

theorem connected_union_lineR {X : Set Cell} (hX : ConnectedShape X) {u : Cell} (hu : u ∈ X) :
    ∀ m : ℕ, ConnectedShape (X ∪ lineR u m)
  | 0 => by
    rw [lineR_zero, Set.union_empty]
    exact hX
  | m + 1 => by
    rw [lineR_succ, Set.union_insert]
    exact connected_insert (connected_union_lineR hX hu m) (end_mem hu m)
      (adj_right (u.1 + (m : ℤ)) u.2)

theorem line_eq (u : Cell) (k : ℕ) :
    {u} ∪ lineR u k = (fun x => x + u) '' {x | ∃ j : ℕ, j < k + 1 ∧ x = ((j : ℤ), 0)} := by
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, mem_lineR, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · refine ⟨(((0 : ℕ) : ℤ), 0), ⟨0, by omega, rfl⟩, Prod.ext ?_ ?_⟩
      · show ((0 : ℕ) : ℤ) + x.1 = x.1
        omega
      · show (0 : ℤ) + x.2 = x.2
        omega
    · refine ⟨(((j + 1 : ℕ) : ℤ), 0), ⟨j + 1, by omega, rfl⟩, Prod.ext ?_ ?_⟩
      · show ((j + 1 : ℕ) : ℤ) + u.1 = u.1 + (j : ℤ) + 1
        omega
      · show (0 : ℤ) + u.2 = u.2
        omega
  · rintro ⟨y, ⟨j, hj, rfl⟩, rfl⟩
    cases j with
    | zero =>
      left
      refine Prod.ext ?_ ?_
      · show ((0 : ℕ) : ℤ) + u.1 = u.1
        omega
      · show (0 : ℤ) + u.2 = u.2
        omega
    | succ j =>
      right
      refine ⟨j, by omega, Prod.ext ?_ ?_⟩
      · show u.1 + (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) + u.1
        omega
      · show u.2 = (0 : ℤ) + u.2
        omega

/-! ## One phase -/

/-- The walk of the removed module `v` to the cell right of the end of the line, avoiding the
rest of the shape. -/
theorem avoid_walk {R : Set Cell} {u v z : Cell} (m : ℕ) (hu : u ∈ R) (hvu : v ≠ u)
    (hRu : ∀ r ∈ R, r.1 ≤ u.1) (hv : v ∈ R) (hz : u.1 < z.1) (w : grid.Walk v z)
    (hw : ∀ x ∈ w.support, x ∉ R \ {v}) :
    ∃ W : grid.Walk v (u.1 + (m : ℤ) + 1, u.2), ∀ x ∈ W.support, x ∉ (R \ {v}) ∪ lineR u m := by
  have huR : u ∈ R \ {v} := ⟨hu, fun h => hvu (Set.mem_singleton_iff.1 h).symm⟩
  obtain ⟨c, w1, hc1, hc2, hw1⟩ :=
    walk_prefix u w (hRu v hv) hz (fun x hx he => hw x hx (by rw [he]; exact huR))
  obtain ⟨w2, hw2⟩ := row_walk' c.2 c.1 (u.1 + (m : ℤ) + 1) (by omega)
  obtain ⟨w3, hw3⟩ := col_walk' (u.1 + (m : ℤ) + 1) c.2 u.2
  refine ⟨w1.append (w2.append w3), ?_⟩
  intro x hx hxA
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hx
  rcases hxA with hxA | hxA
  · have hx1 := hRu x hxA.1
    rcases hx with hx | hx | hx
    · exact hw x (hw1 x hx).1 hxA
    · obtain ⟨h1, h2⟩ := hw2 x hx
      omega
    · have h1 := hw3 x hx
      omega
  · obtain ⟨hl1, hl2, hl3⟩ := lineR_bound hxA
    rcases hx with hx | hx | hx
    · rcases (hw1 x hx).2 with h | h
      · omega
      · rw [h] at hl3
        exact hc2 hl3
    · obtain ⟨h1, h2⟩ := hw2 x hx
      omega
    · have h1 := hw3 x hx
      omega

/-- **Theorem 14, the phases**: from `R ∪ lineR u m` with `|R| = k + 1`, the shape reaches
`{u} ∪ lineR u (k + m)` in at most `k (8 N + 8)` moves. -/
theorem phase_run
    (hB : ∀ (A : Set Cell), ConnectedShape A → A.Finite → ∀ (p q : Cell),
      (∃ a ∈ A, grid.Adj p a) → (∃ a ∈ A, grid.Adj q a) →
      ∀ (w : grid.Walk p q), (∀ x ∈ w.support, x ∉ A) →
      ∃ T ≤ 8 * A.ncard + 8, ∃ f : ℕ → Cell, f 0 = p ∧ f T = q ∧
      ∀ t < T, Problems.RotationOrSlidingMove (insert (f t) A) (f t) (f (t + 1)))
    (hC : ∀ (R : Set Cell), ConnectedShape R → R.Finite → 2 ≤ R.ncard → ∀ u ∈ R,
      ∃ v ∈ R, v ≠ u ∧ ConnectedShape (R \ {v}) ∧
      ∃ (z : Cell) (w : grid.Walk v z), (∀ r ∈ R, r.1 < z.1) ∧ ∀ x ∈ w.support, x ∉ R \ {v})
    (u : Cell) (N : ℕ) (k : ℕ) :
    ∀ (R : Set Cell) (m : ℕ), ConnectedShape R → R.Finite → u ∈ R → (∀ r ∈ R, r.1 ≤ u.1) →
      R.ncard = k + 1 → k + 1 + m = N →
      ∃ (c : ℕ → Set Cell) (T : ℕ), c 0 = R ∪ lineR u m ∧
        (∀ t < T, MoveStep (c t) (c (t + 1))) ∧ c T = {u} ∪ lineR u (k + m) ∧
        T ≤ k * (8 * N + 8) := by
  induction k with
  | zero =>
    intro R m _ _ hu _ hcard _
    have hRu' : R = {u} := by
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hcard
      rw [ha] at hu ⊢
      rw [Set.mem_singleton_iff.1 hu]
    refine ⟨fun _ => R ∪ lineR u m, 0, rfl, fun t ht => absurd ht (Nat.not_lt_zero t), ?_,
      Nat.zero_le _⟩
    show R ∪ lineR u m = {u} ∪ lineR u (0 + m)
    rw [hRu', Nat.zero_add]
  | succ k ih =>
    intro R m hR hfin hu hRu hcard hN
    obtain ⟨v, hv, hvu, hRv, z, w, hz, hw⟩ := hC R hR hfin (by omega) u hu
    have huR : u ∈ R \ {v} := ⟨hu, fun h => hvu (Set.mem_singleton_iff.1 h).symm⟩
    have hvA : v ∉ (R \ {v}) ∪ lineR u m := by
      rintro (⟨-, h⟩ | h)
      · exact h (Set.mem_singleton v)
      · obtain ⟨h1, -, -⟩ := lineR_bound h
        have := hRu v hv
        omega
    have hAconn : ConnectedShape ((R \ {v}) ∪ lineR u m) := connected_union_lineR hRv huR m
    have hRvfin : (R \ {v}).Finite := hfin.subset (fun x hx => hx.1)
    have hAfin : ((R \ {v}) ∪ lineR u m).Finite := hRvfin.union (lineR_finite u m)
    have hAcard : ((R \ {v}) ∪ lineR u m).ncard ≤ N := by
      calc ((R \ {v}) ∪ lineR u m).ncard ≤ (R ∪ lineR u m).ncard :=
            Set.ncard_le_ncard (fun x hx => hx.elim (fun h => Or.inl h.1) Or.inr)
              (hfin.union (lineR_finite u m))
        _ ≤ R.ncard + (lineR u m).ncard := Set.ncard_union_le _ _
        _ ≤ N := by
          have := lineR_card u m
          omega
    have hpA : ∃ a ∈ (R \ {v}) ∪ lineR u m, grid.Adj v a := by
      obtain ⟨a, haR, hav, hva⟩ := exists_adj_of_ne hR hv hu hvu
      exact ⟨a, Or.inl ⟨haR, fun h => hav (Set.mem_singleton_iff.1 h)⟩, hva⟩
    have hqA : ∃ a ∈ (R \ {v}) ∪ lineR u m, grid.Adj (u.1 + (m : ℤ) + 1, u.2) a :=
      ⟨_, end_mem huR m, (adj_right (u.1 + (m : ℤ)) u.2).symm⟩
    obtain ⟨W, hW⟩ := avoid_walk m hu hvu hRu hv (hz u hu) w hw
    obtain ⟨T₁, hT₁, f, hf0, hfT, hmove⟩ := hB _ hAconn hAfin v _ hpA hqA W hW
    obtain ⟨c', T', hc0, hst', hcT, hT'⟩ := ih (R \ {v}) (m + 1) hRv hRvfin huR
      (fun r hr => hRu r hr.1) (by have := hfin.to_subtype; rw [Set.ncard_sdiff_singleton_of_mem hv]; omega)
      (by omega)
    have hnot : ∀ t ≤ T₁, f t ∉ (R \ {v}) ∪ lineR u m := by
      intro t ht
      cases t with
      | zero =>
        rw [hf0]
        exact hvA
      | succ t =>
        exact fun h => (rotationOrSlidingMove_sound _ _ _ (hmove t (by omega))).2
          (Set.mem_insert_of_mem _ h)
    obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℕ → Set Cell,
        ∀ t, c₁ t = insert (f t) ((R \ {v}) ∪ lineR u m) := ⟨_, fun _ => rfl⟩
    have hst₁ : ∀ t < T₁, MoveStep (c₁ t) (c₁ (t + 1)) := by
      intro t ht
      rw [hc₁, hc₁]
      exact ⟨f t, f (t + 1), hmove t ht, by rw [insert_diff_self' (hnot t ht.le)]⟩
    have hj : c₁ T₁ = c' 0 := by
      rw [hc₁, hfT, hc0, lineR_succ, Set.union_insert]
    refine ⟨catRun c₁ c' T₁, T₁ + T', ?_, catRun_steps hst₁ hst' hj, ?_, ?_⟩
    · rw [catRun_of_le (Nat.zero_le _), hc₁, hf0]
      ext x
      by_cases hx : x = v
      · subst hx
        simp [hv]
      · simp [hx]
    · rw [catRun_add hj, hcT, show k + 1 + m = k + (m + 1) by omega]
    · nlinarith [hT₁, hAcard, hT']

/-- **[Michail2019Transformation], Theorems 14–15, given Lemmas 11 and 12.** -/
theorem flatten_of_walk_removable
    (hB : ∀ (A : Set Cell), ConnectedShape A → A.Finite → ∀ (p q : Cell),
      (∃ a ∈ A, grid.Adj p a) → (∃ a ∈ A, grid.Adj q a) →
      ∀ (w : grid.Walk p q), (∀ x ∈ w.support, x ∉ A) →
      ∃ T ≤ 8 * A.ncard + 8, ∃ f : ℕ → Cell, f 0 = p ∧ f T = q ∧
      ∀ t < T, Problems.RotationOrSlidingMove (insert (f t) A) (f t) (f (t + 1)))
    (hC : ∀ (R : Set Cell), ConnectedShape R → R.Finite → 2 ≤ R.ncard → ∀ u ∈ R,
      ∃ v ∈ R, v ≠ u ∧ ConnectedShape (R \ {v}) ∧
      ∃ (z : Cell) (w : grid.Walk v z), (∀ r ∈ R, r.1 < z.1) ∧ ∀ x ∈ w.support, x ∉ R \ {v})
    (S : Set Cell) (hS : ConnectedShape S) (hfin : S.Finite) :
    ∃ (c : ℕ → Set Cell) (T : ℕ) (v : Cell), c 0 = S ∧
      (∀ t < T, ∃ p p', Problems.RotationOrSlidingMove (c t) p p' ∧
        c (t + 1) = insert p' (c t \ {p})) ∧
      c T = (fun x => x + v) '' {x | ∃ k : ℕ, k < S.ncard ∧ x = ((k : ℤ), 0)} ∧
      T ≤ 16 * S.ncard ^ 2 + 16 := by
  have hS' : (inducedGrid S).Connected := hS
  obtain ⟨⟨x₀, hx₀⟩⟩ := hS'.nonempty
  have hne : hfin.toFinset.Nonempty := ⟨x₀, hfin.mem_toFinset.2 hx₀⟩
  obtain ⟨u, hu, hmax⟩ := hfin.toFinset.exists_max_image Prod.fst hne
  have huS : u ∈ S := hfin.mem_toFinset.1 hu
  have hmax' : ∀ r ∈ S, r.1 ≤ u.1 := fun r hr => hmax r (hfin.mem_toFinset.2 hr)
  obtain ⟨k, hk⟩ : ∃ k, S.ncard = k + 1 :=
    ⟨S.ncard - 1, by have := (Set.ncard_pos hfin).2 ⟨u, huS⟩; omega⟩
  obtain ⟨c, T, hc0, hst, hcT, hT⟩ :=
    phase_run hB hC u S.ncard k S 0 hS hfin huS hmax' hk (by omega)
  refine ⟨c, T, u, ?_, hst, ?_, ?_⟩
  · rw [hc0, lineR_zero, Set.union_empty]
  · rw [hcT, Nat.add_zero, hk]
    exact line_eq u k
  · rw [hk] at hT ⊢
    nlinarith [hT]

end MobilityMatters.Survey.CentralisedTransformations.SlidingFlatten
