module

public import MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTEnd

@[expose] public section

/-!
# Infinite grid, round robin: the target relation of algorithm `A_ST`

Source: [Cicerone2025Gathering] section 6.3 pp.20-21 (Tasks 1-4 of `A_ST`, Figure 9).  Subtask of
#1161 (`ast_core`).  The relation `astT` is a reformulation of `A_ST` with the same phases:
* **shrink** (Task 2): while `mbr(S)` is wider than 3 columns, or taller than 3 rows, or `3 × 3`,
  a robot on an extreme column (row) of a shrinkable direction moves one step inward;
* **table** (Tasks 1 and 3): the `(1×3)`, `(2×3)` configurations and the full `2 × 2` square, one
  canonical move per orbit (`tabEntries`), leading to the nice star without ever forming two
  adjacent nodes or three corners of a unit square;
* **end** (Task 4, `EndRel`): the moves of `EndRules`.
Every robot without a move stays.  `Symz` closes the canonical moves under the isometries, so the
relation is symmetric; ties (symmetric views) give every symmetric choice.

| Source | Lean name | Status |
| --- | --- | --- |
| Tasks 1-4 p.20-21 | `astT` | definition |
| invariance (frames chosen by the adversary, engine finding E4) | `astT_symmetric` | PROVED |
| moves are engine moves | `astT_local` | PROVED |
| Task 4 | `astT_endRules` | PROVED |
| starts not in `U_ST` (p.20) | `classify` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRules

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRun
open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTEnd

/-- `S` spans at least `n` columns-steps: two occupied nodes whose first coordinates differ by `≥ n`. -/
def spanX (S : Finset (ℤ × ℤ)) (n : ℤ) : Prop := ∃ a ∈ S, ∃ b ∈ S, a.1 + n ≤ b.1

/-- `S` spans at least `n` row-steps. -/
def spanY (S : Finset (ℤ × ℤ)) (n : ℤ) : Prop := ∃ a ∈ S, ∃ b ∈ S, a.2 + n ≤ b.2

/-- The horizontal extent of `mbr(S)` may shrink: width `≥ 3` edges, or width and height `2`+. -/
def XShr (S : Finset (ℤ × ℤ)) : Prop := spanX S 3 ∨ (spanX S 2 ∧ spanY S 2)

/-- The vertical extent of `mbr(S)` may shrink. -/
def YShr (S : Finset (ℤ × ℤ)) : Prop := spanY S 3 ∨ (spanY S 2 ∧ spanX S 2)

/-- **Shrink phase** (Task 2): `mbr(S)` is larger than `3 × 2` in some direction. -/
def Shrinkable (S : Finset (ℤ × ℤ)) : Prop := XShr S ∨ YShr S

/-- **Table phase** (Tasks 1 and 3): a `(1×3)`, `(2×3)` configuration (in either orientation)
or the full `2 × 2` square. -/
def TableClass (S : Finset (ℤ × ℤ)) : Prop :=
  ¬ Shrinkable S ∧ (spanX S 2 ∨ spanY S 2 ∨ S.card = 4)

/-- The **nice star**: two opposite corners of a unit square. -/
def IsStar (S : Finset (ℤ × ℤ)) : Prop := ∃ a b, DiagAdj a b ∧ S = {a, b}

/-- Canonical shrink move: a robot on the leftmost column moves east, when the width may shrink. -/
def ShrinkBase (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop :=
  p ∈ S ∧ q = p + (1, 0) ∧ (∀ z ∈ S, p.1 ≤ z.1) ∧ XShr S

/-- The table of Tasks 1 and 3, one representative `(S, p, q)` per orbit of configurations under
the isometries; cells `a₀ = (0,0)`, `b₀ = (1,0)`, `c₀ = (2,0)`, `a₁ = (0,1)`, `b₁ = (1,1)`,
`c₁ = (2,1)`.  The robot on `p` moves to `q`. -/
def tabEntries : List (Finset (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  [ ({(0, 0), (2, 1)}, (0, 0), (1, 0)),                                  -- K   → star / H
    ({(0, 0), (1, 0), (2, 1)}, (0, 0), (1, 0)),                          -- H   → star / H
    ({(0, 0), (0, 1), (2, 0)}, (0, 0), (0, 1)),                          -- J   → K / J
    ({(0, 0), (1, 1), (2, 0)}, (0, 0), (0, 1)),                          -- W   → H / Y
    ({(0, 0), (0, 1), (1, 1), (2, 0)}, (0, 0), (0, 1)),                  -- Y   → H / Y
    ({(0, 0), (1, 0), (2, 0), (1, 1)}, (1, 0), (0, 0)),                  -- T4  → W / T4
    ({(0, 0), (1, 0), (1, 1), (2, 1)}, (1, 0), (0, 0)),                  -- Z   → H / Z
    ({(0, 0), (0, 1), (1, 0), (2, 0)}, (1, 0), (0, 0)),                  -- LT  → J / LT
    ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}, (1, 0), (0, 0)),          -- P5  → Y / P5
    ({(0, 0), (0, 1), (2, 0), (2, 1)}, (0, 0), (1, 0)),                  -- U0  → Y / U
    ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)}, (0, 1), (0, 0)),          -- U   → LT / U
    ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)}, (1, 0), (0, 0)),  -- F6  → U / F6
    ({(0, 0), (2, 0)}, (0, 0), (0, 1)),                                  -- G2  → K / J
    ({(0, 0), (1, 0), (2, 0)}, (1, 0), (1, 1)),                          -- L3  → W / T4
    ({(0, 0), (1, 0), (0, 1), (1, 1)}, (0, 0), (-1, 0)) ]                -- F4  → Y / P5

/-- The canonical moves: the table and the shrink move. -/
def Base (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop := (S, p, q) ∈ tabEntries ∨ ShrinkBase S p q

/-- Closure of a canonical relation under the isometries of the grid. -/
def Symz (B : Finset (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → Prop) (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) :
    Prop :=
  ∃ g v, B (S.image (iso g v)) (iso g v p) (iso g v q)

/-- The endgame moves of Task 4 (as `EndRules`): on two adjacent nodes move to the other; on
three corners of a unit square an end moves to the centre; on the nice star move to a common
neighbour. -/
def EndRel (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop :=
  (S = {p, q} ∧ gridGraph.Adj p q) ∨
  (∃ b, S = {p, q, b} ∧ gridGraph.Adj p q ∧ gridGraph.Adj q b ∧ DiagAdj p b) ∨
  (∃ b, S = {p, b} ∧ DiagAdj p b ∧ gridGraph.Adj p q ∧ gridGraph.Adj q b)

/-- All moves of algorithm `A_ST`. -/
def Rel (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop := EndRel S p q ∨ Symz Base S p q

/-- **The target relation of `A_ST`**: the moves of `Rel`, or stay when there is none. -/
noncomputable def astT : Targets := by
  classical
  exact fun S p => if ∃ q, Rel S p q then {q | Rel S p q} else {p}

/-! ## Helpers: isometries of the grid -/

/-- Composition of two grid symmetries (as a symmetry). -/
def gcomp (g₁ g₂ : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (g₁.1 != g₂.1, g₁.2.1 != (if g₁.1 then g₂.2.2 else g₂.2.1),
    g₁.2.2 != (if g₁.1 then g₂.2.1 else g₂.2.2))

/-- The inverse of a grid symmetry. -/
def ginv (g : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (g.1, if g.1 then g.2.2 else g.2.1, if g.1 then g.2.1 else g.2.2)

/-- Applying the symmetry `g₂` and then `g₁` to `x` is the same as applying the single composed symmetry `gcomp g₁ g₂` to `x`. -/
theorem gsym_comp (g₁ g₂ : Bool × Bool × Bool) (x : ℤ × ℤ) :
    gsym g₁ (gsym g₂ x) = gsym (gcomp g₁ g₂) x := by
  obtain ⟨a, b, c⟩ := g₁
  obtain ⟨d, e, f⟩ := g₂
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> ext <;>
    simp [gsym, gcomp]

/-- The symmetry `ginv g` undoes `g`: applying `g` and then its inverse `ginv g` returns every node `x` to itself. -/
theorem gsym_ginv (g : Bool × Bool × Bool) (x : ℤ × ℤ) : gsym (ginv g) (gsym g x) = x := by
  obtain ⟨a, b, c⟩ := g
  cases a <;> cases b <;> cases c <;> ext <;> simp [gsym, ginv]

/-- The symmetry `g` is additive: it distributes over addition of coordinate pairs, so `gsym g (x + y)` is `gsym g x + gsym g y`. -/
theorem gsym_add (g : Bool × Bool × Bool) (x y : ℤ × ℤ) :
    gsym g (x + y) = gsym g x + gsym g y := by
  obtain ⟨a, b, c⟩ := g
  cases a <;> cases b <;> cases c <;> ext <;> simp [gsym] <;> omega

/-- The isometries are closed under composition with an inverse. -/
theorem iso_comp (g : Bool × Bool × Bool) (v : ℤ × ℤ) (g' : Bool × Bool × Bool) (v' : ℤ × ℤ) :
    ∃ h u, ∀ x, iso h u (iso g v x) = iso g' v' x := by
  refine ⟨gcomp g' (ginv g), v' - gsym (gcomp g' (ginv g)) v, fun x => ?_⟩
  have key : gsym (gcomp g' (ginv g)) (gsym g x) = gsym g' x := by
    rw [← gsym_comp, gsym_ginv]
  simp only [iso, gsym_add, key]
  abel

/-- The isometry `iso g v` preserves Manhattan distance: the distance between the images of `a` and `b` equals the distance between `a` and `b`. -/
theorem iso_manhattan (g : Bool × Bool × Bool) (v a b : ℤ × ℤ) :
    manhattan (iso g v a) (iso g v b) = manhattan a b := by
  obtain ⟨s, c, d⟩ := g
  cases s <;> cases c <;> cases d <;> simp [iso, gsym, manhattan] <;> omega

/-- Adjacency is preserved by the isometry `iso g v`: if `a` and `b` are adjacent (`gridGraph.Adj a b`, i.e. at Manhattan distance `1`), then so are their images under `iso g v`. -/
theorem iso_adj (g : Bool × Bool × Bool) (v : ℤ × ℤ) {a b : ℤ × ℤ} (h : gridGraph.Adj a b) :
    gridGraph.Adj (iso g v a) (iso g v b) := by
  show manhattan _ _ = 1
  rw [iso_manhattan]
  exact h

/-- Diagonal adjacency is preserved by the isometry `iso g v`: if `a` and `b` are diagonally adjacent (`DiagAdj a b`), then so are their images under `iso g v`. -/
theorem iso_diag (g : Bool × Bool × Bool) (v : ℤ × ℤ) {a b : ℤ × ℤ} (h : DiagAdj a b) :
    DiagAdj (iso g v a) (iso g v b) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨s, c, d⟩ := g
  refine ⟨?_, ?_⟩ <;> (cases s <;> cases c <;> cases d <;> simp [iso, gsym] <;> omega)

/-- The coordinate closeness of `a` and `b` (both `a.1 ≤ b.1 + 1 ∧ a.2 ≤ b.2 + 1` and `b.1 ≤ a.1 + 1 ∧ b.2 ≤ a.2 + 1`) is preserved by the isometry `iso g v`: the bound `(iso g v a).1 ≤ (iso g v b).1 + 1 ∧ (iso g v a).2 ≤ (iso g v b).2 + 1` holds for the images. -/
theorem iso_close (g : Bool × Bool × Bool) (v a b : ℤ × ℤ)
    (h1 : a.1 ≤ b.1 + 1 ∧ a.2 ≤ b.2 + 1) (h2 : b.1 ≤ a.1 + 1 ∧ b.2 ≤ a.2 + 1) :
    (iso g v a).1 ≤ (iso g v b).1 + 1 ∧ (iso g v a).2 ≤ (iso g v b).2 + 1 := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  obtain ⟨s, c, d⟩ := g
  refine ⟨?_, ?_⟩ <;> (cases s <;> cases c <;> cases d <;> simp [iso, gsym] <;> omega)

/-! ## Helpers: the relation -/

/-- Membership in `astT S p` is exactly the definition of `astT`: `q` is a target when `Rel S p q` holds, or, when no `r` satisfies `Rel S p r`, when `q = p` (the robot stays). -/
theorem mem_astT (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) :
    q ∈ astT S p ↔ Rel S p q ∨ ((¬ ∃ r, Rel S p r) ∧ q = p) := by
  by_cases h : ∃ r, Rel S p r
  · rw [show astT S p = {r | Rel S p r} from ite_eq_left h]
    exact ⟨Or.inl, fun h' => h'.elim id (fun h'' => (h''.1 h).elim)⟩
  · rw [show astT S p = {p} from ite_eq_right h]
    exact ⟨fun hq => Or.inr ⟨h, hq⟩,
      fun h' => h'.elim (fun hr => (h ⟨q, hr⟩).elim) (fun h'' => h''.2)⟩

/-- The relation `Rel` is invariant under the isometry `iso g v`: if `Rel S p q` holds, then `Rel` also holds for the image configuration `S.image (iso g v)` and the image nodes `iso g v p` and `iso g v q`. -/
theorem rel_iso (g : Bool × Bool × Bool) (v : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ)
    (h : Rel S p q) : Rel (S.image (iso g v)) (iso g v p) (iso g v q) := by
  rcases h with (⟨hS, hA⟩ | ⟨b, hS, h1, h2, hD⟩ | ⟨b, hS, hD, h1, h2⟩) | ⟨g', v', hB⟩
  · exact Or.inl (Or.inl ⟨by rw [hS, Finset.image_insert, Finset.image_singleton],
      iso_adj g v hA⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨iso g v b,
      by rw [hS]; simp only [Finset.image_insert, Finset.image_singleton],
      iso_adj g v h1, iso_adj g v h2, iso_diag g v hD⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨iso g v b,
      by rw [hS, Finset.image_insert, Finset.image_singleton],
      iso_diag g v hD, iso_adj g v h1, iso_adj g v h2⟩))
  · obtain ⟨h, u, hx⟩ := iso_comp g v g' v'
    have hf : iso h u ∘ iso g v = iso g' v' := funext hx
    refine Or.inr ⟨h, u, ?_⟩
    rw [Finset.image_image, hf, hx, hx]
    exact hB

/-- Every entry `e` of `tabEntries` is a unit move: the robot node `e.2.1` and the destination `e.2.2` are at Manhattan distance `1`. -/
theorem tabEntries_unit : ∀ e ∈ tabEntries, manhattan e.2.1 e.2.2 = 1 := by
  intro e he
  simp only [tabEntries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals rfl

/-- Every entry `e` of `tabEntries` is wide in one of two ways: its configuration `e.1` has at least `4` nodes, or it contains `(0, 0)` together with `(2, 0)` or `(2, 1)`, so a canonical move never arises from a small configuration. -/
theorem tabEntries_wide : ∀ e ∈ tabEntries,
    4 ≤ e.1.card ∨ (((0 : ℤ), (0 : ℤ)) ∈ e.1 ∧
      (((2 : ℤ), (0 : ℤ)) ∈ e.1 ∨ ((2 : ℤ), (1 : ℤ)) ∈ e.1)) := by
  intro e he
  simp only [tabEntries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals decide

/-- Every canonical move is a unit step: if `Base S p q` holds (through `tabEntries` or through `ShrinkBase`), then `manhattan p q = 1`. -/
theorem base_unit {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (h : Base S p q) : manhattan p q = 1 := by
  rcases h with h | ⟨_, rfl, _, _⟩
  · exact tabEntries_unit _ h
  · simp [manhattan]

theorem rel_unit {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (h : Rel S p q) : manhattan p q = 1 := by
  rcases h with (⟨_, hA⟩ | ⟨_, _, hA, _⟩ | ⟨_, _, _, hA, _⟩) | ⟨g, v, hB⟩
  · exact hA
  · exact hA
  · exact hA
  · rw [← iso_manhattan g v]
    exact base_unit hB

theorem unit_move {p q : ℤ × ℤ} (h : manhattan p q = 1) : ∃ m : GMove, p + m.delta = q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  have h' : (p1 - q1).natAbs + (p2 - q2).natAbs = 1 := h
  have : (q1 = p1 + 1 ∧ q2 = p2) ∨ (q1 = p1 - 1 ∧ q2 = p2) ∨ (q1 = p1 ∧ q2 = p2 + 1) ∨
      (q1 = p1 ∧ q2 = p2 - 1) := by omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨.east, Prod.ext (by simp [GMove.delta]; omega) (by simp [GMove.delta]; omega)⟩
  · exact ⟨.west, Prod.ext (by simp [GMove.delta]; omega) (by simp [GMove.delta]; omega)⟩
  · exact ⟨.north, Prod.ext (by simp [GMove.delta]; omega) (by simp [GMove.delta]; omega)⟩
  · exact ⟨.south, Prod.ext (by simp [GMove.delta]; omega) (by simp [GMove.delta]; omega)⟩

/-! ## Helpers: small sets (single, `P2`, `L`, star) have no canonical move -/

/-- Every coordinate difference is at most `1` and there are at most 3 nodes. -/
def Small (S : Finset (ℤ × ℤ)) : Prop :=
  S.card ≤ 3 ∧ ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 + 1 ∧ a.2 ≤ b.2 + 1

theorem small_iso (g : Bool × Bool × Bool) (v : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (h : Small S) :
    Small (S.image (iso g v)) := by
  refine ⟨Finset.card_image_le.trans h.1, ?_⟩
  intro a ha b hb
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
  exact iso_close g v a' b' (h.2 a' ha' b' hb') (h.2 b' hb' a' ha')

theorem no_base_small {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hS : Small S) : ¬ Base S p q := by
  rintro (h | ⟨_, _, _, hX⟩)
  · rcases tabEntries_wide _ h with h4 | ⟨h0, h2 | h2⟩
    · have h4' : 4 ≤ S.card := h4
      have := hS.1
      omega
    · have := (hS.2 (2, 0) h2 (0, 0) h0).1
      norm_num at this
    · have := (hS.2 (2, 1) h2 (0, 0) h0).1
      norm_num at this
  · obtain ⟨a, ha, b, hb, hab⟩ : spanX S 2 := by
      rcases hX with h | h
      · obtain ⟨a, ha, b, hb, hab⟩ := h
        exact ⟨a, ha, b, hb, by omega⟩
      · exact h.1
    have := (hS.2 b hb a ha).1
    omega

theorem rel_small {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hS : Small S) (h : Rel S p q) :
    EndRel S p q :=
  Or.resolve_right h (fun ⟨g, v, hB⟩ => no_base_small (small_iso g v S hS) hB)

theorem adj_irrefl (z : ℤ × ℤ) : ¬ gridGraph.Adj z z := fun h => by
  have : manhattan z z = 1 := h
  simp [manhattan] at this

theorem diag_irrefl (z : ℤ × ℤ) : ¬ DiagAdj z z := fun h => by
  have := h.1
  simp at this

theorem adj_diag {a b : ℤ × ℤ} (h1 : gridGraph.Adj a b) (h2 : DiagAdj a b) : False := by
  have h : manhattan a b = 1 := h1
  obtain ⟨d1, d2⟩ := h2
  simp only [manhattan] at h
  omega

/-! ## Helpers: classification -/

theorem classify_set (S : Finset (ℤ × ℤ)) (hne : S.Nonempty)
    (hP2 : ¬ ∃ p q : ℤ × ℤ, gridGraph.Adj p q ∧ S = {p, q})
    (h3 : ¬ ∃ x y : ℤ, S.card = 3 ∧ S ⊆ {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)}) :
    S.card = 1 ∨ IsStar S ∨ TableClass S ∨ Shrinkable S := by
  by_cases hsh : Shrinkable S
  · exact Or.inr (Or.inr (Or.inr hsh))
  by_cases h2 : spanX S 2 ∨ spanY S 2 ∨ S.card = 4
  · exact Or.inr (Or.inr (Or.inl ⟨hsh, h2⟩))
  have hX : ¬ spanX S 2 := fun h => h2 (Or.inl h)
  have hY : ¬ spanY S 2 := fun h => h2 (Or.inr (Or.inl h))
  have h4 : S.card ≠ 4 := fun h => h2 (Or.inr (Or.inr h))
  have hx : ∀ a ∈ S, ∀ b ∈ S, b.1 ≤ a.1 + 1 := fun a ha b hb => by
    by_contra h
    exact hX ⟨a, ha, b, hb, by omega⟩
  have hy : ∀ a ∈ S, ∀ b ∈ S, b.2 ≤ a.2 + 1 := fun a ha b hb => by
    by_contra h
    exact hY ⟨a, ha, b, hb, by omega⟩
  obtain ⟨a0, ha0⟩ := hne
  have hxs : ∃ x : ℤ, ∀ z ∈ S, z.1 = x ∨ z.1 = x + 1 := by
    by_cases h : ∃ z ∈ S, z.1 < a0.1
    · obtain ⟨z, hz, hlt⟩ := h
      refine ⟨a0.1 - 1, fun w hw => ?_⟩
      have := hx z hz w hw
      have := hx w hw a0 ha0
      omega
    · push Not at h
      refine ⟨a0.1, fun w hw => ?_⟩
      have := h w hw
      have := hx a0 ha0 w hw
      omega
  have hys : ∃ y : ℤ, ∀ z ∈ S, z.2 = y ∨ z.2 = y + 1 := by
    by_cases h : ∃ z ∈ S, z.2 < a0.2
    · obtain ⟨z, hz, hlt⟩ := h
      refine ⟨a0.2 - 1, fun w hw => ?_⟩
      have := hy z hz w hw
      have := hy w hw a0 ha0
      omega
    · push Not at h
      refine ⟨a0.2, fun w hw => ?_⟩
      have := h w hw
      have := hy a0 ha0 w hw
      omega
  obtain ⟨x, hxs⟩ := hxs
  obtain ⟨y, hys⟩ := hys
  have hsub : S ⊆ {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)} := by
    intro z hz
    rcases hxs z hz with h1 | h1 <;> rcases hys z hz with h2 | h2 <;>
      (rw [show z = (_, _) from Prod.ext h1 h2]; simp)
  have hc4 : S.card ≤ 4 := (Finset.card_le_card hsub).trans Finset.card_le_four
  have hc1 : 1 ≤ S.card := Finset.card_pos.2 ⟨a0, ha0⟩
  have hc3 : S.card ≠ 3 := fun h => h3 ⟨x, y, h, hsub⟩
  rcases (by omega : S.card = 1 ∨ S.card = 2) with h | h
  · exact Or.inl h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
    have ha : a ∈ ({a, b} : Finset (ℤ × ℤ)) := by simp
    have hb : b ∈ ({a, b} : Finset (ℤ × ℤ)) := by simp
    have e1 := hx a ha b hb
    have e2 := hx b hb a ha
    have e3 := hy a ha b hb
    have e4 := hy b hb a ha
    by_cases hd : a.1 = b.1 ∨ a.2 = b.2
    · exfalso
      have hne' : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
        by_contra hc
        push Not at hc
        exact hab (Prod.ext hc.1 hc.2)
      exact hP2 ⟨a, b, by show (a.1 - b.1).natAbs + (a.2 - b.2).natAbs = 1; omega, rfl⟩
    · push Not at hd
      exact Or.inr (Or.inl ⟨a, b, ⟨by omega, by omega⟩, rfl⟩)

/-- `astT` is invariant under translations and the 8 grid symmetries. -/
theorem astT_symmetric : Symmetric astT := by
  intro g v S p q hq
  rcases (mem_astT S p q).1 hq with hr | ⟨hn, rfl⟩
  · exact (mem_astT _ _ _).2 (Or.inl (rel_iso g v S p q hr))
  · refine (mem_astT _ _ _).2 (Or.inr ⟨?_, rfl⟩)
    rintro ⟨r, hr⟩
    obtain ⟨h, u, hx⟩ := iso_comp g v (false, false, false) 0
    have hid : ∀ x, iso h u (iso g v x) = x := fun x => by rw [hx]; simp [iso, gsym]
    have hf : iso h u ∘ iso g v = id := funext hid
    have := rel_iso h u _ _ _ hr
    rw [Finset.image_image, hf, Finset.image_id, hid] at this
    exact hn ⟨_, this⟩

/-- Every target set of `astT` contains a stay or a unit step. -/
theorem astT_local : Local astT := by
  intro S p
  by_cases h : ∃ r, Rel S p r
  · obtain ⟨r, hr⟩ := h
    obtain ⟨m, hm⟩ := unit_move (rel_unit hr)
    exact ⟨m, (mem_astT _ _ _).2 (Or.inl (by rw [hm]; exact hr))⟩
  · exact ⟨.stay, (mem_astT _ _ _).2
      (Or.inr ⟨h, Prod.ext (by simp [GMove.delta]) (by simp [GMove.delta])⟩)⟩

/-- `astT` has the endgame rules of Task 4. -/
theorem astT_endRules : EndRules astT := by
  refine ⟨fun x => ?_, fun x y hxy => ?_, fun a c b hac hcb hab => ?_, fun a b hab => ?_⟩
  · -- one node
    intro q hq
    have hsm : Small {x} := ⟨by simp, fun a ha b hb => by
      simp only [Finset.mem_singleton] at ha hb
      subst ha; subst hb
      exact ⟨by omega, by omega⟩⟩
    rcases (mem_astT _ _ _).1 hq with hr | ⟨-, rfl⟩
    · exfalso
      rcases rel_small hsm hr with ⟨hS, hA⟩ | ⟨b, hS, hA, -, -⟩ | ⟨b, hS, hD, -, -⟩
      · have hq' : q ∈ ({x} : Finset (ℤ × ℤ)) := by rw [hS]; simp
        rw [Finset.mem_singleton] at hq'
        subst hq'
        exact adj_irrefl _ hA
      · have hq' : q ∈ ({x} : Finset (ℤ × ℤ)) := by rw [hS]; simp
        rw [Finset.mem_singleton] at hq'
        subst hq'
        exact adj_irrefl _ hA
      · have hb : b ∈ ({x} : Finset (ℤ × ℤ)) := by rw [hS]; simp
        rw [Finset.mem_singleton] at hb
        subst hb
        exact diag_irrefl _ hD
    · exact Set.mem_singleton _
  · -- two adjacent nodes
    intro q hq
    have e : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1 := hxy
    have hsm : Small {x, y} := by
      refine ⟨le_trans Finset.card_le_two (by norm_num), ?_⟩
      intro z hz z' hz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;> exact ⟨by omega, by omega⟩
    rcases (mem_astT _ _ _).1 hq with hr | ⟨hn, -⟩
    · rcases rel_small hsm hr with ⟨hS, hA⟩ | ⟨b, hS, hA, -, -⟩ | ⟨b, hS, hD, hA, -⟩
      · have hq' : q ∈ ({x, y} : Finset (ℤ × ℤ)) := by rw [hS]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with rfl | rfl
        · exact (adj_irrefl _ hA).elim
        · exact Set.mem_singleton _
      · have hq' : q ∈ ({x, y} : Finset (ℤ × ℤ)) := by rw [hS]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with rfl | rfl
        · exact (adj_irrefl _ hA).elim
        · exact Set.mem_singleton _
      · exfalso
        have hb : b ∈ ({x, y} : Finset (ℤ × ℤ)) := by rw [hS]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact diag_irrefl _ hD
        · exact adj_diag hxy hD
    · exact (hn ⟨y, Or.inl (Or.inl ⟨rfl, hxy⟩)⟩).elim
  · -- three corners of a unit square
    intro q hq
    have hac' : a ≠ c := fun h => by subst h; exact adj_irrefl _ hac
    have hcb' : c ≠ b := fun h => by subst h; exact adj_irrefl _ hcb
    have hab' : a ≠ b := fun h => by subst h; exact diag_irrefl _ hab
    have h3 : ({a, c, b} : Finset (ℤ × ℤ)).card = 3 :=
      Finset.card_eq_three.2 ⟨a, c, b, hac', hab', hcb', rfl⟩
    have hsm : Small {a, c, b} := by
      refine ⟨h3.le, ?_⟩
      have e1 : (a.1 - c.1).natAbs + (a.2 - c.2).natAbs = 1 := hac
      have e2 : (c.1 - b.1).natAbs + (c.2 - b.2).natAbs = 1 := hcb
      obtain ⟨e3, e4⟩ := hab
      intro z hz z' hz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
      rcases hz with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;>
        exact ⟨by omega, by omega⟩
    rcases (mem_astT _ _ _).1 hq with hr | ⟨hn, -⟩
    · rcases rel_small hsm hr with ⟨hS, hA⟩ | ⟨b', hS, hA, -, -⟩ | ⟨b', hS, -, -, -⟩
      · exfalso
        rw [hS] at h3
        have := (Finset.card_le_two : ({a, q} : Finset (ℤ × ℤ)).card ≤ 2)
        omega
      · have hq' : q ∈ ({a, c, b} : Finset (ℤ × ℤ)) := by rw [hS]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with rfl | rfl | rfl
        · exact (adj_irrefl _ hA).elim
        · exact Set.mem_singleton _
        · exact (adj_diag hA hab).elim
      · exfalso
        rw [hS] at h3
        have := (Finset.card_le_two : ({a, b'} : Finset (ℤ × ℤ)).card ≤ 2)
        omega
    · exact (hn ⟨c, Or.inl (Or.inr (Or.inl ⟨b, rfl, hac, hcb, hab⟩))⟩).elim
  · -- the nice star
    intro q hq
    have hsm : Small {a, b} := by
      refine ⟨le_trans Finset.card_le_two (by norm_num), ?_⟩
      obtain ⟨e1, e2⟩ := hab
      intro z hz z' hz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;> exact ⟨by omega, by omega⟩
    rcases (mem_astT _ _ _).1 hq with hr | ⟨hn, -⟩
    · rcases rel_small hsm hr with ⟨hS, hA⟩ | ⟨b', hS, hA, -, -⟩ | ⟨b', hS, hD, hA, hA2⟩
      · exfalso
        have hq' : q ∈ ({a, b} : Finset (ℤ × ℤ)) := by rw [hS]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with rfl | rfl
        · exact adj_irrefl _ hA
        · exact adj_diag hA hab
      · exfalso
        have hq' : q ∈ ({a, b} : Finset (ℤ × ℤ)) := by rw [hS]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with rfl | rfl
        · exact adj_irrefl _ hA
        · exact adj_diag hA hab
      · have hb : b' ∈ ({a, b} : Finset (ℤ × ℤ)) := by rw [hS]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact (diag_irrefl _ hD).elim
        · exact ⟨hA, hA2⟩
    · exfalso
      obtain ⟨e1, e2⟩ := hab
      apply hn
      refine ⟨(b.1, a.2), Or.inl (Or.inr (Or.inr ⟨b, rfl, ⟨e1, e2⟩, ?_, ?_⟩))⟩
      · show (a.1 - b.1).natAbs + (a.2 - a.2).natAbs = 1
        omega
      · show (b.1 - b.1).natAbs + (a.2 - b.2).natAbs = 1
        omega

/-- A start not in `U_ST` is one node, the nice star, a table configuration or shrinkable. -/
theorem classify (w : GInstance) (hw : notUST w) :
    (occupied w.start).card = 1 ∨ IsStar (occupied w.start) ∨ TableClass (occupied w.start) ∨
      Shrinkable (occupied w.start) := by
  apply classify_set
  · exact ⟨w.start ⟨0, w.one_le⟩, mem_occupied.2 ⟨_, rfl⟩⟩
  · exact fun h => hw (Or.inl h)
  · exact fun h => hw (Or.inr h)

end MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRules
