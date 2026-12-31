module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesignTwo

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: a hole goes to the next spot

Hub task #7106, obligation **H** of the second design for `compact_skyline` (CompactDesignTwo.lean,
#7018). **Our own schedule, not the printed one** of [Michail2019Transformation] Theorem 19 (p. 32). The
idea of moving modules as holes inside a thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck,
Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2.

| source | Lean name | status |
|---|---|---|
| obligation H of our second design (own), with 152 moves | `hopAt` | PROVED (no hypothesis) |
| obligation H as named in CompactDesignTwo.lean (own) | `hopStmt` | PROVED (no hypothesis) |

No row of the survey is booked. The other obligations of the design are not touched.

**Proof.** Let `U` be the shape with the first spot `p` filled. A shape with a hole at `h` is `U \ {h}`. If
all nine cells around `a` lie in `U` and in the window, then the module at `a` slides into a hole at a
neighbour `h` of `a` (`hole_step`): its line of support is full, and its other neighbours are linked around
it. So the hole walks along every path of such cells (`hole_path`). The path from `p` to `q`: two cells to
the left, along that column to the row two cells below `q`, along that row to the column two cells left of
`q`, two cells up, two cells right. Such columns and rows are two cells away from all spots, and at least
one cell away from the first and last column or row of a block, so the path avoids all other spots and all
corners, also between two blocks. The constant 152 is the sum of simple bounds for the five parts; it is
not optimal.

**Test before the proof** (evidence only): this path was run for all 6480 pairs `p ≠ q` with `A = B` and all
6561 pairs for each of the four directions, with all other spots, all corners and all cells outside the two
blocks empty. Every move was legal, and the longest run had 112 moves.

For the other tasks of the design: `LocalRun.append`, `LocalRun.mono`, `hole_step`, `hole_path`,
`row_run`, `col_run`, `mem_of_thick`.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

/-! ## Local runs -/

/-- A local run may do nothing. -/
theorem LocalRun.idle (c : ℕ) (W S : Set Cell) : LocalRun c W S S :=
  ⟨fun _ => S, rfl, rfl, fun _ _ => Or.inl rfl⟩

/-- Two local runs in the same window, one after the other. -/
theorem LocalRun.append {c c' : ℕ} {W S S' S'' : Set Cell} (h : LocalRun c W S S')
    (h' : LocalRun c' W S' S'') : LocalRun (c + c') W S S'' := by
  obtain ⟨σ, h0, h1, hs⟩ := h
  obtain ⟨ρ, g0, g1, gs⟩ := h'
  obtain ⟨f, hf, hg⟩ : ∃ f : ℕ → Set Cell, (∀ t ≤ c, f t = σ t) ∧ ∀ t, f (c + t) = ρ t := by
    refine ⟨fun t => if t ≤ c then σ t else ρ (t - c), fun t ht => ite_eq_left ht, fun t => ?_⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · change (if c + 0 ≤ c then σ (c + 0) else ρ (c + 0 - c)) = ρ 0
      rw [ite_eq_left (by omega), Nat.add_zero, h1, g0]
    · change (if c + t ≤ c then σ (c + t) else ρ (c + t - c)) = ρ t
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  refine ⟨f, by rw [hf 0 (Nat.zero_le _), h0], by rw [hg, g1], fun t ht => ?_⟩
  by_cases htc : t < c
  · rw [hf t (by omega), hf (t + 1) (by omega)]
    exact hs t htc
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt htc)
    rw [Nat.add_assoc, hg, hg]
    exact gs k (by omega)

/-- More moves are allowed: a local run may be idle at the end. -/
theorem LocalRun.mono {c c' : ℕ} {W S S' : Set Cell} (h : LocalRun c W S S') (hc : c ≤ c') :
    LocalRun c' W S S' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  exact h.append (LocalRun.idle k W S')

/-! ## A hole in a full region -/

theorem mem_unit4_iff {w : Cell} : w ∈ unit4 ↔ (w.1 = 1 ∧ w.2 = 0) ∨ (w.1 = 0 ∧ w.2 = 1) ∨
    (w.1 = -1 ∧ w.2 = 0) ∨ (w.1 = 0 ∧ w.2 = -1) := by
  simp only [unit4, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]

/-- `c` is one of the nine cells around `a` (with `a`). -/
def Near (a c : Cell) : Prop := a.1 - 1 ≤ c.1 ∧ c.1 ≤ a.1 + 1 ∧ a.2 - 1 ≤ c.2 ∧ c.2 ≤ a.2 + 1

/-- **One step of a hole**: if the nine cells around `h + w` are full, except `h`, and lie in the window,
then the module at `h + w` slides into the hole `h`. -/
theorem hole_step {U W : Set Cell} {h w : Cell} (hw : w ∈ unit4)
    (h9 : ∀ c, Near (h + w) c → c ∈ U ∧ c ∈ W) : LocMv (U \ {h}) W (h + w) h (rot90 w) := by
  have cw := mem_unit4_iff.1 hw
  have hr : rot90 w ∈ unit4 := by
    rw [mem_unit4_iff]
    simp only [rot90]
    omega
  have hadj : grid.Adj h (h + w) := ⟨w, hw, rfl⟩
  have n0 : Near (h + w) (h + w) := by simp only [Near]; omega
  have nh : Near (h + w) h := by simp only [Near, Prod.fst_add, Prod.snd_add]; omega
  have n1 : Near (h + w) (h + w + rot90 w) := by
    simp only [Near, Prod.fst_add, Prod.snd_add, rot90]; omega
  have n2 : Near (h + w) (h + rot90 w) := by
    simp only [Near, Prod.fst_add, Prod.snd_add, rot90]; omega
  have hin : ∀ c, Near (h + w) c → c ≠ h → c ≠ h + w → c ∈ ((U \ {h}) ∩ W) \ {h + w} :=
    fun c h1 h2 h3 => ⟨⟨⟨(h9 c h1).1, h2⟩, (h9 c h1).2⟩, h3⟩
  have hne : ∀ {c c' : Cell}, (c.1 ≠ c'.1 ∨ c.2 ≠ c'.2) → c ≠ c' := by
    rintro c c' h1 rfl
    simp at h1
  have m1 : h + w + rot90 w ∈ ((U \ {h}) ∩ W) \ {h + w} := by
    refine hin _ n1 (hne ?_) (hne ?_) <;> simp only [Prod.fst_add, Prod.snd_add, rot90] <;> omega
  have m2 : h + rot90 w ∈ ((U \ {h}) ∩ W) \ {h + w} := by
    refine hin _ n2 (hne ?_) (hne ?_) <;> simp only [Prod.fst_add, Prod.snd_add, rot90] <;> omega
  refine ⟨⟨(h9 _ n0).1, fun e => hadj.ne' e⟩,
    ⟨hr, ⟨rot90 (rot90 w), Or.inl rfl, Or.inl ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, rot90] <;> omega
  · rintro c (hc | ⟨-, hc⟩)
    · rw [hc]; exact ⟨m1.1.1, m1.2⟩
    · rw [hc]; exact ⟨m2.1.1, m2.2⟩
  · refine Set.disjoint_left.2 ?_
    rintro c (hc | hc | ⟨hn, -⟩) hc'
    · exact hc'.2 hc
    · exact hc'.1.2 hc
    · exact hn hadj.symm
  · rintro c (hc | hc | ⟨hn, -⟩)
    · rw [hc]; exact (h9 _ n0).2
    · rw [hc]; exact (h9 _ nh).2
    · exact absurd hadj.symm hn
  · rintro c (hc | ⟨-, hc⟩)
    · rw [hc]; exact m1.1.2
    · rw [hc]; exact m2.1.2
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := hq.symm
    have cv := mem_unit4_iff.1 hv
    refine (h9 _ ?_).2
    simp only [Near, Prod.fst_add, Prod.snd_add]; omega
  · have key : ∀ p ∈ U \ {h}, grid.Adj p (h + w) →
        Rch (((U \ {h}) ∩ W) \ {h + w}) p (h + w + w) ∧
        Rch (((U \ {h}) ∩ W) \ {h + w}) (h + w + w) p := by
      intro p hp hpa
      obtain ⟨v, hv, rfl⟩ := hpa.symm
      have cv := mem_unit4_iff.1 hv
      by_cases e : v = w
      · rw [e]; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      have e1 : ¬ (v.1 = w.1 ∧ v.2 = w.2) := fun h1 => e (Prod.ext h1.1 h1.2)
      have e2 : ¬ (v.1 = -w.1 ∧ v.2 = -w.2) := by
        rintro ⟨h1, h2⟩
        refine hp.2 (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
      have k1 : h + w + v ∈ ((U \ {h}) ∩ W) \ {h + w} := by
        refine hin _ ?_ (hne ?_) (hne ?_) <;>
          simp only [Near, Prod.fst_add, Prod.snd_add] <;> omega
      have k2 : h + w + w + v ∈ ((U \ {h}) ∩ W) \ {h + w} := by
        refine hin _ ?_ (hne ?_) (hne ?_) <;>
          simp only [Near, Prod.fst_add, Prod.snd_add] <;> omega
      have k0 : h + w + w ∈ ((U \ {h}) ∩ W) \ {h + w} := by
        refine hin _ ?_ (hne ?_) (hne ?_) <;>
          simp only [Near, Prod.fst_add, Prod.snd_add] <;> omega
      have l1 : grid.Adj (h + w + v) (h + w + w + v) := ⟨w, hw, by abel⟩
      have l2 : grid.Adj (h + w + w) (h + w + w + v) := ⟨v, hv, rfl⟩
      exact ⟨(Relation.ReflTransGen.single ⟨l1, k1, k2⟩).tail ⟨l2.symm, k2, k0⟩,
        (Relation.ReflTransGen.single ⟨l2, k0, k2⟩).tail ⟨l1.symm, k2, k1⟩⟩
    intro p q hp hq hpa hqa
    exact (key p hp hpa).1.trans (key q hq hqa).2

/-- **A hole walks along a path** whose cells, after the first one, have all nine cells around them in the
full shape `U` and in the window. -/
theorem hole_path {U W : Set Cell} (c : ℕ → Cell) (n : ℕ)
    (hs : ∀ t < n, grid.Adj (c t) (c (t + 1)))
    (h9 : ∀ t < n, ∀ x, Near (c (t + 1)) x → x ∈ U ∧ x ∈ W) :
    LocalRun n W (U \ {c 0}) (U \ {c n}) := by
  refine ⟨fun t => U \ {c t}, rfl, rfl, fun t ht => Or.inr ?_⟩
  obtain ⟨w, hw, he⟩ := hs t ht
  have h1 := h9 t ht
  rw [he] at h1
  have cw := mem_unit4_iff.1 hw
  have hU : c t ∈ U := (h1 _ (by simp only [Near, Prod.fst_add, Prod.snd_add]; omega)).1
  have hne : c t ≠ c t + w := by rw [← he]; exact (hs t ht).ne
  refine ⟨c t + w, c t, rot90 w, hole_step hw h1, ?_⟩
  change U \ {c (t + 1)} = _
  rw [he]
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨h2, h3⟩
    by_cases hx : x = c t
    · exact Or.inl hx
    · exact Or.inr ⟨⟨h2, hx⟩, h3⟩
  · rintro (h2 | ⟨⟨h2, -⟩, h3⟩)
    · rw [h2]; exact ⟨hU, hne⟩
    · exact ⟨h2, h3⟩

/-- A hole walks along a row, in either direction. -/
theorem row_run {U W : Set Cell} (n : ℕ) (x x' y : ℤ) (h1 : x' - x ≤ n) (h2 : x - x' ≤ n)
    (h9 : ∀ t, (x ≤ t ∧ t ≤ x') ∨ (x' ≤ t ∧ t ≤ x) → ∀ c, Near (t, y) c → c ∈ U ∧ c ∈ W) :
    LocalRun n W (U \ {(x, y)}) (U \ {(x', y)}) := by
  rcases le_total x x' with hx | hx
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hx)
    have h := hole_path (U := U) (W := W) (fun t => (x + (t : ℤ), y)) k
      (fun t _ => ⟨(1, 0), mem_unit4_iff.2 (Or.inl ⟨rfl, rfl⟩), by
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega⟩)
      (fun t ht => h9 _ (by push_cast; omega))
    have e0 : (x + ((0 : ℕ) : ℤ), y) = (x, y) := by simp
    have e1 : (x + (k : ℤ), y) = (x', y) := Prod.ext (by change x + (k : ℤ) = x'; omega) rfl
    simp only [e0, e1] at h
    exact h.mono (by omega)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hx)
    have h := hole_path (U := U) (W := W) (fun t => (x - (t : ℤ), y)) k
      (fun t _ => ⟨(-1, 0), mem_unit4_iff.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), by
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega⟩)
      (fun t ht => h9 _ (by push_cast; omega))
    have e0 : (x - ((0 : ℕ) : ℤ), y) = (x, y) := by simp
    have e1 : (x - (k : ℤ), y) = (x', y) := Prod.ext (by change x - (k : ℤ) = x'; omega) rfl
    simp only [e0, e1] at h
    exact h.mono (by omega)

/-- A hole walks along a column, in either direction. -/
theorem col_run {U W : Set Cell} (n : ℕ) (x y y' : ℤ) (h1 : y' - y ≤ n) (h2 : y - y' ≤ n)
    (h9 : ∀ t, (y ≤ t ∧ t ≤ y') ∨ (y' ≤ t ∧ t ≤ y) → ∀ c, Near (x, t) c → c ∈ U ∧ c ∈ W) :
    LocalRun n W (U \ {(x, y)}) (U \ {(x, y')}) := by
  rcases le_total y y' with hy | hy
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hy)
    have h := hole_path (U := U) (W := W) (fun t => (x, y + (t : ℤ))) k
      (fun t _ => ⟨(0, 1), mem_unit4_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), by
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega⟩)
      (fun t ht => h9 _ (by push_cast; omega))
    have e0 : (x, y + ((0 : ℕ) : ℤ)) = (x, y) := by simp
    have e1 : (x, y + (k : ℤ)) = (x, y') := Prod.ext rfl (by change y + (k : ℤ) = y'; omega)
    simp only [e0, e1] at h
    exact h.mono (by omega)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hy)
    have h := hole_path (U := U) (W := W) (fun t => (x, y - (t : ℤ))) k
      (fun t _ => ⟨(0, -1), mem_unit4_iff.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), by
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega⟩)
      (fun t ht => h9 _ (by push_cast; omega))
    have e0 : (x, y - ((0 : ℕ) : ℤ)) = (x, y) := by simp
    have e1 : (x, y - (k : ℤ)) = (x, y') := Prod.ext rfl (by change y - (k : ℤ) = y'; omega)
    simp only [e0, e1] at h
    exact h.mono (by omega)

/-! ## Thick blocks -/

/-- In a thick block only cells with both coordinates divisible by 4 may be missing, apart from the
corners. -/
theorem mem_of_thick {S : Set Cell} {b c : Cell} (h : Thick S b) (hc : c ∈ body b)
    (hn : ¬ (4 ∣ c.1 ∧ 4 ∣ c.2)) : c ∈ S := by
  by_contra hs
  obtain ⟨i, j, -, -, -, -, he⟩ := h ⟨hc, hs⟩
  have h1 : c.1 = 40 * b.1 + 4 * i := congrArg Prod.fst he
  have h2 : c.2 = 40 * b.2 + 4 * j := congrArg Prod.snd he
  omega

/-- **H with 152 moves**: a hole at a spot of a thick block goes to any full spot of the same or an adjacent
thick block, by local moves near the two blocks; all other cells are unchanged at the end. -/
theorem hopAt : HopAt 152 := by
  intro S A B p q hAB hA hB hp hpS hq hqS
  obtain ⟨a₁, a₂⟩ := A
  obtain ⟨b₁, b₂⟩ := B
  obtain ⟨i, j, hi, hi', hj, hj', rfl⟩ := hp
  obtain ⟨k, l, hk, hk', hl, hl', rfl⟩ := hq
  have hab : (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₁ + 1 ∧ b₂ = a₂) ∨ (b₁ = a₁ ∧ b₂ = a₂ + 1) ∨
      (b₁ = a₁ - 1 ∧ b₂ = a₂) ∨ (b₁ = a₁ ∧ b₂ = a₂ - 1) := by
    rcases hAB with h | ⟨u, hu, h⟩
    · rw [Prod.ext_iff] at h
      simp only at h
      omega
    · have cu := mem_unit4_iff.1 hu
      rw [Prod.ext_iff] at h
      simp only [Prod.fst_add, Prod.snd_add] at h
      omega
  simp only at hpS hqS ⊢
  set U : Set Cell := insert (40 * a₁ + 4 * i, 40 * a₂ + 4 * j) S with hU
  have hne : ((40 * b₁ + 4 * k, 40 * b₂ + 4 * l) : Cell) ≠ (40 * a₁ + 4 * i, 40 * a₂ + 4 * j) :=
    fun e => hpS (e ▸ hqS)
  have hS : S = U \ {(40 * a₁ + 4 * i, 40 * a₂ + 4 * j)} := by
    ext x
    simp only [hU, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · exact fun hx => ⟨Or.inr hx, fun e => hpS (e ▸ hx)⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
  have hE : insert (40 * a₁ + 4 * i, 40 * a₂ + 4 * j) (S \ {(40 * b₁ + 4 * k, 40 * b₂ + 4 * l)}) =
      U \ {(40 * b₁ + 4 * k, 40 * b₂ + 4 * l)} := by
    ext x
    simp only [hU, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, fun e => hne (e.symm.trans h1)⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2⟩
  have hG : ∀ c : Cell, (c ∈ body (a₁, a₂) ∨ c ∈ body (b₁, b₂)) →
      (¬ (4 ∣ c.1 ∧ 4 ∣ c.2) ∨ (c.1 = 40 * a₁ + 4 * i ∧ c.2 = 40 * a₂ + 4 * j) ∨
        (c.1 = 40 * b₁ + 4 * k ∧ c.2 = 40 * b₂ + 4 * l)) →
      c ∈ U ∧ c ∈ win (a₁, a₂) (b₁, b₂) := by
    intro c hc h
    constructor
    · rcases h with h | h | h
      · rcases hc with hc | hc
        · exact Or.inr (mem_of_thick hA hc h)
        · exact Or.inr (mem_of_thick hB hc h)
      · exact Or.inl (Prod.ext h.1 h.2)
      · have e : c = (40 * b₁ + 4 * k, 40 * b₂ + 4 * l) := Prod.ext h.1 h.2
        rw [e]; exact Or.inr hqS
    · refine ⟨c, ?_, by simp, by simp⟩
      rcases hc with hc | hc
      · exact Or.inl hc.1
      · exact Or.inr hc.1
  rw [hE]
  conv => arg 3; rw [hS]
  have r1 : LocalRun 2 (win (a₁, a₂) (b₁, b₂)) (U \ {(40 * a₁ + 4 * i, 40 * a₂ + 4 * j)})
      (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j)}) := by
    refine row_run 2 _ _ _ (by omega) (by omega) fun t ht c hc => hG c ?_ ?_
    · left
      simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
      omega
    · simp only [Near] at hc
      omega
  have r2 : LocalRun 74 (win (a₁, a₂) (b₁, b₂)) (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j)})
      (U \ {(40 * a₁ + 4 * i - 2, 40 * b₂ + 4 * l - 2)}) := by
    refine col_run 74 _ _ _ (by omega) (by omega) fun t ht c hc => hG c ?_ ?_
    · simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · simp only [Near] at hc
      omega
  have r3 : LocalRun 72 (win (a₁, a₂) (b₁, b₂))
      (U \ {(40 * a₁ + 4 * i - 2, 40 * b₂ + 4 * l - 2)})
      (U \ {(40 * b₁ + 4 * k - 2, 40 * b₂ + 4 * l - 2)}) := by
    refine row_run 72 _ _ _ (by omega) (by omega) fun t ht c hc => hG c ?_ ?_
    · simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · simp only [Near] at hc
      omega
  have r4 : LocalRun 2 (win (a₁, a₂) (b₁, b₂))
      (U \ {(40 * b₁ + 4 * k - 2, 40 * b₂ + 4 * l - 2)})
      (U \ {(40 * b₁ + 4 * k - 2, 40 * b₂ + 4 * l)}) := by
    refine col_run 2 _ _ _ (by omega) (by omega) fun t ht c hc => hG c ?_ ?_
    · right
      simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
      omega
    · simp only [Near] at hc
      omega
  have r5 : LocalRun 2 (win (a₁, a₂) (b₁, b₂)) (U \ {(40 * b₁ + 4 * k - 2, 40 * b₂ + 4 * l)})
      (U \ {(40 * b₁ + 4 * k, 40 * b₂ + 4 * l)}) := by
    refine row_run 2 _ _ _ (by omega) (by omega) fun t ht c hc => hG c ?_ ?_
    · right
      simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
      omega
    · simp only [Near] at hc
      omega
  exact (((r1.append r2).append r3).append r4).append r5

/-- **Obligation H** of the second design, exactly as named in CompactDesignTwo.lean. -/
theorem hopStmt : HopStmt :=
  ⟨152, fun _ hc S A B p q h1 h2 h3 h4 h5 h6 h7 => (hopAt S A B p q h1 h2 h3 h4 h5 h6 h7).mono hc⟩

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two
