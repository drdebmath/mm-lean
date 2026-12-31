module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoFill

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: from a chain of blocks to a skyline

Hub task #7108, obligation **E** of the second design for `compact_skyline` (CompactDesignTwo.lean,
#7018). **Our own schedule, not the printed one** of [Michail2019Transformation] Theorem 19 (p. 32). The
idea of moving modules as holes inside a thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck,
Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2.

| source | Lean name | status |
|---|---|---|
| a chain of at least 3202 blocks reaches a skyline in `O(n)` steps (own) | `long_chain` | PROVED (no hypothesis) |
| obligation E as named in CompactDesignTwo.lean (own) | `finishStmt_of_small` | PROVED (CONDITIONAL: `SmallStmt`) |
| the assembly without F, H and E (own) | `compactSkyline_of_blocks'` | PROVED (CONDITIONAL: `BirthStmt`, `SmallStmt`, `PlanStmt`) |

`SmallStmt` (hub task #7107) is used for the chains of fewer than 3202 blocks only, whose number of modules
is bounded. It is a hypothesis of the assembly anyway, so the condition costs nothing there. No row of the
survey is booked.

**Proof for long chains.** One module moves at a time; a chain of `m` blocks has at least `m` modules, so
`O(m)` steps are allowed.
1. The next block at either end holds anything. It is filled cell by cell (`next_fill`); the hole walks
   along row 4 through the full chain and leaves at the top of the middle of an inner block, another one
   for each filling (`end_step`, `fill_end`). At most 3200 fillings of `O(m)` steps.
2. In each block the two bottom corners are filled, if they are empty; the hole leaves at the top of the
   same block (`corner_step`). At most 78 steps for each corner.
3. Now the rows `0, ..., 38` are full, and the row `39` may be anything: a skyline.

**Test before the proof** (evidence only; numbers in the note of the task): both phases were run for chains
of 8 to 62 blocks with random corners and random cells missing at the ends, with a check of every move.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

/-! ## One module at a time -/

theorem LocMv.window {S W W' : Set Cell} {a b d : Cell} (h : LocMv S W a b d) (hW : W ⊆ W') :
    LocMv S W' a b d :=
  ⟨h.mem, h.legal, h.swept.trans hW, h.supp.trans hW, fun q hq => hW (h.nbr q hq),
    fun p q h1 h2 h3 h4 => rch_mono (R := (S ∩ W) \ {a}) (R' := (S ∩ W') \ {a})
      (fun _ hx => ⟨⟨hx.1.1, hW hx.1.2⟩, hx.2⟩)
      (h.detour p q h1 h2 h3 h4)⟩

theorem LocalRun.window {c : ℕ} {S S' W W' : Set Cell} (h : LocalRun c W S S') (hW : W ⊆ W') :
    LocalRun c W' S S' := by
  obtain ⟨σ, h0, h1, hs⟩ := h
  refine ⟨σ, h0, h1, fun t ht => ?_⟩
  rcases hs t ht with h | ⟨a, b, d, hl, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, b, d, hl.window hW, he⟩

/-- A local run in the whole plane is a parallel run. -/
theorem LocalRun.parRun {c : ℕ} {S S' : Set Cell} (h : LocalRun c Set.univ S S') :
    ParRun c S S' := by
  refine opStep_parRun (Or.inl ⟨{0}, fun _ => S', fun _ => Set.univ, fun i hi j hj hne => ?_,
    fun _ _ => h, fun _ _ _ _ => Iff.rfl, fun p hp => ?_⟩)
  · exact absurd ((Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hj).symm) hne
  · exact absurd (Set.mem_univ p) (hp 0 (Finset.mem_singleton_self 0))

theorem pair_mem {U : Set Cell} {a b a' b' : ℤ} (h : ((a, b) : Cell) ∈ U) (h1 : a' = a)
    (h2 : b' = b) : ((a', b') : Cell) ∈ U := by
  rw [h1, h2]; exact h

theorem insert_diff_self {S : Set Cell} {y : Cell} (hy : y ∉ S) : insert y S \ {y} = S := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd h h'
    · exact h
  · exact fun h => ⟨Or.inr h, fun h' => hy (h' ▸ h)⟩

theorem insert_diff_comm' {S : Set Cell} {y q : Cell} (hy : y ∉ S) (hq : q ∈ S) :
    insert y S \ {q} = insert y (S \ {q}) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · exact ⟨Or.inl h, fun h' => hy (by rw [← h, h']; exact hq)⟩
    · exact ⟨Or.inr h, h'⟩

theorem fr_std (s t : ℤ) : fr 0 (1, 0) (0, 1) s t = (s, t) := by
  refine Prod.ext ?_ ?_ <;> simp [fr]

theorem isFr_std : IsFr (1, 0) (0, 1) := by
  refine ⟨mem_unit4_iff.2 (Or.inl ⟨rfl, rfl⟩), Or.inl ?_⟩
  refine Prod.ext ?_ ?_ <;> simp [rot90]

/-- `slide_run` in the coordinates of the plane. -/
theorem slide_xy {U : Set Cell} (s t i j i' j' s' t' : ℤ)
    (hu : (j = 0 ∧ i' = 0 ∧ (i = 1 ∨ i = -1) ∧ (j' = 1 ∨ j' = -1)) ∨
      (i = 0 ∧ j' = 0 ∧ (j = 1 ∨ j = -1) ∧ (i' = 1 ∨ i' = -1)))
    (es : s' = s + i) (et : t' = t + j) (h0 : ((s, t) : Cell) ∈ U)
    (ha : ((s + i, t + j) : Cell) ∈ U) (h1 : ((s + i + i', t + j + j') : Cell) ∈ U)
    (h2 : ((s + i', t + j') : Cell) ∈ U) (h3 : ((s + i + i, t + j + j) : Cell) ∈ U)
    (h4 : ((s + i + i + i', t + j + j + j') : Cell) ∈ U)
    (h5 : ((s + i + -i', t + j + -j') : Cell) ∈ U →
      ((s + i + i + -i', t + j + j + -j') : Cell) ∈ U) :
    LocalRun 1 Set.univ (U \ {(s, t)}) (U \ {(s', t')}) := by
  have h := slide_run isFr_std (o := 0) (U := U) (W := Set.univ) s t i j i' j' s' t' hu es et
  simp only [fr_std] at h
  exact h h0 ha h1 h2 h3 h4 h5 fun _ _ => Set.mem_univ _

/-- One more link at the start of a two-way path. -/
theorem rch_cons {R : Set Cell} {p m c : Cell} (h1 : grid.Adj p m) (hp : p ∈ R) (hm : m ∈ R)
    (h : Rch R m c ∧ Rch R c m) : Rch R p c ∧ Rch R c p :=
  ⟨Relation.ReflTransGen.head ⟨h1, hp, hm⟩ h.1, h.2.tail ⟨h1.symm, hm, hp⟩⟩

/-- A hole at `(x, Y + 37)` below a full top row goes out at the top `(x, Y + 39)`. -/
theorem top_out {U : Set Cell} (x Y : ℤ)
    (hU : ∀ s t, x - 1 ≤ s → s ≤ x + 1 → Y + 36 ≤ t → t ≤ Y + 39 → ((s, t) : Cell) ∈ U)
    (h40 : ((x, Y + 40) : Cell) ∉ U) :
    LocalRun 2 Set.univ (U \ {(x, Y + 37)}) (U \ {(x, Y + 39)}) := by
  have a := slide_xy (U := U) x (Y + 37) 0 1 (-1) 0 x (Y + 38) (by omega) (by omega) (by omega)
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (fun _ => hU _ _ (by omega) (by omega) (by omega) (by omega))
  refine a.append (run_of_loc (d := (1, 0))
    (hU _ _ (by omega) (by omega) (by omega) (by omega)) ?_)
  have hM : ∀ s t, x - 1 ≤ s → s ≤ x + 1 → Y + 36 ≤ t → t ≤ Y + 39 → (s ≠ x ∨ t < Y + 38) →
      ((s, t) : Cell) ∈ ((U \ {(x, Y + 38)}) ∩ Set.univ) \ {(x, Y + 39)} := by
    intro s t h1 h2 h3 h4 h5
    refine ⟨⟨⟨hU s t h1 h2 h3 h4, fun h => ?_⟩, Set.mem_univ _⟩, fun h => ?_⟩ <;>
      · have := Prod.mk.inj h
        omega
  have ed : ((x, Y + 38) : Cell) = (x, Y + 39) + (0, -1) :=
    Prod.ext (by simp) (by change Y + 38 = Y + 39 + -1; omega)
  have hdn : ∀ s t t' : ℤ, t = t' + 1 → grid.Adj ((s, t) : Cell) (s, t') := fun s t t' h =>
    ⟨(0, -1), mem_unit4_iff.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
      Prod.ext (by simp) (by change t' = t + -1; omega)⟩
  have hadj : grid.Adj ((x, Y + 39) : Cell) (x, Y + 38) := hdn _ _ _ (by omega)
  have e1 : ((x, Y + 39) : Cell) + (1, 0) = (x + 1, Y + 39) := Prod.ext rfl (by simp)
  have e2 : ((x, Y + 38) : Cell) + (1, 0) = (x + 1, Y + 38) := Prod.ext rfl (by simp)
  have ha : ((x, Y + 39) : Cell) ∈ U := hU _ _ (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨ha, fun h => ?_⟩, ⟨mem_unit4_iff.2 (Or.inl ⟨rfl, rfl⟩), ⟨(0, -1), ?_, Or.inl ed⟩, ?_, ?_⟩,
    Set.subset_univ _, Set.subset_univ _, fun _ _ => Set.mem_univ _, ?_⟩
  · have := Prod.mk.inj h
    omega
  · refine Or.inr (Prod.ext ?_ ?_) <;> simp [rot90]
  · rintro c (hc | ⟨-, hc⟩)
    · rw [hc, e1]
      have := hM (x + 1) (Y + 39) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨this.1.1, this.2⟩
    · rw [hc, e2]
      have := hM (x + 1) (Y + 38) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨this.1.1, this.2⟩
  · refine Set.disjoint_left.2 ?_
    rintro c (hc | hc | ⟨hn, -⟩) hc'
    · exact hc'.2 hc
    · exact hc'.1.2 hc
    · exact hn hadj
  · have side : ∀ δ : ℤ, (δ = 1 ∨ δ = -1) →
        Rch (((U \ {(x, Y + 38)}) ∩ Set.univ) \ {(x, Y + 39)}) (x + δ, Y + 39) (x, Y + 37) ∧
        Rch (((U \ {(x, Y + 38)}) ∩ Set.univ) \ {(x, Y + 39)}) (x, Y + 37) (x + δ, Y + 39) := by
      intro δ hδ
      have h0 := hM x (Y + 37) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h1 := hM (x + δ) (Y + 37) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h2 := hM (x + δ) (Y + 38) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h3 := hM (x + δ) (Y + 39) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hs : grid.Adj ((x, Y + 37) : Cell) (x + δ, Y + 37) := by
        refine ⟨(δ, 0), mem_unit4_iff.2 ?_, Prod.ext rfl (by simp)⟩
        rcases hδ with h | h
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
      exact rch_cons (hdn _ _ _ (by omega)) h3 h2 (rch_cons (hdn _ _ _ (by omega)) h2 h1
        (rch_cons hs.symm h1 h0 ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩))
    have key : ∀ p ∈ U \ {((x, Y + 38) : Cell)}, grid.Adj p (x, Y + 39) →
        Rch (((U \ {(x, Y + 38)}) ∩ Set.univ) \ {(x, Y + 39)}) p (x, Y + 37) ∧
        Rch (((U \ {(x, Y + 38)}) ∩ Set.univ) \ {(x, Y + 39)}) (x, Y + 37) p := by
      intro p hp hpa
      obtain ⟨⟨u₁, u₂⟩, hu, he⟩ := hpa.symm
      have he' : p = (x + u₁, Y + 39 + u₂) := he
      have cu := mem_unit4_iff.1 hu
      simp only at cu
      rcases cu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [he', add_zero]; exact side 1 (Or.inl rfl)
      · rw [he'] at hp
        exact absurd (pair_mem hp.1 (by omega) (by omega)) h40
      · rw [he', add_zero]; exact side (-1) (Or.inr rfl)
      · refine absurd ?_ hp.2
        rw [he']
        exact Prod.ext (by simp) (by change Y + 39 + -1 = Y + 38; omega)
    intro p q hp hq hpa hqa
    exact (key p hp hpa).1.trans (key q hq hqa).2

/-- A hole in the full rows of a strip goes out at the top of a column of the strip. -/
theorem to_top {U : Set Cell} (lo hi Y x₀ x r : ℤ) (n : ℕ) (hr : 2 ≤ r) (hr' : r ≤ 37)
    (hU : ∀ s t, lo ≤ s → s ≤ hi → Y + 1 ≤ t → t ≤ Y + 38 → ((s, t) : Cell) ∈ U)
    (h1 : lo + 1 ≤ x₀) (h2 : x₀ ≤ hi - 1) (h3 : lo + 1 ≤ x) (h4 : x ≤ hi - 1)
    (ht : ∀ s, x - 1 ≤ s → s ≤ x + 1 → ((s, Y + 39) : Cell) ∈ U)
    (h40 : ((x, Y + 40) : Cell) ∉ U) (hn : x - x₀ ≤ n) (hn' : x₀ - x ≤ n) :
    LocalRun (n + 37) Set.univ (U \ {(x₀, Y + r)}) (U \ {(x, Y + 39)}) := by
  have a : LocalRun n Set.univ (U \ {(x₀, Y + r)}) (U \ {(x, Y + r)}) := by
    refine row_run n _ _ _ hn hn' fun t ht c hc => ⟨?_, Set.mem_univ _⟩
    simp only [Near] at hc
    exact hU c.1 c.2 (by omega) (by omega) (by omega) (by omega)
  have b : LocalRun 35 Set.univ (U \ {(x, Y + r)}) (U \ {(x, Y + 37)}) := by
    refine col_run 35 _ _ _ (by omega) (by omega) fun t ht c hc => ⟨?_, Set.mem_univ _⟩
    simp only [Near] at hc
    exact hU c.1 c.2 (by omega) (by omega) (by omega) (by omega)
  have c := top_out (U := U) x Y (fun s t a1 a2 a3 a4 => by
    by_cases h : t = Y + 39
    · rw [h]; exact ht s a1 a2
    · exact hU s t (by omega) (by omega) (by omega) (by omega)) h40
  exact ((a.append b).append c).mono (by omega)

/-! ## The two phases, one filling each -/

/-- One filling of the block `E` next to the end `A` of a strip of full rows; the hole leaves at the top
of the column `x`. -/
theorem end_step {S : Set Cell} {A E : Cell} (lo hi x : ℤ) (n : ℕ) (hAE : grid.Adj A E)
    (hrow : E.2 = A.2) (hA : body A ⊆ S) (hne : (body E \ S).Nonempty)
    (hU : ∀ s t, lo ≤ s → s ≤ hi → 40 * A.2 + 1 ≤ t → t ≤ 40 * A.2 + 38 → ((s, t) : Cell) ∈ S)
    (hlo : lo ≤ 40 * A.1) (hhi : 40 * A.1 + 39 ≤ hi) (h3 : lo + 1 ≤ x) (h4 : x ≤ hi - 1)
    (hn : hi - lo ≤ n) (ht : ∀ s, x - 1 ≤ s → s ≤ x + 1 → ((s, 40 * A.2 + 39) : Cell) ∈ S)
    (h40 : ((x, 40 * A.2 + 40) : Cell) ∉ S) :
    ∃ y ∈ body E \ S, LocalRun (130 + (n + 37)) Set.univ S
      (insert y (S \ {(x, 40 * A.2 + 39)})) := by
  obtain ⟨y, hy, hf⟩ := next_fill hAE hne
  refine ⟨y, hy, ?_⟩
  have hq : ((40 * A.1 + 4 * 1, 40 * A.2 + 4 * 1) : Cell) ∈ S :=
    hU _ _ (by omega) (by omega) (by omega) (by omega)
  have r1 := (hf S (40 * A.1 + 4 * 1, 40 * A.2 + 4 * 1) (fun _ _ => Iff.rfl)
    (fun p hp => absurd (hA hp.1) hp.2)
    ⟨1, 1, by omega, by omega, by omega, by omega, rfl⟩ hq).window (Set.subset_univ _)
  have r2 := to_top (U := insert y S) lo hi (40 * A.2) (40 * A.1 + 4 * 1) x (4 * 1) n (by omega)
    (by omega) (fun s t a1 a2 a3 a4 => Or.inr (hU s t a1 a2 a3 a4)) (by omega) (by omega) h3 h4
    (fun s a1 a2 => Or.inr (ht s a1 a2)) (by
      rintro (h | h)
      · have h1 := hy.1.1.2.2.2
        rw [← h, hrow] at h1
        simp only at h1
        omega
      · exact h40 h) (by omega) (by omega)
  rw [insert_diff_comm' hy.2 hq] at r2
  rw [insert_diff_comm' hy.2 (ht x (by omega) (by omega))] at r2
  exact r1.append r2

/-- A bottom corner `(x, Y)` of a block with full rows is filled; the hole leaves at the top of the column
`x'` of the same block. -/
theorem corner_step {S : Set Cell} (lo x δ Y x' : ℤ)
    (hx : (x = lo ∧ δ = 1) ∨ (x = lo + 39 ∧ δ = -1)) (hy : ((x, Y) : Cell) ∉ S)
    (hU : ∀ s t, lo ≤ s → s ≤ lo + 39 → Y + 1 ≤ t → t ≤ Y + 38 → ((s, t) : Cell) ∈ S)
    (h2 : ((x + δ, Y) : Cell) ∈ S)
    (h3 : ∀ t, Y + 1 ≤ t → t ≤ Y + 2 → ((x - δ, t) : Cell) ∈ S → ((x - δ, t + 1) : Cell) ∈ S)
    (h4 : lo + 1 ≤ x') (h5 : x' ≤ lo + 38)
    (ht : ∀ s, x' - 1 ≤ s → s ≤ x' + 1 → ((s, Y + 39) : Cell) ∈ S)
    (h40 : ((x', Y + 40) : Cell) ∉ S) :
    LocalRun 78 Set.univ S (insert (x, Y) (S \ {(x', Y + 39)})) := by
  have hU' : ∀ s t, lo ≤ s → s ≤ lo + 39 → Y + 1 ≤ t → t ≤ Y + 38 →
      ((s, t) : Cell) ∈ insert ((x, Y) : Cell) S := fun s t a1 a2 a3 a4 => Or.inr (hU s t a1 a2 a3 a4)
  have hc : ∀ t, Y + 1 ≤ t → t ≤ Y + 2 → ((x - δ, t) : Cell) ∈ insert ((x, Y) : Cell) S →
      ((x - δ, t + 1) : Cell) ∈ insert ((x, Y) : Cell) S := by
    rintro t a1 a2 (h | h)
    · have := Prod.mk.inj h
      omega
    · exact Or.inr (h3 t a1 a2 h)
  have m1 := slide_xy (U := insert ((x, Y) : Cell) S) x Y 0 1 δ 0 x (Y + 1) (by omega) (by omega)
    (by omega) (Or.inl rfl) (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (pair_mem (U := insert ((x, Y) : Cell) S) (Or.inr h2) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (fun h => pair_mem (hc (Y + 1) (by omega) (by omega) (pair_mem h (by omega) (by omega)))
      (by omega) (by omega))
  have m2 := slide_xy (U := insert ((x, Y) : Cell) S) x (Y + 1) 0 1 δ 0 x (Y + 2) (by omega)
    (by omega) (by omega) (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (fun h => pair_mem (hc (Y + 2) (by omega) (by omega) (pair_mem h (by omega) (by omega)))
      (by omega) (by omega))
  have m3 := slide_xy (U := insert ((x, Y) : Cell) S) x (Y + 2) δ 0 0 1 (x + δ) (Y + 2) (by omega)
    (by omega) (by omega) (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (hU' _ _ (by omega) (by omega) (by omega) (by omega))
    (fun _ => hU' _ _ (by omega) (by omega) (by omega) (by omega))
  have m4 := to_top (U := insert ((x, Y) : Cell) S) lo (lo + 39) Y (x + δ) x' 2 38 (by omega)
    (by omega) hU' (by omega) (by omega) (by omega) (by omega)
    (fun s a1 a2 => Or.inr (ht s a1 a2)) (by
      rintro (h | h)
      · have := Prod.mk.inj h
        omega
      · exact h40 h) (by omega) (by omega)
  have m := ((m1.append m2).append m3).append m4
  rw [insert_diff_self hy, insert_diff_comm' hy (ht x' (by omega) (by omega))] at m
  exact m.mono (by omega)

/-! ## Counting -/

theorem rect_card {S : Set Cell} (w h : ℕ) (X Y : ℤ)
    (hS : ∀ p ∈ S, X ≤ p.1 ∧ p.1 < X + w ∧ Y ≤ p.2 ∧ p.2 < Y + h) : S.ncard ≤ w * h := by
  classical
  have hsub : S ⊆ ↑(((Finset.range w) ×ˢ (Finset.range h)).image
      (fun q : ℕ × ℕ => ((X + (q.1 : ℤ), Y + (q.2 : ℤ)) : Cell))) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hS p hp
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨((p.1 - X).toNat, (p.2 - Y).toNat),
      Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, Prod.ext ?_ ?_⟩)
    · change (p.1 - X).toNat < w; omega
    · change (p.2 - Y).toNat < h; omega
    · change X + ((p.1 - X).toNat : ℤ) = p.1; omega
    · change Y + ((p.2 - Y).toNat : ℤ) = p.2; omega
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-! ## Phase 1: the two end blocks -/

/-- The tops of the middle columns of the blocks `1, ..., k` of the chain. -/
def UsedTop (b₁ b₂ k : ℤ) (p : Cell) : Prop :=
  ∃ l : ℤ, 1 ≤ l ∧ l ≤ k ∧ p.1 = 40 * b₁ + 40 * l + 20 ∧ p.2 = 40 * b₂ + 39

/-- The state in phase 1: a chain of `m` blocks of which at most the cells of `UsedTop` are gone. -/
def EndInv (b₁ b₂ m k : ℤ) (S : Set Cell) : Prop :=
  (∀ p ∈ S, 40 * b₁ - 40 ≤ p.1 ∧ p.1 < 40 * b₁ + 40 * m + 40 ∧ 40 * b₂ ≤ p.2 ∧ p.2 < 40 * b₂ + 40) ∧
    ∀ i : ℤ, 0 ≤ i → i < m → ∀ p ∈ body (b₁ + i, b₂), p ∈ S ∨ UsedTop b₁ b₂ k p

theorem fill_end {b₁ b₂ m a e : ℤ} {n : ℕ} (hn : 40 * m ≤ n)
    (hae : (a = 0 ∧ e = -1) ∨ (a = m - 1 ∧ e = m)) (f : ℕ) :
    ∀ (k : ℤ) (S : Set Cell), (body (b₁ + e, b₂) \ S).ncard = f → 0 ≤ k → k + f + 2 ≤ m →
      EndInv b₁ b₂ m k S → ∃ (T : ℕ) (S' : Set Cell), ParRun T S S' ∧ T ≤ f * (167 + n) ∧
        EndInv b₁ b₂ m (k + f) S' ∧ body (b₁ + e, b₂) ⊆ S' ∧
        ∀ p ∈ S, p ∈ S' ∨ UsedTop b₁ b₂ (k + f) p := by
  have hfin : ∀ S : Set Cell, (body (b₁ + e, b₂) \ S).Finite := fun S =>
    (blk_finite _).subset fun p hp => hp.1.1
  induction f with
  | zero =>
    intro k S hf hk hm hI
    have e0 : k + ((0 : ℕ) : ℤ) = k := by simp
    rw [e0]
    refine ⟨0, S, ParRun.nil S, Nat.zero_le _, hI, fun p hp => ?_, fun p hp => Or.inl hp⟩
    by_contra h
    have h1 : p ∈ body (b₁ + e, b₂) \ S := ⟨hp, h⟩
    rw [(Set.ncard_eq_zero (hfin S)).1 hf] at h1
    exact h1
  | succ f ih =>
    intro k S hf hk hm hI
    push_cast at hm
    obtain ⟨hR, hB⟩ := hI
    have hadj : grid.Adj ((b₁ + a, b₂) : Cell) (b₁ + e, b₂) := by
      refine ⟨(e - a, 0), mem_unit4_iff.2 ?_, Prod.ext ?_ ?_⟩
      · rcases hae with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by change e - a = -1; omega, rfl⟩))
        · exact Or.inl ⟨by change e - a = 1; omega, rfl⟩
      · change b₁ + e = b₁ + a + (e - a); omega
      · simp
    have hA : body ((b₁ + a, b₂) : Cell) ⊆ S := by
      intro p hp
      rcases hB a (by omega) (by omega) p hp with h | ⟨l, l1, l2, l3, l4⟩
      · exact h
      · simp only [body, blk, Set.mem_ofPred_eq] at hp
        omega
    have hU : ∀ s t, 40 * b₁ ≤ s → s ≤ 40 * b₁ + 40 * m - 1 → 40 * b₂ + 1 ≤ t →
        t ≤ 40 * b₂ + 38 → ((s, t) : Cell) ∈ S := by
      intro s t a1 a2 a3 a4
      rcases hB ((s - 40 * b₁) / 40) (by omega) (by omega) (s, t) (by
        simp only [body, blk, Set.mem_ofPred_eq]; omega) with h | ⟨l, l1, l2, l3, l4⟩
      · exact h
      · simp only at l4
        omega
    have ht : ∀ s, 40 * b₁ + 40 * (k + 1) + 20 - 1 ≤ s → s ≤ 40 * b₁ + 40 * (k + 1) + 20 + 1 →
        ((s, 40 * b₂ + 39) : Cell) ∈ S := by
      intro s a1 a2
      rcases hB (k + 1) (by omega) (by omega) (s, 40 * b₂ + 39) (by
        simp only [body, blk, Set.mem_ofPred_eq]; omega) with h | ⟨l, l1, l2, l3, l4⟩
      · exact h
      · simp only at l3
        omega
    have hne : (body (b₁ + e, b₂) \ S).Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero ?_
      omega
    obtain ⟨y, hy, hrun⟩ := end_step (S := S) (40 * b₁) (40 * b₁ + 40 * m - 1)
      (40 * b₁ + 40 * (k + 1) + 20) n hadj rfl hA hne hU (by simp only; omega) (by simp only; omega)
      (by omega) (by omega) (by omega) ht (fun h => by
        have := (hR _ h).2.2.2
        simp only at this
        omega)
    simp only at hrun
    set z : Cell := (40 * b₁ + 40 * (k + 1) + 20, 40 * b₂ + 39) with hz
    have hy1 := hy.1
    simp only [body, blk, Set.mem_ofPred_eq] at hy1
    have hzE : z ∉ body (b₁ + e, b₂) := by
      intro h
      simp only [hz, body, blk, Set.mem_ofPred_eq] at h
      omega
    have hzu : UsedTop b₁ b₂ (k + 1) z := ⟨k + 1, by omega, le_rfl, rfl, rfl⟩
    have hinv : EndInv b₁ b₂ m (k + 1) (insert y (S \ {z})) := by
      refine ⟨?_, fun i i1 i2 p hp => ?_⟩
      · rintro p (h | h)
        · rw [h]; omega
        · exact hR p h.1
      · by_cases h1 : p = z
        · rw [h1]; exact Or.inr hzu
        rcases hB i i1 i2 p hp with h | ⟨l, l1, l2, l3⟩
        · exact Or.inl (Or.inr ⟨h, h1⟩)
        · exact Or.inr ⟨l, l1, by omega, l3⟩
    have hs : body (b₁ + e, b₂) \ insert y (S \ {z}) = (body (b₁ + e, b₂) \ S) \ {y} := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun h3 => h2 (Or.inr ⟨h3, fun h4 => hzE (by rw [← show p = z from h4]; exact h1)⟩)⟩,
          fun h3 => h2 (Or.inl h3)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, ?_⟩
        rintro (h4 | h4)
        · exact h3 h4
        · exact h2 h4.1
    have hc : (body (b₁ + e, b₂) \ insert y (S \ {z})).ncard = f := by
      rw [hs, Set.ncard_sdiff_singleton_of_mem hy]
      omega
    obtain ⟨T, S', h1, h2, h3, h4, h5⟩ := ih (k + 1) _ hc (by omega) (by omega) hinv
    have ek : k + ((f + 1 : ℕ) : ℤ) = k + 1 + f := by push_cast; ring
    rw [ek]
    refine ⟨130 + (n + 37) + T, S', hrun.parRun.append h1, ?_, h3, h4, fun p hp => ?_⟩
    · rw [Nat.succ_mul]
      omega
    · by_cases h6 : p = z
      · right
        rw [h6]
        exact ⟨k + 1, by omega, by omega, rfl, rfl⟩
      · exact h5 p (Or.inr ⟨hp, h6⟩)

/-! ## Phase 2: the bottom corners -/

/-- The state in phase 2 for `M` blocks from the column `L` on: the inner rows are full, the bottom row is
full up to the block `j` and else up to the corners, and the tops to be used later are there. -/
structure CorInv (L Y M j : ℤ) (S : Set Cell) : Prop where
  rect : ∀ p ∈ S, L ≤ p.1 ∧ p.1 < L + 40 * M ∧ Y ≤ p.2 ∧ p.2 < Y + 40
  full : ∀ s t, L ≤ s → s < L + 40 * M → Y + 1 ≤ t → t ≤ Y + 38 → ((s, t) : Cell) ∈ S
  bot : ∀ i c : ℤ, 0 ≤ i → i < M → 0 ≤ c → c ≤ 39 → (i < j ∨ (1 ≤ c ∧ c ≤ 38)) →
    ((L + 40 * i + c, Y) : Cell) ∈ S
  top : ∀ i c : ℤ, j ≤ i → 0 ≤ i → i < M → ((9 ≤ c ∧ c ≤ 11) ∨ (29 ≤ c ∧ c ≤ 31)) →
    ((L + 40 * i + c, Y + 39) : Cell) ∈ S

/-- One corner: filled, if it is empty. -/
theorem corner_half {L Y M j : ℤ} {S : Set Cell} (hj : 0 ≤ j) (hjM : j < M) (x δ x' : ℤ)
    (hx : (x = L + 40 * j ∧ δ = 1) ∨ (x = L + 40 * j + 39 ∧ δ = -1))
    (hR : ∀ p ∈ S, L ≤ p.1 ∧ p.1 < L + 40 * M ∧ Y ≤ p.2 ∧ p.2 < Y + 40)
    (hF : ∀ s t, L ≤ s → s < L + 40 * M → Y + 1 ≤ t → t ≤ Y + 38 → ((s, t) : Cell) ∈ S)
    (h2 : ((x + δ, Y) : Cell) ∈ S) (h4 : L + 40 * j + 1 ≤ x') (h5 : x' ≤ L + 40 * j + 38)
    (ht : ∀ s, x' - 1 ≤ s → s ≤ x' + 1 → ((s, Y + 39) : Cell) ∈ S) :
    ∃ S', ParRun 78 S S' ∧ ((x, Y) : Cell) ∈ S' ∧ (∀ p ∈ S, p ∈ S' ∨ p = (x', Y + 39)) ∧
      ∀ p ∈ S', p ∈ S ∨ p = (x, Y) := by
  by_cases hy : ((x, Y) : Cell) ∈ S
  · exact ⟨S, (LocalRun.idle 78 Set.univ S).parRun, hy, fun p hp => Or.inl hp, fun p hp => Or.inl hp⟩
  have h := corner_step (S := S) (L + 40 * j) x δ Y x' hx hy
    (fun s t a1 a2 a3 a4 => hF s t (by omega) (by omega) a3 a4) h2
    (fun t a1 a2 a3 => by
      have := hR _ a3
      simp only at this
      exact hF _ _ (by omega) (by omega) (by omega) (by omega)) h4 h5 ht (fun h => by
      have := (hR _ h).2.2.2
      simp only at this
      omega)
  refine ⟨_, h.parRun, Or.inl rfl, fun p hp => ?_, ?_⟩
  · by_cases h1 : p = (x', Y + 39)
    · exact Or.inr h1
    · exact Or.inl (Or.inr ⟨hp, h1⟩)
  · rintro p (h1 | h1)
    · exact Or.inr h1
    · exact Or.inl h1.1

/-- Both corners of the block `j`. -/
theorem corner_block {L Y M j : ℤ} {S : Set Cell} (hj : 0 ≤ j) (hjM : j < M)
    (h : CorInv L Y M j S) : ∃ S', ParRun 156 S S' ∧ CorInv L Y M (j + 1) S' := by
  obtain ⟨S₁, r1, a1, a2, a3⟩ := corner_half hj hjM (L + 40 * j) 1 (L + 40 * j + 10)
    (Or.inl ⟨rfl, rfl⟩) h.rect h.full (h.bot j 1 hj hjM (by omega) (by omega) (by omega)) (by omega)
    (by omega) (fun s b1 b2 => pair_mem (h.top j (s - L - 40 * j) le_rfl hj hjM (by omega))
      (by omega) rfl)
  have hR1 : ∀ p ∈ S₁, L ≤ p.1 ∧ p.1 < L + 40 * M ∧ Y ≤ p.2 ∧ p.2 < Y + 40 := by
    intro p hp
    rcases a3 p hp with h1 | h1
    · exact h.rect p h1
    · rw [h1]; simp only; omega
  have keep1 : ∀ s t : ℤ, ((s, t) : Cell) ∈ S → (s ≠ L + 40 * j + 10 ∨ t ≠ Y + 39) →
      ((s, t) : Cell) ∈ S₁ := by
    intro s t h1 h2
    rcases a2 _ h1 with h3 | h3
    · exact h3
    · have := Prod.mk.inj h3
      omega
  have hF1 : ∀ s t, L ≤ s → s < L + 40 * M → Y + 1 ≤ t → t ≤ Y + 38 → ((s, t) : Cell) ∈ S₁ :=
    fun s t b1 b2 b3 b4 => keep1 s t (h.full s t b1 b2 b3 b4) (by omega)
  obtain ⟨S₂, r2, c1, c2, c3⟩ := corner_half hj hjM (L + 40 * j + 39) (-1) (L + 40 * j + 30)
    (Or.inr ⟨rfl, rfl⟩) hR1 hF1 (pair_mem (keep1 _ _ (h.bot j 38 hj hjM (by omega) (by omega)
      (by omega)) (by omega)) (by omega) rfl) (by omega) (by omega) (fun s b1 b2 =>
      keep1 _ _ (pair_mem (h.top j (s - L - 40 * j) le_rfl hj hjM (by omega)) (by omega) rfl)
        (by omega))
  have keep2 : ∀ s t : ℤ, ((s, t) : Cell) ∈ S₁ → (s ≠ L + 40 * j + 30 ∨ t ≠ Y + 39) →
      ((s, t) : Cell) ∈ S₂ := by
    intro s t h1 h2
    rcases c2 _ h1 with h3 | h3
    · exact h3
    · have := Prod.mk.inj h3
      omega
  refine ⟨S₂, r1.append r2, ⟨fun p hp => ?_, fun s t b1 b2 b3 b4 =>
    keep2 s t (hF1 s t b1 b2 b3 b4) (by omega), fun i c b1 b2 b3 b4 b5 => ?_,
    fun i c b1 b2 b3 b4 => ?_⟩⟩
  · rcases c3 p hp with h1 | h1
    · exact hR1 p h1
    · rw [h1]; simp only; omega
  · by_cases hc : i = j ∧ c = 0
    · exact keep2 _ _ (pair_mem a1 (by omega) rfl) (by omega)
    by_cases hc' : i = j ∧ c = 39
    · exact pair_mem c1 (by omega) rfl
    · exact keep2 _ _ (keep1 _ _ (h.bot i c b1 b2 b3 b4 (by omega)) (by omega)) (by omega)
  · exact keep2 _ _ (keep1 _ _ (h.top i c (by omega) b2 b3 b4) (by omega)) (by omega)

theorem corner_all {L Y M : ℤ} (n : ℕ) : ∀ (j : ℤ) (S : Set Cell), 0 ≤ j → j + n = M →
    CorInv L Y M j S → ∃ (T : ℕ) (S' : Set Cell), ParRun T S S' ∧ T ≤ n * 156 ∧ CorInv L Y M M S' := by
  induction n with
  | zero =>
    intro j S hj hM h
    have e0 : j = M := by push_cast at hM; omega
    exact ⟨0, S, ParRun.nil S, Nat.zero_le _, e0 ▸ h⟩
  | succ n ih =>
    intro j S hj hM h
    push_cast at hM
    obtain ⟨S₁, r1, h1⟩ := corner_block hj (by omega) h
    obtain ⟨T, S₂, r2, hT, h2⟩ := ih (j + 1) S₁ (by omega) (by omega) h1
    exact ⟨156 + T, S₂, r1.append r2, by omega, h2⟩

/-- After phase 2 the shape is a skyline. -/
theorem CorInv.skyline {L Y : ℤ} {M : ℕ} {S : Set Cell} (hM : 0 < M) (h : CorInv L Y M M S) :
    Skyline S := by
  classical
  refine ⟨Y, L, 40 * M, fun c => if ((c, Y + 39) : Cell) ∈ S then 40 else 39, by omega,
    fun c _ _ => ?_, ?_⟩
  · by_cases hc : ((c, Y + 39) : Cell) ∈ S
    · simp [hc]
    · simp [hc]
  · ext ⟨s, t⟩
    constructor
    · intro hp
      obtain ⟨h1, h2, h3, h4⟩ := h.rect _ hp
      refine ⟨h1, by push_cast; exact h2, h3, ?_⟩
      change t < Y + ((if ((s, Y + 39) : Cell) ∈ S then 40 else 39 : ℕ) : ℤ)
      simp only at h4
      by_cases hc : ((s, Y + 39) : Cell) ∈ S
      · simp only [hc, ite_true]; push_cast; omega
      · have : t ≠ Y + 39 := fun e => hc (e ▸ hp)
        simp only [hc, ite_false]; push_cast; omega
    · rintro ⟨h1, h2, h3, h4⟩
      change t < Y + ((if ((s, Y + 39) : Cell) ∈ S then 40 else 39 : ℕ) : ℤ) at h4
      simp only at h1 h2 h3
      push_cast at h2
      by_cases h0 : t = Y
      · exact pair_mem (h.bot ((s - L) / 40) ((s - L) % 40) (by omega) (by omega) (by omega)
          (by omega) (by omega)) (by omega) h0
      by_cases h9 : t ≤ Y + 38
      · exact h.full s t h1 h2 (by omega) h9
      by_cases hc : ((s, Y + 39) : Cell) ∈ S
      · simp only [hc, ite_true] at h4
        push_cast at h4
        exact pair_mem hc rfl (by omega)
      · simp only [hc, ite_false] at h4
        push_cast at h4
        omega

/-! ## The finish -/

/-- **Long chains.** A chain of `m ≥ 3202` blocks reaches a skyline by a parallel run (one module at a
time) of at most `600000 m + 600000` steps. -/
theorem long_chain {b₁ b₂ : ℤ} {m : ℕ} (hm : 3202 ≤ m) {G : Set Cell}
    (hB : ∀ i : ℕ, i < m → body (b₁ + i, b₂) ⊆ G)
    (hR : ∀ p ∈ G, ∃ i : ℤ, -1 ≤ i ∧ i ≤ m ∧ p ∈ blk (b₁ + i, b₂)) :
    ∃ (T : ℕ) (H : Set Cell), ParRun T G H ∧ Skyline H ∧ T ≤ 600000 * m + 600000 := by
  have hcard : ∀ (e : ℤ) (S : Set Cell), (body (b₁ + e, b₂) \ S).ncard ≤ 1600 := fun e S => by
    refine rect_card 40 40 (40 * (b₁ + e)) (40 * b₂) fun p hp => ?_
    have := hp.1
    simp only [body, blk, Set.mem_ofPred_eq] at this
    push_cast
    omega
  have hI : EndInv b₁ b₂ m 0 G := by
    refine ⟨fun p hp => ?_, fun i i1 i2 p hp => ?_⟩
    · obtain ⟨i, i1, i2, h⟩ := hR p hp
      simp only [blk, Set.mem_ofPred_eq] at h
      omega
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le i1
      exact Or.inl (hB j (by omega) hp)
  have c1 := hcard (-1) G
  obtain ⟨T₁, S₁, r1, t1, I1, f1, -⟩ := fill_end (n := 40 * m) (a := 0) (e := -1)
    (by push_cast; omega) (Or.inl ⟨rfl, rfl⟩) _ 0 G rfl le_rfl (by omega) hI
  have c2 := hcard m S₁
  obtain ⟨T₂, S₂, r2, t2, I2, f2, g2⟩ := fill_end (n := 40 * m) (a := m - 1) (e := m)
    (by push_cast; omega) (Or.inr ⟨rfl, rfl⟩) _ _ S₁ rfl (by omega) (by omega) I1
  generalize hk : (0 : ℤ) + ((body (b₁ + -1, b₂) \ G).ncard : ℤ) +
    ((body (b₁ + (m : ℤ), b₂) \ S₁).ncard : ℤ) = k at I2 g2
  have hkm : k + 2 ≤ m := by omega
  have all : ∀ i : ℤ, -1 ≤ i → i ≤ m → ∀ p ∈ body (b₁ + i, b₂), p ∈ S₂ ∨ UsedTop b₁ b₂ k p := by
    intro i i1 i2 p hp
    by_cases h1 : i = -1
    · subst h1
      exact g2 p (f1 hp)
    by_cases h2 : i = m
    · subst h2
      exact Or.inl (f2 hp)
    · exact I2.2 i (by omega) (by omega) p hp
  have hC : CorInv (40 * b₁ - 40) (40 * b₂) ((m + 2 : ℕ) : ℤ) 0 S₂ := by
    refine ⟨fun p hp => ?_, fun s t a1 a2 a3 a4 => ?_, fun i c a1 a2 a3 a4 a5 => ?_,
      fun i c _ a2 a3 a4 => ?_⟩
    · have := I2.1 p hp
      push_cast
      omega
    · push_cast at a2
      rcases all ((s - 40 * b₁) / 40) (by omega) (by omega) (s, t) (by
        simp only [body, blk, Set.mem_ofPred_eq]; omega) with h | ⟨l, l1, l2, l3, l4⟩
      · exact h
      · simp only at l4
        omega
    · push_cast at a2
      rcases all (i - 1) (by omega) (by omega) (40 * b₁ - 40 + 40 * i + c, 40 * b₂) (by
        simp only [body, blk, Set.mem_ofPred_eq]; omega) with h | ⟨l, l1, l2, l3, l4⟩
      · exact h
      · simp only at l4
        omega
    · push_cast at a3
      rcases all (i - 1) (by omega) (by omega) (40 * b₁ - 40 + 40 * i + c, 40 * b₂ + 39) (by
        simp only [body, blk, Set.mem_ofPred_eq]; omega) with h | ⟨l, l1, l2, l3, l4⟩
      · exact h
      · simp only at l3
        omega
  obtain ⟨T₃, S₃, r3, t3, h3⟩ := corner_all (m + 2) 0 S₂ le_rfl (by omega) hC
  refine ⟨T₁ + T₂ + T₃, S₃, (r1.append r2).append r3, h3.skyline (by omega), ?_⟩
  have u1 := t1.trans (Nat.mul_le_mul_right (167 + 40 * m) c1)
  have u2 := t2.trans (Nat.mul_le_mul_right (167 + 40 * m) c2)
  omega

/-- **Obligation E** of the second design, from `SmallStmt`: long chains by `long_chain`, and the others
have at most `1600 * 3203` modules. -/
theorem finishStmt_of_small (hS : SmallStmt) : FinishStmt := by
  obtain ⟨K, hK⟩ := hS (1600 * 3203 + 1)
  refine ⟨K + 600000, fun G hG hf hch => ?_⟩
  obtain ⟨⟨b₁, b₂⟩, m, hm, hB, hR⟩ := hch
  simp only at hB hR
  by_cases hlt : G.ncard < 1600 * 3203 + 1
  · obtain ⟨x, T, H, h1, h2, h3⟩ := hK G hG hf hlt
    refine ⟨x, T, H, h1, h2, h3.trans ?_⟩
    have : 0 ≤ (K + 600000) * G.ncard := Nat.zero_le _
    omega
  have hup : G.ncard ≤ (40 * (m + 2)) * 40 := by
    refine rect_card _ _ (40 * b₁ - 40) (40 * b₂) fun p hp => ?_
    obtain ⟨i, i1, i2, h⟩ := hR p hp
    simp only [blk, Set.mem_ofPred_eq] at h
    push_cast
    omega
  have hlow : m ≤ G.ncard := by
    have hinj : Set.InjOn (fun i : ℕ => ((40 * b₁ + 40 * (i : ℤ) + 20, 40 * b₂ + 20) : Cell))
        (Set.Iio m) := by
      intro i _ j _ h
      have := (Prod.mk.inj h).1
      omega
    have h1 : ((fun i : ℕ => ((40 * b₁ + 40 * (i : ℤ) + 20, 40 * b₂ + 20) : Cell)) ''
        Set.Iio m).ncard = m := by
      rw [hinj.ncard_image, Set.ncard_eq_toFinset_card']
      simp
    rw [← h1]
    refine Set.ncard_le_ncard ?_ hf
    rintro _ ⟨i, hi, rfl⟩
    refine hB i hi ?_
    simp only [body, blk, Set.mem_ofPred_eq]
    omega
  obtain ⟨T, H, hr, hH, hT⟩ := long_chain (by omega) hB hR
  obtain ⟨⟨x, hx⟩, -⟩ := parRun_good hr hG hf
  refine ⟨x, T, H, hx, hH, hT.trans ?_⟩
  have h2 : (K + 600000) * G.ncard = K * G.ncard + 600000 * G.ncard := by ring
  rw [h2]
  omega

/-- The assembly of the second design with the proved obligations F, H and E: three are left. -/
theorem compactSkyline_of_blocks' (hB : BirthStmt) (hS : SmallStmt) (hP : PlanStmt) :
    CompactSkyline :=
  compactSkyline_of_blocks hB hS fillStmt hopStmt hP (finishStmt_of_small hS)

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two
